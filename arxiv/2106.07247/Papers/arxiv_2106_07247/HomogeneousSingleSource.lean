module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import «Papers».arxiv_2106_07247.StochasticHybridSystem
import Mathlib.Tactic

/-!
# Age of Information in Homogeneous Single-Source Multiple-Server Networks

This module formalizes the virtual-server Stochastic Hybrid System reduction and closed-form
average Age of Information for a homogeneous single-source `n`-server LCFS network from
Section III-A of Alireza Javani, Marwen Zorgui, and Zhiying Wang, *Age of Information for
Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.homoArrivalMap` and `homoArrivalMatrix`: continuous age-vector
  transformation and reset matrix `A_l` (`0 \le l \le n - 1`) when a fresh status update arrives
  at virtual server `l + 1` and reorders virtual servers `1, \dots, l + 1`.
* `Papers.arxiv_2106_07247.homoDeliveryMap` and `homoDeliveryMatrix`: continuous age-vector
  transformation and reset matrix `A_l` (`n \le l \le 2n - 1`, indexed by `k = l - n : Fin n`)
  when virtual server `k + 1` delivers its update under fake-update and fake-preemption reduction.
* `Papers.arxiv_2106_07247.homoSingleSHS`, `isStationaryDist_homoSingleSHS`, and
  `isYatesBalance_homoSingleSHS_iff`: the single-state reduced SHS (`Q = \{0\}`, `2n` self-loop
  transitions) and componentwise Yates balance characterization.
* `Papers.arxiv_2106_07247.homoSingleFactor`, `homoSingleRhoFactor`, `homoSingleW`,
  `homoSingleV`, `homoSingleAoI`, `isYatesSolution_homoSingleV`,
  `eq_homoSingleV_of_isYatesBalance`, `homoSingle_average_aoi_eq`, and
  `homoSingle_trajectory_average_aoi_eq`: explicit product formulas, existence, strict positivity,
  uniqueness, forward moment-trajectory AoI convergence, and closed-form average AoI, with the
  single-server boundary evaluation `homoSingleAoI_one`.

## Source correspondence

* Section III-A, Table I and Equations (4)-(5) (lines 294-385, Figure 3
  `\label{fig3}`): `homoArrivalMap`, `homoArrivalMatrix`, `vecMul_homoArrivalMatrix`,
  `homoDeliveryMap`, `homoDeliveryMatrix`, `vecMul_homoDeliveryMatrix`, `homoSingleSHS`,
  `homoSingleSHS_rate_nonneg`, `homoSingleSHS_A_nonneg`, `homoSingleSHS_b_mul_one_pos`,
  `isStationaryDist_homoSingleSHS`.
* Section III-A, Theorem 1 and Equations (6)-(12) (`\label{AoI_single_source}`, lines 390-516):
  `isYatesBalance_homoSingleSHS_iff`, `homoSingle_coord_zero_eq`,
  `homoSingle_coord_one_eq`, `homoSingle_coord_ge_two_eq`, `homoSingle_diff_recurrence`,
  `homoSingle_diff_two_eq`, `homoSingle_diff_eq_homoSingleW`, `homoSingle_mean_server_age_eq`,
  `isYatesSolution_homoSingleV`, `eq_homoSingleV_of_isYatesBalance`, `homoSingle_average_aoi_eq`,
  `homoSingle_trajectory_average_aoi_eq`.
* Section III-A, closed form for `n = 1` (lines 403-409): `homoSingleAoI_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2106_07247

/-! ### Virtual-Server Reset Maps and Matrices -/

/-- Continuous age-state transformation upon arrival of a fresh status update at virtual server
`l + 1` (`l : Fin n`):
`(x_0, x_1, \dots, x_n) \mapsto (x_0, 0, x_1, \dots, x_l, x_{l+2}, \dots, x_n)`. -/
def homoArrivalMap (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = 0 then x 0 else if (j : ℕ) = 1 then 0
  else if (j : ℕ) ≤ (l : ℕ) + 1 then x ⟨(j : ℕ) - 1, by omega⟩ else x j
@[simp] theorem homoArrivalMap_zero (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) :
    homoArrivalMap n l x 0 = x 0 := by unfold homoArrivalMap; rfl
@[simp] theorem homoArrivalMap_one (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) (h1 : 1 < n + 1) :
    homoArrivalMap n l x ⟨1, h1⟩ = 0 := by unfold homoArrivalMap; simp
theorem homoArrivalMap_of_le (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj2 : 2 ≤ (j : ℕ)) (hjl : (j : ℕ) ≤ (l : ℕ) + 1) :
    homoArrivalMap n l x j = x ⟨(j : ℕ) - 1, by omega⟩ := by
  unfold homoArrivalMap; simp [show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega, hjl]
theorem homoArrivalMap_of_gt (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hjl : (l : ℕ) + 1 < (j : ℕ)) :
    homoArrivalMap n l x j = x j := by
  unfold homoArrivalMap
  simp [show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega, show ¬ (j : ℕ) ≤ (l : ℕ) + 1 by omega]

/-- Continuous-state reset matrix `A_l` (`l : Fin n`) representing an update arrival at virtual
server `l + 1` in the homogeneous single-source `n`-server SHS. -/
def homoArrivalMatrix (n : ℕ) (l : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r c ↦
  if (c : ℕ) = 0 then if r = 0 then 1 else 0 else if (c : ℕ) = 1 then 0
  else if (c : ℕ) ≤ (l : ℕ) + 1 then if r = ⟨(c : ℕ) - 1, by omega⟩ then 1 else 0
  else if r = c then 1 else 0
/-- Right-multiplying a row vector `x` by `homoArrivalMatrix n l` implements `homoArrivalMap n l`:
`\mathbf{x} A_l = (x_0, 0, x_1, \dots, x_l, x_{l+2}, \dots, x_n)`. -/
@[simp] theorem vecMul_homoArrivalMatrix (n : ℕ) (l : Fin n) (x : Fin (n + 1) → ℝ) :
    Matrix.vecMul x (homoArrivalMatrix n l) = homoArrivalMap n l x := by
  ext c; simp only [Matrix.vecMul, dotProduct, homoArrivalMatrix, homoArrivalMap]
  split_ifs with hc0 hc1 hcl <;> simp

/-- Continuous age-state transformation upon delivery of a status update from virtual server
`k + 1` (`k : Fin n`) under fake-update and fake-preemption reduction:
`(x_0, x_1, \dots, x_n) \mapsto (x_{k+1}, x_1, \dots, x_k, x_{k+1}, \dots, x_{k+1})`. -/
def homoDeliveryMap (n : ℕ) (k : Fin n) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = 0 then x k.succ else if (j : ℕ) ≤ (k : ℕ) then x j else x k.succ
@[simp] theorem homoDeliveryMap_zero (n : ℕ) (k : Fin n) (x : Fin (n + 1) → ℝ) :
    homoDeliveryMap n k x 0 = x k.succ := by unfold homoDeliveryMap; rfl
theorem homoDeliveryMap_of_le (n : ℕ) (k : Fin n) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj0 : (j : ℕ) ≠ 0) (hjk : (j : ℕ) ≤ (k : ℕ)) :
    homoDeliveryMap n k x j = x j := by unfold homoDeliveryMap; simp [hj0, hjk]
theorem homoDeliveryMap_of_gt (n : ℕ) (k : Fin n) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hjk : (k : ℕ) < (j : ℕ)) :
    homoDeliveryMap n k x j = x k.succ := by
  unfold homoDeliveryMap; simp [show (j : ℕ) ≠ 0 by omega, show ¬ (j : ℕ) ≤ (k : ℕ) by omega]

/-- Continuous-state reset matrix `A_{n+k}` (`k : Fin n`) representing delivery of an update from
virtual server `k + 1` to the monitor in the homogeneous single-source `n`-server SHS. -/
def homoDeliveryMatrix (n : ℕ) (k : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r c ↦
  if (c : ℕ) = 0 then if r = k.succ then 1 else 0
  else if (c : ℕ) ≤ (k : ℕ) then if r = c then 1 else 0 else if r = k.succ then 1 else 0
/-- Right-multiplying a row vector `x` by `homoDeliveryMatrix n k` implements
`homoDeliveryMap n k`:
`\mathbf{x} A_{n+k} = (x_{k+1}, x_1, \dots, x_k, x_{k+1}, \dots, x_{k+1})`. -/
@[simp] theorem vecMul_homoDeliveryMatrix (n : ℕ) (k : Fin n) (x : Fin (n + 1) → ℝ) :
    Matrix.vecMul x (homoDeliveryMatrix n k) = homoDeliveryMap n k x := by
  ext c; simp only [Matrix.vecMul, dotProduct, homoDeliveryMatrix, homoDeliveryMap]
  split_ifs with hc0 hck <;> simp

/-! ### Reduced Single-State SHS Model -/

/-- The reduced single-state Stochastic Hybrid System for a homogeneous single-source `n`-server
LCFS network with per-server arrival rate `\lambda` and service rate `\mu`. The discrete state
space is `Unit` (`\mathcal{Q} = \{0\}`), and the `2n` transitions (`Fin n ⊕ Fin n`) comprise `n`
arrival transitions (`Sum.inl l` at rate `\lambda` with reset matrix `homoArrivalMatrix n l`) and
`n` delivery transitions (`Sum.inr k` at rate `\mu` with reset matrix `homoDeliveryMatrix n k`),
with unit continuous growth `\mathbf{b}_0 = (1, 1, \dots, 1)`. -/
def homoSingleSHS (n : ℕ) (lam μ : ℝ) : SHS n Unit (Fin n ⊕ Fin n) where
  src _ := (); dst _ := (); b _ _ := 1
  rate := Sum.elim (fun _ ↦ lam) (fun _ ↦ μ)
  A := Sum.elim (homoArrivalMatrix n) (homoDeliveryMatrix n)

/-- The trivial probability distribution `\pi_0 = 1` on `Unit` is a stationary distribution of
`homoSingleSHS n lam μ`. -/
theorem isStationaryDist_homoSingleSHS (n : ℕ) (lam μ : ℝ) :
    (homoSingleSHS n lam μ).IsStationaryDist (fun _ : Unit ↦ (1 : ℝ)) :=
  (homoSingleSHS n lam μ).isStationaryDist_unit

/-- Every transition rate of `homoSingleSHS n lam μ` is non-negative when `\lambda \ge 0` and
`\mu \ge 0`. -/
theorem homoSingleSHS_rate_nonneg (n : ℕ) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (l : Fin n ⊕ Fin n) : 0 ≤ (homoSingleSHS n lam μ).rate l := by
  cases l <;> simp [homoSingleSHS, hlam, hμ]

/-- Every reset matrix of `homoSingleSHS n lam μ` is entrywise non-negative. -/
theorem homoSingleSHS_A_nonneg (n : ℕ) (lam μ : ℝ) (l : Fin n ⊕ Fin n) (r c : Fin (n + 1)) :
    0 ≤ (homoSingleSHS n lam μ).A l r c := by
  cases l <;> simp only [homoSingleSHS, Sum.elim_inl, Sum.elim_inr, homoArrivalMatrix,
    homoDeliveryMatrix] <;> split_ifs <;> norm_num

/-- Strictly positive steady-state drift forcing `(homoSingleSHS n lam μ).b q i * 1 > 0`. -/
theorem homoSingleSHS_b_mul_one_pos (n : ℕ) (lam μ : ℝ) (q : Unit) (i : Fin (n + 1)) :
    0 < (homoSingleSHS n lam μ).b q i * (1 : ℝ) := by simp [homoSingleSHS]

/-- Total outgoing transition rate `n\lambda + n\mu` from the unique discrete state of
`homoSingleSHS n lam μ`. -/
theorem sum_outgoing_rate_homoSingleSHS (n : ℕ) (lam μ : ℝ) (q : Unit) :
    ∑ l ∈ (homoSingleSHS n lam μ).outgoing q, (homoSingleSHS n lam μ).rate l =
      (n : ℝ) * lam + (n : ℝ) * μ := by
  rw [SHS.outgoing_eq_univ_of_subsingleton]; simp [homoSingleSHS, Fintype.sum_sum_type]

/-! ### Finite-Index Partition Helpers for Virtual-Server Transition Sums -/

private theorem filter_val_lt_zero (n : ℕ) :
    Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < 0) = ∅ := by ext k; simp
private theorem filter_val_lt_succ {n : ℕ} (m : ℕ) (hm : m < n) :
    Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m)) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
private theorem card_filter_val_lt {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m < n := Nat.lt_of_succ_le hm
    rw [filter_val_lt_succ m hmn, Finset.card_insert_of_notMem (by simp), ih (le_of_lt hmn)]
private theorem card_filter_not_val_lt {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < m)).card = n - m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun k : Fin n ↦ (k : ℕ) < m)
  rw [card_filter_val_lt m hm, Finset.card_univ, Fintype.card_fin] at h; omega
private theorem sum_filter_val_lt_eq_add_pred {n : ℕ} (f : Fin n → ℝ)
    (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m), f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m - 1), f k) +
        f ⟨m - 1, by omega⟩ := by
  have hfilter : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m) =
      insert ⟨m - 1, by omega⟩ (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m - 1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp)]; ring
private theorem filter_val_lt_self (n : ℕ) :
    Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < n) = Finset.univ :=
  Finset.filter_true_of_mem fun k _ ↦ k.isLt
private theorem sum_filter_val_lt_pred_add_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < n - 1), f k) +
        f ⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩ := by
  conv_lhs => rw [← filter_val_lt_self n]
  exact sum_filter_val_lt_eq_add_pred f n hn (le_refl n)

/-- Sum of `homoArrivalMap n l v` across all `n` arrival transitions at coordinate `0`. -/
theorem sum_homoArrivalMap_zero (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∑ l : Fin n, homoArrivalMap n l v 0) = (n : ℝ) * v 0 := by simp

/-- Sum of `homoArrivalMap n l v` across all `n` arrival transitions at coordinate `1`. -/
theorem sum_homoArrivalMap_one (n : ℕ) (v : Fin (n + 1) → ℝ) (h1 : 1 < n + 1) :
    (∑ l : Fin n, homoArrivalMap n l v ⟨1, h1⟩) = 0 := by simp

/-- Sum of `homoArrivalMap n l v` across all `n` arrival transitions at coordinate `i`
(`2 \le i \le n`): `i - 1` transitions leave `v_i` in place and `n - i + 1` transitions shift
`v_{i-1}` into coordinate `i`. -/
theorem sum_homoArrivalMap_of_ge_two (n : ℕ) (v : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (hi2 : 2 ≤ (i : ℕ)) :
    (∑ l : Fin n, homoArrivalMap n l v i) =
      ((n : ℝ) - (i : ℝ) + 1) * v ⟨(i : ℕ) - 1, by omega⟩ + ((i : ℝ) - 1) * v i := by
  have hi_lt : (i : ℕ) < n + 1 := i.isLt
  have h_eq : ∀ l : Fin n, homoArrivalMap n l v i =
      if (l : ℕ) < (i : ℕ) - 1 then v i else v ⟨(i : ℕ) - 1, by omega⟩ := fun l ↦ by
    split_ifs with hlt
    · exact homoArrivalMap_of_gt n l v i (by omega)
    · exact homoArrivalMap_of_le n l v i hi2 (by omega)
  simp_rw [h_eq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hm : (i : ℕ) - 1 ≤ n := by omega
  rw [card_filter_val_lt ((i : ℕ) - 1) hm, card_filter_not_val_lt ((i : ℕ) - 1) hm,
    Nat.cast_sub hm, Nat.cast_sub (by omega : 1 ≤ (i : ℕ)), Nat.cast_one]
  ring

/-- Sum of `homoDeliveryMap n k v` across all `n` delivery transitions at coordinate `0`. -/
theorem sum_homoDeliveryMap_zero (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, homoDeliveryMap n k v 0) = ∑ k : Fin n, v k.succ := by simp

/-- Sum of `homoDeliveryMap n k v` across all `n` delivery transitions at coordinate `i`
(`1 \le i \le n`). -/
theorem sum_homoDeliveryMap_of_pos (n : ℕ) (v : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (hi1 : 1 ≤ (i : ℕ)) :
    (∑ k : Fin n, homoDeliveryMap n k v i) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ) - 1), v k.succ) +
        ((n : ℝ) - (i : ℝ) + 1) * v i := by
  have hi_lt : (i : ℕ) < n + 1 := i.isLt
  have h_eq : ∀ k : Fin n, homoDeliveryMap n k v i =
      if (k : ℕ) < (i : ℕ) - 1 then v k.succ else v i := fun k ↦ by
    split_ifs with hlt
    · exact homoDeliveryMap_of_gt n k v i (by omega)
    · by_cases heq : (k : ℕ) = (i : ℕ) - 1
      · rw [homoDeliveryMap_of_gt n k v i (by omega)]; congr 1; ext; simp [Fin.val_succ]; omega
      · exact homoDeliveryMap_of_le n k v i (by omega) (by omega)
  simp_rw [h_eq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hm : (i : ℕ) - 1 ≤ n := by omega
  rw [card_filter_not_val_lt ((i : ℕ) - 1) hm, Nat.cast_sub hm, Nat.cast_sub hi1, Nat.cast_one]
  ring

@[simp] theorem sum_homoDeliveryMap_one (n : ℕ) (v : Fin (n + 1) → ℝ) (h1 : 1 < n + 1) :
    (∑ k : Fin n, homoDeliveryMap n k v ⟨1, h1⟩) = (n : ℝ) * v ⟨1, h1⟩ := by
  rw [sum_homoDeliveryMap_of_pos n v ⟨1, h1⟩ (le_refl 1)]; simp

/-! ### Componentwise Yates Equations for the Homogeneous Single-Source Network -/

/-- A vector `v : Fin (n + 1) → ℝ` satisfies Yates's SHS balance equation on `homoSingleSHS n lam μ`
with `\pi_0 = 1` if and only if for every coordinate `i : Fin (n + 1)`:
`((n : ℝ) * lam + (n : ℝ) * μ) * v i = 1 + lam * ∑ l, homoArrivalMap n l v i +
μ * ∑ k, homoDeliveryMap n k v i`. -/
theorem isYatesBalance_homoSingleSHS_iff (n : ℕ) (lam μ : ℝ) (v : Fin (n + 1) → ℝ) :
    (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v) ↔
      ∀ i : Fin (n + 1),
        ((n : ℝ) * lam + (n : ℝ) * μ) * v i =
          1 + lam * (∑ l : Fin n, homoArrivalMap n l v i) +
            μ * (∑ k : Fin n, homoDeliveryMap n k v i) := by
  rw [SHS.isYatesBalance_def]; refine ⟨fun h i ↦ ?_, fun h q i ↦ ?_⟩
  · have hi := h () i
    rw [sum_outgoing_rate_homoSingleSHS, SHS.incoming_eq_univ_of_subsingleton] at hi
    simp only [homoSingleSHS, mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      vecMul_homoArrivalMatrix, vecMul_homoDeliveryMatrix, ← Finset.mul_sum] at hi; linarith
  · have hi := h i; rw [sum_outgoing_rate_homoSingleSHS, SHS.incoming_eq_univ_of_subsingleton]
    simp only [homoSingleSHS, mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      vecMul_homoArrivalMatrix, vecMul_homoDeliveryMatrix, ← Finset.mul_sum]; linarith

/-- Coordinate `0` of Yates's balance system on `homoSingleSHS n lam μ`:
`n\mu v_0 = 1 + \mu \sum_{j=1}^n v_j`. -/
theorem homoSingle_coord_zero_balance {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    (n : ℝ) * μ * v 0 = 1 + μ * ∑ k : Fin n, v k.succ := by
  have h0 := (isYatesBalance_homoSingleSHS_iff n lam μ v).mp h 0
  rw [sum_homoArrivalMap_zero, sum_homoDeliveryMap_zero] at h0; linarith
/-- Monitor coordinate formula `v_0 = \frac{1}{n\mu} + \frac{1}{n}\sum_{j=1}^n v_j` when
`n \ge 1` and `\mu \ne 0`. -/
theorem homoSingle_coord_zero_eq {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hμ : μ ≠ 0)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    v 0 = ((n : ℝ) * μ)⁻¹ + (∑ k : Fin n, v k.succ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hn0 hμ)
  rw [homoSingle_coord_zero_balance h]; field_simp
/-- Coordinate `1` of Yates's balance system on `homoSingleSHS n lam μ`: `n\lambda v_1 = 1`. -/
theorem homoSingle_coord_one_balance {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ} (h1 : 1 < n + 1)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    (n : ℝ) * lam * v ⟨1, h1⟩ = 1 := by
  have hone := (isYatesBalance_homoSingleSHS_iff n lam μ v).mp h ⟨1, h1⟩
  rw [sum_homoArrivalMap_one, sum_homoDeliveryMap_one] at hone; linarith
/-- Freshest virtual server coordinate formula `v_1 = \frac{1}{n\lambda}` when `n \ge 1`. -/
theorem homoSingle_coord_one_eq {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ} (hn : 1 ≤ n)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    v ⟨1, by omega⟩ = ((n : ℝ) * lam)⁻¹ :=
  eq_inv_of_mul_eq_one_right (homoSingle_coord_one_balance (by omega) h)
/-- Coordinate `i` (`2 \le i \le n`) of Yates's balance system on `homoSingleSHS n lam μ`:
`((n - i + 1)\lambda + (i - 1)\mu) v_i =
1 + \mu \sum_{j=1}^{i-1} v_j + \lambda (n - i + 1)v_{i-1}`. -/
theorem homoSingle_coord_ge_two_eq {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v))
    (i : Fin (n + 1)) (hi2 : 2 ≤ (i : ℕ)) :
    (((n : ℝ) - (i : ℝ) + 1) * lam + ((i : ℝ) - 1) * μ) * v i =
      1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ) - 1), v k.succ) +
        lam * ((n : ℝ) - (i : ℝ) + 1) * v ⟨(i : ℕ) - 1, by omega⟩ := by
  have hi := (isYatesBalance_homoSingleSHS_iff n lam μ v).mp h i
  rw [sum_homoArrivalMap_of_ge_two n v i hi2, sum_homoDeliveryMap_of_pos n v i (by omega)] at hi
  linarith

/-- Two-term difference relation for virtual-server coordinates (`2 \le i \le n - 1`):
`(i\mu + (n - i)\lambda)(v_{i+1} - v_i) = \lambda (n - i + 1)(v_i - v_{i-1})`. -/
theorem homoSingle_diff_recurrence {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v))
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 ≤ n) :
    ((i : ℝ) * μ + ((n : ℝ) - (i : ℝ)) * lam) * (v ⟨i + 1, by omega⟩ - v ⟨i, by omega⟩) =
      lam * ((n : ℝ) - (i : ℝ) + 1) * (v ⟨i, by omega⟩ - v ⟨i - 1, by omega⟩) := by
  have eq_i := homoSingle_coord_ge_two_eq h ⟨i, by omega⟩ hi2
  have eq_succ := homoSingle_coord_ge_two_eq h ⟨i + 1, by omega⟩ (by change 2 ≤ i + 1; omega)
  have hsum := sum_filter_val_lt_eq_add_pred (fun k : Fin n ↦ v k.succ) i (by omega) (by omega)
  rw [show (⟨i - 1, by omega⟩ : Fin n).succ = ⟨i, by omega⟩ by ext; simp; omega] at hsum
  change (((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) * lam + (((i + 1 : ℕ) : ℝ) - 1) * μ) *
      v ⟨i + 1, by omega⟩ =
    1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < i), v k.succ) +
      lam * ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) * v ⟨i, by omega⟩ at eq_succ
  rw [Nat.cast_add_one, hsum] at eq_succ
  change (((n : ℝ) - (i : ℝ) + 1) * lam + ((i : ℝ) - 1) * μ) * v ⟨i, by omega⟩ =
    1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < i - 1), v k.succ) +
      lam * ((n : ℝ) - (i : ℝ) + 1) * v ⟨i - 1, by omega⟩ at eq_i
  linear_combination eq_succ - eq_i

/-- Initial difference formula `w_2 = v_2 - v_1 = \frac{1}{(n - 1)\lambda + \mu}` for `n \ge 2`. -/
theorem homoSingle_diff_two_eq {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    v ⟨2, by omega⟩ - v ⟨1, by omega⟩ = (((n : ℝ) - 1) * lam + μ)⁻¹ := by
  have eq2 := homoSingle_coord_ge_two_eq h ⟨2, by omega⟩ (le_refl 2)
  have hsum1 := sum_filter_val_lt_eq_add_pred (fun k : Fin n ↦ v k.succ) 1 (le_refl 1) (by omega)
  simp only [Nat.sub_self, filter_val_lt_zero, Finset.sum_empty, zero_add] at hsum1
  change (((n : ℝ) - (2 : ℝ) + 1) * lam + ((2 : ℝ) - 1) * μ) * v ⟨2, by omega⟩ =
    1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < 1), v k.succ) +
      lam * ((n : ℝ) - (2 : ℝ) + 1) * v ⟨1, by omega⟩ at eq2
  rw [hsum1, show (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ from rfl] at eq2
  exact eq_inv_of_mul_eq_one_right (by linear_combination eq2)

/-- Average virtual-server age identity:
`\frac{1}{n}\sum_{i=1}^n v_i = \frac{\lambda}{n\mu}(v_n - v_{n-1}) + v_n - \frac{1}{n\mu}`
for `n \ge 2` and `\mu \ne 0`. -/
theorem homoSingle_mean_server_age_eq {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hn : 2 ≤ n) (hμ : μ ≠ 0)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    (∑ k : Fin n, v k.succ) / (n : ℝ) =
      lam / ((n : ℝ) * μ) * (v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩) +
        v ⟨n, by omega⟩ - ((n : ℝ) * μ)⁻¹ := by
  have eqn := homoSingle_coord_ge_two_eq h ⟨n, by omega⟩ hn
  have hsum_n := sum_filter_val_lt_pred_add_last (by omega : 1 ≤ n) (fun k : Fin n ↦ v k.succ)
  rw [show (⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩ : Fin n).succ = ⟨n, by omega⟩ by
    ext; simp; omega] at hsum_n
  change (((n : ℝ) - (n : ℝ) + 1) * lam + ((n : ℝ) - 1) * μ) * v ⟨n, by omega⟩ =
    1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < n - 1), v k.succ) +
      lam * ((n : ℝ) - (n : ℝ) + 1) * v ⟨n - 1, by omega⟩ at eqn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * μ * ((∑ k : Fin n, v k.succ) / (n : ℝ)) =
      lam * (v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩) + (n : ℝ) * μ * v ⟨n, by omega⟩ - 1 := by
    rw [show (n : ℝ) * μ * ((∑ k : Fin n, v k.succ) / (n : ℝ)) = μ * ∑ k : Fin n, v k.succ by
      field_simp, hsum_n]
    linear_combination -eqn
  apply mul_left_cancel₀ (mul_ne_zero hn0 hμ); rw [hmul]; field_simp

/-! ### Explicit Closed-Form Solution and Average AoI -/

/-- The `i`-th ratio factor `\frac{\lambda(n - i + 1)}{i\mu + (n - i)\lambda}` in `w_j`. -/
noncomputable def homoSingleFactor (n : ℕ) (lam μ : ℝ) (i : ℕ) : ℝ :=
  lam * ((n : ℝ) - (i : ℝ) + 1) / ((i : ℝ) * μ + ((n : ℝ) - (i : ℝ)) * lam)

@[simp] theorem homoSingleFactor_def (n : ℕ) (lam μ : ℝ) (i : ℕ) :
    homoSingleFactor n lam μ i =
      lam * ((n : ℝ) - (i : ℝ) + 1) / ((i : ℝ) * μ + ((n : ℝ) - (i : ℝ)) * lam) := by
  unfold homoSingleFactor; rfl

/-- Normalized ratio factor `\frac{\rho(n - i + 1)}{i + (n - i)\rho}` for `\rho = \lambda / \mu`. -/
noncomputable def homoSingleRhoFactor (n : ℕ) (ρ : ℝ) (i : ℕ) : ℝ :=
  ρ * ((n : ℝ) - (i : ℝ) + 1) / ((i : ℝ) + ((n : ℝ) - (i : ℝ)) * ρ)

@[simp] theorem homoSingleRhoFactor_def (n : ℕ) (ρ : ℝ) (i : ℕ) :
    homoSingleRhoFactor n ρ i =
      ρ * ((n : ℝ) - (i : ℝ) + 1) / ((i : ℝ) + ((n : ℝ) - (i : ℝ)) * ρ) := by
  unfold homoSingleRhoFactor; rfl

/-- Equivalence between `homoSingleRhoFactor` and `homoSingleFactor` when `\mu \ne 0`. -/
theorem homoSingleRhoFactor_trafficIntensity (n : ℕ) {lam μ : ℝ} (hμ : μ ≠ 0) (i : ℕ) :
    homoSingleRhoFactor n (trafficIntensity lam μ) i = homoSingleFactor n lam μ i := by
  unfold homoSingleRhoFactor homoSingleFactor
  rw [trafficIntensity_def,
    show lam / μ * ((n : ℝ) - (i : ℝ) + 1) = (lam * ((n : ℝ) - (i : ℝ) + 1)) / μ by ring,
    show (i : ℝ) + ((n : ℝ) - (i : ℝ)) * (lam / μ) =
      ((i : ℝ) * μ + ((n : ℝ) - (i : ℝ)) * lam) / μ by field_simp,
    div_div_div_cancel_right₀ hμ]

theorem homoSingleFactor_denom_pos {n : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    0 < (i : ℝ) * μ + ((n : ℝ) - (i : ℝ)) * lam := by
  nlinarith [show (0 : ℝ) < (i : ℝ) from Nat.cast_pos.mpr (by omega),
    sub_nonneg.mpr (Nat.cast_le.mpr hin : (i : ℝ) ≤ (n : ℝ))]

theorem homoSingleFactor_pos {n : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    0 < homoSingleFactor n lam μ i := by
  unfold homoSingleFactor
  refine div_pos (mul_pos hlam ?_) (homoSingleFactor_denom_pos hlam hμ hi1 hin)
  linarith [show (i : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hin]

/-- Explicit product formula for the virtual-server age increments
`w_j = \frac{1}{n\lambda} \prod_{i=1}^{j-1} \frac{\lambda(n - i + 1)}{i\mu + (n - i)\lambda}`. -/
noncomputable def homoSingleW (n : ℕ) (lam μ : ℝ) (j : ℕ) : ℝ :=
  ((n : ℝ) * lam)⁻¹ * ∏ i ∈ Finset.Icc 1 (j - 1), homoSingleFactor n lam μ i

@[simp] theorem homoSingleW_def (n : ℕ) (lam μ : ℝ) (j : ℕ) :
    homoSingleW n lam μ j =
      ((n : ℝ) * lam)⁻¹ * ∏ i ∈ Finset.Icc 1 (j - 1), homoSingleFactor n lam μ i := by
  unfold homoSingleW; rfl

/-- Equivalent traffic-intensity product representation of `w_j` for `\mu \ne 0`. -/
theorem homoSingleW_eq_rho_prod (n : ℕ) {lam μ : ℝ} (hμ : μ ≠ 0) (j : ℕ) :
    homoSingleW n lam μ j =
      ((n : ℝ) * lam)⁻¹ *
        ∏ i ∈ Finset.Icc 1 (j - 1), homoSingleRhoFactor n (trafficIntensity lam μ) i := by
  unfold homoSingleW; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (homoSingleRhoFactor_trafficIntensity n hμ i).symm

theorem homoSingleW_one (n : ℕ) (lam μ : ℝ) :
    homoSingleW n lam μ 1 = ((n : ℝ) * lam)⁻¹ := by simp [homoSingleW]

theorem homoSingleW_succ (n : ℕ) (lam μ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    homoSingleW n lam μ (k + 1) = homoSingleW n lam μ k * homoSingleFactor n lam μ k := by
  unfold homoSingleW
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [Nat.add_sub_cancel, hIcc]; rw [Finset.prod_insert (by simp; omega)]; ring

theorem homoSingleW_mul_rel {n : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((k : ℝ) * μ + ((n : ℝ) - (k : ℝ)) * lam) * homoSingleW n lam μ (k + 1) =
      lam * ((n : ℝ) - (k : ℝ) + 1) * homoSingleW n lam μ k := by
  rw [homoSingleW_succ n lam μ hk1]; unfold homoSingleFactor
  have hden := ne_of_gt (homoSingleFactor_denom_pos hlam hμ hk1 hkn); field_simp

theorem homoSingleW_pos {n : ℕ} {lam μ : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ)
    {j : ℕ} (hjn : j ≤ n) : 0 < homoSingleW n lam μ j := by
  unfold homoSingleW
  refine mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hlam)) ?_
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  exact homoSingleFactor_pos hlam hμ hi'.1 (by omega)

/-- Closed-form expression for the average Age of Information `\Delta` at the monitor of a
homogeneous single-source `n`-server LCFS network. -/
noncomputable def homoSingleAoI (n : ℕ) (lam μ : ℝ) : ℝ :=
  let ρ := trafficIntensity lam μ
  μ⁻¹ *
    (((n : ℝ) * ρ)⁻¹ *
        (∑ j ∈ Finset.Icc 1 (n - 1), ∏ i ∈ Finset.Icc 1 j, homoSingleRhoFactor n ρ i) +
      ((n : ℝ) * ρ)⁻¹ +
      ((n : ℝ) ^ 2)⁻¹ * (∏ i ∈ Finset.Icc 1 (n - 1), homoSingleRhoFactor n ρ i))

@[simp] theorem homoSingleAoI_def (n : ℕ) (lam μ : ℝ) :
    homoSingleAoI n lam μ =
      let ρ := trafficIntensity lam μ
      μ⁻¹ *
        (((n : ℝ) * ρ)⁻¹ *
            (∑ j ∈ Finset.Icc 1 (n - 1), ∏ i ∈ Finset.Icc 1 j, homoSingleRhoFactor n ρ i) +
          ((n : ℝ) * ρ)⁻¹ +
          ((n : ℝ) ^ 2)⁻¹ * (∏ i ∈ Finset.Icc 1 (n - 1), homoSingleRhoFactor n ρ i)) := by
  unfold homoSingleAoI; rfl

/-- Explicit stationary correlation vector `\mathbf{v} = (v_0, v_1, \dots, v_n)` for the
homogeneous single-source `n`-server LCFS network. -/
noncomputable def homoSingleV (n : ℕ) (lam μ : ℝ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) = 0 then
    (∑ j ∈ Finset.Icc 1 n, homoSingleW n lam μ j) + lam / ((n : ℝ) * μ) * homoSingleW n lam μ n
  else ∑ j ∈ Finset.Icc 1 (i : ℕ), homoSingleW n lam μ j

@[simp] theorem homoSingleV_zero (n : ℕ) (lam μ : ℝ) :
    homoSingleV n lam μ 0 =
      (∑ j ∈ Finset.Icc 1 n, homoSingleW n lam μ j) +
        lam / ((n : ℝ) * μ) * homoSingleW n lam μ n := by
  unfold homoSingleV; rfl

theorem homoSingleV_of_pos (n : ℕ) (lam μ : ℝ) (i : Fin (n + 1)) (hi : 1 ≤ (i : ℕ)) :
    homoSingleV n lam μ i = ∑ j ∈ Finset.Icc 1 (i : ℕ), homoSingleW n lam μ j := by
  unfold homoSingleV; simp [show (i : ℕ) ≠ 0 by omega]

@[simp] theorem homoSingleV_one (n : ℕ) (lam μ : ℝ) (h1 : 1 < n + 1) :
    homoSingleV n lam μ ⟨1, h1⟩ = ((n : ℝ) * lam)⁻¹ := by
  rw [homoSingleV_of_pos n lam μ ⟨1, h1⟩ (le_refl 1)]; simp

theorem homoSingleV_sub_prev (n : ℕ) (lam μ : ℝ) (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    homoSingleV n lam μ ⟨j, by omega⟩ - homoSingleV n lam μ ⟨j - 1, by omega⟩ =
      homoSingleW n lam μ j := by
  rw [homoSingleV_of_pos n lam μ ⟨j, by omega⟩ (by simp; omega),
    homoSingleV_of_pos n lam μ ⟨j - 1, by omega⟩ (by simp; omega)]
  have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  change (∑ x ∈ Finset.Icc 1 j, homoSingleW n lam μ x) -
      (∑ x ∈ Finset.Icc 1 (j - 1), homoSingleW n lam μ x) = homoSingleW n lam μ j
  rw [hIcc, Finset.sum_insert (by simp; omega)]; ring

/-- The monitor coordinate `homoSingleV n lam μ 0` equals `homoSingleAoI n lam μ`. -/
theorem homoSingleV_zero_eq_homoSingleAoI {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hμ : μ ≠ 0) :
    homoSingleV n lam μ 0 = homoSingleAoI n lam μ := by
  rw [homoSingleV_zero, homoSingleAoI_def]; dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIcc_split :
      (∑ j ∈ Finset.Icc 1 n, homoSingleW n lam μ j) =
        homoSingleW n lam μ 1 + ∑ j ∈ Finset.Icc 1 (n - 1), homoSingleW n lam μ (j + 1) := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun a ha b hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun b hb ↦ by
        simp only [Finset.mem_Icc] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega])
  rw [hIcc_split, homoSingleW_one]
  let P : ℕ → ℝ :=
    fun j ↦ ∏ i ∈ Finset.Icc 1 j, homoSingleRhoFactor n (trafficIntensity lam μ) i
  have hsum_eq : (∑ j ∈ Finset.Icc 1 (n - 1), homoSingleW n lam μ (j + 1)) =
      ((n : ℝ) * lam)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - 1), P j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa [P] using homoSingleW_eq_rho_prod n hμ (j + 1)
  have hwn_eq : homoSingleW n lam μ n = ((n : ℝ) * lam)⁻¹ * P (n - 1) :=
    homoSingleW_eq_rho_prod n hμ n
  change ((n : ℝ) * lam)⁻¹ +
      (∑ j ∈ Finset.Icc 1 (n - 1), homoSingleW n lam μ (j + 1)) +
      lam / ((n : ℝ) * μ) * homoSingleW n lam μ n =
    μ⁻¹ * (((n : ℝ) * trafficIntensity lam μ)⁻¹ * (∑ j ∈ Finset.Icc 1 (n - 1), P j) +
      ((n : ℝ) * trafficIntensity lam μ)⁻¹ + ((n : ℝ) ^ 2)⁻¹ * P (n - 1))
  rw [hsum_eq, hwn_eq, trafficIntensity_def]; field_simp; ring

/-! ### Positivity, Yates Balance, and Uniqueness -/

private noncomputable def homoPrefixSum (n : ℕ) (lam μ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, homoSingleW n lam μ j

private theorem homoPrefixSum_zero (n : ℕ) (lam μ : ℝ) :
    homoPrefixSum n lam μ 0 = 0 := by simp [homoPrefixSum]

private theorem homoPrefixSum_succ (n : ℕ) (lam μ : ℝ) (m : ℕ) :
    homoPrefixSum n lam μ (m + 1) = homoPrefixSum n lam μ m + homoSingleW n lam μ (m + 1) := by
  unfold homoPrefixSum
  rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  ring

private theorem homoPrefixSum_balance {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (((n : ℝ) - (m : ℝ) + 1) * lam + ((m : ℝ) - 1) * μ) * homoPrefixSum n lam μ m =
        1 + μ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m - 1),
            homoPrefixSum n lam μ ((k : ℕ) + 1)) +
          lam * ((n : ℝ) - (m : ℝ) + 1) * homoPrefixSum n lam μ (m - 1) := by
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _
    simp only [Nat.cast_one, sub_self, add_zero, zero_mul, Nat.sub_self, filter_val_lt_zero,
      Finset.sum_empty, mul_zero, homoPrefixSum_zero]
    rw [homoPrefixSum_succ, homoPrefixSum_zero, zero_add, homoSingleW_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    field_simp; ring
  | succ m hm1 ih =>
    intro hmn
    have ihm := ih (by omega)
    have hsum := sum_filter_val_lt_eq_add_pred
      (fun k : Fin n ↦ homoPrefixSum n lam μ ((k : ℕ) + 1)) m hm1 (by omega)
    rw [show homoPrefixSum n lam μ (((⟨m - 1, by omega⟩ : Fin n) : ℕ) + 1) =
      homoPrefixSum n lam μ m by congr 1; simp; omega] at hsum
    simp only [Nat.add_sub_cancel]; rw [Nat.cast_add_one, hsum]
    have hw_rel := homoSingleW_mul_rel hlam hμ hm1 (by omega : m ≤ n)
    have hV_succ := homoPrefixSum_succ n lam μ m
    have hV_prev : homoPrefixSum n lam μ m =
        homoPrefixSum n lam μ (m - 1) + homoSingleW n lam μ m := by
      simpa [show m - 1 + 1 = m by omega] using homoPrefixSum_succ n lam μ (m - 1)
    linear_combination ihm + hw_rel + (((n : ℝ) - (m : ℝ)) * lam + (m : ℝ) * μ) * hV_succ -
      lam * ((n : ℝ) - (m : ℝ) + 1) * hV_prev

/-- Every coordinate of `homoSingleV n lam μ` is strictly positive when `n \ge 1`, `\lambda > 0`,
and `\mu > 0`. -/
theorem homoSingleV_pos {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ) (i : Fin (n + 1)) :
    0 < homoSingleV n lam μ i := by
  have hi_lt : (i : ℕ) < n + 1 := i.isLt
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [homoSingleV_zero]
    refine add_pos_of_pos_of_nonneg ?_
      (mul_nonneg (div_nonneg (le_of_lt hlam) (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hμ)))
        (le_of_lt (homoSingleW_pos hn hlam hμ (le_refl n))))
    exact Finset.sum_pos (fun j hj ↦ homoSingleW_pos hn hlam hμ (Finset.mem_Icc.mp hj).2)
      ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
  · have hi1 : 1 ≤ (i : ℕ) := by omega
    rw [homoSingleV_of_pos n lam μ i hi1]
    exact Finset.sum_pos
      (fun j hj ↦ homoSingleW_pos hn hlam hμ (by have := (Finset.mem_Icc.mp hj).2; omega))
      ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hi1⟩⟩

/-- The explicit vector `homoSingleV n lam μ` satisfies Yates's SHS balance equations on
`homoSingleSHS n lam μ`. -/
theorem isYatesBalance_homoSingleV {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ) :
    (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ homoSingleV n lam μ) := by
  rw [isYatesBalance_homoSingleSHS_iff]; intro i
  have hi_lt : (i : ℕ) < n + 1 := i.isLt
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [sum_homoArrivalMap_zero, sum_homoDeliveryMap_zero]
    have hbal_n := homoPrefixSum_balance hn hlam hμ n hn (le_refl n)
    have hsum_n : (∑ k : Fin n, homoSingleV n lam μ k.succ) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < n - 1),
            homoPrefixSum n lam μ ((k : ℕ) + 1)) + homoPrefixSum n lam μ n := by
      have hconv : (∑ k : Fin n, homoSingleV n lam μ k.succ) =
          ∑ k : Fin n, homoPrefixSum n lam μ ((k : ℕ) + 1) :=
        Finset.sum_congr rfl fun k _ ↦ homoSingleV_of_pos n lam μ k.succ (by simp [Fin.val_succ])
      rw [hconv, sum_filter_val_lt_pred_add_last hn
        (fun k : Fin n ↦ homoPrefixSum n lam μ ((k : ℕ) + 1))]
      congr 2; simp; omega
    have hV_prev :
        homoPrefixSum n lam μ n = homoPrefixSum n lam μ (n - 1) + homoSingleW n lam μ n := by
      simpa [show n - 1 + 1 = n by omega] using homoPrefixSum_succ n lam μ (n - 1)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    have hv0_mul : (n : ℝ) * μ * homoSingleV n lam μ 0 =
        (n : ℝ) * μ * homoPrefixSum n lam μ n + lam * homoSingleW n lam μ n := by
      rw [homoSingleV_zero]; change (n : ℝ) * μ * (homoPrefixSum n lam μ n + _) = _
      rw [mul_add]; congr 1; field_simp
    linear_combination hv0_mul + hbal_n - μ * hsum_n - lam * hV_prev
  · by_cases hi1 : (i : ℕ) = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, sum_homoArrivalMap_one,
        sum_homoDeliveryMap_one, homoSingleV_one]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      linarith [mul_inv_cancel₀ (mul_ne_zero hn0 (ne_of_gt hlam))]
    · have hi2 : 2 ≤ (i : ℕ) := by omega
      rw [sum_homoArrivalMap_of_ge_two n _ i hi2, sum_homoDeliveryMap_of_pos n _ i (by omega)]
      have hbal_i := homoPrefixSum_balance hn hlam hμ (i : ℕ) (by omega) (by omega)
      have hVi : homoSingleV n lam μ i = homoPrefixSum n lam μ (i : ℕ) :=
        homoSingleV_of_pos n lam μ i (by omega)
      have hVi_prev : homoSingleV n lam μ ⟨(i : ℕ) - 1, by omega⟩ =
          homoPrefixSum n lam μ ((i : ℕ) - 1) :=
        homoSingleV_of_pos n lam μ ⟨(i : ℕ) - 1, by omega⟩ (by simp; omega)
      have hsum_i :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ) - 1),
              homoSingleV n lam μ k.succ) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ) - 1),
              homoPrefixSum n lam μ ((k : ℕ) + 1) :=
        Finset.sum_congr rfl fun k _ ↦ homoSingleV_of_pos n lam μ k.succ (by simp [Fin.val_succ])
      rw [hVi, hVi_prev, hsum_i]; linear_combination hbal_i

/-- The explicit vector `homoSingleV n lam μ` is a non-negative Yates solution on
`homoSingleSHS n lam μ`. -/
theorem isYatesSolution_homoSingleV {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ) :
    (homoSingleSHS n lam μ).IsYatesSolution (fun _ ↦ 1) (fun _ ↦ homoSingleV n lam μ) := by
  rw [SHS.isYatesSolution_def]
  exact ⟨fun _ i ↦ le_of_lt (homoSingleV_pos hn hlam hμ i), isYatesBalance_homoSingleV hn hlam hμ⟩

/-- For any solution `v` of Yates's balance equations on `homoSingleSHS n lam μ`, the
virtual-server age differences satisfy `v_j - v_{j-1} = homoSingleW n lam μ j` for all
`2 \le j \le n`. -/
theorem homoSingle_diff_eq_homoSingleW {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v))
    (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    v ⟨j, by omega⟩ - v ⟨j - 1, by omega⟩ = homoSingleW n lam μ j := by
  induction j, hj2 using Nat.le_induction with
  | base =>
    rw [homoSingle_diff_two_eq hjn h, homoSingleW_succ n lam μ (le_refl 1), homoSingleW_one]
    unfold homoSingleFactor
    rw [show (n : ℝ) - ((1 : ℕ) : ℝ) + 1 = (n : ℝ) by push_cast; ring,
      show ((1 : ℕ) : ℝ) * μ + ((n : ℝ) - ((1 : ℕ) : ℝ)) * lam =
        ((n : ℝ) - 1) * lam + μ by push_cast; ring]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    field_simp
  | succ j hj2 ih =>
    have hden : (j : ℝ) * μ + ((n : ℝ) - (j : ℝ)) * lam ≠ 0 :=
      ne_of_gt (homoSingleFactor_denom_pos (n := n) hlam hμ (i := j) (by omega) (by omega))
    apply mul_left_cancel₀ hden; simp only [Nat.add_sub_cancel]
    rw [homoSingle_diff_recurrence h j hj2 hjn, ih (by omega),
      homoSingleW_mul_rel hlam hμ (by omega : 1 ≤ j) (by omega : j ≤ n)]

/-- Uniqueness of the Yates balance solution for `homoSingleSHS n lam μ`. -/
theorem eq_homoSingleV_of_isYatesBalance {n : ℕ} {lam μ : ℝ} {v : Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ)
    (h : (homoSingleSHS n lam μ).IsYatesBalance (fun _ ↦ 1) (fun _ ↦ v)) :
    v = homoSingleV n lam μ := by
  have hpos_coord : ∀ m : ℕ, 1 ≤ m → ∀ (hmn : m ≤ n),
      v ⟨m, Nat.lt_succ_of_le hmn⟩ = homoSingleV n lam μ ⟨m, Nat.lt_succ_of_le hmn⟩ := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; rw [homoSingle_coord_one_eq hn h, homoSingleV_one]
    | succ m hm1 ih =>
      intro hmn; have ihm := ih (by omega)
      have hdiff_v := homoSingle_diff_eq_homoSingleW hlam hμ h (m + 1) (by omega) hmn
      have hdiff_V := homoSingleV_sub_prev n lam μ (m + 1) (by omega) hmn
      simp only [Nat.add_sub_cancel] at hdiff_v hdiff_V; linarith
  ext i
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [homoSingle_coord_zero_eq hn (ne_of_gt hμ) h,
      homoSingle_coord_zero_eq hn (ne_of_gt hμ) (isYatesBalance_homoSingleV hn hlam hμ)]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ hpos_coord ((k : ℕ) + 1) (by omega) k.isLt
  · exact hpos_coord (i : ℕ) (by omega) (Nat.le_of_lt_succ i.isLt)

/-- Main average Age of Information result for the homogeneous single-source `n`-server LCFS
network: for any `n \ge 1`, `\lambda > 0`, and `\mu > 0`, `homoSingleV n lam μ` is the unique
solution of Yates's SHS balance equations on `homoSingleSHS n lam μ`, is strictly positive, and
yields monitor average Age of Information `homoSingleAoI n lam μ`. -/
theorem homoSingle_average_aoi_eq {n : ℕ} {lam μ : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ) :
    (homoSingleSHS n lam μ).IsStationaryDist (fun _ : Unit ↦ 1) ∧
    (homoSingleSHS n lam μ).IsYatesSolution (fun _ : Unit ↦ 1) (fun _ ↦ homoSingleV n lam μ) ∧
    (∀ v : Fin (n + 1) → ℝ,
      (homoSingleSHS n lam μ).IsYatesBalance (fun _ : Unit ↦ 1) (fun _ ↦ v) →
        v = homoSingleV n lam μ) ∧
    shsAverageAoI (fun _ : Unit ↦ homoSingleV n lam μ) = homoSingleAoI n lam μ := by
  refine ⟨isStationaryDist_homoSingleSHS n lam μ, isYatesSolution_homoSingleV hn hlam hμ,
    fun v hv ↦ eq_homoSingleV_of_isYatesBalance hn hlam hμ hv, ?_⟩
  rw [shsAverageAoI_unit, homoSingleV_zero_eq_homoSingleAoI hn (ne_of_gt hlam) (ne_of_gt hμ)]

/-- Forward moment-trajectory convergence and average Age of Information for the homogeneous
single-source `n`-server LCFS network: for any `n \ge 1`, `\lambda > 0`, `\mu > 0`, and any
trajectory `(\pi(t), \mathbf{v}(t))` satisfying the SHS first-moment differential equation on
`homoSingleSHS n lam μ` with `\pi_0(t) \to 1`, the correlation vector converges componentwise to
`homoSingleV n lam μ` and the expected monitor age `t \mapsto v_{0, 0}(t)` has both
ensemble-average and time-average Age of Information equal to `homoSingleAoI n lam μ`. -/
theorem homoSingle_trajectory_average_aoi_eq {n : ℕ} {lam μ : ℝ}
    {π : ℝ → Unit → ℝ} {v : ℝ → Unit → Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hμ : 0 < μ)
    (hODE : (homoSingleSHS n lam μ).IsSHSMomentODE π v)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop (nhds 1)) :
    (∀ i, Tendsto (fun t ↦ v t () i) atTop (nhds (homoSingleV n lam μ i))) ∧
    HasEnsembleAverageAoI (fun t ↦ v t () 0) (homoSingleAoI n lam μ) ∧
    HasTimeAverageAoI (fun t ↦ v t () 0) (homoSingleAoI n lam μ) := by
  obtain ⟨hπ_stat, hv_sol, _, hshs_aoi⟩ := homoSingle_average_aoi_eq hn hlam hμ
  obtain ⟨_, _, hv_lim, hens, htime⟩ := (homoSingleSHS n lam μ).yates_shs_average_aoi
    (homoSingleSHS_rate_nonneg n hlam.le hμ.le) (homoSingleSHS_A_nonneg n lam μ)
    (homoSingleSHS_b_mul_one_pos n lam μ) hπ_stat hv_sol hODE hπ_lim
  simp only [Fintype.sum_unique, hshs_aoi] at hens htime; exact ⟨fun i ↦ hv_lim () i, hens, htime⟩

/-! ### Explicit Closed-Form Evaluation for a Single Server -/

/-- For `n = 1` server, `\Delta = \frac{1}{\mu}\left(\frac{1}{\rho} + 1\right) = \frac{1}{\lambda}
+ \frac{1}{\mu}`. -/
theorem homoSingleAoI_one {lam μ : ℝ} (hlam : lam ≠ 0) (hμ : μ ≠ 0) :
    homoSingleAoI 1 lam μ = μ⁻¹ * ((trafficIntensity lam μ)⁻¹ + 1) ∧
    homoSingleAoI 1 lam μ = lam⁻¹ + μ⁻¹ := by
  have h1 : homoSingleAoI 1 lam μ = μ⁻¹ * ((trafficIntensity lam μ)⁻¹ + 1) := by
    simp [homoSingleAoI]
  exact ⟨h1, by rw [h1, trafficIntensity_def]; field_simp⟩

end Papers.arxiv_2106_07247

end
