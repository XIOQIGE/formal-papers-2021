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

public import Papers.arxiv_2107_07358.KMeansAlgorithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 Isolated-Cluster Approximation Proof (`main.tex:304-378`)

Proves that when every optimal cluster is isolated (Case 2 of the two-case analysis in Section 2.4),
the greedy disjoint-ball candidate generator `case2ForGuess` produces a `k`-center candidate of cost
at most `3 * OPT_F` at any guess `tildeO ∈ [OPT_F, 2 * OPT_F]`.

## Main results

* `Papers.arxiv_2107_07358.exists_grid_guess`: logarithmic doubling grid contains a factor-`2`
  estimate of `OPT_F`.
* `Papers.arxiv_2107_07358.case2_for_guess_approx`: Case 2 `3 * OPT_F` candidate existence.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Filtered List Counts, Centroids, and Squared-Distance Helpers -/

private theorem sqDist_toEuclidean_le_of_rat {dim : ℕ} {x y : RatPoint} {q : ℚ}
    (hx : x.length = dim) (hy : y.length = dim) (h : ratSqDist x y ≤ q) :
    sqDist (toEuclidean dim x) (toEuclidean dim y) ≤ (q : ℝ) := by
  rw [← ratSqDist_eq_sqDist hx hy]
  exact_mod_cast h

private theorem rat_le_sqDist_toEuclidean_of_lt {dim : ℕ} {x y : RatPoint} {q : ℚ}
    (hx : x.length = dim) (hy : y.length = dim) (h : q < ratSqDist x y) :
    (q : ℝ) ≤ sqDist (toEuclidean dim x) (toEuclidean dim y) := by
  rw [← ratSqDist_eq_sqDist hx hy]
  exact_mod_cast h.le

private theorem filter_length_eq_card_fin {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length =
      (Finset.univ.filter (fun j : Fin l.length => P l[j] = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter]
    change (List.filter P (a :: t)).length =
      ∑ i : Fin (t.length + 1), if P (a :: t)[i] = true then 1 else 0
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin t.length, (if P (a :: t)[j.succ] = true then 1 else 0) =
        (Finset.univ.filter (fun j : Fin t.length => P t[j] = true)).card := by
      rw [Finset.card_filter]; rfl
    rw [htail, ← ih]
    cases hpa : P a
    · simp [hpa]
    · simp [hpa]; omega

private theorem filter_foldl_add_eq_sum_fin (l : List RatPoint) (P : RatPoint → Bool) (r : ℕ) :
    (((l.filter P).foldl (fun acc x => acc + x.getD r 0) 0 : ℚ) : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => P l[j] = true),
        ((l[j].getD r 0 : ℚ) : ℝ) := by
  have hshift : ∀ (xs : List RatPoint) (init : ℚ),
      xs.foldl (fun acc x => acc + x.getD r 0) init =
        init + xs.foldl (fun acc x => acc + x.getD r 0) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + x.getD r 0), ih (x.getD r 0), add_assoc]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.sum_filter]
    change (((List.filter P (a :: t)).foldl (fun acc x => acc + x.getD r 0) 0 : ℚ) : ℝ) =
      ∑ i : Fin (t.length + 1), if P (a :: t)[i] = true then ((a :: t)[i].getD r 0 : ℝ) else 0
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin t.length,
        (if P (a :: t)[j.succ] = true then ((a :: t)[j.succ].getD r 0 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin t.length => P t[j] = true),
          ((t[j].getD r 0 : ℚ) : ℝ) := by
      rw [Finset.sum_filter]; rfl
    rw [htail, ← ih]
    cases hpa : P a
    · simp [hpa]
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.foldl_cons, zero_add,
        Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
      rw [hshift (t.filter P) (a.getD r 0), Rat.cast_add]

private theorem toEuclidean_ratCentroid_filter (dim : ℕ) (D : List RatPoint)
    (P : RatPoint → Bool) :
    toEuclidean dim (ratCentroid (D.filter P) dim) =
      indexedCentroid (Finset.univ.filter (fun j : Fin D.length => P D[j] = true))
        (fun j => toEuclidean dim D[j]) := by
  ext r
  rw [toEuclidean_apply, ratCentroid_eq_map, indexedCentroid_eq_inv_smul]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, toEuclidean_apply]
  have hr : r.val < ((List.range dim).map fun r =>
      ((D.filter P).foldl (fun acc x => acc + x.getD r 0) 0) /
        ((D.filter P).length : ℚ)).length := by
    simp [r.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some,
    List.getElem_map, List.getElem_range, Rat.cast_div, Rat.cast_natCast,
    filter_foldl_add_eq_sum_fin, filter_length_eq_card_fin, div_eq_inv_mul]

private theorem subcluster_centroid_cost_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A C : Finset ι} {p : ι → E}
    (hAC : A ⊆ C) (hC : C.Nonempty) (hcard : 24 * C.card ≤ 25 * A.card) :
    A.Nonempty ∧
    ∑ j ∈ C, sqDist (p j) (indexedCentroid A p) ≤ 3 * indexedClusterCost C p := by
  have hCpos : 0 < C.card := Finset.card_pos.mpr hC
  have hApos : 0 < A.card := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp hApos
  refine ⟨hAne, ?_⟩
  set μC := indexedCentroid C p
  set μA := indexedCentroid A p
  have h1 : (A.card : ℝ) * sqDist μA μC ≤ indexedClusterCost C p := by
    have hpa := sum_sqDist_eq_indexedClusterCost_add A hAne p μC
    have hle : ∑ j ∈ A, sqDist (p j) μC ≤ ∑ j ∈ C, sqDist (p j) μC :=
      Finset.sum_le_sum_of_subset_of_nonneg hAC fun j _ _ => sqDist_nonneg (p j) μC
    have hnn : 0 ≤ indexedClusterCost A p :=
      Finset.sum_nonneg fun j _ => sqDist_nonneg (p j) μA
    change ∑ j ∈ A, sqDist (p j) μC =
      indexedClusterCost A p + (A.card : ℝ) * sqDist μA μC at hpa
    change ∑ j ∈ A, sqDist (p j) μC ≤ indexedClusterCost C p at hle
    linarith
  have h2 : (C.card : ℝ) * sqDist μC μA ≤ 2 * indexedClusterCost C p := by
    rw [sqDist_comm]
    have hc_r : (24 : ℝ) * (C.card : ℝ) ≤ 25 * (A.card : ℝ) := by exact_mod_cast hcard
    have hd_nn : 0 ≤ sqDist μA μC := sqDist_nonneg _ _
    have hcl_nn : 0 ≤ indexedClusterCost C p :=
      Finset.sum_nonneg fun j _ => sqDist_nonneg (p j) μC
    nlinarith
  rw [sum_sqDist_eq_indexedClusterCost_add C hC p μA]
  linarith

private theorem sqDist_le_two_mul_add {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    sqDist x z ≤ 2 * sqDist x y + 2 * sqDist y z := by
  have htri := sqrt_sqDist_triangle x y z
  set a := Real.sqrt (sqDist x y)
  set b := Real.sqrt (sqDist y z)
  have hnn := Real.sqrt_nonneg (sqDist x z)
  have h1 : Real.sqrt (sqDist x z) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  rw [Real.sq_sqrt (sqDist_nonneg _ _)] at h1
  have ha2 : a ^ 2 = sqDist x y := Real.sq_sqrt (sqDist_nonneg _ _)
  have hb2 : b ^ 2 = sqDist y z := Real.sq_sqrt (sqDist_nonneg _ _)
  linarith

private theorem sqDist_le_four_mul_of_le {E : Type*} [NormedAddCommGroup E] {x y z : E} {r : ℝ}
    (h1 : sqDist x y ≤ r) (h2 : sqDist y z ≤ r) : sqDist x z ≤ 4 * r := by
  have h := sqDist_le_two_mul_add x y z
  linarith

private theorem sqDist_le_100_of_chain {E : Type*} [NormedAddCommGroup E] {x a b c d : E}
    {q : ℝ} (hq : 0 ≤ q) (h1 : sqDist x a ≤ q) (h2 : sqDist b a ≤ 16 * q)
    (h3 : sqDist c b ≤ q) (h4 : sqDist c d ≤ q) : sqDist x d ≤ 100 * q := by
  have h2' : sqDist a b ≤ 16 * q := by rw [sqDist_comm]; exact h2
  have h3' : sqDist b c ≤ q := by rw [sqDist_comm]; exact h3
  have ht1 := sqrt_sqDist_triangle x a b
  have ht2 := sqrt_sqDist_triangle x b c
  have ht3 := sqrt_sqDist_triangle x c d
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt (sqDist a b) ≤ 4 * Real.sqrt q := by
    calc Real.sqrt (sqDist a b) ≤ Real.sqrt (16 * q) := Real.sqrt_le_sqrt h2'
      _ = Real.sqrt 16 * Real.sqrt q := Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt q := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs3 := Real.sqrt_le_sqrt h3'
  have hs4 := Real.sqrt_le_sqrt h4
  have htot : Real.sqrt (sqDist x d) ≤ 7 * Real.sqrt q := by linarith
  have hnn := Real.sqrt_nonneg (sqDist x d)
  have hsq : Real.sqrt (sqDist x d) ^ 2 ≤ (7 * Real.sqrt q) ^ 2 := by nlinarith
  rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt hq] at hsq
  linarith

/-- For any positive `OPT` bracketed by `[R2 / 2, n * R2]`, the logarithmic doubling grid
`{(R2 / 2) * 2^r : r < Nat.log 2 (2 * n) + 2}` contains a factor-`2` estimate of `OPT`. -/
public theorem exists_grid_guess {OPT R2 : ℝ} (hOPT : 0 < OPT) (hR2 : 0 < R2) (n : ℕ)
    (hlo : R2 / 2 ≤ OPT) (hhi : OPT ≤ (n : ℝ) * R2) :
    ∃ r < Nat.log 2 (2 * n) + 2,
      OPT ≤ (R2 / 2) * (2 : ℝ) ^ r ∧ (R2 / 2) * (2 : ℝ) ^ r ≤ 2 * OPT := by
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, zero_mul] at hhi
    linarith
  let S : Finset ℕ := (Finset.range (Nat.log 2 (2 * n) + 2)).filter
    (fun r => OPT ≤ (R2 / 2) * (2 : ℝ) ^ r)
  have hlast_mem : Nat.log 2 (2 * n) + 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hpow : 2 * n < 2 ^ (Nat.log 2 (2 * n) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (2 * n)
    have hpow_r : (2 * n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (2 * n) + 1) := by exact_mod_cast hpow.le
    calc OPT ≤ (n : ℝ) * R2 := hhi
      _ = (R2 / 2) * (2 * n : ℝ) := by ring
      _ ≤ (R2 / 2) * (2 : ℝ) ^ (Nat.log 2 (2 * n) + 1) :=
            mul_le_mul_of_nonneg_left hpow_r (by linarith)
  let r := S.min' ⟨_, hlast_mem⟩
  have hr_mem : r ∈ S := Finset.min'_mem S ⟨_, hlast_mem⟩
  have hr_lt : r < Nat.log 2 (2 * n) + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hr_ge : OPT ≤ (R2 / 2) * (2 : ℝ) ^ r := (Finset.mem_filter.mp hr_mem).2
  refine ⟨r, hr_lt, hr_ge, ?_⟩
  cases hr_eq : r with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ r' =>
    have hr'_not : r' ∉ S := fun h => by
      have := Finset.min'_le S r' h
      change r ≤ r' at this
      omega
    have hr'_lt_opt : (R2 / 2) * (2 : ℝ) ^ r' < OPT := by
      by_contra hge
      push Not at hge
      exact hr'_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
    rw [pow_succ]; linarith

/-! ### Case 2 Factored Helpers -/

/-- Under the Case 2 isolation condition, every low-cost cluster `o` with
`w(o) ≤ (eps1 / 100000) * OPT_F` is separated from all other centers by `> 500 * q_o`,
from all external points by `> 100 * q_o`, and satisfies Property P1 at `(f_o, n_o, q_o)`. -/
private theorem case2_iso_satisfiesP1 {dim : ℕ} {D F : List RatPoint}
    {eps1 tildeO : ℚ} (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (heps1_pos : 0 < eps1)
    {Sstar : Finset (EuclideanSpace ℝ (Fin dim))}
    (hSstar_sub : Sstar ⊆ (F.map (toEuclidean dim)).toFinset)
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (hassign_mem : ∀ j, assign j ∈ Sstar)
    (hassign_min : ∀ j, ∀ o ∈ Sstar,
      sqDist (toEuclidean dim D[j]) (assign j) ≤ sqDist (toEuclidean dim D[j]) o)
    (hcell_ne : ∀ o ∈ Sstar, (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (htilde_lo : ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) ≤ (tildeO : ℝ))
    (htilde_hi : (tildeO : ℝ) ≤ 2 * ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j))
    (hOPT_pos : 0 < ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j))
    (hcase2 : ∀ o ∈ Sstar, ∀ o' ∈ Sstar, o' ≠ o →
      (eps1 : ℝ) * (∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)) <
        (∑ j ∈ Finset.univ.filter (fun j : Fin D.length => assign j = o),
          sqDist (toEuclidean dim D[j]) o) +
        2 * ((Finset.univ.filter (fun j : Fin D.length => assign j = o)).card : ℝ) *
          sqDist o o')
    {o : EuclideanSpace ℝ (Fin dim)} (hoS : o ∈ Sstar)
    (hwo_le : (∑ j ∈ Finset.univ.filter (fun j : Fin D.length => assign j = o),
        sqDist (toEuclidean dim D[j]) o) ≤
      ((eps1 : ℝ) / 100000) * ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)) :
    let cell := Finset.univ.filter (fun j : Fin D.length => assign j = o)
    let q_o : ℚ := tildeO * eps1 / (4000 * (cell.card : ℚ))
    (∀ o' ∈ Sstar, o' ≠ o → 500 * (q_o : ℝ) < sqDist o o') ∧
    (∀ j : Fin D.length, assign j ≠ o → 100 * (q_o : ℝ) < sqDist (toEuclidean dim D[j]) o) ∧
    (∃ f_o ∈ F, toEuclidean dim f_o = o ∧ satisfiesP1 D (f_o, cell.card, q_o) = true) := by
  classical
  dsimp only []
  set OPTF : ℝ := ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)
  set cell := Finset.univ.filter (fun j : Fin D.length => assign j = o)
  set n_o := cell.card
  have hn_pos : 1 ≤ n_o := Finset.card_pos.mpr (hcell_ne o hoS)
  have heps1_r_pos : (0 : ℝ) < (eps1 : ℝ) := by exact_mod_cast heps1_pos
  have htilde_r_pos : (0 : ℝ) < (tildeO : ℝ) := lt_of_lt_of_le hOPT_pos htilde_lo
  set q_o : ℚ := tildeO * eps1 / (4000 * (n_o : ℚ))
  have hq_r : (q_o : ℝ) = (tildeO : ℝ) * (eps1 : ℝ) / (4000 * (n_o : ℝ)) := by
    dsimp [q_o]; push_cast; rfl
  have hq_pos : (0 : ℝ) < (q_o : ℝ) := by rw [hq_r]; positivity
  have hn_r_pos : (0 : ℝ) < (n_o : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n_o : ℝ) ≠ 0 := hn_r_pos.ne'
  have hsep_o : ∀ o' ∈ Sstar, o' ≠ o → 500 * (q_o : ℝ) < sqDist o o' := by
    intro o' ho' hne
    have hc2 := hcase2 o hoS o' ho' hne
    have h1 : (eps1 : ℝ) * OPTF / 4 < (n_o : ℝ) * sqDist o o' := by nlinarith
    have h2 : 500 * (q_o : ℝ) * (n_o : ℝ) ≤ (eps1 : ℝ) * OPTF / 4 := by
      have hcalc : 500 * ((tildeO : ℝ) * (eps1 : ℝ) / (4000 * (n_o : ℝ))) * (n_o : ℝ) =
          (tildeO : ℝ) * (eps1 : ℝ) / 8 := by field_simp [hn_ne]; ring
      rw [hq_r, hcalc]; nlinarith
    nlinarith
  have hout_o : ∀ j : Fin D.length, assign j ≠ o →
      100 * (q_o : ℝ) < sqDist (toEuclidean dim D[j]) o := by
    intro j hne
    have hmin := hassign_min j o hoS
    have h4 : sqDist o (assign j) ≤ 4 * sqDist (toEuclidean dim D[j]) o := by
      have h1 := sqDist_le_two_mul_add o (toEuclidean dim D[j]) (assign j)
      rw [sqDist_comm o (toEuclidean dim D[j])] at h1
      linarith
    have h500 := hsep_o (assign j) (hassign_mem j) hne
    linarith
  obtain ⟨f_o, hf_o_F, hf_o_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hSstar_sub hoS))
  refine ⟨hsep_o, hout_o, f_o, hf_o_F, hf_o_eq, ?_⟩
  rw [satisfiesP1_eq_true_iff]
  rw [filter_length_eq_card_fin, filter_length_eq_card_fin]
  set B_in := Finset.univ.filter
    (fun j : Fin D.length => decide (ratSqDist D[j] f_o ≤ q_o) = true)
  set B_big := Finset.univ.filter
    (fun j : Fin D.length => decide (ratSqDist D[j] f_o ≤ 100 * q_o) = true)
  have hBin_sub : B_in ⊆ cell := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hne
    have hgt := hout_o j hne
    have hle_q : ratSqDist D[j] f_o ≤ q_o := of_decide_eq_true hj.2
    have hle_r := sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp))
      (hFlen _ hf_o_F) hle_q
    rw [hf_o_eq] at hle_r
    linarith
  have hBbig_sub : B_big ⊆ cell := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hne
    have hgt := hout_o j hne
    have hle_q : ratSqDist D[j] f_o ≤ 100 * q_o := of_decide_eq_true hj.2
    have hle_r := sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp))
      (hFlen _ hf_o_F) hle_q
    rw [hf_o_eq] at hle_r
    have hq100 : ((100 * q_o : ℚ) : ℝ) = 100 * (q_o : ℝ) := by push_cast; rfl
    linarith
  refine ⟨?_, Finset.card_le_card hBbig_sub⟩
  have hmarkov : ((cell \ B_in).card : ℝ) * (q_o : ℝ) ≤
      ∑ j ∈ cell, sqDist (toEuclidean dim D[j]) o := by
    calc ((cell \ B_in).card : ℝ) * (q_o : ℝ)
        = ∑ _j ∈ cell \ B_in, (q_o : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ cell \ B_in, sqDist (toEuclidean dim D[j]) o := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnot : j ∉ B_in := (Finset.mem_sdiff.mp hj).2
          have hgt_q : q_o < ratSqDist D[j] f_o := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, decide_eq_true hle⟩)
          have hle_r := rat_le_sqDist_toEuclidean_of_lt (hDlen D[j] (by simp))
            (hFlen _ hf_o_F) hgt_q
          rwa [hf_o_eq] at hle_r
      _ ≤ ∑ j ∈ cell, sqDist (toEuclidean dim D[j]) o :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun j _ _ => sqDist_nonneg _ _
  have hwo_q : ∑ j ∈ cell, sqDist (toEuclidean dim D[j]) o ≤ (n_o : ℝ) * (q_o : ℝ) / 25 := by
    have hcalc : (n_o : ℝ) * ((tildeO : ℝ) * (eps1 : ℝ) / (4000 * (n_o : ℝ))) / 25 =
        (tildeO : ℝ) * (eps1 : ℝ) / 100000 := by field_simp [hn_ne]; ring
    rw [hq_r, hcalc]; nlinarith
  have hsdiff_le : ((cell \ B_in).card : ℝ) ≤ (n_o : ℝ) / 25 := by nlinarith
  have hsdiff_card : (cell \ B_in).card + B_in.card = n_o :=
    Finset.card_sdiff_add_card_eq_card hBin_sub
  have h24 : (24 : ℝ) * (n_o : ℝ) ≤ 25 * (B_in.card : ℝ) := by
    have hsum_r : ((cell \ B_in).card : ℝ) + (B_in.card : ℝ) = (n_o : ℝ) := by
      exact_mod_cast hsdiff_card
    linarith
  exact_mod_cast h24

/-- Points in `A_ball idx` belonging to the at-most-one close isolated cluster (`q < q_o` and
center within `25 q`) make up at most `m / 25` points. -/
private theorem case2_pay_exc_card {dim : ℕ} {D : List RatPoint} {eps1 tildeO : ℚ}
    (heps1_pos : 0 < eps1) (htilde_pos : 0 < tildeO)
    {Sstar I_iso : Finset (EuclideanSpace ℝ (Fin dim))}
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (hI_sub : I_iso ⊆ Sstar)
    (hcell_ne : ∀ o ∈ Sstar, (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (G : List (RatPoint × ℕ × ℚ))
    (hA_disj : ∀ a b : Fin G.length, a ≠ b →
      Disjoint
        (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[a].1 ≤ G[a].2.2) = true)
        (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[b].1 ≤ G[b].2.2) = true))
    (hiso_sep : ∀ o ∈ I_iso, ∀ o' ∈ Sstar, o' ≠ o →
      500 * ((tildeO * eps1 /
        (4000 * ((Finset.univ.filter fun j : Fin D.length => assign j = o).card : ℚ)) : ℚ) : ℝ) <
      sqDist o o')
    (capFn : {o // o ∈ I_iso} → Fin G.length)
    (hcapFn_sub : ∀ o : {o // o ∈ I_iso},
      (Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true) ⊆
        (Finset.univ.filter fun j : Fin D.length => assign j = o.1) ∧
      24 * (Finset.univ.filter fun j : Fin D.length => assign j = o.1).card ≤
        25 * (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true).card)
    {idx : Fin G.length} (hm_pos : 1 ≤ G[idx].2.1)
    (hq_eq : G[idx].2.2 = tildeO * eps1 / (4000 * (G[idx].2.1 : ℚ)))
    (hidx_notIso : ∀ o : {o // o ∈ I_iso}, capFn o ≠ idx) :
    let cell (o : EuclideanSpace ℝ (Fin dim)) :=
      Finset.univ.filter (fun j : Fin D.length => assign j = o)
    let closeIso := I_iso.filter fun o =>
      G[idx].2.2 < tildeO * eps1 / (4000 * ((cell o).card : ℚ)) ∧
      sqDist (toEuclidean dim G[idx].1) o ≤ 25 * (G[idx].2.2 : ℝ)
    25 * ((Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true).filter
        (fun j => assign j ∈ closeIso)).card ≤ G[idx].2.1 := by
  classical
  dsimp only []
  let cell (o : EuclideanSpace ℝ (Fin dim)) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => assign j = o)
  let A_ball (i : Fin G.length) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => decide (ratSqDist D[j] G[i].1 ≤ G[i].2.2) = true)
  set f := G[idx].1
  set m := G[idx].2.1
  set q := G[idx].2.2
  let closeIso : Finset (EuclideanSpace ℝ (Fin dim)) := I_iso.filter fun o =>
    q < tildeO * eps1 / (4000 * ((cell o).card : ℚ)) ∧
    sqDist (toEuclidean dim f) o ≤ 25 * (q : ℝ)
  have hclose_le1 : closeIso.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro o₁ ho₁ o₂ ho₂
    by_contra hne
    have h1 := Finset.mem_filter.mp ho₁
    have h2 := Finset.mem_filter.mp ho₂
    have hsep := hiso_sep o₁ h1.1 o₂ (hI_sub h2.1) (Ne.symm hne)
    have hqlt : (q : ℝ) <
        ((tildeO * eps1 / (4000 * ((Finset.univ.filter fun j : Fin D.length =>
          assign j = o₁).card : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast h1.2.1
    have h4 : sqDist o₁ o₂ ≤ 100 * (q : ℝ) := by
      have h1d := h1.2.2
      rw [sqDist_comm] at h1d
      have := sqDist_le_four_mul_of_le h1d h2.2.2
      linarith
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by
      have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
      have hq_q : (0 : ℚ) ≤ q := by rw [hq_eq]; positivity
      exact_mod_cast hq_q
    linarith
  let exc : Finset (Fin D.length) := (A_ball idx).filter (fun j => assign j ∈ closeIso)
  change 25 * exc.card ≤ m
  rcases Finset.eq_empty_or_nonempty closeIso with hemp | ⟨o_star, ho_star⟩
  · have : exc = ∅ := by simp [exc, hemp]
    rw [this, Finset.card_empty]; omega
  · have hclose_eq : closeIso = {o_star} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ho_star, fun o' ho' =>
        Finset.card_le_one.mp hclose_le1 o' ho' o_star ho_star⟩
    have ho_spec := Finset.mem_filter.mp ho_star
    let o_sub : {o // o ∈ I_iso} := ⟨o_star, ho_spec.1⟩
    have hcap := hcapFn_sub o_sub
    have hne_idx : idx ≠ capFn o_sub := (hidx_notIso o_sub).symm
    have hdisj := hA_disj idx (capFn o_sub) hne_idx
    have hexc_sub : exc ⊆ cell o_star \ A_ball (capFn o_sub) := by
      intro j hj
      have hjf := Finset.mem_filter.mp hj
      have hjo : assign j = o_star := by
        rw [hclose_eq, Finset.mem_singleton] at hjf; exact hjf.2
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjo⟩,
         Finset.disjoint_left.mp hdisj hjf.1⟩
    have hcard_sdiff : (cell o_star \ A_ball (capFn o_sub)).card +
        (A_ball (capFn o_sub)).card = (cell o_star).card :=
      Finset.card_sdiff_add_card_eq_card hcap.1
    have hno_lt_m : (cell o_star).card < m := by
      have hlt := ho_spec.2.1
      rw [hq_eq] at hlt
      have hnum_pos : (0 : ℚ) < tildeO * eps1 := mul_pos htilde_pos heps1_pos
      have hm1 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
      have hm2 : (0 : ℚ) < ((cell o_star).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr (hcell_ne o_star (hI_sub ho_spec.1))
      rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < 4000 * (m : ℚ))
        (by positivity : (0 : ℚ) < 4000 * ((cell o_star).card : ℚ))] at hlt
      have : ((cell o_star).card : ℚ) < (m : ℚ) := by nlinarith
      exact_mod_cast this
    have h1 := Finset.card_le_card hexc_sub
    have h2 : 24 * (cell o_star).card ≤ 25 * (A_ball (capFn o_sub)).card := hcap.2
    omega

/-- Every non-capturing, non-heavy-hitting ball `idx ∈ G` pays at least `(eps1 / 5000) * OPT_F`
in optimal clustering cost inside its ball `A_ball idx`. -/
private theorem case2_pay_each_bound {dim : ℕ} {D F : List RatPoint}
    {eps1 tildeO : ℚ} (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (heps1_pos : 0 < eps1) (htilde_pos : 0 < tildeO)
    {Sstar H₀ I_iso : Finset (EuclideanSpace ℝ (Fin dim))}
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (hassign_mem : ∀ j, assign j ∈ Sstar)
    (hpart : ∀ o ∈ Sstar, o ∈ H₀ ∨ o ∈ I_iso)
    (hI_sub : I_iso ⊆ Sstar)
    (hcell_ne : ∀ o ∈ Sstar, (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (htilde_lo : ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) ≤ (tildeO : ℝ))
    (G : List (RatPoint × ℕ × ℚ))
    (hG_spec : ∀ g ∈ G, g.1 ∈ F ∧ 1 ≤ g.2.1 ∧ g.2.1 ≤ D.length ∧
      g.2.2 = tildeO * eps1 / (4000 * (g.2.1 : ℚ)) ∧ satisfiesP1 D g = true)
    (hG_q_pos : ∀ idx : Fin G.length, (0 : ℚ) < G[idx].2.2)
    (hA_disj : ∀ a b : Fin G.length, a ≠ b →
      Disjoint
        (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[a].1 ≤ G[a].2.2) = true)
        (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[b].1 ≤ G[b].2.2) = true))
    (hiso_sep : ∀ o ∈ I_iso, ∀ o' ∈ Sstar, o' ≠ o →
      500 * ((tildeO * eps1 /
        (4000 * ((Finset.univ.filter fun j : Fin D.length => assign j = o).card : ℚ)) : ℚ) : ℝ) <
      sqDist o o')
    (capFn : {o // o ∈ I_iso} → Fin G.length)
    (hcapFn_spec : ∀ o : {o // o ∈ I_iso},
      G[capFn o].2.2 ≤
        tildeO * eps1 /
          (4000 * ((Finset.univ.filter fun j : Fin D.length => assign j = o.1).card : ℚ)) ∧
      sqDist o.1 (toEuclidean dim G[capFn o].1) ≤
        16 * ((tildeO * eps1 / (4000 *
          ((Finset.univ.filter fun j : Fin D.length => assign j = o.1).card : ℚ)) : ℚ) : ℝ) ∧
      (Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true) ⊆
        (Finset.univ.filter fun j : Fin D.length => assign j = o.1) ∧
      24 * (Finset.univ.filter fun j : Fin D.length => assign j = o.1).card ≤
        25 * (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true).card)
    {idx : Fin G.length}
    (hidx_notIso : ∀ o : {o // o ∈ I_iso}, capFn o ≠ idx)
    (hidx_notH : ∀ h ∈ H₀, ∀ j : Fin D.length,
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true →
      assign j = h → (G[idx].2.2 : ℝ) < sqDist (toEuclidean dim D[j]) h) :
    ((eps1 : ℝ) / 5000) * (∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin D.length =>
          decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true),
        sqDist (toEuclidean dim D[j]) (assign j) := by
  classical
  let cell (o : EuclideanSpace ℝ (Fin dim)) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => assign j = o)
  let A_ball (i : Fin G.length) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => decide (ratSqDist D[j] G[i].1 ≤ G[i].2.2) = true)
  have hgs := hG_spec G[idx] (List.getElem_mem idx.isLt)
  set f := G[idx].1
  set m := G[idx].2.1
  set q := G[idx].2.2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hG_q_pos idx
  have hq_r : (q : ℝ) = (tildeO : ℝ) * (eps1 : ℝ) / (4000 * (m : ℝ)) := by
    have := hgs.2.2.2.1; exact_mod_cast this
  have hp1_g := hgs.2.2.2.2
  rw [satisfiesP1_eq_true_iff] at hp1_g
  rw [filter_length_eq_card_fin, filter_length_eq_card_fin] at hp1_g
  set B_big := Finset.univ.filter
    (fun j : Fin D.length => decide (ratSqDist D[j] f ≤ 100 * q) = true)
  have hA_card_ge : 24 * m ≤ 25 * (A_ball idx).card := hp1_g.1
  have hBbig_le : B_big.card ≤ m := hp1_g.2
  let closeIso : Finset (EuclideanSpace ℝ (Fin dim)) := I_iso.filter fun o =>
    q < tildeO * eps1 / (4000 * ((cell o).card : ℚ)) ∧
    sqDist (toEuclidean dim f) o ≤ 25 * (q : ℝ)
  let exc : Finset (Fin D.length) := (A_ball idx).filter (fun j => assign j ∈ closeIso)
  have hexc_le : 25 * exc.card ≤ m :=
    case2_pay_exc_card heps1_pos htilde_pos assign hI_sub hcell_ne G hA_disj hiso_sep capFn
      (fun o => ⟨(hcapFn_spec o).2.2.1, (hcapFn_spec o).2.2.2⟩) hgs.2.1 hgs.2.2.2.1 hidx_notIso
  have hgt_q : ∀ j ∈ A_ball idx \ exc, (q : ℝ) < sqDist (toEuclidean dim D[j]) (assign j) := by
    intro j hj
    have hjA : j ∈ A_ball idx := (Finset.mem_sdiff.mp hj).1
    have hjNotExc : j ∉ exc := (Finset.mem_sdiff.mp hj).2
    have hjNotClose : assign j ∉ closeIso := fun hc =>
      hjNotExc (Finset.mem_filter.mpr ⟨hjA, hc⟩)
    have hdj_f : sqDist (toEuclidean dim D[j]) (toEuclidean dim f) ≤ (q : ℝ) :=
      sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp)) (hFlen _ hgs.1)
        (of_decide_eq_true (Finset.mem_filter.mp hjA).2)
    rcases hpart (assign j) (hassign_mem j) with hjH | hjIso
    · exact hidx_notH (assign j) hjH j (Finset.mem_filter.mp hjA).2 rfl
    · set o := assign j
      set q_o : ℚ := tildeO * eps1 / (4000 * ((cell o).card : ℚ))
      by_cases hq_lt_qo : q < q_o
      · have hfar_fo : 25 * (q : ℝ) < sqDist (toEuclidean dim f) o := by
          by_contra hle; push Not at hle
          exact hjNotClose (Finset.mem_filter.mpr ⟨hjIso, hq_lt_qo, hle⟩)
        have htri := sqrt_sqDist_triangle (toEuclidean dim f) (toEuclidean dim D[j]) o
        have hdj_f' : sqDist (toEuclidean dim f) (toEuclidean dim D[j]) ≤ (q : ℝ) := by
          rw [sqDist_comm]; exact hdj_f
        have hs1 := Real.sqrt_le_sqrt hdj_f'
        have hs_fo : 5 * Real.sqrt (q : ℝ) < Real.sqrt (sqDist (toEuclidean dim f) o) := by
          have h5 : 5 * Real.sqrt (q : ℝ) = Real.sqrt (25 * (q : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num),
              show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h5]
          exact Real.sqrt_lt_sqrt (by linarith) hfar_fo
        have hgt4 : 4 * Real.sqrt (q : ℝ) < Real.sqrt (sqDist (toEuclidean dim D[j]) o) := by
          linarith
        have hsq : 16 * (q : ℝ) < sqDist (toEuclidean dim D[j]) o := by
          have hnn : 0 ≤ 4 * Real.sqrt (q : ℝ) := by positivity
          have h1 : (4 * Real.sqrt (q : ℝ)) ^ 2 <
              Real.sqrt (sqDist (toEuclidean dim D[j]) o) ^ 2 := by nlinarith
          rw [mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt (sqDist_nonneg _ _)] at h1
          linarith
        linarith
      · have hqo_le : q_o ≤ q := le_of_not_gt hq_lt_qo
        have hm_le_no : m ≤ (cell o).card := by
          have hle := hqo_le
          rw [hgs.2.2.2.1] at hle
          have hnum_pos : (0 : ℚ) < tildeO * eps1 := mul_pos htilde_pos heps1_pos
          have hm1 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hgs.2.1
          have hm2 : (0 : ℚ) < ((cell o).card : ℚ) := by
            exact_mod_cast Finset.card_pos.mpr (hcell_ne o (hassign_mem j))
          dsimp only [q_o] at hle
          rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < 4000 * ((cell o).card : ℚ))
            (by positivity : (0 : ℚ) < 4000 * (m : ℚ))] at hle
          have : (m : ℚ) ≤ ((cell o).card : ℚ) := by nlinarith
          exact_mod_cast this
        by_contra hle; push Not at hle
        let o_sub : {o // o ∈ I_iso} := ⟨o, hjIso⟩
        have hcap := hcapFn_spec o_sub
        have hne_idx : idx ≠ capFn o_sub := (hidx_notIso o_sub).symm
        have hdisj := hA_disj idx (capFn o_sub) hne_idx
        set g_cap := G[capFn o_sub]
        have hg_cap_F : g_cap.1 ∈ F := (hG_spec g_cap (List.getElem_mem (capFn o_sub).isLt)).1
        have hqo_r_le : (q_o : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqo_le
        have hcap_d : sqDist o (toEuclidean dim g_cap.1) ≤ 16 * (q : ℝ) := by
          have h0 : sqDist o (toEuclidean dim g_cap.1) ≤ 16 * (q_o : ℝ) := hcap.2.1
          linarith
        have hsub_big : A_ball (capFn o_sub) ⊆ B_big := by
          intro y hy
          have hy_q : ratSqDist D[y] g_cap.1 ≤ g_cap.2.2 :=
            of_decide_eq_true (Finset.mem_filter.mp hy).2
          have hy_r : sqDist (toEuclidean dim D[y]) (toEuclidean dim g_cap.1) ≤ (q : ℝ) :=
            sqDist_toEuclidean_le_of_rat (hDlen D[y] (by simp)) (hFlen _ hg_cap_F)
              (hy_q.trans (hcap.1.trans hqo_le))
          have hsq_tot : sqDist (toEuclidean dim D[y]) (toEuclidean dim f) ≤ 100 * (q : ℝ) :=
            sqDist_le_100_of_chain hq_pos.le hy_r hcap_d hle hdj_f
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, decide_eq_true ?_⟩
          have hrat := ratSqDist_eq_sqDist (hDlen D[y] (by simp)) (hFlen _ hgs.1)
          rw [← hrat] at hsq_tot
          exact_mod_cast hsq_tot
        have hA_sub_big : A_ball idx ⊆ B_big := by
          intro y hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, decide_eq_true ?_⟩
          have hy_q : ratSqDist D[y] f ≤ q := of_decide_eq_true (Finset.mem_filter.mp hy).2
          have hq_nn : (0 : ℚ) ≤ q := (hG_q_pos idx).le
          linarith
        have hcard_u : (A_ball idx).card + (A_ball (capFn o_sub)).card ≤ B_big.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hA_sub_big hsub_big)
        have hcap_card : 24 * (cell o).card ≤ 25 * (A_ball (capFn o_sub)).card := hcap.2.2.2
        have hno_pos : 1 ≤ (cell o).card := Finset.card_pos.mpr (hcell_ne o (hassign_mem j))
        omega
  have hrem_card : 23 * m ≤ 25 * (A_ball idx \ exc).card := by
    have hs : (A_ball idx \ exc).card + exc.card = (A_ball idx).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have heps1_r_pos : (0 : ℝ) < (eps1 : ℝ) := by exact_mod_cast heps1_pos
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  calc ((eps1 : ℝ) / 5000) * (∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j))
      ≤ (23 / 25 : ℝ) * ((m : ℝ) * (q : ℝ)) := by
          have hcalc : (23 / 25 : ℝ) * ((m : ℝ) *
              ((tildeO : ℝ) * (eps1 : ℝ) / (4000 * (m : ℝ)))) =
              (23 / 100000 : ℝ) * ((tildeO : ℝ) * (eps1 : ℝ)) := by field_simp [hm_ne]; ring
          rw [hq_r, hcalc]; nlinarith
    _ ≤ ((A_ball idx \ exc).card : ℝ) * (q : ℝ) := by
          have h23 : (23 / 25 : ℝ) * (m : ℝ) ≤ ((A_ball idx \ exc).card : ℝ) := by
            have hnat : (23 : ℝ) * (m : ℝ) ≤ 25 * ((A_ball idx \ exc).card : ℝ) := by
              exact_mod_cast hrem_card
            linarith
          nlinarith
    _ = ∑ _j ∈ A_ball idx \ exc, (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ A_ball idx \ exc, sqDist (toEuclidean dim D[j]) (assign j) :=
          Finset.sum_le_sum fun j hj => (hgt_q j hj).le
    _ ≤ ∑ j ∈ A_ball idx, sqDist (toEuclidean dim D[j]) (assign j) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sqDist_nonneg _ _

/-- At most `|H₀|` balls from `G` can contain a point `j` within squared distance `G[idx].2.2`
of a heavy center `h ∈ H₀`, because any two such balls hitting the same `h` would have centers
within `16 * max(q_a, q_b)`. -/
private theorem case2_hitH_card {dim : ℕ} {D F : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (G : List (RatPoint × ℕ × ℚ)) (hGF : ∀ g ∈ G, g.1 ∈ F)
    (hG_pair_sep : ∀ a b : Fin G.length, a.val < b.val →
      G[a].2.2 ≤ G[b].2.2 ∧
      16 * (G[b].2.2 : ℝ) < sqDist (toEuclidean dim G[b].1) (toEuclidean dim G[a].1))
    (H₀ : Finset (EuclideanSpace ℝ (Fin dim)))
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (bad : Finset (Fin G.length)) :
    (bad.filter fun idx =>
      ∃ h ∈ H₀, ∃ j : Fin D.length,
        decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true ∧
        assign j = h ∧ sqDist (toEuclidean dim D[j]) h ≤ (G[idx].2.2 : ℝ)).card ≤ H₀.card := by
  classical
  set G_hitH := bad.filter fun idx =>
    ∃ h ∈ H₀, ∃ j : Fin D.length,
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true ∧
      assign j = h ∧ sqDist (toEuclidean dim D[j]) h ≤ (G[idx].2.2 : ℝ)
  let hitWit : {idx // idx ∈ G_hitH} → {h // h ∈ H₀} := fun u =>
    let hex := (Finset.mem_filter.mp u.2).2
    ⟨hex.choose, hex.choose_spec.1⟩
  have hhit_inj : Function.Injective hitWit := by
    intro u₁ u₂ heq
    apply Subtype.ext
    by_contra hne
    have hord : ∀ a b : {idx // idx ∈ G_hitH},
        a.1.val < b.1.val → hitWit a = hitWit b → False := by
      intro a b hab hweq
      obtain ⟨hqle, hsep⟩ := hG_pair_sep a.1 b.1 hab
      have haF : G[a.1].1 ∈ F := hGF _ (List.getElem_mem a.1.isLt)
      have hbF : G[b.1].1 ∈ F := hGF _ (List.getElem_mem b.1.isLt)
      set h := (hitWit a).1
      obtain ⟨ja, hjaA, _, hjah⟩ := (Finset.mem_filter.mp a.2).2.choose_spec.2
      obtain ⟨jb, hjbA, _, hjbh⟩ := (Finset.mem_filter.mp b.2).2.choose_spec.2
      have h_eq : (Finset.mem_filter.mp b.2).2.choose = h := congrArg Subtype.val hweq.symm
      rw [h_eq] at hjbh
      have hja_f := sqDist_toEuclidean_le_of_rat (hDlen D[ja] (by simp)) (hFlen _ haF)
        ((of_decide_eq_true hjaA).trans hqle)
      have hjb_f := sqDist_toEuclidean_le_of_rat (hDlen D[jb] (by simp)) (hFlen _ hbF)
        (of_decide_eq_true hjbA)
      have hjah' : sqDist (toEuclidean dim D[ja]) h ≤ (G[b.1].2.2 : ℝ) :=
        hjah.trans (by exact_mod_cast hqle)
      have hd_ah : sqDist (toEuclidean dim G[a.1].1) h ≤ 4 * (G[b.1].2.2 : ℝ) := by
        rw [sqDist_comm] at hja_f
        exact sqDist_le_four_mul_of_le hja_f hjah'
      have hd_bh : sqDist (toEuclidean dim G[b.1].1) h ≤ 4 * (G[b.1].2.2 : ℝ) := by
        rw [sqDist_comm] at hjb_f
        exact sqDist_le_four_mul_of_le hjb_f hjbh
      have hd_ba : sqDist (toEuclidean dim G[b.1].1) (toEuclidean dim G[a.1].1) ≤
          16 * (G[b.1].2.2 : ℝ) := by
        rw [sqDist_comm] at hd_ah
        have := sqDist_le_four_mul_of_le hd_bh hd_ah
        linarith
      linarith
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hord u₁ u₂ h heq
    · exact hord u₂ u₁ h heq.symm
  have hc := Fintype.card_le_of_injective hitWit hhit_inj
  simpa only [Fintype.card_coe] using hc

/-- Capture lemma for an isolated cluster `o ∈ I_iso`: `G` contains a ball `idx` whose radius
is at most `q_o`, whose center is within `16 q_o` of `o`, and whose ball `A_ball idx` lies inside
`cell o` with cardinality at least `(24 / 25) * |cell o|`. -/
private theorem case2_cap_iso {dim : ℕ} {D F : List RatPoint} {eps1 tildeO : ℚ}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (heps1_pos : 0 < eps1) (htilde_pos : 0 < tildeO)
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (G : List (RatPoint × ℕ × ℚ))
    (hG_spec : ∀ g ∈ G, g.1 ∈ F ∧ 1 ≤ g.2.1 ∧ g.2.1 ≤ D.length ∧
      g.2.2 = tildeO * eps1 / (4000 * (g.2.1 : ℚ)) ∧ satisfiesP1 D g = true)
    (hG_cap : ∀ (f : RatPoint) (m : ℕ), f ∈ F → 1 ≤ m → m ≤ D.length →
      let q := tildeO * eps1 / (4000 * (m : ℚ))
      satisfiesP1 D (f, m, q) = true →
      ∃ g ∈ G, g.2.2 ≤ q ∧ ratSqDist f g.1 ≤ 16 * q)
    {o : EuclideanSpace ℝ (Fin dim)}
    (hcell_ne : (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (hout_o : ∀ j : Fin D.length, assign j ≠ o →
      100 * ((tildeO * eps1 /
        (4000 * ((Finset.univ.filter fun j : Fin D.length => assign j = o).card : ℚ)) : ℚ) : ℝ) <
      sqDist (toEuclidean dim D[j]) o)
    {f_o : RatPoint} (hf_o_F : f_o ∈ F) (hf_o_eq : toEuclidean dim f_o = o)
    (hp1 : satisfiesP1 D (f_o, (Finset.univ.filter fun j : Fin D.length => assign j = o).card,
      tildeO * eps1 /
        (4000 * ((Finset.univ.filter fun j : Fin D.length => assign j = o).card : ℚ))) = true) :
    let cell := Finset.univ.filter (fun j : Fin D.length => assign j = o)
    ∃ idx : Fin G.length,
      G[idx].2.2 ≤ tildeO * eps1 / (4000 * (cell.card : ℚ)) ∧
      sqDist o (toEuclidean dim G[idx].1) ≤
        16 * ((tildeO * eps1 / (4000 * (cell.card : ℚ)) : ℚ) : ℝ) ∧
      (Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true) ⊆ cell ∧
      24 * cell.card ≤ 25 * (Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true).card := by
  classical
  dsimp only []
  set cell := Finset.univ.filter (fun j : Fin D.length => assign j = o)
  have hn_pos : 1 ≤ cell.card := Finset.card_pos.mpr hcell_ne
  have hn_le_D : cell.card ≤ D.length := by
    have := Finset.card_le_univ cell; simpa using this
  set q_o : ℚ := tildeO * eps1 / (4000 * (cell.card : ℚ))
  obtain ⟨g, hgG, hgle, hgdist⟩ := hG_cap f_o cell.card hf_o_F hn_pos hn_le_D hp1
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hgG
  let idx : Fin G.length := ⟨i, hi⟩
  have hg_eq : G[idx] = g := hget
  have hg_spec := hG_spec G[idx] (List.getElem_mem idx.isLt)
  have hdist_r : sqDist o (toEuclidean dim G[idx].1) ≤ 16 * (q_o : ℝ) := by
    have h1 := sqDist_toEuclidean_le_of_rat (hFlen _ hf_o_F) (hFlen _ hg_spec.1) (hg_eq ▸ hgdist)
    rw [hf_o_eq] at h1
    have h16 : ((16 * q_o : ℚ) : ℝ) = 16 * (q_o : ℝ) := by push_cast; rfl
    linarith
  have hA_sub : (Finset.univ.filter fun j : Fin D.length =>
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true) ⊆ cell := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hne
    have hgt := hout_o j hne
    have hle_qo : G[idx].2.2 ≤ q_o := hg_eq ▸ hgle
    have hj_r := sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp))
      (hFlen _ hg_spec.1) ((of_decide_eq_true (Finset.mem_filter.mp hj).2).trans hle_qo)
    have hq_nn : (0 : ℝ) ≤ (q_o : ℝ) := by
      have : (0 : ℚ) ≤ q_o := by
        dsimp only [q_o]
        have : (0 : ℚ) < (cell.card : ℚ) := by exact_mod_cast hn_pos
        positivity
      exact_mod_cast this
    have htri := sqrt_sqDist_triangle (toEuclidean dim D[j]) (toEuclidean dim G[idx].1) o
    have hdist_r' : sqDist (toEuclidean dim G[idx].1) o ≤ 16 * (q_o : ℝ) := by
      rw [sqDist_comm]; exact hdist_r
    have hs1 := Real.sqrt_le_sqrt hj_r
    have hs2 : Real.sqrt (sqDist (toEuclidean dim G[idx].1) o) ≤ 4 * Real.sqrt (q_o : ℝ) := by
      calc Real.sqrt (sqDist (toEuclidean dim G[idx].1) o)
          ≤ Real.sqrt (16 * (q_o : ℝ)) := Real.sqrt_le_sqrt hdist_r'
        _ = Real.sqrt 16 * Real.sqrt (q_o : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 4 * Real.sqrt (q_o : ℝ) := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnn := Real.sqrt_nonneg (sqDist (toEuclidean dim D[j]) o)
    have hsq : Real.sqrt (sqDist (toEuclidean dim D[j]) o) ^ 2 ≤
        (5 * Real.sqrt (q_o : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt hq_nn] at hsq
    linarith
  have hm_ge : cell.card ≤ G[idx].2.1 := by
    have hle_q : G[idx].2.2 ≤ q_o := hg_eq ▸ hgle
    rw [hg_spec.2.2.2.1] at hle_q
    have hnum_pos : (0 : ℚ) < tildeO * eps1 := mul_pos htilde_pos heps1_pos
    have hm1 : (0 : ℚ) < (G[idx].2.1 : ℚ) := by exact_mod_cast hg_spec.2.1
    have hm2 : (0 : ℚ) < (cell.card : ℚ) := by exact_mod_cast hn_pos
    dsimp only [q_o] at hle_q
    rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < 4000 * (G[idx].2.1 : ℚ))
      (by positivity : (0 : ℚ) < 4000 * (cell.card : ℚ))] at hle_q
    have : (cell.card : ℚ) ≤ (G[idx].2.1 : ℚ) := by nlinarith
    exact_mod_cast this
  have hp1_g := hg_spec.2.2.2.2
  rw [satisfiesP1_eq_true_iff] at hp1_g
  rw [filter_length_eq_card_fin] at hp1_g
  refine ⟨idx, hg_eq ▸ hgle, hdist_r, hA_sub, ?_⟩
  have h24 : 24 * G[idx].2.1 ≤ 25 * (Finset.univ.filter fun j : Fin D.length =>
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true).card := hp1_g.1
  omega

/-- Assemble the Case 2 candidate `H_list ++ kept` from the heavy set `H₀`, the capturing index
map `capFn : I_iso → Fin G.length`, and the false-positive set `bad = univ \ image capFn`, proving
membership in `case2ForGuess`, length `k`, and cost at most `3 * OPT_F`. -/
private theorem case2_build_cand {dim k L Kconst : ℕ} {D F : List RatPoint} {eps1 tildeO : ℚ}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (G : List (RatPoint × ℕ × ℚ)) (hG_def : greedyDisjointBalls D F tildeO eps1 = G)
    {Sstar H₀ I_iso : Finset (EuclideanSpace ℝ (Fin dim))}
    (hSstar_sub : Sstar ⊆ (F.map (toEuclidean dim)).toFinset)
    (hH_sub : H₀ ⊆ Sstar) (hH_card : H₀.card ≤ L)
    (hpart : ∀ o ∈ Sstar, o ∈ H₀ ∨ o ∈ I_iso) (hpart_card : H₀.card + I_iso.card = k) (hk : 1 ≤ k)
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (hassign_mem : ∀ j, assign j ∈ Sstar)
    (hcell_ne : ∀ o ∈ Sstar, (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (capFn : {o // o ∈ I_iso} → Fin G.length)
    (hcapFn_inj : Function.Injective capFn)
    (hcapFn_sub : ∀ o : {o // o ∈ I_iso},
      (Finset.univ.filter fun j : Fin D.length =>
        decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true) ⊆
        (Finset.univ.filter fun j : Fin D.length => assign j = o.1) ∧
      24 * (Finset.univ.filter fun j : Fin D.length => assign j = o.1).card ≤
        25 * (Finset.univ.filter fun j : Fin D.length =>
          decide (ratSqDist D[j] G[capFn o].1 ≤ G[capFn o].2.2) = true).card)
    (hbad_card : (Finset.univ \ Finset.univ.image capFn).card ≤ Kconst) :
    ∃ S_cand ∈ case2ForGuess D F dim L Kconst tildeO eps1,
      S_cand ≠ [] ∧ S_cand.length = k ∧
      (ratKMeansCost D S_cand : ℝ) ≤
        3 * ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) := by
  classical
  let cell (o : EuclideanSpace ℝ (Fin dim)) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => assign j = o)
  let w (o : EuclideanSpace ℝ (Fin dim)) : ℝ :=
    ∑ j ∈ cell o, sqDist (toEuclidean dim D[j]) o
  have hw_nn : ∀ o, 0 ≤ w o := fun o => Finset.sum_nonneg fun j _ => sqDist_nonneg _ _
  have hsum_w : ∑ o ∈ Sstar, w o =
      ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin D.length)))
      (t := Sstar) (g := assign) (f := fun j => sqDist (toEuclidean dim D[j]) (assign j))
      (fun j _ => hassign_mem j)
    rw [← hfib]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  let G_iso : Finset (Fin G.length) := Finset.univ.image capFn
  have hG_iso_card : G_iso.card = I_iso.card := by
    rw [Finset.card_image_of_injective _ hcapFn_inj, Finset.card_univ, Fintype.card_coe]
  let bad : Finset (Fin G.length) := Finset.univ \ G_iso
  have hH_lift : ∀ o ∈ H₀, ∃ f ∈ F, toEuclidean dim f = o := fun o ho =>
    List.mem_map.mp (List.mem_toFinset.mp (hSstar_sub (hH_sub ho)))
  let H_list : List RatPoint := H₀.toList.map fun o =>
    if ho : o ∈ H₀ then (hH_lift o ho).choose else []
  have hH_list_len : H_list.length = H₀.card := by simp [H_list]
  have hH_list_mem : H_list ∈ tuplesUpTo L F := by
    rw [mem_tuplesUpTo]
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    have hoH : o ∈ H₀ := Finset.mem_toList.mp ho
    simp only [hoH, ↓reduceDIte]
    exact (hH_lift o hoH).choose_spec.1
  have hH_list_covers : ∀ o ∈ H₀, ∃ f ∈ H_list, toEuclidean dim f = o := by
    intro o ho
    refine ⟨(hH_lift o ho).choose, List.mem_map.mpr ⟨o, Finset.mem_toList.mpr ho, by simp [ho]⟩,
      (hH_lift o ho).choose_spec.2⟩
  let bad_list : List ℕ := bad.toList.map Fin.val
  have hbad_list_mem : bad_list ∈ tuplesUpTo Kconst (List.range G.length) := by
    rw [mem_tuplesUpTo]
    refine ⟨by simp only [bad_list, List.length_map, Finset.length_toList]; exact hbad_card,
      fun x hx => ?_⟩
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr idx.isLt
  have hbad_list_iff : ∀ idx : Fin G.length,
      bad_list.any (fun b => decide (b = idx.val)) = true ↔ idx ∈ bad := by
    intro idx
    simp only [List.any_eq_true, decide_eq_true_eq, bad_list, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, heq⟩; exact (Fin.ext heq) ▸ hi
    · intro h; exact ⟨idx.val, ⟨idx, h, rfl⟩, rfl⟩
  set mus := G.map fun g =>
    ratCentroid (D.filter (fun x => decide (ratSqDist x g.1 ≤ g.2.2))) dim
  set keptIdx := (List.range G.length).filter
    (fun idx => !(bad_list.any (fun b => decide (b = idx))))
  set kept := keptIdx.map (fun idx => mus.getD idx [])
  set S_cand := H_list ++ kept
  have hS_in : S_cand ∈ case2ForGuess D F dim L Kconst tildeO eps1 := by
    have hmem := mem_case2ForGuess_of_mem D F dim L Kconst tildeO eps1 hH_list_mem
      (hG_def.symm ▸ hbad_list_mem)
    simpa only [hG_def] using hmem
  have hkept_len : kept.length = G_iso.card := by
    have hbij : keptIdx.toFinset.card = G_iso.card := by
      refine Finset.card_bij (fun idx hidx => ⟨idx, by
          have := List.mem_filter.mp (List.mem_toFinset.mp hidx)
          exact List.mem_range.mp this.1⟩)
        (fun idx hidx => by
          have hm := List.mem_filter.mp (List.mem_toFinset.mp hidx)
          have hlt := List.mem_range.mp hm.1
          have hnot : (⟨idx, hlt⟩ : Fin G.length) ∉ bad := fun hb => by
            have := (hbad_list_iff ⟨idx, hlt⟩).mpr hb
            simp [this] at hm
          by_contra hnotI
          exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotI⟩))
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun idx hidx => by
          have hnotBad : idx ∉ bad := fun hb => (Finset.mem_sdiff.mp hb).2 hidx
          have hbf : bad_list.any (fun b => decide (b = idx.val)) = false :=
            Bool.eq_false_iff.mpr fun ht => hnotBad ((hbad_list_iff idx).mp ht)
          refine ⟨idx.val, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr idx.isLt, by simp [hbf]⟩), Fin.ext rfl⟩)
    have hnd : keptIdx.Nodup := (List.nodup_range).filter _
    rw [List.toFinset_card_of_nodup hnd] at hbij
    simpa [kept] using hbij
  have hS_len : S_cand.length = k := by
    simp only [S_cand, List.length_append, hH_list_len, hkept_len, hG_iso_card, hpart_card]
  have hS_ne : S_cand ≠ [] := by intro h; rw [h] at hS_len; simp at hS_len; omega
  have hS_dim : ∀ s ∈ S_cand, s.length = dim := by
    intro s hs
    rcases List.mem_append.mp hs with hsH | hsK
    · exact hFlen s ((mem_tuplesUpTo.mp hH_list_mem).2 s hsH)
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hsK
      have hlt := List.mem_range.mp (List.mem_filter.mp hidx).1
      have hlt_m : idx < mus.length := by simpa [mus] using hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
        mus, List.getElem_map, ratCentroid_length]
  refine ⟨S_cand, hS_in, hS_ne, hS_len, ?_⟩
  rw [ratKMeansCost_eq_indexedKMeansCost hDlen hS_ne hS_dim]
  set SE := (S_cand.map (toEuclidean dim)).toFinset
  rw [indexedKMeansCost_eq_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin D.length)))
    (t := Sstar) (g := assign) (f := fun j => sqDistToSet (toEuclidean dim D[j]) SE)
    (fun j _ => hassign_mem j)
  rw [← hfib, ← hsum_w, Finset.mul_sum]
  refine Finset.sum_le_sum fun o hoS => ?_
  rcases hpart o hoS with hoH | hoIso
  · obtain ⟨f, hfH, hfeq⟩ := hH_list_covers o hoH
    have hoSE : o ∈ SE := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨f, List.mem_append_left _ hfH, hfeq⟩)
    calc ∑ j ∈ cell o, sqDistToSet (toEuclidean dim D[j]) SE
        ≤ ∑ j ∈ cell o, sqDist (toEuclidean dim D[j]) o :=
            Finset.sum_le_sum fun j _ => sqDistToSet_le (toEuclidean dim D[j]) hoSE
      _ = w o := rfl
      _ ≤ 3 * w o := by linarith [hw_nn o]
  · let o_sub : {o // o ∈ I_iso} := ⟨o, hoIso⟩
    set idx := capFn o_sub
    have hcap := hcapFn_sub o_sub
    have hnotBad : idx ∉ bad := fun hb =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨o_sub, Finset.mem_univ _, rfl⟩)
    have hbf : bad_list.any (fun b => decide (b = idx.val)) = false :=
      Bool.eq_false_iff.mpr fun ht => hnotBad ((hbad_list_iff idx).mp ht)
    have hidx_kept : idx.val ∈ keptIdx :=
      List.mem_filter.mpr ⟨List.mem_range.mpr idx.isLt, by simp [hbf]⟩
    have hmu_in : mus.getD idx.val [] ∈ S_cand :=
      List.mem_append_right _ (List.mem_map_of_mem hidx_kept)
    have hlt_m : idx.val < mus.length := by simp [mus]
    let A_idx := Finset.univ.filter fun j : Fin D.length =>
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true
    have hmu_eq : toEuclidean dim (mus.getD idx.val []) =
        indexedCentroid A_idx (fun j => toEuclidean dim D[j]) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
        mus, List.getElem_map]
      exact toEuclidean_ratCentroid_filter dim D
        (fun x => decide (ratSqDist x G[idx].1 ≤ G[idx].2.2))
    have hcent_SE : indexedCentroid A_idx (fun j => toEuclidean dim D[j]) ∈ SE :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨mus.getD idx.val [], hmu_in, hmu_eq⟩)
    have hsub_c := (subcluster_centroid_cost_le (p := fun j => toEuclidean dim D[j])
      hcap.1 (hcell_ne o hoS) hcap.2).2
    have hcl_le : indexedClusterCost (cell o) (fun j => toEuclidean dim D[j]) ≤ w o :=
      indexedClusterCost_le_sum_sqDist (cell o) (hcell_ne o hoS)
        (fun j => toEuclidean dim D[j]) o
    calc ∑ j ∈ cell o, sqDistToSet (toEuclidean dim D[j]) SE
        ≤ ∑ j ∈ cell o,
            sqDist (toEuclidean dim D[j])
              (indexedCentroid A_idx (fun j => toEuclidean dim D[j])) :=
            Finset.sum_le_sum fun j _ => sqDistToSet_le (toEuclidean dim D[j]) hcent_SE
      _ ≤ 3 * indexedClusterCost (cell o) (fun j => toEuclidean dim D[j]) := hsub_c
      _ ≤ 3 * w o := by linarith

private theorem card_le_of_disj_pay {ι α : Type*} [Fintype α]
    (S : Finset ι) (A : ι → Finset α) (f : α → ℝ) (eps1 : ℚ) (OPT : ℝ)
    (heps1_inv : (1 : ℝ) / (eps1.den : ℝ) ≤ (eps1 : ℝ)) (hOPT : 0 < OPT)
    (hf_nn : ∀ j, 0 ≤ f j) (hOPT_eq : ∑ j : α, f j = OPT)
    (hdisj : ∀ a b : ι, a ≠ b → Disjoint (A a) (A b))
    (hpay : ∀ idx ∈ S, ((eps1 : ℝ) / 5000) * OPT ≤ ∑ j ∈ A idx, f j) :
    S.card ≤ 5000 * eps1.den := by
  classical
  have hsum_pay : (S.card : ℝ) * (((eps1 : ℝ) / 5000) * OPT) ≤ OPT := by
    calc (S.card : ℝ) * (((eps1 : ℝ) / 5000) * OPT)
        = ∑ _idx ∈ S, ((eps1 : ℝ) / 5000) * OPT := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ idx ∈ S, ∑ j ∈ A idx, f j := Finset.sum_le_sum hpay
      _ = ∑ j ∈ S.biUnion A, f j :=
            (Finset.sum_biUnion fun a _ b _ hne => hdisj a b hne).symm
      _ ≤ ∑ j : α, f j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf_nn j
      _ = OPT := hOPT_eq
  have hden_pos : (0 : ℝ) < (eps1.den : ℝ) := by exact_mod_cast eps1.pos
  have h1 : (S.card : ℝ) ≤ 5000 * (eps1.den : ℝ) := by
    have hmul : (S.card : ℝ) / (5000 * (eps1.den : ℝ)) * OPT ≤ 1 * OPT := by
      have hstep : (1 : ℝ) / (eps1.den : ℝ) / 5000 * OPT ≤ ((eps1 : ℝ) / 5000) * OPT := by
        nlinarith
      calc (S.card : ℝ) / (5000 * (eps1.den : ℝ)) * OPT
          = (S.card : ℝ) * ((1 : ℝ) / (eps1.den : ℝ) / 5000 * OPT) := by ring
        _ ≤ (S.card : ℝ) * (((eps1 : ℝ) / 5000) * OPT) :=
              mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ ≤ OPT := hsum_pay
        _ = 1 * OPT := (one_mul _).symm
    have h2 : (S.card : ℝ) / (5000 * (eps1.den : ℝ)) ≤ 1 :=
      le_of_mul_le_mul_right hmul hOPT
    rwa [div_le_one (by positivity)] at h2
  exact_mod_cast h1

/-! ### Main Case 2 Theorem -/

/-- Under the Case 2 isolation condition, `case2ForGuess` at a guess `tildeO ∈ [OPT_F, 2 OPT_F]`
contains a `k`-center candidate of cost at most `3 * OPT_F`. -/
public theorem case2_for_guess_approx {dim k L Kconst : ℕ} {D F : List RatPoint}
    {eps1 tildeO : ℚ}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFlen : ∀ y ∈ F, y.length = dim)
    (heps1_pos : 0 < eps1)
    (hL : 100000 * eps1.den ≤ L) (hKconst : L + 5000 * eps1.den ≤ Kconst)
    {Sstar : Finset (EuclideanSpace ℝ (Fin dim))}
    (hSstar_sub : Sstar ⊆ (F.map (toEuclidean dim)).toFinset)
    (hSstar_card : Sstar.card = k) (hk : 1 ≤ k)
    (assign : Fin D.length → EuclideanSpace ℝ (Fin dim))
    (hassign_mem : ∀ j, assign j ∈ Sstar)
    (hassign_min : ∀ j, ∀ o ∈ Sstar,
      sqDist (toEuclidean dim D[j]) (assign j) ≤ sqDist (toEuclidean dim D[j]) o)
    (hcell_ne : ∀ o ∈ Sstar, (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty)
    (hOPT_pos : 0 < ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j))
    (htilde_lo : ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) ≤ (tildeO : ℝ))
    (htilde_hi : (tildeO : ℝ) ≤ 2 * ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j))
    (hcase2 : ∀ o ∈ Sstar, ∀ o' ∈ Sstar, o' ≠ o →
      (eps1 : ℝ) * (∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)) <
        (∑ j ∈ Finset.univ.filter (fun j : Fin D.length => assign j = o),
          sqDist (toEuclidean dim D[j]) o) +
        2 * ((Finset.univ.filter (fun j : Fin D.length => assign j = o)).card : ℝ) *
          sqDist o o') :
    ∃ S_cand ∈ case2ForGuess D F dim L Kconst tildeO eps1,
      S_cand ≠ [] ∧ S_cand.length = k ∧
      (ratKMeansCost D S_cand : ℝ) ≤
        3 * ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j) := by
  classical
  set OPTF : ℝ := ∑ j : Fin D.length, sqDist (toEuclidean dim D[j]) (assign j)
  let cell (o : EuclideanSpace ℝ (Fin dim)) : Finset (Fin D.length) :=
    Finset.univ.filter (fun j : Fin D.length => assign j = o)
  let w (o : EuclideanSpace ℝ (Fin dim)) : ℝ :=
    ∑ j ∈ cell o, sqDist (toEuclidean dim D[j]) o
  have hw_nn : ∀ o, 0 ≤ w o := fun o => Finset.sum_nonneg fun j _ => sqDist_nonneg _ _
  have hsum_w : ∑ o ∈ Sstar, w o = OPTF := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin D.length)))
      (t := Sstar) (g := assign) (f := fun j => sqDist (toEuclidean dim D[j]) (assign j))
      (fun j _ => hassign_mem j)
    dsimp only [OPTF]
    rw [← hfib]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have heps1_r_pos : (0 : ℝ) < (eps1 : ℝ) := by exact_mod_cast heps1_pos
  have heps1_inv : (1 : ℝ) / (eps1.den : ℝ) ≤ (eps1 : ℝ) := by
    have hnum_ge1 : (1 : ℚ) ≤ (eps1.num : ℚ) := by
      have : (1 : ℤ) ≤ eps1.num := Rat.num_pos.mpr heps1_pos
      exact_mod_cast this
    have hq : (1 : ℚ) / (eps1.den : ℚ) ≤ eps1 :=
      calc (1 : ℚ) / (eps1.den : ℚ) ≤ (eps1.num : ℚ) / (eps1.den : ℚ) :=
            div_le_div_of_nonneg_right hnum_ge1 (Nat.cast_nonneg _)
        _ = eps1 := Rat.num_div_den eps1
    simpa using (Rat.cast_le (K := ℝ)).mpr hq
  have htilde_pos : (0 : ℚ) < tildeO := by
    have : (0 : ℝ) < (tildeO : ℝ) := lt_of_lt_of_le hOPT_pos htilde_lo
    exact_mod_cast this
  set thresh : ℝ := ((eps1 : ℝ) / 100000) * OPTF
  let H₀ : Finset (EuclideanSpace ℝ (Fin dim)) := Sstar.filter (fun o => thresh < w o)
  let I_iso : Finset (EuclideanSpace ℝ (Fin dim)) := Sstar.filter (fun o => w o ≤ thresh)
  have hH_card : H₀.card ≤ L := by
    have hsum_H : (H₀.card : ℝ) * thresh ≤ OPTF := by
      calc (H₀.card : ℝ) * thresh
          = ∑ _o ∈ H₀, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ o ∈ H₀, w o := Finset.sum_le_sum fun o ho => (Finset.mem_filter.mp ho).2.le
        _ ≤ ∑ o ∈ Sstar, w o :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun o _ _ => hw_nn o
        _ = OPTF := hsum_w
    have hden_pos : (0 : ℝ) < (eps1.den : ℝ) := by exact_mod_cast eps1.pos
    have h1 : (H₀.card : ℝ) ≤ 100000 * (eps1.den : ℝ) := by
      have hmul : (H₀.card : ℝ) * ((1 : ℝ) / (eps1.den : ℝ) / 100000 * OPTF) ≤ OPTF := by
        have hstep : (1 : ℝ) / (eps1.den : ℝ) / 100000 * OPTF ≤ thresh := by
          dsimp only [thresh]; nlinarith
        exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans hsum_H
      have h2 : (H₀.card : ℝ) / (100000 * (eps1.den : ℝ)) * OPTF ≤ 1 * OPTF := by
        calc (H₀.card : ℝ) / (100000 * (eps1.den : ℝ)) * OPTF
            = (H₀.card : ℝ) * ((1 : ℝ) / (eps1.den : ℝ) / 100000 * OPTF) := by ring
          _ ≤ OPTF := hmul
          _ = 1 * OPTF := (one_mul _).symm
      have h3 : (H₀.card : ℝ) / (100000 * (eps1.den : ℝ)) ≤ 1 :=
        le_of_mul_le_mul_right h2 hOPT_pos
      rwa [div_le_one (by positivity)] at h3
    have hnat : H₀.card ≤ 100000 * eps1.den := by exact_mod_cast h1
    omega
  have hpart_card : H₀.card + I_iso.card = k := by
    have hunion : H₀ ∪ I_iso = Sstar := by
      ext o; simp only [Finset.mem_union, H₀, I_iso, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun ho => by
        rcases lt_or_ge thresh (w o) with h | h
        · exact Or.inl ⟨ho, h⟩
        · exact Or.inr ⟨ho, h⟩⟩
    have hdisj : Disjoint H₀ I_iso := Finset.disjoint_left.mpr fun o h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hSstar_card]
  obtain ⟨hG_spec, hG_sorted, hG_sep, hG_cap⟩ :=
    greedyDisjointBalls_spec D F tildeO eps1 htilde_pos.le heps1_pos.le
  generalize hG_def : greedyDisjointBalls D F tildeO eps1 = G at hG_spec hG_sorted hG_sep hG_cap
  let A_ball (idx : Fin G.length) : Finset (Fin D.length) :=
    Finset.univ.filter fun j : Fin D.length =>
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true
  have hG_q_pos : ∀ idx : Fin G.length, (0 : ℚ) < G[idx].2.2 := by
    intro idx
    have hs := hG_spec G[idx] (List.getElem_mem idx.isLt)
    rw [hs.2.2.2.1]
    have hm_pos : (0 : ℚ) < (G[idx].2.1 : ℚ) := by exact_mod_cast hs.2.1
    positivity
  have hG_pair_sep : ∀ a b : Fin G.length, a.val < b.val →
      G[a].2.2 ≤ G[b].2.2 ∧
      16 * (G[b].2.2 : ℝ) < sqDist (toEuclidean dim G[b].1) (toEuclidean dim G[a].1) := by
    intro a b hab
    have hq := (List.pairwise_iff_getElem.mp hG_sorted) a.val b.val a.isLt b.isLt hab
    have hd := (List.pairwise_iff_getElem.mp hG_sep) a.val b.val a.isLt b.isLt hab
    refine ⟨hq, ?_⟩
    have haF := (hG_spec G[a] (List.getElem_mem a.isLt)).1
    have hbF := (hG_spec G[b] (List.getElem_mem b.isLt)).1
    have hrat := ratSqDist_eq_sqDist (hFlen _ hbF) (hFlen _ haF)
    rw [← hrat]
    exact_mod_cast hd
  have hA_disj : ∀ a b : Fin G.length, a ≠ b → Disjoint (A_ball a) (A_ball b) := by
    intro a b hne
    have hord : ∀ u v : Fin G.length, u.val < v.val → Disjoint (A_ball u) (A_ball v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro j hju hjv
      obtain ⟨hqle, hsep⟩ := hG_pair_sep u v huv
      have huF := (hG_spec G[u] (List.getElem_mem u.isLt)).1
      have hvF := (hG_spec G[v] (List.getElem_mem v.isLt)).1
      have h1 := sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp)) (hFlen _ huF)
        ((of_decide_eq_true (Finset.mem_filter.mp hju).2).trans hqle)
      have h2 := sqDist_toEuclidean_le_of_rat (hDlen D[j] (by simp)) (hFlen _ hvF)
        (of_decide_eq_true (Finset.mem_filter.mp hjv).2)
      have hsq : sqDist (toEuclidean dim G[v].1) (toEuclidean dim G[u].1) ≤
          4 * (G[v].2.2 : ℝ) := by
        rw [sqDist_comm] at h2
        exact sqDist_le_four_mul_of_le h2 h1
      have hqv_pos : (0 : ℝ) < (G[v].2.2 : ℝ) := by exact_mod_cast hG_q_pos v
      linarith
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hord a b h
    · exact (hord b a h).symm
  have hiso_props : ∀ o ∈ I_iso,
      let q_o : ℚ := tildeO * eps1 / (4000 * ((cell o).card : ℚ))
      (∀ o' ∈ Sstar, o' ≠ o → 500 * (q_o : ℝ) < sqDist o o') ∧
      (∀ j : Fin D.length, assign j ≠ o → 100 * (q_o : ℝ) < sqDist (toEuclidean dim D[j]) o) ∧
      (∃ f_o ∈ F, toEuclidean dim f_o = o ∧ satisfiesP1 D (f_o, (cell o).card, q_o) = true) :=
    fun o ho => case2_iso_satisfiesP1 hDlen hFlen heps1_pos hSstar_sub assign hassign_mem
      hassign_min hcell_ne htilde_lo htilde_hi hOPT_pos hcase2
      (Finset.mem_filter.mp ho).1 (Finset.mem_filter.mp ho).2
  -- Capture map `o ∈ I_iso ↦ idx_o : Fin G.length`.
  have hcap_iso : ∀ o ∈ I_iso,
      ∃ idx : Fin G.length,
        G[idx].2.2 ≤ tildeO * eps1 / (4000 * ((cell o).card : ℚ)) ∧
        sqDist o (toEuclidean dim G[idx].1) ≤
          16 * ((tildeO * eps1 / (4000 * ((cell o).card : ℚ)) : ℚ) : ℝ) ∧
        A_ball idx ⊆ cell o ∧
        24 * (cell o).card ≤ 25 * (A_ball idx).card := by
    intro o ho
    obtain ⟨_, hout_o, f_o, hf_o_F, hf_o_eq, hp1⟩ := hiso_props o ho
    exact case2_cap_iso hDlen hFlen heps1_pos htilde_pos assign G hG_spec hG_cap
      (hcell_ne o (Finset.mem_filter.mp ho).1) hout_o hf_o_F hf_o_eq hp1
  let capFn : {o // o ∈ I_iso} → Fin G.length := fun o => (hcap_iso o.1 o.2).choose
  have hcapFn_spec : ∀ o : {o // o ∈ I_iso},
      G[capFn o].2.2 ≤ tildeO * eps1 / (4000 * ((cell o.1).card : ℚ)) ∧
      sqDist o.1 (toEuclidean dim G[capFn o].1) ≤
        16 * ((tildeO * eps1 / (4000 * ((cell o.1).card : ℚ)) : ℚ) : ℝ) ∧
      A_ball (capFn o) ⊆ cell o.1 ∧
      24 * (cell o.1).card ≤ 25 * (A_ball (capFn o)).card :=
    fun o => (hcap_iso o.1 o.2).choose_spec
  have hcapFn_inj : Function.Injective capFn := by
    intro o₁ o₂ heq
    apply Subtype.ext
    have h1 := hcapFn_spec o₁
    have h2 := hcapFn_spec o₂
    have hA_ne : (A_ball (capFn o₁)).Nonempty := by
      have hcpos : 0 < (cell o₁.1).card :=
        Finset.card_pos.mpr (hcell_ne o₁.1 (Finset.mem_filter.mp o₁.2).1)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hA_ne
    have hj1 : assign j = o₁.1 := (Finset.mem_filter.mp (h1.2.2.1 hj)).2
    have hj2 : assign j = o₂.1 := (Finset.mem_filter.mp (h2.2.2.1 (heq ▸ hj))).2
    exact hj1.symm.trans hj2
  let G_iso : Finset (Fin G.length) := Finset.univ.image capFn
  have hG_iso_card : G_iso.card = I_iso.card := by
    rw [Finset.card_image_of_injective _ hcapFn_inj, Finset.card_univ, Fintype.card_coe]
  let bad : Finset (Fin G.length) := Finset.univ \ G_iso
  let G_hitH : Finset (Fin G.length) := bad.filter fun idx =>
    ∃ h ∈ H₀, ∃ j : Fin D.length,
      decide (ratSqDist D[j] G[idx].1 ≤ G[idx].2.2) = true ∧
      assign j = h ∧ sqDist (toEuclidean dim D[j]) h ≤ (G[idx].2.2 : ℝ)
  let G_pay : Finset (Fin G.length) := bad \ G_hitH
  have hhitH_card : G_hitH.card ≤ H₀.card :=
    case2_hitH_card hDlen hFlen G (fun g hg => (hG_spec g hg).1) hG_pair_sep H₀ assign bad
  have hpay_each : ∀ idx ∈ G_pay,
      ((eps1 : ℝ) / 5000) * OPTF ≤
        ∑ j ∈ A_ball idx, sqDist (toEuclidean dim D[j]) (assign j) := by
    intro idx hidx
    have hidx_bad : idx ∈ bad := (Finset.mem_sdiff.mp hidx).1
    have hidx_notH : idx ∉ G_hitH := (Finset.mem_sdiff.mp hidx).2
    have hidx_notIso : idx ∉ G_iso := (Finset.mem_sdiff.mp hidx_bad).2
    exact case2_pay_each_bound hDlen hFlen heps1_pos htilde_pos assign hassign_mem
      (fun o ho => by
        rcases lt_or_ge thresh (w o) with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨ho, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨ho, h⟩))
      (Finset.filter_subset _ _) hcell_ne htilde_lo G hG_spec hG_q_pos hA_disj
      (fun o ho => (hiso_props o ho).1) capFn hcapFn_spec
      (fun o heq => hidx_notIso (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, heq⟩))
      (fun h hh j hjA hjh => by
        by_contra hle; push Not at hle
        exact hidx_notH (Finset.mem_filter.mpr ⟨hidx_bad, h, hh, j, hjA, hjh, hle⟩))
  have hpay_card : G_pay.card ≤ 5000 * eps1.den :=
    card_le_of_disj_pay G_pay A_ball (fun j => sqDist (toEuclidean dim D[j]) (assign j))
      eps1 OPTF heps1_inv hOPT_pos (fun _ => sqDist_nonneg _ _) rfl hA_disj hpay_each
  have hbad_card : bad.card ≤ Kconst := by
    have hs : G_pay.card + G_hitH.card = bad.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  exact case2_build_cand hDlen hFlen G hG_def hSstar_sub (Finset.filter_subset _ _) hH_card
    (fun o ho => by
      rcases lt_or_ge thresh (w o) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨ho, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨ho, h⟩))
    hpart_card hk assign hassign_mem hcell_ne capFn hcapFn_inj
    (fun o => ⟨(hcapFn_spec o).2.2.1, (hcapFn_spec o).2.2.2⟩) hbad_card

end Papers.arxiv_2107_07358
