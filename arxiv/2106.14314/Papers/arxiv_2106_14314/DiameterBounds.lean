module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.DiameterDefs

/-!
# Truncated Metric Dimension of the Lollipop Family $U_{n, \delta}$

This module completes Section 4.2 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E.
Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Lemma 4.4 (``, repaired to $n \ge \delta + 2$)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph` — for $k \ge 1$, $\delta \ge 1$,
   and $n \ge \delta + 2$, $\beta_k(U_{n, \delta}) = n - \delta$ if $\delta \le 2(k + 1)$ and
   $n - \delta + \beta_k(P_{\delta - 2k - 1})$ otherwise.
2. **Boundary counterexample**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph_counterexample` — showing
   $\mathrm{diam}(U_{4, 3}) = 3$ and $\beta_1(U_{4, 3}) = 2 \ne 4 - 3$.
3. **Section 4.2 gap remark**:
   `Papers.arxiv_2106_14314.diam_upper_sub_lollipop_le_one` — the gap between the Lemma 4.3
   upper bound $\beta_k(P_{\delta + 1}) + (n - (\delta + 1))$ and $\beta_k(U_{n, \delta})$ lies
   in $\{0, 1\}$.

## Main declarations

* `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph_counterexample`,
  `Papers.arxiv_2106_14314.diam_upper_sub_lollipop_le_one`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lemma 4.4 (``) & Section 4.2 gap remark:
    `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph_counterexample`,
    `Papers.arxiv_2106_14314.diam_upper_sub_lollipop_le_one`.

## Formalization Notes

* Lemma 4.4 (``): the stated hypothesis $n \ge \delta$ omits
  $n \ge \delta + 2$; for $n = \delta$, $U_{\delta, \delta} \cong P_\delta$ has diameter
  $\delta - 1$ and $n - \delta = 0 < \beta_k(P_\delta)$, and for $n = \delta + 1$,
  $U_{4, 3} \cong P_4$ has $\beta_1(U_{4, 3}) = 2 \ne 1 = 4 - 3$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Truncated Metric Dimension of $U_{n, \delta}$ (Lemma 4.4 and Gap Remark) -/

private lemma truncatedMetricDim_lollipopGraph_le_small {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) (hδ_le : δ ≤ 2 * (k + 1)) :
    truncatedMetricDim (lollipopGraph n δ) k ≤ n - δ := by
  classical
  have hδn : δ ≤ n := by omega
  have hconn := connected_lollipopGraph (n := n) hδ hδn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Kpart : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val ∧ v.val < n - 1
  have hKcard : Kpart.card = n - δ - 1 := by
    let f : Fin (n - δ - 1) → Fin n := fun i ↦ ⟨δ + i.val, by omega⟩
    have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp [f] at this; omega)
    have heq : Kpart = Finset.univ.image f := by
      ext x; simp only [Kpart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - δ, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [f]; omega⟩
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  let w0 : Fin n := ⟨δ, by omega⟩
  have hw0_K : w0 ∈ Kpart := by simp [Kpart, w0]; omega
  let u0 : Fin n := ⟨δ - 1 - min k (δ - 1), by omega⟩
  have hu0_notK : u0 ∉ Kpart := by simp [Kpart, u0]; omega
  let R : Finset (Fin n) := insert u0 Kpart
  have hRcard : R.card = n - δ := by
    rw [Finset.card_insert_of_notMem hu0_notK, hKcard]; omega
  refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans_eq hRcard
  rw [isTruncatedResolving_iff_dist hconn]
  refine ⟨⟨u0, by simp [R]⟩, fun x y heq ↦ ?_⟩
  by_cases hx : x ∈ R
  · have hEq := heq x (Finset.mem_coe.mpr hx)
    rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq.symm
  · by_cases hy : y ∈ R
    · have hEq := heq y (Finset.mem_coe.mpr hy)
      rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq
    · have hEq_u0 := heq u0 (by simp [R])
      have hEq_w0 := heq w0 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw0_K))
      have hx_notK : ¬ (δ ≤ x.val ∧ x.val < n - 1) := fun h ↦
        hx (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hy_notK : ¬ (δ ≤ y.val ∧ y.val < n - 1) := fun h ↦
        hy (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hxw0 : x ≠ w0 := fun h ↦ hx (Finset.mem_insert_of_mem (h ▸ hw0_K))
      have hyw0 : y ≠ w0 := fun h ↦ hy (Finset.mem_insert_of_mem (h ▸ hw0_K))
      have hu0_lt : u0.val < δ := by simp [u0]; omega
      have hw0_ge : δ ≤ w0.val := by simp [w0]
      have hw0_ge1 : δ - 1 ≤ w0.val := Nat.le_trans (Nat.sub_le δ 1) hw0_ge
      simp only [truncatedDist_def] at hEq_u0 hEq_w0
      by_cases hxδ : x.val < δ <;> by_cases hyδ : y.val < δ
      · rw [dist_lollipopGraph_path hδ hδn hxδ hu0_lt,
          dist_lollipopGraph_path hδ hδn hyδ hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_path_clique hδ hδn hxδ hw0_ge,
          dist_lollipopGraph_path_clique hδ hδn hyδ hw0_ge] at hEq_w0
        have : u0.val = δ - 1 - min k (δ - 1) := rfl
        exact Fin.ext (by omega)
      · have hyδ' : δ ≤ y.val := Nat.le_of_not_lt hyδ
        have hyδ1 : δ - 1 ≤ y.val := Nat.le_trans (Nat.sub_le δ 1) hyδ'
        rw [dist_lollipopGraph_path hδ hδn hxδ hu0_lt,
          dist_lollipopGraph_clique_path hδ hδn hyδ' hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_path_clique hδ hδn hxδ hw0_ge,
          dist_lollipopGraph_clique_ne hyδ1 hw0_ge1 hyw0] at hEq_w0
        have : u0.val = δ - 1 - min k (δ - 1) := rfl
        exfalso; omega
      · have hxδ' : δ ≤ x.val := Nat.le_of_not_lt hxδ
        have hxδ1 : δ - 1 ≤ x.val := Nat.le_trans (Nat.sub_le δ 1) hxδ'
        rw [dist_lollipopGraph_clique_path hδ hδn hxδ' hu0_lt,
          dist_lollipopGraph_path hδ hδn hyδ hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_clique_ne hxδ1 hw0_ge1 hxw0,
          dist_lollipopGraph_path_clique hδ hδn hyδ hw0_ge] at hEq_w0
        have : u0.val = δ - 1 - min k (δ - 1) := rfl
        exfalso; omega
      · exact Fin.ext (by omega)

private lemma truncatedMetricDim_lollipopGraph_le_large {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) (hδ_gt : ¬ δ ≤ 2 * (k + 1)) :
    truncatedMetricDim (lollipopGraph n δ) k ≤
      n - δ + truncatedMetricDim (pathGraph (δ - 2 * k - 1)) k := by
  classical
  have hδn : δ ≤ n := by omega
  have hconn := connected_lollipopGraph (n := n) hδ hδn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Kpart : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val ∧ v.val < n - 1
  have hKcard : Kpart.card = n - δ - 1 := by
    let f : Fin (n - δ - 1) → Fin n := fun i ↦ ⟨δ + i.val, by omega⟩
    have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp [f] at this; omega)
    have heq : Kpart = Finset.univ.image f := by
      ext x; simp only [Kpart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - δ, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [f]; omega⟩
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  let w0 : Fin n := ⟨δ, by omega⟩
  have hw0_K : w0 ∈ Kpart := by simp [Kpart, w0]; omega
  let u0 : Fin n := ⟨δ - 1 - k, by omega⟩
  have hu0_notK : u0 ∉ Kpart := by simp [Kpart, u0]; omega
  set m := δ - 2 * k - 1
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Rrem, hRrem_card, hRrem⟩ := exists_finset_card_eq_truncatedMetricDim (pathGraph m) k
  have hpath_conn : (pathGraph m).Connected := ⟨preconnected_pathGraph m⟩
  rw [isTruncatedResolving_iff_dist hpath_conn] at hRrem
  let emb : Fin m → Fin n := fun i ↦ ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ Fin.ext (Fin.mk.inj h)
  let R : Finset (Fin n) := insert u0 Kpart ∪ Rrem.image emb
  have hRcard : R.card ≤ n - δ + truncatedMetricDim (pathGraph m) k := by
    calc R.card ≤ (insert u0 Kpart).card + (Rrem.image emb).card := Finset.card_union_le _ _
      _ = (n - δ) + Rrem.card := by
        rw [Finset.card_insert_of_notMem hu0_notK, hKcard,
          Finset.card_image_of_injective _ hemb_inj]; omega
      _ = n - δ + truncatedMetricDim (pathGraph m) k := by rw [hRrem_card]
  refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans hRcard
  rw [isTruncatedResolving_iff_dist hconn]
  refine ⟨⟨u0, by simp [R]⟩, fun x y heq ↦ ?_⟩
  by_cases hx : x ∈ R
  · have hEq := heq x (Finset.mem_coe.mpr hx)
    rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq.symm
  · by_cases hy : y ∈ R
    · have hEq := heq y (Finset.mem_coe.mpr hy)
      rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq
    · have hEq_u0 := heq u0 (by simp [R])
      have hEq_w0 := heq w0 (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem hw0_K)))
      have hx_notK : ¬ (δ ≤ x.val ∧ x.val < n - 1) := fun h ↦
        hx (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hy_notK : ¬ (δ ≤ y.val ∧ y.val < n - 1) := fun h ↦
        hy (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hxw0 : x ≠ w0 :=
        fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_insert_of_mem (h ▸ hw0_K)))
      have hyw0 : y ≠ w0 :=
        fun h ↦ hy (Finset.mem_union_left _ (Finset.mem_insert_of_mem (h ▸ hw0_K)))
      have hu0_val : u0.val = δ - 1 - k := rfl
      have hu0_lt : u0.val < δ := by omega
      have hw0_ge : δ ≤ w0.val := by simp [w0]
      have hw0_ge1 : δ - 1 ≤ w0.val := Nat.le_trans (Nat.sub_le δ 1) hw0_ge
      simp only [truncatedDist_def] at hEq_u0 hEq_w0
      by_cases hxδ : x.val < δ <;> by_cases hyδ : y.val < δ
      · rw [dist_lollipopGraph_path hδ hδn hxδ hu0_lt,
          dist_lollipopGraph_path hδ hδn hyδ hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_path_clique hδ hδn hxδ hw0_ge,
          dist_lollipopGraph_path_clique hδ hδn hyδ hw0_ge] at hEq_w0
        by_cases hx_rem : x.val < m
        · have hy_rem : y.val < m := by omega
          have hEq_ij : (⟨x.val, hx_rem⟩ : Fin m) = ⟨y.val, hy_rem⟩ :=
            hRrem.2 fun r hr ↦ by
              have hEq_r := heq (emb r) (Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨r, Finset.mem_coe.mp hr, rfl⟩)))
              have hrδ : (emb r).val < δ := by simp [emb]; omega
              simp only [truncatedDist_def, dist_pathGraph]
              simp only [truncatedDist_def] at hEq_r
              rw [dist_lollipopGraph_path hδ hδn hxδ hrδ,
                dist_lollipopGraph_path hδ hδn hyδ hrδ] at hEq_r
              exact hEq_r
          exact Fin.ext (Fin.mk.inj hEq_ij)
        · exact Fin.ext (by omega)
      · have hyδ' : δ ≤ y.val := Nat.le_of_not_lt hyδ
        have hyδ1 : δ - 1 ≤ y.val := Nat.le_trans (Nat.sub_le δ 1) hyδ'
        rw [dist_lollipopGraph_path hδ hδn hxδ hu0_lt,
          dist_lollipopGraph_clique_path hδ hδn hyδ' hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_path_clique hδ hδn hxδ hw0_ge,
          dist_lollipopGraph_clique_ne hyδ1 hw0_ge1 hyw0] at hEq_w0
        exfalso; omega
      · have hxδ' : δ ≤ x.val := Nat.le_of_not_lt hxδ
        have hxδ1 : δ - 1 ≤ x.val := Nat.le_trans (Nat.sub_le δ 1) hxδ'
        rw [dist_lollipopGraph_clique_path hδ hδn hxδ' hu0_lt,
          dist_lollipopGraph_path hδ hδn hyδ hu0_lt] at hEq_u0
        rw [dist_lollipopGraph_clique_ne hxδ1 hw0_ge1 hxw0,
          dist_lollipopGraph_path_clique hδ hδn hyδ hw0_ge] at hEq_w0
        exfalso; omega
      · exact Fin.ext (by omega)

private lemma truncatedMetricDim_lollipopGraph_le {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) :
    truncatedMetricDim (lollipopGraph n δ) k ≤
      if δ ≤ 2 * (k + 1) then n - δ
      else n - δ + truncatedMetricDim (pathGraph (δ - 2 * k - 1)) k := by
  split_ifs with hδ_le
  · exact truncatedMetricDim_lollipopGraph_le_small hk hδ hn hδ_le
  · exact truncatedMetricDim_lollipopGraph_le_large hk hδ hn hδ_le

private lemma le_truncatedMetricDim_lollipopGraph {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) :
    (if δ ≤ 2 * (k + 1) then n - δ
      else n - δ + truncatedMetricDim (pathGraph (δ - 2 * k - 1)) k) ≤
      truncatedMetricDim (lollipopGraph n δ) k := by
  classical
  have hconn := connected_lollipopGraph (n := n) hδ (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  rw [isTruncatedResolving_iff_dist hconn] at hR
  let R_K : Finset (Fin n) := R.filter fun v ↦ δ ≤ v.val
  let R_P : Finset (Fin n) := R.filter fun v ↦ v.val < δ
  have hR_split : R.card = R_K.card + R_P.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := R) (p := fun v : Fin n ↦ δ ≤ v.val)
    have h2 : R.filter (fun v : Fin n ↦ ¬ δ ≤ v.val) = R_P := by
      ext x; simp only [Finset.mem_filter, not_le, R_P]
    rw [h2] at h1
    exact h1.symm
  have hRK_ge : n - δ - 1 ≤ R_K.card := by
    let Kmiss : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val ∧ v ∉ R
    have hKmiss_le : Kmiss.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Kmiss.card)
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      have heq : u₁ = u₂ := hR.2 fun r hr ↦ by
        have hrR : r ∈ R := Finset.mem_coe.mp hr
        have hr1 : u₁ ≠ r := fun h ↦ h1.2 (h ▸ hrR)
        have hr2 : u₂ ≠ r := fun h ↦ h2.2 (h ▸ hrR)
        simp only [truncatedDist_def]
        by_cases hrδ : r.val < δ
        · rw [dist_lollipopGraph_clique_path hδ (by omega) h1.1 hrδ,
            dist_lollipopGraph_clique_path hδ (by omega) h2.1 hrδ]
        · rw [dist_lollipopGraph_clique_ne (by omega) (by omega) hr1,
            dist_lollipopGraph_clique_ne (by omega) (by omega) hr2]
      exact hne heq
    have hpart :
        R_K.card + Kmiss.card = (Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val).card := by
      have hdisj : Disjoint R_K Kmiss := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2.2 (Finset.mem_filter.mp hx1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R_K, Kmiss]
      tauto
    rw [card_filter_ge_fin (by omega)] at hpart; omega
  let embP : Fin n → Fin (δ + 1) := fun v ↦ ⟨min v.val δ, by omega⟩
  let S_path : Finset (Fin (δ + 1)) := insert ⟨δ, by omega⟩ (R_P.image embP)
  have hS_path_card : S_path.card ≤ R_P.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hS_path_res :
      IsTruncatedResolving (pathGraph (δ + 1)) k (S_path : Set (Fin (δ + 1))) := by
    have hpc := connected_pathGraph_add_one δ
    rw [isTruncatedResolving_iff_dist hpc]
    refine ⟨⟨⟨δ, by omega⟩, by simp [S_path]⟩, fun x y heq ↦ ?_⟩
    by_cases hx : x.val = δ
    · have hEq := heq ⟨δ, by omega⟩ (by simp [S_path])
      have hx' : x = ⟨δ, by omega⟩ := Fin.ext hx
      rw [hx', truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hpc] at hEq
      exact hx'.trans hEq.symm
    · by_cases hy : y.val = δ
      · have hEq := heq ⟨δ, by omega⟩ (by simp [S_path])
        have hy' : y = ⟨δ, by omega⟩ := Fin.ext hy
        rw [hy', truncatedDist_self, truncatedDist_eq_zero_iff hpc] at hEq
        exact hEq.trans hy'.symm
      · let xu : Fin n := ⟨x.val, by omega⟩
        let yu : Fin n := ⟨y.val, by omega⟩
        have hxy : xu = yu := hR.2 fun r hr ↦ by
          have hrR : r ∈ R := Finset.mem_coe.mp hr
          by_cases hrδ : r.val < δ
          · have hrP : r ∈ R_P := Finset.mem_filter.mpr ⟨hrR, hrδ⟩
            have hEq := heq (embP r) (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hrP, rfl⟩)))
            simp only [truncatedDist_def, dist_pathGraph, embP,
              min_eq_left (le_of_lt hrδ)] at hEq
            simp only [truncatedDist_def]
            rw [dist_lollipopGraph_path hδ (by omega) (by simp [xu]; omega) hrδ,
              dist_lollipopGraph_path hδ (by omega) (by simp [yu]; omega) hrδ]
            exact hEq
          · have hEq := heq ⟨δ, by omega⟩ (by simp [S_path])
            simp only [truncatedDist_def, dist_pathGraph] at hEq
            simp only [truncatedDist_def]
            rw [dist_lollipopGraph_path_clique hδ (by omega) (by simp [xu]; omega) (by omega),
              dist_lollipopGraph_path_clique hδ (by omega) (by simp [yu]; omega) (by omega)]
            have hx_le : x.val ≤ δ := by omega
            have hy_le : y.val ≤ δ := by omega
            simp only [xu, yu]
            omega
        have hval : xu.val = yu.val := congrArg Fin.val hxy
        exact Fin.ext hval
  have hex_miss_of_lt : ¬ n - δ ≤ R_K.card → ∃ w' : Fin n, δ ≤ w'.val ∧ w' ∉ R := by
    intro hlt; by_contra h; push Not at h
    have hsub : (Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val) ⊆ R_K := fun v hv ↦
      Finset.mem_filter.mpr ⟨h v (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hv).2⟩
    have := Finset.card_le_card hsub
    rw [card_filter_ge_fin (by omega)] at this; omega
  split_ifs with hδ_le
  · by_cases hfull : n - δ ≤ R_K.card
    · omega
    · obtain ⟨w', hw'_ge, hw'_notR⟩ := hex_miss_of_lt hfull
      have hRP_pos : 1 ≤ R_P.card := by
        by_contra h0
        have hRP0 : R_P = ∅ := Finset.card_eq_zero.mp (by omega)
        let c_v : Fin n := ⟨δ - 1, by omega⟩
        have hcw : c_v ≠ w' := fun h ↦ by have := congrArg Fin.val h; simp [c_v] at this; omega
        have heq : c_v = w' := hR.2 fun r hr ↦ by
          have hrR : r ∈ R := Finset.mem_coe.mp hr
          have hr_ge : δ ≤ r.val := by
            by_contra hlt
            have : r ∈ R_P := Finset.mem_filter.mpr ⟨hrR, by omega⟩
            rw [hRP0] at this; exact Finset.notMem_empty _ this
          have hrc : c_v ≠ r := fun h ↦ by have := congrArg Fin.val h; simp [c_v] at this; omega
          have hrw : w' ≠ r := fun h ↦ hw'_notR (h ▸ hrR)
          simp only [truncatedDist_def]
          rw [dist_lollipopGraph_clique_ne (by simp [c_v]) (by omega) hrc,
            dist_lollipopGraph_clique_ne (by omega) (by omega) hrw]
        exact hcw heq
      omega
  · set m := δ - 2 * k - 1
    rw [truncatedMetricDim_pathGraph (by omega) hk]
    by_cases hfull : n - δ ≤ R_K.card
    · have hle1 : truncatedMetricDim (pathGraph (δ + 1)) k ≤ R_P.card + 1 :=
        (truncatedMetricDim_le_of_isTruncatedResolving hS_path_res).trans hS_path_card
      rw [truncatedMetricDim_pathGraph (by omega) hk] at hle1
      have hgap_formula : pathTruncatedMetricDimFormula m k + 1 ≤
          pathTruncatedMetricDimFormula (δ + 1) k := by
        set s := pathTruncatedMetricDimFormula (δ + 1) k
        have hs_ge2 : 2 ≤ s := by
          by_contra hlt
          have hs1 : s ≤ 1 := by omega
          have hle_max := (pathTruncatedMetricDimFormula_le_iff hk (by omega)).mp hs1
          rw [maxPathLen_def] at hle_max
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
            show (1 : ℕ) / 2 = 0 by omega] at hle_max
          omega
        have hδ_le_max : δ + 1 ≤ maxPathLen k s :=
          (pathTruncatedMetricDimFormula_le_iff hk (by omega)).mp le_rfl
        have hm_le_max : m ≤ maxPathLen k (s - 1) := by
          rw [maxPathLen_def] at hδ_le_max ⊢
          have hs0 : s ≠ 0 := by omega
          have hs10 : s - 1 ≠ 0 := by omega
          simp only [hs0, hs10, ↓reduceIte] at hδ_le_max ⊢
          rcases Nat.mod_two_eq_zero_or_one s with hs_even | hs_odd
          · obtain ⟨q, hq⟩ : ∃ q : ℕ, s = 2 * (q + 1) := ⟨s / 2 - 1, by omega⟩
            have hq1 : s - 1 = 2 * q + 1 := by omega
            have h1 : s % 2 = 0 := hs_even
            have h2 : (s - 1) % 2 ≠ 0 := by omega
            have h3 : s / 2 = q + 1 := by omega
            have h4 : (s - 1) / 2 = q := by omega
            simp only [h1, h2, ↓reduceIte, h3, h4] at hδ_le_max ⊢
            have hmul : (3 * k + 2) * (q + 1) = (3 * k + 2) * q + (3 * k + 2) := by ring
            rw [hmul] at hδ_le_max
            omega
          · have h1 : s % 2 ≠ 0 := by omega
            have h2 : (s - 1) % 2 = 0 := by omega
            have h3 : (s - 1) / 2 = s / 2 := by omega
            simp only [h1, h2, ↓reduceIte, h3] at hδ_le_max ⊢
            omega
        have hle_s1 := (pathTruncatedMetricDimFormula_le_iff hk (by omega)).mpr hm_le_max
        omega
      omega
    · obtain ⟨w', hw'_ge, hw'_notR⟩ := hex_miss_of_lt hfull
      have hex_near : ∃ r₀ ∈ R_P, δ - 1 - r₀.val ≤ k := by
        by_contra hfar; push Not at hfar
        let c_v : Fin n := ⟨δ - 1, by omega⟩
        have hcw : c_v ≠ w' := fun h ↦ by have := congrArg Fin.val h; simp [c_v] at this; omega
        have heq : c_v = w' := hR.2 fun r hr ↦ by
          have hrR : r ∈ R := Finset.mem_coe.mp hr
          have hrw : w' ≠ r := fun h ↦ hw'_notR (h ▸ hrR)
          simp only [truncatedDist_def]
          by_cases hrδ : r.val < δ
          · have hgt := hfar r (Finset.mem_filter.mpr ⟨hrR, hrδ⟩)
            rw [dist_lollipopGraph_path hδ (by omega) (by simp [c_v]; omega) hrδ,
              dist_lollipopGraph_clique_path hδ (by omega) hw'_ge hrδ]
            simp only [c_v]; omega
          · have hrc : c_v ≠ r := fun h ↦ by have := congrArg Fin.val h; simp [c_v] at this; omega
            rw [dist_lollipopGraph_clique_ne (by simp [c_v]) (by omega) hrc,
              dist_lollipopGraph_clique_ne (by omega) (by omega) hrw]
        exact hcw heq
      obtain ⟨r₀, hr₀_P, hr₀_near⟩ := hex_near
      have hr₀_lt : r₀.val < δ := (Finset.mem_filter.mp hr₀_P).2
      let embExt : Fin n → Fin (δ + k + 1) := fun v ↦ ⟨min v.val δ, by omega⟩
      let S_ext : Finset (Fin (δ + k + 1)) := insert ⟨δ, by omega⟩ (R_P.image embExt)
      have hS_ext_card : S_ext.card ≤ R_P.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have hS_ext_res :
          IsTruncatedResolving (pathGraph (δ + k + 1)) k (S_ext : Set (Fin (δ + k + 1))) := by
        have hpc := connected_pathGraph_add_one (δ + k)
        rw [isTruncatedResolving_iff_dist hpc]
        refine ⟨⟨⟨δ, by omega⟩, by simp [S_ext]⟩, fun x y heq ↦ ?_⟩
        have hEqδ := heq ⟨δ, by omega⟩ (by simp [S_ext])
        have hEqr₀ := heq (embExt r₀) (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r₀, hr₀_P, rfl⟩)))
        simp only [truncatedDist_def, dist_pathGraph, embExt,
          min_eq_left (le_of_lt hr₀_lt)] at hEqδ hEqr₀
        by_cases hx : x.val ≤ δ
        · by_cases hy : y.val ≤ δ
          · have hpc0 := connected_pathGraph_add_one δ
            rw [isTruncatedResolving_iff_dist hpc0] at hS_path_res
            have hEq_xy : (⟨x.val, by omega⟩ : Fin (δ + 1)) = ⟨y.val, by omega⟩ :=
              hS_path_res.2 fun r hr ↦ by
                have hr' : r ∈ S_path := Finset.mem_coe.mp hr
                simp only [S_path, Finset.mem_insert, Finset.mem_image] at hr'
                rcases hr' with rfl | ⟨w, hwP, rfl⟩
                · simpa only [truncatedDist_def, dist_pathGraph] using hEqδ
                · have hwlt : w.val < δ := (Finset.mem_filter.mp hwP).2
                  have hEqw := heq (embExt w) (Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hwP, rfl⟩)))
                  simpa only [truncatedDist_def, dist_pathGraph, embP, embExt,
                    min_eq_left (le_of_lt hwlt)] using hEqw
            exact Fin.ext (Fin.mk.inj hEq_xy)
          · exact Fin.ext (by omega)
        · by_cases hy : y.val ≤ δ
          · exact Fin.ext (by omega)
          · exact Fin.ext (by omega)
      have hle_ext : truncatedMetricDim (pathGraph (δ + k + 1)) k ≤ R_P.card + 1 :=
        (truncatedMetricDim_le_of_isTruncatedResolving hS_ext_res).trans hS_ext_card
      rw [truncatedMetricDim_pathGraph (by omega) hk] at hle_ext
      have hblock : pathTruncatedMetricDimFormula (δ + k + 1) k =
          pathTruncatedMetricDimFormula m k + 2 := by
        have heq_len : δ + k + 1 = m + (3 * k + 2) := by omega
        rw [heq_len, pathTruncatedMetricDimFormula_def, pathTruncatedMetricDimFormula_def]
        have hne1 : m + (3 * k + 2) ≠ 1 := by omega
        have hne2 : m ≠ 1 := by omega
        simp only [hne1, hne2, ↓reduceIte, Nat.add_div_right _ (by omega : 0 < 3 * k + 2),
          Nat.add_mod_right]
        split_ifs <;> omega
      omega

/-- **Lemma 4.4 (``, repaired to $n \ge \delta + 2$)**:
for $k \ge 1$, $\delta \ge 1$, and $n \ge \delta + 2$,
$$\beta_k(U_{n, \delta}) = \begin{cases}
  n - \delta, & \text{if } \delta \le 2(k + 1), \\
  n - \delta + \beta_k(P_{\delta - 2k - 1}), & \text{otherwise.}
\end{cases}$$ -/
theorem truncatedMetricDim_lollipopGraph {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) :
    truncatedMetricDim (lollipopGraph n δ) k =
      if δ ≤ 2 * (k + 1) then n - δ
      else n - δ + truncatedMetricDim (pathGraph (δ - 2 * k - 1)) k :=
  le_antisymm (truncatedMetricDim_lollipopGraph_le hk hδ hn)
    (le_truncatedMetricDim_lollipopGraph hk hδ hn)

/-- **Errata witness for Lemma 4.4 (``)**: the stated condition
$n \ge \delta$ fails at the boundary $n = \delta + 1$. For $n = 4, \delta = 3, k = 1$,
`lollipopGraph 4 3` is isomorphic to $P_4$, has diameter $3$, and satisfies
$\beta_1(U_{4, 3}) = 2 \ne 1 = 4 - 3$. -/
theorem truncatedMetricDim_lollipopGraph_counterexample :
    (lollipopGraph 4 3).diam = 3 ∧
      truncatedMetricDim (lollipopGraph 4 3) 1 = 2 ∧
      truncatedMetricDim (lollipopGraph 4 3) 1 ≠ 4 - 3 := by
  have hiso : lollipopGraph 4 3 ≃g pathGraph 4 :=
    { toEquiv := Equiv.refl (Fin 4)
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp only [pathGraph_adj, lollipopGraph_adj] <;> decide }
  have hdim : truncatedMetricDim (lollipopGraph 4 3) 1 = 2 := by
    rw [iso_truncatedMetricDim_eq hiso 1, truncatedMetricDim_pathGraph (by omega) (by omega),
      pathTruncatedMetricDimFormula_def]
    decide
  exact ⟨diam_lollipopGraph (by omega) (by omega), hdim, by omega⟩

/-- **Section 4.2 gap remark**: for $k \ge 1$, $\delta \ge 1$, and $n \ge \delta + 2$, the
difference between the Lemma 4.3 upper bound $\beta_k(P_{\delta + 1}) + (n - (\delta + 1))$ and
$\beta_k(U_{n, \delta})$ lies in $\{0, 1\}$. -/
theorem diam_upper_sub_lollipop_le_one {n δ k : ℕ} (hk : 0 < k) (hδ : 1 ≤ δ)
    (hn : δ + 2 ≤ n) :
    truncatedMetricDim (lollipopGraph n δ) k ≤
      truncatedMetricDim (pathGraph (δ + 1)) k + (n - (δ + 1)) ∧
    (truncatedMetricDim (pathGraph (δ + 1)) k + (n - (δ + 1))) -
      truncatedMetricDim (lollipopGraph n δ) k ≤ 1 := by
  have h1 : truncatedMetricDim (lollipopGraph n δ) k ≤
      truncatedMetricDim (pathGraph (δ + 1)) k + (n - (δ + 1)) := by
    have hconn := connected_lollipopGraph (n := n) hδ (by omega)
    have h := truncatedMetricDim_le_pathGraph_diam_add hconn k
    rw [diam_lollipopGraph hδ (by omega), Fintype.card_fin] at h
    exact h
  refine ⟨h1, ?_⟩
  rw [truncatedMetricDim_lollipopGraph hk hδ hn, truncatedMetricDim_pathGraph (by omega) hk]
  split_ifs with hδ_le
  · have hle2 : pathTruncatedMetricDimFormula (δ + 1) k ≤ 2 := by
      rw [pathTruncatedMetricDimFormula_le_iff hk (by omega), maxPathLen_def]
      simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show (2 : ℕ) % 2 = 0 by omega]
      omega
    omega
  · set m := δ - 2 * k - 1
    rw [truncatedMetricDim_pathGraph (by omega) hk]
    have hle_diff : pathTruncatedMetricDimFormula (δ + 1) k ≤
        pathTruncatedMetricDimFormula m k + 2 := by
      set s := pathTruncatedMetricDimFormula m k
      have hs_pos : 0 < s := by
        have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
        have h1' := one_le_truncatedMetricDim (pathGraph m) k
        rw [truncatedMetricDim_pathGraph (by omega) hk] at h1'; omega
      have hm_le : m ≤ maxPathLen k s :=
        (pathTruncatedMetricDimFormula_le_iff hk hs_pos).mp le_rfl
      have hδ_le' : δ + 1 ≤ maxPathLen k (s + 2) := by
        simp only [maxPathLen_def] at hm_le ⊢
        have hs0 : s ≠ 0 := by omega
        have hs20 : s + 2 ≠ 0 := by omega
        have hmod : (s + 2) % 2 = s % 2 := by omega
        have hdiv : (s + 2) / 2 = s / 2 + 1 := by omega
        have hmul : (3 * k + 2) * (s / 2 + 1) = (3 * k + 2) * (s / 2) + (3 * k + 2) := by ring
        simp only [hs0, hs20, hmod, hdiv, hmul, ↓reduceIte] at hm_le ⊢
        split_ifs at hm_le ⊢ <;> omega
      exact (pathTruncatedMetricDimFormula_le_iff hk (by omega)).mpr hδ_le'
    omega

end Papers.arxiv_2106_14314
