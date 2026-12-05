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

public import Papers.arxiv_2106_14314.CycleDist

/-!
# Cyclic-Gap Lower Bound for Cycles

This module proves the cyclic-gap lower bound for the $k$-truncated metric dimension of cycles
`cycleGraph n` with $n > 3k + 3$ and $k > 0$, supporting Corollary 3.2 of Richard C. Tillquist,
Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs*
(`arXiv:2106.14314v1`).

## Main declarations

* `Papers.arxiv_2106_14314.cycle_lower_bound_of_gt`: any $k$-truncated resolving set $R$ of
  $C_n$ ($n > 3k + 3$, $k > 0$) satisfies $n \le \mathrm{maxPathLen}(k, |R|)$.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lower-bound step of Corollary 3.2 (``):
    `Papers.arxiv_2106_14314.cycle_lower_bound_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Cyclic-Gap Lower Bound for $C_n$ ($n > 3k + 3$) -/

/-- For `k > 0` and `n > 3 * k + 3`, every finite $k$-truncated resolving set `R` of
`cycleGraph n` satisfies `n ≤ maxPathLen k R.card`. -/
theorem cycle_lower_bound_of_gt {n k : ℕ} (hk : 0 < k) (hn : 3 * k + 3 < n)
    {R : Finset (Fin n)} (hR : IsTruncatedResolving (cycleGraph n) k (R : Set (Fin n))) :
    n ≤ maxPathLen k R.card := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  have hcard_ge2 : 2 ≤ R.card :=
    (two_le_truncatedMetricDim_cycleGraph (by omega) hk).trans
      (truncatedMetricDim_le_of_isTruncatedResolving hR)
  let S : Finset ℕ := R.image Fin.val
  let L : List ℕ := S.sort (· ≤ ·)
  have hScard : S.card = R.card := Finset.card_image_of_injective R Fin.val_injective
  have hLlen : L.length = R.card := by rw [Finset.length_sort, hScard]
  have hLpw : L.Pairwise (· < ·) := pairwise_lt_sort_cycle S
  have hLlt : ∀ r ∈ L, r < n := by
    intro r hr; rw [Finset.mem_sort] at hr
    rcases Finset.mem_image.mp hr with ⟨v, -, rfl⟩; exact v.isLt
  set s := L.length with hs_def
  have hs2 : 2 ≤ s := hLlen ▸ hcard_ge2
  have : NeZero s := ⟨by omega⟩
  let a : Fin s → ℕ := fun i ↦ L.get i
  have ha_strict : StrictMono a := List.pairwise_iff_get.mp hLpw
  have ha_lt : ∀ i : Fin s, a i < n := fun i ↦ hLlt (a i) (List.get_mem L i)
  let nxt : Fin s → Fin s := fun i ↦ ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
  let g : Fin s → ℕ := fun i ↦
    if i.val + 1 < s then a (nxt i) - a i else n + a 0 - a i
  have hg_pos : ∀ i : Fin s, 0 < g i := by
    intro i; simp only [g, nxt]
    split_ifs with h
    · have h1 : (⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨i.val + 1, h⟩ :=
        Fin.ext (Nat.mod_eq_of_lt h)
      have hlt : a i < a ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
        rw [h1]; exact ha_strict (by change i.val < i.val + 1; omega)
      omega
    · have := ha_lt i; omega
  have ha_nxt : ∀ i : Fin s, (a i + g i) % n = a (nxt i) := by
    intro i; simp only [g, nxt]
    split_ifs with hi
    · have h1 : (⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨i.val + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      have hlt_a : a i < a ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
        rw [h1]; exact ha_strict (by change i.val < i.val + 1; omega)
      rw [show a i + (a ⟨(i.val + 1) % s, _⟩ - a i) = a ⟨(i.val + 1) % s, _⟩ by omega,
        Nat.mod_eq_of_lt (ha_lt _)]
    · have h0 : (i.val + 1) % s = 0 := by rw [show i.val + 1 = s by omega, Nat.mod_self]
      have hfin : (⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = 0 := Fin.ext h0
      rw [hfin]
      have := ha_lt i
      rw [show a i + (n + a 0 - a i) = a 0 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (ha_lt 0)]
  -- Sum of cyclic gaps equals `n`:
  have hsum_g : ∑ i : Fin s, g i = n := by
    have htele : ∀ m : ℕ, (hm : m < s) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.val < m), g i = a ⟨m, hm⟩ - a 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        have : Finset.univ.filter (fun i : Fin s ↦ i.val < 0) = ∅ := by ext x; simp
        rw [this, Finset.sum_empty]; exact (Nat.sub_self _).symm
      | succ m ihm =>
        intro hm
        have hlt_m : m < s := by omega
        have hset : Finset.univ.filter (fun i : Fin s ↦ i.val < m + 1) =
            insert ⟨m, hlt_m⟩ (Finset.univ.filter (fun i : Fin s ↦ i.val < m)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hlt_m⟩ : Fin s) ∉ Finset.univ.filter (fun i : Fin s ↦ i.val < m) := by
          simp
        rw [hset, Finset.sum_insert hnotmem, ihm hlt_m]
        have hgm : g ⟨m, hlt_m⟩ = a ⟨m + 1, hm⟩ - a ⟨m, hlt_m⟩ := by
          simp only [g, nxt]
          have hfin : (⟨(m + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨m + 1, hm⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hm)
          simp only [show m + 1 < s from hm, ↓reduceIte, hfin]
        rw [hgm]
        have h0m : a 0 ≤ a ⟨m, hlt_m⟩ := ha_strict.monotone (Nat.zero_le _)
        have hms : a ⟨m, hlt_m⟩ ≤ a ⟨m + 1, hm⟩ := ha_strict.monotone (by change m ≤ m + 1; omega)
        omega
    have hsplit : (Finset.univ : Finset (Fin s)) =
        insert ⟨s - 1, by omega⟩ (Finset.univ.filter (fun i : Fin s ↦ i.val < s - 1)) := by
      ext x
      have hx : x.val < s := x.isLt
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
      change True ↔ x.val = s - 1 ∨ x.val < s - 1
      constructor
      · intro _; change x.val < L.length at hx; change 2 ≤ L.length at hs2
        change x.val = L.length - 1 ∨ x.val < L.length - 1
        omega
      · intro _; trivial
    have hnotmem : (⟨s - 1, by omega⟩ : Fin s) ∉
        Finset.univ.filter (fun i : Fin s ↦ i.val < s - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, htele (s - 1) (by omega)]
    have hglast : g ⟨s - 1, by omega⟩ = n + a 0 - a ⟨s - 1, by omega⟩ := by
      simp only [g]
      have hfalse : ¬ ((s - 1 : ℕ) + 1 < s) := by omega
      simp only [hfalse, ↓reduceIte]
    rw [hglast]
    have h0last : a 0 ≤ a ⟨s - 1, by omega⟩ := ha_strict.monotone (Nat.zero_le _)
    have := ha_lt ⟨s - 1, by omega⟩
    omega
  -- Helper: any `a j` does not lie strictly inside the open cyclic arc `(a i, a i + g i)`
  have hnot_in_arc : ∀ i j : Fin s, (a j + n - a i) % n = 0 ∨ g i ≤ (a j + n - a i) % n := by
    intro i j
    have hai := ha_lt i; have haj := ha_lt j
    simp only [g, nxt]
    split_ifs with hi
    · have hnxt_eq : (⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨i.val + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hnxt_eq]
      by_cases hji : j.val ≤ i.val
      · rcases eq_or_lt_of_le hji with heq | hlt
        · left; have : j = i := Fin.ext heq; subst this
          rw [Nat.add_sub_cancel_left, Nat.mod_self]
        · right; have hlt_a : a j < a i := ha_strict hlt
          rw [cyclic_mod_sub_eq_wrap hai hlt_a]
          have := ha_lt ⟨i.val + 1, hi⟩; omega
      · right
        have hge_a : a ⟨i.val + 1, hi⟩ ≤ a j :=
          ha_strict.monotone (by change i.val + 1 ≤ j.val; omega)
        have hlt_a : a i < a ⟨i.val + 1, hi⟩ := ha_strict (by change i.val < i.val + 1; omega)
        rw [cyclic_mod_sub_eq_sub haj (by omega)]; omega
    · by_cases hji : j = i
      · left; subst hji; rw [Nat.add_sub_cancel_left, Nat.mod_self]
      · right
        have hlt_a : a j < a i := by
          apply ha_strict
          change j.val < i.val
          have := j.isLt
          have := Fin.ext_iff.not.mp hji
          omega
        have h0j : a 0 ≤ a j := ha_strict.monotone (Nat.zero_le _)
        rw [cyclic_mod_sub_eq_wrap hai hlt_a]; omega
  -- Helper: distance from `(a i + d) % n` (`0 < d < g i`) to any `r ∈ R` is `≥ min d (g i - d)`
  have hdist_in_gap : ∀ (i : Fin s) (d : ℕ), 0 < d → d < g i →
      ∀ r ∈ R, min d (g i - d) ≤
        (cycleGraph n).dist ⟨(a i + d) % n, Nat.mod_lt _ (by omega)⟩ r := by
    intro i d hd0 hdg r hr
    have hrS : r.val ∈ L := by
      rw [Finset.mem_sort]; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hrS
    have hrval : r.val = a j := hj.symm
    rw [dist_cycleGraph (by omega), hrval]
    have hai := ha_lt i; have haj := ha_lt j
    set t := (a j + n - a i) % n
    have ht_lt : t < n := Nat.mod_lt _ (by omega)
    have hgi_le : g i ≤ n := by
      have h1 : g i ≤ ∑ x : Fin s, g x :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le (g x)) (Finset.mem_univ i)
      omega
    have h1 : (((a i + d) % n) + n - a j) % n = (d + n - t) % n := by
      have hsub1 : (a i + d) % n + n - a j ≡ (a i + d) + (n - a j) [MOD n] := by
        rw [show (a i + d) % n + n - a j = (a i + d) % n + (n - a j) by omega]
        exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      have hsub2 : (a i + d) + (n - a j) ≡ d + (n - t) [MOD n] := by
        have ht_def : (a j + n - a i) ≡ t [MOD n] := Nat.mod_modEq _ _ |>.symm
        have h_eq : (a i + d + (n - a j) + (a j + n - a i)) % n = (d + (n - t) + t) % n := by
          rw [show a i + d + (n - a j) + (a j + n - a i) = d + n * 2 by omega,
            show d + (n - t) + t = d + n by omega, Nat.add_mul_mod_self_left, Nat.add_mod_right]
        have hL : (a i + d + (n - a j) + t) % n = (d + (n - t) + t) % n :=
          (Nat.ModEq.add_left (a i + d + (n - a j)) ht_def).symm.trans h_eq
        exact Nat.ModEq.add_right_cancel' t hL
      rw [show d + n - t = d + (n - t) by omega]
      exact hsub1.trans hsub2
    have h2 : (a j + n - ((a i + d) % n)) % n = (t + n - d) % n := by
      have hlt_mod : (a i + d) % n < n := Nat.mod_lt _ (by omega)
      have hsum1 : (a j + n - (a i + d) % n) + ((a i + d) % n + n - a j) = 2 * n := by omega
      have hsum2 : (t + n - d) + (d + n - t) = 2 * n := by omega
      have hcongr : (a j + n - (a i + d) % n) + ((a i + d) % n + n - a j) ≡
          (t + n - d) + (d + n - t) [MOD n] := by rw [hsum1, hsum2]
      exact Nat.ModEq.add_right_cancel h1 hcongr
    rw [h1, h2]
    rcases hnot_in_arc i j with ht0 | ht_ge
    · have ht_eq0 : t = 0 := ht0
      rw [ht_eq0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ht_ge' : g i ≤ t := ht_ge
      rw [cyclic_mod_sub_eq_wrap ht_lt (by omega), cyclic_mod_sub_eq_sub ht_lt (by omega)]
      omega
  -- Property 1: `∑ i, (g i - (2k + 1)) ≤ 1`
  have huncov_sum : ∑ i : Fin s, (g i - (2 * k + 1)) ≤ 1 := by
    by_contra hgt; push Not at hgt
    by_cases hex2 : ∃ i : Fin s, 2 * k + 3 ≤ g i
    · obtain ⟨i, hi⟩ := hex2
      let u : Fin n := ⟨(a i + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      let v : Fin n := ⟨(a i + (k + 2)) % n, Nat.mod_lt _ (by omega)⟩
      have huv : u ≠ v := by
        intro h
        have hval : (a i + (k + 1)) % n = (a i + (k + 2)) % n := congrArg Fin.val h
        have h01 : 0 ≡ 1 [MOD n] := Nat.ModEq.add_left_cancel' (a i + (k + 1)) (by
          rw [add_zero, show a i + (k + 1) + 1 = a i + (k + 2) by omega]; exact hval)
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at h01
        omega
      rw [isTruncatedResolving_iff_exists_dist hconn] at hR
      obtain ⟨r, hr, hne⟩ := hR.2 huv
      have hdu : k + 1 ≤ (cycleGraph n).dist u r := by
        have h1 := hdist_in_gap i (k + 1) (by omega) (by omega) r (Finset.mem_coe.mp hr)
        have h2 : min (k + 1) (g i - (k + 1)) = k + 1 := min_eq_left (by omega)
        exact h2 ▸ h1
      have hdv : k + 1 ≤ (cycleGraph n).dist v r := by
        have h1 := hdist_in_gap i (k + 2) (by omega) (by omega) r (Finset.mem_coe.mp hr)
        have h2 : k + 1 ≤ min (k + 2) (g i - (k + 2)) := le_min (by omega) (by omega)
        exact h2.trans h1
      exact hne (((truncatedDist_eq_succ_iff _ _ _ _).mpr hdu).trans
        ((truncatedDist_eq_succ_iff _ _ _ _).mpr hdv).symm)
    · push Not at hex2
      let BigSet : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ 2 * k + 2 ≤ g i
      have hcard_big : 2 ≤ BigSet.card := by
        have hle : ∑ i : Fin s, (g i - (2 * k + 1)) ≤
            ∑ i : Fin s, (if 2 * k + 2 ≤ g i then 1 else 0) :=
          Finset.sum_le_sum fun i _ ↦ by have := hex2 i; split_ifs <;> omega
        rw [Finset.sum_boole, Nat.cast_id] at hle
        change _ ≤ BigSet.card at hle
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < BigSet.card)
      have hgi : 2 * k + 2 ≤ g i := (Finset.mem_filter.mp hi).2
      have hgj : 2 * k + 2 ≤ g j := (Finset.mem_filter.mp hj).2
      let u : Fin n := ⟨(a i + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      let v : Fin n := ⟨(a j + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have huv : u ≠ v := by
        intro h
        have hmod : a i ≡ a j [MOD n] := Nat.ModEq.add_right_cancel' (k + 1) (congrArg Fin.val h)
        rw [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt i), Nat.mod_eq_of_lt (ha_lt j)] at hmod
        exact hij (ha_strict.injective hmod)
      rw [isTruncatedResolving_iff_exists_dist hconn] at hR
      obtain ⟨r, hr, hne⟩ := hR.2 huv
      have hdu : k + 1 ≤ (cycleGraph n).dist u r := by
        have h1 := hdist_in_gap i (k + 1) (by omega) (by omega) r (Finset.mem_coe.mp hr)
        have h2 : k + 1 ≤ min (k + 1) (g i - (k + 1)) := le_min le_rfl (by omega)
        exact h2.trans h1
      have hdv : k + 1 ≤ (cycleGraph n).dist v r := by
        have h1 := hdist_in_gap j (k + 1) (by omega) (by omega) r (Finset.mem_coe.mp hr)
        have h2 : k + 1 ≤ min (k + 1) (g j - (k + 1)) := le_min le_rfl (by omega)
        exact h2.trans h1
      exact hne (((truncatedDist_eq_succ_iff _ _ _ _).mpr hdu).trans
        ((truncatedDist_eq_succ_iff _ _ _ _).mpr hdv).symm)
  -- Property 2: No two adjacent cyclic gaps both exceed `k + 1`
  have hno_adj_long : ∀ i : Fin s, g i ≤ k + 1 ∨ g (nxt i) ≤ k + 1 := by
    intro i; by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
    let w : Fin n := ⟨a (nxt i), ha_lt (nxt i)⟩
    let u : Fin n := ⟨(a i + (g i - 1)) % n, Nat.mod_lt _ (by omega)⟩
    let v : Fin n := ⟨(a (nxt i) + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hu1 : (u.val + 1) % n = w.val := by
      simp only [u, w]
      rw [Nat.mod_add_mod, show a i + (g i - 1) + 1 = a i + g i by omega, ha_nxt i]
    have hv1 : (w.val + 1) % n = v.val := rfl
    have hduw : (cycleGraph n).dist u w = 1 := dist_cycleGraph_succ_eq_one (by omega) hu1
    have hdwv : (cycleGraph n).dist w v = 1 := dist_cycleGraph_succ_eq_one (by omega) hv1
    have huv : u ≠ v := by
      intro h
      have hmod : u.val + 2 ≡ u.val [MOD n] := by
        have h1' : (u.val + 1) % n + 1 ≡ v.val [MOD n] := by
          change ((u.val + 1) % n + 1) % n = v.val % n
          rw [hu1, hv1, Nat.mod_eq_of_lt v.isLt]
        have h2' : (u.val + 1) + 1 ≡ (u.val + 1) % n + 1 [MOD n] :=
          Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
        exact (h2'.trans h1').trans (by rw [h])
      have h20 : 2 ≡ 0 [MOD n] :=
        Nat.ModEq.add_left_cancel' u.val (by simpa [add_comm] using hmod)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < n)] at h20; omega
    rw [isTruncatedResolving_iff_exists_dist hconn] at hR
    obtain ⟨r, hr, hne⟩ := hR.2 huv
    by_cases hrw : r = w
    · subst hrw
      rw [dist_comm] at hdwv
      exact hne (by simp [truncatedDist_def, hduw, hdwv])
    · have hrS : r.val ∈ L := by
        rw [Finset.mem_sort]; exact Finset.mem_image.mpr ⟨r, Finset.mem_coe.mp hr, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hrS
      have hrval : r.val = a j := hj.symm
      have hj_ne : j ≠ nxt i := fun h ↦ hrw (Fin.ext (hrval.trans (congrArg a h)))
      have hdist_w : k + 2 ≤ (cycleGraph n).dist w r := by
        rw [dist_cycleGraph (by omega), hrval]; simp only [w]
        have h1' : g (nxt i) ≤ (a j + n - a (nxt i)) % n := by
          rcases hnot_in_arc (nxt i) j with h0 | hge
          · exfalso
            have hlt_ni := ha_lt (nxt i)
            have hsum : a j + n - a (nxt i) + a (nxt i) = a j + n := by omega
            have hmod1 : (a j + n - a (nxt i)) % n + a (nxt i) ≡ a j + n [MOD n] := by
              have hm :=
                Nat.ModEq.add_right (a (nxt i)) (Nat.mod_modEq (a j + n - a (nxt i)) n)
              rwa [hsum] at hm
            have hmod2 : a j + n ≡ a j [MOD n] := Nat.ModEq.symm (by simp [Nat.ModEq])
            have hmod3 : a (nxt i) ≡ a j [MOD n] := by
              have : 0 + a (nxt i) ≡ a j + n [MOD n] := by rw [← h0]; exact hmod1
              simpa using this.trans hmod2
            rw [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt (nxt i)),
              Nat.mod_eq_of_lt (ha_lt j)] at hmod3
            exact hj_ne (ha_strict.injective hmod3.symm)
          · exact hge
        have h2' : g i ≤ (a (nxt i) + n - a j) % n := by
          have hgi_le : g i ≤ n := by
            have h1'' : g i ≤ ∑ x : Fin s, g x :=
              Finset.single_le_sum (fun x _ ↦ Nat.zero_le (g x)) (Finset.mem_univ i)
            omega
          have hneq_a : a j ≠ a (nxt i) := fun h ↦ hj_ne (ha_strict.injective h)
          rcases hnot_in_arc i j with h0 | hge
          · have haj_eq : a j = a i := by
              have hlt_i := ha_lt i
              have hsum : a j + n - a i + a i = a j + n := by omega
              have hmod1 : (a j + n - a i) % n + a i ≡ a j + n [MOD n] := by
                have hm := Nat.ModEq.add_right (a i) (Nat.mod_modEq (a j + n - a i) n)
                rwa [hsum] at hm
              have hmod2 : a i ≡ a j [MOD n] := by
                have : 0 + a i ≡ a j + n [MOD n] := by rw [← h0]; exact hmod1
                have h3 : a j + n ≡ a j [MOD n] := by simp [Nat.ModEq]
                simpa using this.trans h3
              rw [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt i), Nat.mod_eq_of_lt (ha_lt j)] at hmod2
              exact hmod2.symm
            rw [haj_eq, ← ha_nxt i]
            have hmod : ((a i + g i) % n + n - a i) % n = g i % n := by
              have hlt_i := ha_lt i
              rw [show (a i + g i) % n + n - a i = (a i + g i) % n + (n - a i) by omega]
              have h1'' : (a i + g i) % n + (n - a i) ≡ (a i + g i) + (n - a i) [MOD n] :=
                Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
              have h2'' : (a i + g i) + (n - a i) = g i + n := by omega
              rw [h2''] at h1''
              exact h1''.trans (by simp [Nat.ModEq])
            have hlt_gi : g i < n := by
              have hg_nxt : 0 < g (nxt i) := hg_pos (nxt i)
              have hne_i : nxt i ≠ i := by
                intro h
                have h1' : (i.val + 1) % s = i.val := congrArg Fin.val h
                have h01 : 1 ≡ 0 [MOD s] := by
                  have hm : i.val + 1 ≡ i.val + 0 [MOD s] := by
                    change (i.val + 1) % s = (i.val + 0) % s
                    rw [h1', add_zero, Nat.mod_eq_of_lt i.isLt]
                  exact Nat.ModEq.add_left_cancel' i.val hm
                rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < s)] at h01
                omega
              have h2sum : g i + g (nxt i) ≤ ∑ x : Fin s, g x := by
                have hpair : ({i, nxt i} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset hpair (f := g)
                rw [Finset.sum_pair hne_i.symm] at hle
                exact hle
              omega
            rw [hmod, Nat.mod_eq_of_lt hlt_gi]
          · set t := (a j + n - a i) % n
            have ht_lt : t < n := Nat.mod_lt _ (by omega)
            have ht_ne : t ≠ g i := by
              intro heq
              have hmod1 : a j ≡ a i + t [MOD n] := by
                have hlt_i := ha_lt i
                have h1'' : a i + (a j + n - a i) % n ≡ a i + (a j + n - a i) [MOD n] :=
                  Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
                rw [show a i + (a j + n - a i) = a j + n by omega] at h1''
                exact (h1''.trans (by simp [Nat.ModEq])).symm
              rw [heq] at hmod1
              have hmod2 : a j ≡ a (nxt i) [MOD n] := by
                have hnxt_m : a i + g i ≡ a (nxt i) [MOD n] := by
                  rw [← ha_nxt i]; exact Nat.mod_modEq _ _ |>.symm
                exact hmod1.trans hnxt_m
              rw [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt j),
                Nat.mod_eq_of_lt (ha_lt (nxt i))] at hmod2
              exact hneq_a hmod2
            have hmod : (a (nxt i) + n - a j) % n = g i + n - t := by
              have h1'' :
                  (a (nxt i) + n - a j) + (a j + n - a i) ≡ (g i + n - t) + t [MOD n] := by
                have hlt_j := ha_lt j; have hlt_i := ha_lt i
                rw [show (a (nxt i) + n - a j) + (a j + n - a i) =
                    a (nxt i) + n - a i + n by omega,
                  show (g i + n - t) + t = g i + n by omega]
                have hA :
                    a (nxt i) + n - a i + n ≡ a (nxt i) + n - a i [MOD n] := by
                  simp [Nat.ModEq]
                have hB : a (nxt i) + n - a i ≡ g i [MOD n] := by
                  rw [← ha_nxt i,
                    show (a i + g i) % n + n - a i = (a i + g i) % n + (n - a i) by omega]
                  have h1''' : (a i + g i) % n + (n - a i) ≡ (a i + g i) + (n - a i) [MOD n] :=
                    Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
                  rw [show a i + g i + (n - a i) = g i + n by omega] at h1'''
                  exact h1'''.trans (by simp [Nat.ModEq])
                exact (hA.trans hB).trans (by simp [Nat.ModEq])
              have h2'' : (a (nxt i) + n - a j) + t ≡ (g i + n - t) + t [MOD n] :=
                (Nat.ModEq.add_left _ (Nat.mod_modEq _ _)).trans h1''
              have h3'' : (a (nxt i) + n - a j) ≡ g i + n - t [MOD n] :=
                Nat.ModEq.add_right_cancel' t h2''
              change (a (nxt i) + n - a j) % n = (g i + n - t) % n at h3''
              rw [h3'', Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
        omega
      have htri_u :
          (cycleGraph n).dist w r ≤ (cycleGraph n).dist w u + (cycleGraph n).dist u r :=
        hconn.dist_triangle
      have htri_v :
          (cycleGraph n).dist w r ≤ (cycleGraph n).dist w v + (cycleGraph n).dist v r :=
        hconn.dist_triangle
      rw [dist_comm] at hduw
      have hdu : k + 1 ≤ (cycleGraph n).dist u r := by omega
      have hdv : k + 1 ≤ (cycleGraph n).dist v r := by omega
      exact hne (((truncatedDist_eq_succ_iff _ _ _ _).mpr hdu).trans
        ((truncatedDist_eq_succ_iff _ _ _ _).mpr hdv).symm)
  -- Property 3: Count long gaps via `Lset` and `nxt`
  let Lset : Finset (Fin s) := Finset.univ.filter fun i ↦ k + 2 ≤ g i
  have hnxt_inj : Function.Injective nxt := by
    intro i j hij
    have hmod : i.val ≡ j.val [MOD s] := Nat.ModEq.add_right_cancel' 1 (congrArg Fin.val hij)
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  have hdisj_L : Disjoint Lset (Lset.image nxt) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hx1).2
    rcases hno_adj_long i with h | h <;> omega
  have h2L : 2 * Lset.card ≤ s := by
    have hcard_u := Finset.card_union_of_disjoint hdisj_L
    rw [Finset.card_image_of_injective Lset hnxt_inj] at hcard_u
    have hle : (Lset ∪ Lset.image nxt).card ≤ (Finset.univ : Finset (Fin s)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  have hsum_bound : ∑ i : Fin s, g i ≤
      ∑ i : Fin s, ((k + 1) + (if k + 2 ≤ g i then k else 0) + (g i - (2 * k + 1))) :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
  rw [hsum_g, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_bound
  have hsum_if : ∑ i : Fin s, (if k + 2 ≤ g i then k else 0) = Lset.card * k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hsum_if] at hsum_bound
  have hmul_le : Lset.card * k ≤ (s / 2) * k := Nat.mul_le_mul_right k (by omega)
  rw [← hLlen, maxPathLen_def]
  have hs0 : s ≠ 0 := by omega
  simp only [hs0, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one s with hs_even | hs_odd
  · simp only [hs_even, ↓reduceIte]
    have hs_div : s = 2 * (s / 2) := by omega
    have hsum' : n ≤ (2 * (s / 2)) * (k + 1) + Lset.card * k + ∑ x, (g x - (2 * k + 1)) := by
      rwa [← hs_div]
    nlinarith
  · have hs_not : ¬ s % 2 = 0 := by omega
    simp only [hs_not, ↓reduceIte]
    have hs_div : s = 2 * (s / 2) + 1 := by omega
    have hsum' :
        n ≤ (2 * (s / 2) + 1) * (k + 1) + Lset.card * k + ∑ x, (g x - (2 * k + 1)) := by
      rwa [← hs_div]
    nlinarith

end Papers.arxiv_2106_14314
