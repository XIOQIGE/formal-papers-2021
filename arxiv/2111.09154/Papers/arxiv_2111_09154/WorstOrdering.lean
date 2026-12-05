module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2111_09154.BestOrdering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Order Communication Time (`arXiv:2111.09154`, Theorem 1 Eq. `eq:gtworstw`)

Proof of the worst-ordering half of Theorem 1 (`thm:main`, Eq. `eq:gtworstw`, `main.tex:195-203`,
Appendix `main.tex:380-406`), together with the centroid subtree bound, exact line-graph
characterizations `T_min(P_n) = n - 1` and `T_max(P_n) = ⌊n² / 2⌋ - 1` (`main.tex:177`), the
`6`-node motivating example (`main.tex:159,168`), and the combined Theorem 1 statement `thm_main`.

## Main results

- `Papers.arxiv_2111_09154.commTime_le_sq_div_two_sub_one`,
  `Papers.arxiv_2111_09154.maxCommTime_le_sq_div_two_sub_one`: `T_max(G) ≤ ⌊n² / 2⌋ - 1` for
  every connected graph on `n ≥ 2` vertices.
- `Papers.arxiv_2111_09154.minCommTime_pathGraph`,
  `Papers.arxiv_2111_09154.maxCommTime_pathGraph`: exact line-graph runtimes.
- `Papers.arxiv_2111_09154.thm_main_max`, `Papers.arxiv_2111_09154.thm_main`: Theorem 1
  (`thm:main`, Eqs. `eq:gtworstb` and `eq:gtworstw`).
-/

public section

namespace Papers.arxiv_2111_09154

open SimpleGraph

/-! ### Elementary Combinatorial Helpers -/

section Helpers

/-- For a Boolean sequence `P : Fin n → Bool` (`n ≥ 2`), the number of adjacent transitions
`P(i) ≠ P(i+1)` is at most `2 * #{j | P j = true} - 1_{P 0} - 1_{P (n-1)}`. -/
private theorem sum_bool_transitions_le {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Bool) :
    (∑ i : Fin (n - 1), if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) +
      (if P ⟨0, by omega⟩ then 1 else 0) +
      (if P ⟨n - 1, by omega⟩ then 1 else 0) ≤
    2 * ∑ j : Fin n, if P j = true then 1 else 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have hsum1 :
          (∑ i : Fin 1, if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) =
            if P 0 ≠ P 1 then 1 else 0 := by
        rw [Fin.sum_univ_one]
        rfl
      have hsum2 :
          (∑ j : Fin 2, if P j = true then 1 else 0) =
            (if P 0 = true then 1 else 0) + (if P 1 = true then 1 else 0) := by
        rw [Fin.sum_univ_two]
      change (∑ i : Fin 1, if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) +
        (if P 0 = true then 1 else 0) + (if P 1 = true then 1 else 0) ≤ _
      rw [hsum1, hsum2]
      cases P 0 <;> cases P 1 <;> decide
    · have hm2 : 2 ≤ m := by omega
      let P' : Fin m → Bool := fun j ↦ P ⟨j.val, by omega⟩
      have hih := ih hm2 P'
      have htrans :
          (∑ i : Fin m, if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) =
          (∑ i : Fin (m - 1), if P' ⟨i.val, by omega⟩ ≠ P' ⟨i.val + 1, by omega⟩ then 1 else 0) +
            (if P ⟨m - 1, by omega⟩ ≠ P ⟨m, by omega⟩ then 1 else 0) := by
        have hsplit : m = (m - 1) + 1 := by omega
        have heq :
            (∑ i : Fin m, if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) =
            (∑ i : Fin ((m - 1) + 1),
              if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) :=
          Finset.sum_equiv (finCongr hsplit) (by simp) (fun i _ ↦ by simp)
        rw [heq, Fin.sum_univ_castSucc]
        have hlast_idx : (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [Fin.val_castSucc, Fin.val_last, P', hlast_idx]
      have hcnt :
          (∑ j : Fin (m + 1), if P j = true then 1 else 0) =
          (∑ j : Fin m, if P' j = true then 1 else 0) +
            (if P ⟨m, by omega⟩ = true then 1 else 0) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hstep :
          (if P ⟨m - 1, by omega⟩ ≠ P ⟨m, by omega⟩ then 1 else 0) +
            (if P ⟨m, by omega⟩ = true then 1 else 0) ≤
          (if P ⟨m - 1, by omega⟩ = true then 1 else 0) +
            2 * (if P ⟨m, by omega⟩ = true then 1 else 0) := by
        cases P ⟨m - 1, by omega⟩ <;> cases P ⟨m, by omega⟩ <;> decide
      change (∑ i : Fin m, if P ⟨i.val, by omega⟩ ≠ P ⟨i.val + 1, by omega⟩ then 1 else 0) +
        (if P ⟨0, by omega⟩ = true then 1 else 0) +
        (if P ⟨m, by omega⟩ = true then 1 else 0) ≤ _
      rw [htrans, hcnt]
      have h0eq : P' ⟨0, by omega⟩ = P ⟨0, by omega⟩ := rfl
      have hmeq : P' ⟨m - 1, by omega⟩ = P ⟨m - 1, by omega⟩ := rfl
      rw [h0eq, hmeq] at hih
      omega

/-- Downward-closed level-sum bound: if `f : α → ℕ` on a finite set `S` takes values `≥ 1` and
covers `{1, ..., f x}` for every `x ∈ S`, then `2 * ∑ x ∈ S, f x ≤ |S| * (|S| + 1)`. -/
private theorem two_mul_sum_le_card_mul_card_add_one {α : Type*}
    (S : Finset α) (f : α → ℕ)
    (hpos : ∀ x ∈ S, 1 ≤ f x)
    (hdown : ∀ x ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ f x → ∃ y ∈ S, f y = d) :
    2 * ∑ x ∈ S, f x ≤ S.card * (S.card + 1) := by
  classical
  suffices ∀ k : ℕ, ∀ (S : Finset α), S.card = k →
      (∀ x ∈ S, 1 ≤ f x) →
      (∀ x ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ f x → ∃ y ∈ S, f y = d) →
      2 * ∑ x ∈ S, f x ≤ k * (k + 1) from this S.card S rfl hpos hdown
  intro k
  induction k with
  | zero =>
    intro S hcard _ _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro S hcard hposS hdownS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S f hne
    have hfm_le : f m ≤ k + 1 := by
      have hsub : Finset.Icc 1 (f m) ⊆ S.image f := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        obtain ⟨y, hyS, rfl⟩ := hdownS m hmS d hd.1 hd.2
        exact Finset.mem_image_of_mem f hyS
      have h1 : (Finset.Icc 1 (f m)).card ≤ (S.image f).card := Finset.card_le_card hsub
      have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
      rw [Nat.card_Icc] at h1
      omega
    have hcard' : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      omega
    have hpos' : ∀ x ∈ S.erase m, 1 ≤ f x := fun x hx ↦ hposS x (Finset.mem_of_mem_erase hx)
    have hdown' : ∀ x ∈ S.erase m, ∀ d : ℕ, 1 ≤ d → d ≤ f x → ∃ y ∈ S.erase m, f y = d := by
      intro x hx d hd1 hdfx
      by_cases hdx : d = f x
      · exact ⟨x, hx, hdx.symm⟩
      · obtain ⟨y, hyS, hfy⟩ := hdownS x (Finset.mem_of_mem_erase hx) d hd1 hdfx
        have hfx_le : f x ≤ f m := hmax x (Finset.mem_of_mem_erase hx)
        have hym : y ≠ m := by
          intro heq
          subst heq
          omega
        exact ⟨y, Finset.mem_erase.mpr ⟨hym, hyS⟩, hfy⟩
    have hih := ih (S.erase m) hcard' hpos' hdown'
    rw [← Finset.add_sum_erase S f hmS]
    nlinarith

/-- Sum-of-squares bound for centroid subtree sizes: if `∑ a_i = n - 1` and every `a_i ≤ n / 2`,
then `∑ a_i * (a_i + 1) ≤ n ^ 2 / 2`. -/
private theorem sum_mul_succ_le_sq_div_two {ι : Type*} (s : Finset ι) (a : ι → ℕ) {n : ℕ}
    (hsum : ∑ i ∈ s, a i = n - 1) (hle : ∀ i ∈ s, a i ≤ n / 2) :
    ∑ i ∈ s, a i * (a i + 1) ≤ n ^ 2 / 2 := by
  classical
  have hsplit : ∑ i ∈ s, a i * (a i + 1) = (∑ i ∈ s, a i ^ 2) + ∑ i ∈ s, a i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hsum]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · by_cases hex : ∃ i₀ ∈ s, a i₀ = m
    · obtain ⟨i₀, hi₀, hai₀⟩ := hex
      have hrest_sum : ∑ i ∈ s.erase i₀, a i = m - 1 := by
        have h := Finset.add_sum_erase s a hi₀
        omega
      have hrest_sq : ∑ i ∈ s.erase i₀, a i ^ 2 ≤ (m - 1) ^ 2 := by
        calc
          ∑ i ∈ s.erase i₀, a i ^ 2
              ≤ ∑ i ∈ s.erase i₀, (m - 1) * a i := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hle_i : a i ≤ ∑ j ∈ s.erase i₀, a j :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
                rw [hrest_sum] at hle_i
                nlinarith
          _ = (m - 1) * ∑ i ∈ s.erase i₀, a i := (Finset.mul_sum _ _ _).symm
          _ = (m - 1) ^ 2 := by rw [hrest_sum]; ring
      have hsq : ∑ i ∈ s, a i ^ 2 ≤ m ^ 2 + (m - 1) ^ 2 := by
        rw [← Finset.add_sum_erase s (fun i ↦ a i ^ 2) hi₀, hai₀]
        omega
      have htarget : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
        have : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [htarget]
      rcases m with _ | m'
      · have hzero : ∑ i ∈ s, a i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have := hle i hi; simp [show a i = 0 by omega]
        simp [hzero]
      · have hsub1 : m' + 1 - 1 = m' := by omega
        have hsub2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hsub1] at hsq
        rw [hsub2]
        nlinarith
    · push Not at hex
      have hle' : ∀ i ∈ s, a i ≤ m - 1 := by
        intro i hi
        have h1 := hle i hi
        have h2 := hex i hi
        omega
      have hsq : ∑ i ∈ s, a i ^ 2 ≤ (m - 1) * (2 * m - 1) := by
        calc
          ∑ i ∈ s, a i ^ 2
              ≤ ∑ i ∈ s, (m - 1) * a i := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have := hle' i hi
                nlinarith
          _ = (m - 1) * ∑ i ∈ s, a i := (Finset.mul_sum _ _ _).symm
          _ = (m - 1) * (2 * m - 1) := by rw [hsum]
      have htarget : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
        have : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [htarget]
      rcases m with _ | m'
      · have hzero : ∑ i ∈ s, a i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have := hle i hi; simp [show a i = 0 by omega]
        simp [hzero]
      · have hsub1 : m' + 1 - 1 = m' := by omega
        have hsub2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hsub1, hsub2] at hsq
        rw [hsub2]
        nlinarith
  · have hsq : ∑ i ∈ s, a i ^ 2 ≤ m * (2 * m) := by
      calc
        ∑ i ∈ s, a i ^ 2
            ≤ ∑ i ∈ s, m * a i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have h1 : a i ≤ m := by have := hle i hi; omega
              nlinarith
        _ = m * ∑ i ∈ s, a i := (Finset.mul_sum _ _ _).symm
        _ = m * (2 * m) := by rw [hsum]; simp
    have htarget : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
      have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
      rw [this]
      omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [htarget, hsub]
    nlinarith

/-- Bridge between natural-number division `n ^ 2 / 2` and real floor `⌊(n : ℝ) ^ 2 / 2⌋₊`. -/
theorem nat_floor_sq_div_two (n : ℕ) : Nat.floor ((n : ℝ) ^ 2 / 2) = n ^ 2 / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have h : (n ^ 2 / 2) * 2 ≤ n ^ 2 := Nat.div_mul_le_self (n ^ 2) 2
    have hR : ((n ^ 2 / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  · have h : n ^ 2 < (n ^ 2 / 2 + 1) * 2 := by omega
    have hR : (n : ℝ) ^ 2 < ((n ^ 2 / 2 + 1 : ℕ) : ℝ) * 2 := by exact_mod_cast h
    push_cast at hR
    linarith

end Helpers

/-! ### Centroid Upper Bound for `T_max(G)` -/

section WorstOrderingUpper

variable {V : Type*}

/-- Every finite tree has a centroid `c : V` whose child subtrees each have size at most `|V| / 2`.
Proof: pick `c` minimizing `∑ x, T.dist c x`. -/
private theorem isTree_exists_centroid [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ c : V, ∀ w : V, hT.IsChild c c w → (sectorFinset hT c w).card ≤ Fintype.card V / 2 := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨v⟩ := hT.connected.nonempty
    exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨c, -, hc_min⟩ := Finset.exists_min_image Finset.univ (fun u : V ↦ ∑ x : V, T.dist u x) hne
  refine ⟨c, fun w hw ↦ ?_⟩
  have hcw : T.Adj c w := hw.adj
  have hdist_in : ∀ x ∈ sectorFinset hT c w, T.dist w x + 1 = T.dist c x := by
    intro x hx
    rw [mem_sectorFinset] at hx
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hx
    have h2 : T.dist c w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcw
    omega
  have hdist_out : ∀ x : V, x ∉ sectorFinset hT c w → T.dist w x = T.dist c x + 1 := by
    intro x hx
    rw [mem_sectorFinset, hT.isAncestor_def] at hx
    have hp : (Walk.cons hcw.symm (hT.uniquePath c x)).IsPath :=
      (Walk.cons_isPath_iff hcw.symm (hT.uniquePath c x)).mpr ⟨hT.uniquePath_isPath c x, hx⟩
    have heq := hT.uniquePath_eq_of_isPath hp
    have hlen := congrArg Walk.length heq
    rw [Walk.length_cons, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist] at hlen
    omega
  have hrel : (∑ x : V, T.dist w x) + (sectorFinset hT c w).card =
      (∑ x : V, T.dist c x) + (Fintype.card V - (sectorFinset hT c w).card) := by
    have hsum1 : ∑ x : V, (T.dist w x + if x ∈ sectorFinset hT c w then 1 else 0) =
        ∑ x : V, (T.dist c x + if x ∉ sectorFinset hT c w then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ sectorFinset hT c w
      · simp only [hx, ↓reduceIte, not_true_eq_false]
        have := hdist_in x hx
        omega
      · simp only [hx, ↓reduceIte, not_false_eq_true]
        have := hdist_out x hx
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
      Nat.cast_id, Nat.cast_id] at hsum1
    have hfilt1 : Finset.univ.filter (fun x : V ↦ x ∈ sectorFinset hT c w) =
        sectorFinset hT c w := by
      ext x; simp
    have hfilt2 : (Finset.univ.filter (fun x : V ↦ x ∉ sectorFinset hT c w)).card =
        Fintype.card V - (sectorFinset hT c w).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun x : V ↦ x ∈ sectorFinset hT c w)
      rw [hfilt1, Finset.card_univ] at h
      omega
    rw [hfilt1, hfilt2] at hsum1
    exact hsum1
  have hmin : ∑ x : V, T.dist c x ≤ ∑ x : V, T.dist w x := hc_min w (Finset.mem_univ w)
  have hcard_le : (sectorFinset hT c w).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Upper bound of Theorem 1, Eq. `eq:gtworstw`: for any connected undirected graph `G` on `n ≥ 2`
vertices and any ordering `π`, `T(G, π) ≤ ⌊n² / 2⌋ - 1`. -/
theorem commTime_le_sq_div_two_sub_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : V ≃ Fin (Fintype.card V)) :
    commTime G π ≤ Fintype.card V ^ 2 / 2 - 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := exists_spanning_tree hconn
  refine le_trans (commTime_anti hTG hT.connected π) ?_
  obtain ⟨c, hc_cent⟩ := isTree_exists_centroid hT
  -- Step 1: Express `commTime T π` by summing sector crossings over all `v ∈ univ.erase c`.
  have hcomm_eq : commTime T π =
      ∑ v ∈ Finset.univ.erase c,
        ∑ i : Fin (Fintype.card V - 1),
          if decide (hT.IsAncestor c v (π.symm ⟨i.val, by omega⟩)) ≠
              decide (hT.IsAncestor c v (π.symm ⟨i.val + 1, by omega⟩)) then 1 else 0 := by
    rw [commTime_eq_sum]
    have h1 : ∀ i : Fin (Fintype.card V - 1),
        T.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) =
          ∑ v ∈ Finset.univ.erase c,
            if decide (hT.IsAncestor c v (π.symm ⟨i.val, by omega⟩)) ≠
                decide (hT.IsAncestor c v (π.symm ⟨i.val + 1, by omega⟩)) then 1 else 0 := by
      intro i
      rw [isTree_dist_eq_card_sector_flip hT c, Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), Finset.sum_comm]
  -- Step 2: Apply the Boolean transition bound to each `v ∈ univ.erase c`.
  let u₀ : V := π.symm ⟨0, by omega⟩
  let u₁ : V := π.symm ⟨Fintype.card V - 1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have hv := congrArg Fin.val (π.symm.injective h)
    simp at hv
    omega
  have hcross_le : ∀ v ∈ Finset.univ.erase c,
      (∑ i : Fin (Fintype.card V - 1),
        if decide (hT.IsAncestor c v (π.symm ⟨i.val, by omega⟩)) ≠
            decide (hT.IsAncestor c v (π.symm ⟨i.val + 1, by omega⟩)) then 1 else 0) +
      (if hT.IsAncestor c v u₀ then 1 else 0) +
      (if hT.IsAncestor c v u₁ then 1 else 0) ≤
      2 * (sectorFinset hT c v).card := by
    intro v _
    let P : Fin (Fintype.card V) → Bool := fun j ↦ decide (hT.IsAncestor c v (π.symm j))
    have h := sum_bool_transitions_le hcard P
    have hsumP : (∑ j : Fin (Fintype.card V), if P j = true then 1 else 0) =
        (sectorFinset hT c v).card := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun j _ ↦ π.symm j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [mem_sectorFinset]
        simpa [P] using hj.2
      · intro j₁ _ j₂ _ h
        exact π.symm.injective h
      · intro x hx
        rw [mem_sectorFinset] at hx
        exact ⟨π x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P, hx]⟩, by simp⟩
    rw [hsumP] at h
    simpa [P, u₀, u₁] using h
  have hsum_bound := Finset.sum_le_sum hcross_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hcomm_eq, ← Finset.mul_sum,
    isTree_sum_card_sectorFinset_eq_sum_dist hT c] at hsum_bound
  have hdist_anc : ∀ x : V,
      ∑ v ∈ Finset.univ.erase c, (if hT.IsAncestor c v x then 1 else 0) = T.dist c x := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
    have hset : (Finset.univ.erase c).filter (fun v ↦ hT.IsAncestor c v x) =
        (hT.ancestorFinset c x).erase c := by
      ext v
      simp [Finset.mem_erase, hT.mem_ancestorFinset_iff]
    rw [hset, Finset.card_erase_of_mem (hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root c x)),
      hT.card_ancestorFinset, SimpleGraph.vertexLength_def]
    omega
  rw [hdist_anc u₀, hdist_anc u₁] at hsum_bound
  have hend_pos : 1 ≤ T.dist c u₀ + T.dist c u₁ := by
    by_cases h0 : u₀ = c
    · have h1 : u₁ ≠ c := fun h ↦ hu_ne (h0.trans h.symm)
      have hpos : 0 < T.dist c u₁ := by
        by_contra hle0
        exact h1 (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
      omega
    · have hpos : 0 < T.dist c u₀ := by
        by_contra hle0
        exact h0 (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
      omega
  -- Step 3: Bound `2 * ∑ x, T.dist c x ≤ n ^ 2 / 2` by partitioning into centroid subtrees.
  let C : Finset V := Finset.univ.filter (fun w ↦ hT.IsChild c c w)
  have hdisj : (C : Set V).PairwiseDisjoint (fun w ↦ sectorFinset hT c w) := by
    intro w₁ hw₁ w₂ hw₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, C] at hw₁ hw₂
    change Disjoint (sectorFinset hT c w₁) (sectorFinset hT c w₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_sectorFinset] at hy₁ hy₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hw₁ hw₂ hne) hy₁ hy₂
  have huniv_decomp : (Finset.univ : Finset V) =
      insert c (C.biUnion (fun w ↦ sectorFinset hT c w)) := by
    ext x
    rw [← sectorFinset_root hT c]
    simp only [mem_sectorFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, C]
    have h := hT.sector_eq_insert_biUnion_children c c
    have hmem : x ∈ hT.sector c c ↔
        x ∈ insert c (⋃ w ∈ hT.children c c, hT.sector c w) := by rw [h]
    simpa [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_children_iff] using hmem
  have hc_not_biUnion : c ∉ C.biUnion (fun w ↦ sectorFinset hT c w) := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C,
      mem_sectorFinset, not_exists, not_and]
    intro w hcw
    exact hT.notMem_sector_of_isChild hcw
  have hcard_sum : ∑ w ∈ C, (sectorFinset hT c w).card = Fintype.card V - 1 := by
    have h := congrArg Finset.card huniv_decomp
    rw [Finset.card_univ, Finset.card_insert_of_notMem hc_not_biUnion,
      Finset.card_biUnion hdisj] at h
    omega
  have hdist_sum_eq : ∑ x : V, T.dist c x =
      ∑ w ∈ C, ∑ x ∈ sectorFinset hT c w, T.dist c x := by
    conv_lhs => rw [huniv_decomp]
    rw [Finset.sum_insert hc_not_biUnion, SimpleGraph.dist_self, zero_add,
      Finset.sum_biUnion hdisj]
  have hsub_le : ∀ w ∈ C,
      2 * ∑ x ∈ sectorFinset hT c w, T.dist c x ≤
        (sectorFinset hT c w).card * ((sectorFinset hT c w).card + 1) := by
    intro w hw
    have hchild : hT.IsChild c c w := (Finset.mem_filter.mp hw).2
    refine two_mul_sum_le_card_mul_card_add_one (sectorFinset hT c w) (T.dist c) ?_ ?_
    · intro x hx
      rw [mem_sectorFinset] at hx
      have hxc : x ≠ c := fun h ↦ by
        subst h
        exact hT.notMem_sector_of_isChild hchild hx
      have hpos : 0 < T.dist c x := by
        by_contra h0
        exact hxc (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
      omega
    · intro x hx d hd1 hdfx
      rw [mem_sectorFinset] at hx
      let p : T.Walk c x := hT.uniquePath c x
      have hplen : p.length = T.dist c x := hT.uniquePath_length_eq_dist c x
      let y : V := p.getVert d
      have hy_dist : T.dist c y = d := by
        have h1 : T.dist c y ≤ d := by
          simpa using dist_getVert_le p (Nat.zero_le d) (by omega)
        have h2 : T.dist y x ≤ T.dist c x - d := by
          have h := dist_getVert_le p (by omega : d ≤ p.length) le_rfl
          rw [Walk.getVert_length] at h
          simpa [y, hplen] using h
        obtain ⟨q1, hq1⟩ := (hT.connected c y).exists_walk_length_eq_dist
        obtain ⟨q2, hq2⟩ := (hT.connected y x).exists_walk_length_eq_dist
        have htri : T.dist c x ≤ T.dist c y + T.dist y x := by
          calc
            T.dist c x ≤ (q1.append q2).length := SimpleGraph.dist_le (q1.append q2)
            _ = q1.length + q2.length := Walk.length_append q1 q2
            _ = T.dist c y + T.dist y x := by rw [hq1, hq2]
        omega
      have hy_in_w : y ∈ sectorFinset hT c w := by
        rw [mem_sectorFinset]
        have hpw : w ∈ p.support := hx
        have hp_decomp : (hT.uniquePath c w).append (hT.uniquePath w x) = p :=
          hT.uniquePath_append_of_mem_support hpw
        have hw_pos1 : p.getVert 1 = w := by
          rw [← hp_decomp, Walk.getVert_append]
          have hlen1 : (hT.uniquePath c w).length = 1 := by
            rw [hT.uniquePath_length_eq_dist, SimpleGraph.dist_eq_one_iff_adj.mpr hchild.adj]
          simp [hlen1]
        have hy_supp : y ∈ p.support := p.getVert_mem_support d
        have hpy_decomp : (hT.uniquePath c y).append (hT.uniquePath y x) = p :=
          hT.uniquePath_append_of_mem_support hy_supp
        have hlen_y : (hT.uniquePath c y).length = d := by
          rw [hT.uniquePath_length_eq_dist, hy_dist]
        by_cases hd_eq1 : d = 1
        · have hyw : y = w := by simpa [y, hd_eq1] using hw_pos1
          subst hyw
          exact hT.isAncestor_refl c y
        · have hlt1 : 1 < (hT.uniquePath c y).length := by omega
          have hw_on_y : (hT.uniquePath c y).getVert 1 = w := by
            have h := congrArg (fun q : T.Walk c x ↦ q.getVert 1) hpy_decomp
            rw [Walk.getVert_append] at h
            simp only [hlt1, ↓reduceIte] at h
            exact h.trans hw_pos1
          rw [hT.isAncestor_def, ← hw_on_y]
          exact (hT.uniquePath c y).getVert_mem_support 1
      exact ⟨y, hy_in_w, hy_dist⟩
  have hcentC : ∀ w ∈ C, (sectorFinset hT c w).card ≤ Fintype.card V / 2 := fun w hw ↦
    hc_cent w (Finset.mem_filter.mp hw).2
  have h2sum_le : 2 * ∑ x : V, T.dist c x ≤ Fintype.card V ^ 2 / 2 := by
    rw [hdist_sum_eq, Finset.mul_sum]
    calc
      ∑ w ∈ C, 2 * ∑ x ∈ sectorFinset hT c w, T.dist c x
          ≤ ∑ w ∈ C, (sectorFinset hT c w).card * ((sectorFinset hT c w).card + 1) :=
            Finset.sum_le_sum hsub_le
      _ ≤ Fintype.card V ^ 2 / 2 :=
            sum_mul_succ_le_sq_div_two C (fun w ↦ (sectorFinset hT c w).card) hcard_sum hcentC
  omega

/-- Upper bound of Theorem 1, Eq. `eq:gtworstw`: `T_max(G) ≤ ⌊n² / 2⌋ - 1` for every connected
undirected graph `G` on `n ≥ 2` vertices. -/
theorem maxCommTime_le_sq_div_two_sub_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    maxCommTime G ≤ Fintype.card V ^ 2 / 2 - 1 := by
  obtain ⟨π, hπ⟩ := exists_commTime_eq_maxCommTime G
  rw [← hπ]
  exact commTime_le_sq_div_two_sub_one hconn hcard π

end WorstOrderingUpper

/-! ### Line Graph Attainment and Headline Theorem 1 -/

section PathGraphAndMain

/-- Exact distance on `pathGraph n`: `(pathGraph n).dist u v = Int.natAbs (u - v)`. -/
theorem dist_pathGraph_eq {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  have hlower : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ (pathGraph n).dist u v := by
    have hwalk : ∀ {a b : Fin n} (w : (pathGraph n).Walk a b),
        Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ w.length := by
      intro a b w
      induction w with
      | nil => simp
      | @cons x y z hxy tail ih =>
        rw [pathGraph_adj] at hxy
        rw [Walk.length_cons]
        omega
    have hconnP : (pathGraph n).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by have := u.isLt; omega)
    obtain ⟨w, hw⟩ := (hconnP u v).exists_walk_length_eq_dist
    rw [← hw]
    exact hwalk w
  have hupper_le : ∀ {a b : Fin n}, a.val ≤ b.val → (pathGraph n).dist a b ≤ b.val - a.val := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hex : ∀ k : ℕ, (hk : a.val + k < n) →
        ∃ p : (pathGraph n).Walk a ⟨a.val + k, hk⟩, p.length = k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨Walk.nil, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨p, hp⟩ := ih (by omega)
        have hadj : (pathGraph n).Adj ⟨a.val + k, by omega⟩ ⟨a.val + k + 1, hk⟩ := by
          simp [pathGraph_adj]
        exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩
    obtain ⟨p, hp⟩ := hex d (by have := b.isLt; omega)
    have hbeq : (⟨a.val + d, by have := b.isLt; omega⟩ : Fin n) = b := Fin.ext hd.symm
    let p' : (pathGraph n).Walk a b := p.copy rfl hbeq
    calc
      (pathGraph n).dist a b ≤ p'.length := SimpleGraph.dist_le p'
      _ = d := by simp [p', hp]
      _ = b.val - a.val := by omega
  have hupper : (pathGraph n).dist u v ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
    rcases le_total u.val v.val with huv | hvu
    · have h := hupper_le huv
      omega
    · have h := hupper_le hvu
      rw [SimpleGraph.dist_comm]
      omega
  exact le_antisymm hupper hlower

/-- Best-order communication time on the line graph `pathGraph n` (`n ≥ 1`) is `n - 1`
(`main.tex:159,177`). -/
theorem minCommTime_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    minCommTime (pathGraph n) = n - 1 := by
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  apply le_antisymm
  · let π : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    have hcomm : commTime (pathGraph n) π = n - 1 := by
      rw [commTime_eq_sum]
      have hterm : ∀ i : Fin (Fintype.card (Fin n) - 1),
          (pathGraph n).dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) = 1 := by
        intro i
        rw [dist_pathGraph_eq]
        have h1 : (π.symm ⟨i.val, by omega⟩).val = i.val := by simp [π]
        have h2 : (π.symm ⟨i.val + 1, by omega⟩).val = i.val + 1 := by simp [π]
        rw [h1, h2]
        omega
      simp [hterm]
    rw [← hcomm]
    exact minCommTime_le (pathGraph n) π
  · obtain ⟨π, hπ⟩ := exists_commTime_eq_minCommTime (pathGraph n)
    rw [← hπ]
    simpa using card_sub_one_le_commTime hconn π

/-- Explicit worst-case ordering on `pathGraph n` (`n ≥ 2`) achieving communication time
`⌊n² / 2⌋ - 1` (`main.tex:177,405`). -/
theorem maxCommTime_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxCommTime (pathGraph n) = n ^ 2 / 2 - 1 := by
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  apply le_antisymm
  · simpa using maxCommTime_le_sq_div_two_sub_one hconn (by simpa using hn)
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- Even `n = 2 * m` (`m ≥ 1`): `σ(2j) = m - 1 - j`, `σ(2j+1) = 2m - 1 - j`.
      have hm : 1 ≤ m := by omega
      let σ : Fin (2 * m) → Fin (2 * m) := fun i ↦
        if i.val % 2 = 0 then ⟨m - 1 - i.val / 2, by omega⟩
        else ⟨2 * m - 1 - i.val / 2, by omega⟩
      have hσ_inj : Function.Injective σ := by
        intro a b hab
        have hval := congrArg Fin.val hab
        simp only [σ] at hval
        by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;>
          simp only [ha, hb, ↓reduceIte] at hval <;> exact Fin.ext (by omega)
      have hσ_bij : Function.Bijective σ :=
        (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
      let π : Fin (2 * m) ≃ Fin (Fintype.card (Fin (2 * m))) :=
        (Equiv.ofBijective σ hσ_bij).symm.trans (finCongr (Fintype.card_fin (2 * m)).symm)
      have hcomm : commTime (pathGraph (2 * m)) π = (2 * m) ^ 2 / 2 - 1 := by
        rw [commTime_eq_sum]
        have hterm : ∀ i : Fin (Fintype.card (Fin (2 * m)) - 1),
            (pathGraph (2 * m)).dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) =
              if i.val % 2 = 0 then m else m + 1 := by
          intro i
          rw [dist_pathGraph_eq]
          have hi_lt : i.val < 2 * m - 1 := by have := i.isLt; simp at this; omega
          have h1 : (π.symm ⟨i.val, by omega⟩).val = (σ ⟨i.val, by omega⟩).val := by simp [π]
          have h2 : (π.symm ⟨i.val + 1, by omega⟩).val = (σ ⟨i.val + 1, by omega⟩).val := by
            simp [π]
          rw [h1, h2]
          by_cases hi : i.val % 2 = 0
          · have hi1 : (i.val + 1) % 2 ≠ 0 := by omega
            simp only [σ, hi, hi1, ↓reduceIte]
            omega
          · have hi1 : (i.val + 1) % 2 = 0 := by omega
            simp only [σ, hi, hi1, ↓reduceIte]
            omega
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
        have hsum_even_odd : ∀ k : ℕ,
            ∑ i : Fin (2 * k + 1), (if i.val % 2 = 0 then m else m + 1) =
              (k + 1) * m + k * (m + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have heq :
                (∑ i : Fin (2 * (k + 1) + 1), (if i.val % 2 = 0 then m else m + 1)) =
                (∑ i : Fin ((2 * k + 1) + 1 + 1), (if i.val % 2 = 0 then m else m + 1)) :=
              Finset.sum_equiv (finCongr (by omega)) (by simp) (fun i _ ↦ by simp)
            rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih]
            have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
            have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
            simp only [h1, h2, ↓reduceIte]
            ring
        have hcard_eq : Fintype.card (Fin (2 * m)) - 1 = 2 * (m - 1) + 1 := by
          rw [Fintype.card_fin]; omega
        have hsum_val :
            ∑ i : Fin (Fintype.card (Fin (2 * m)) - 1), (if i.val % 2 = 0 then m else m + 1) =
              ∑ i : Fin (2 * (m - 1) + 1), (if i.val % 2 = 0 then m else m + 1) :=
          Finset.sum_equiv (finCongr hcard_eq) (by simp) (fun i _ ↦ by simp)
        rw [hsum_val, hsum_even_odd (m - 1)]
        have htarget : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
          have : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
        rw [htarget]
        zify [show 1 ≤ m from hm, show 1 ≤ 2 * m ^ 2 from by nlinarith]
        ring
      rw [← hcomm]
      exact le_maxCommTime (pathGraph (2 * m)) π
    · -- Odd `n = 2 * m + 1` (`m ≥ 1`): `σ(0) = m`, `σ(2j) = 2m + 1 - j` (`j ≥ 1`), `σ(2j+1) = j`.
      have hm : 1 ≤ m := by omega
      let σ : Fin (2 * m + 1) → Fin (2 * m + 1) := fun i ↦
        if h0 : i.val = 0 then ⟨m, by omega⟩
        else if h2 : i.val % 2 = 0 then ⟨2 * m + 1 - i.val / 2, by omega⟩
        else ⟨i.val / 2, by omega⟩
      have hσ_inj : Function.Injective σ := by
        intro a b hab
        have hval := congrArg Fin.val hab
        simp only [σ] at hval
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · by_cases hb2 : b.val % 2 = 0 <;> simp only [ha0, hb0, hb2, ↓reduceDIte] at hval <;>
            exact Fin.ext (by have := b.isLt; omega)
        · by_cases ha2 : a.val % 2 = 0 <;> simp only [ha0, hb0, ha2, ↓reduceDIte] at hval <;>
            exact Fin.ext (by have := a.isLt; omega)
        · by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0 <;>
            simp only [ha0, hb0, ha2, hb2, ↓reduceDIte] at hval <;>
            exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      have hσ_bij : Function.Bijective σ :=
        (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
      let π : Fin (2 * m + 1) ≃ Fin (Fintype.card (Fin (2 * m + 1))) :=
        (Equiv.ofBijective σ hσ_bij).symm.trans (finCongr (Fintype.card_fin (2 * m + 1)).symm)
      have hcomm : commTime (pathGraph (2 * m + 1)) π = (2 * m + 1) ^ 2 / 2 - 1 := by
        rw [commTime_eq_sum]
        have hterm : ∀ i : Fin (Fintype.card (Fin (2 * m + 1)) - 1),
            (pathGraph (2 * m + 1)).dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) =
              if i.val = 0 then m else 2 * m + 1 - i.val := by
          intro i
          rw [dist_pathGraph_eq]
          have hi_lt : i.val < 2 * m := by have := i.isLt; simp at this; omega
          have h1 : (π.symm ⟨i.val, by omega⟩).val = (σ ⟨i.val, by omega⟩).val := by simp [π]
          have h2 : (π.symm ⟨i.val + 1, by omega⟩).val = (σ ⟨i.val + 1, by omega⟩).val := by
            simp [π]
          rw [h1, h2]
          by_cases hi0 : i.val = 0
          · have hσ0 : (σ ⟨i.val, by omega⟩).val = m := by simp [σ, hi0]
            have hσ1 : (σ ⟨i.val + 1, by omega⟩).val = 0 := by simp [σ, hi0]
            rw [hσ0, hσ1]
            simp only [hi0, ↓reduceIte]
            omega
          · by_cases hi2 : i.val % 2 = 0
            · have hσi : (σ ⟨i.val, by omega⟩).val = 2 * m + 1 - i.val / 2 := by
                simp [σ, hi0, hi2]
              have hσi1 : (σ ⟨i.val + 1, by omega⟩).val = (i.val + 1) / 2 := by
                have hne2 : (i.val + 1) % 2 ≠ 0 := by omega
                simp [σ, hne2]
              rw [hσi, hσi1]
              simp only [hi0, ↓reduceIte]
              omega
            · have hσi : (σ ⟨i.val, by omega⟩).val = i.val / 2 := by
                simp [σ, hi0, hi2]
              have hσi1 : (σ ⟨i.val + 1, by omega⟩).val = 2 * m + 1 - (i.val + 1) / 2 := by
                have heq2 : (i.val + 1) % 2 = 0 := by omega
                simp [σ, heq2]
              rw [hσi, hσi1]
              simp only [hi0, ↓reduceIte]
              omega
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
        have hcard_eq : Fintype.card (Fin (2 * m + 1)) - 1 = 2 * m := by
          rw [Fintype.card_fin]; omega
        have hsum_val :
            ∑ i : Fin (Fintype.card (Fin (2 * m + 1)) - 1),
              (if i.val = 0 then m else 2 * m + 1 - i.val) =
            ∑ i : Fin (2 * m), (if i.val = 0 then m else 2 * m + 1 - i.val) :=
          Finset.sum_equiv (finCongr hcard_eq) (by simp) (fun i _ ↦ by simp)
        rw [hsum_val]
        have hsum_k : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m →
            2 * ∑ i : Fin k, (if i.val = 0 then m else 2 * m + 1 - i.val) =
              2 * m + (k - 1) * (4 * m + 2 - k) := by
          intro k hk1
          induction k with
          | zero => omega
          | succ k ih =>
            intro hkm
            by_cases hk0 : k = 0
            · subst hk0
              rw [Fin.sum_univ_one]
              simp
            · have hk1' : 1 ≤ k := by omega
              have hih := ih hk1' (by omega)
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last, hk0, ↓reduceIte]
              have hmul : 2 * ((∑ i : Fin k, if i.val = 0 then m else 2 * m + 1 - i.val) +
                  (2 * m + 1 - k)) =
                  2 * (∑ i : Fin k, if i.val = 0 then m else 2 * m + 1 - i.val) +
                    2 * (2 * m + 1 - k) := by ring
              rw [hmul, hih, Nat.add_sub_cancel]
              zify [show 1 ≤ k from hk1', show k ≤ 2 * m + 1 from by omega,
                show k ≤ 4 * m + 2 from by omega, show k + 1 ≤ 4 * m + 2 from by omega]
              ring
        have h2 := hsum_k (2 * m) (by omega) le_rfl
        have htarget : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
          have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
          rw [this]
          omega
        rw [htarget]
        have h2eq : 2 * m + (2 * m - 1) * (4 * m + 2 - 2 * m) = 2 * (2 * m ^ 2 + 2 * m - 1) := by
          zify [show 1 ≤ 2 * m from by omega, show 2 * m ≤ 4 * m + 2 from by omega,
            show 1 ≤ 2 * m ^ 2 + 2 * m from by nlinarith]
          ring
        omega
      rw [← hcomm]
      exact le_maxCommTime (pathGraph (2 * m + 1)) π

/-- Motivating example (`main.tex:159,168,177`): on the `6`-node line graph, `T_min = 5` and
`T_max = 17`. -/
theorem commTime_pathGraph_six :
    minCommTime (pathGraph 6) = 5 ∧ maxCommTime (pathGraph 6) = 17 :=
  ⟨minCommTime_pathGraph (by omega), maxCommTime_pathGraph (by omega)⟩

/-- **Theorem 1, Eq. `eq:gtworstw` (`main.tex:195-200`)**: for `n ≥ 3` agents, the maximum
worst-order communication time `max_G T_max(G)` over all undirected connected graphs on `n` vertices
is `⌊n² / 2⌋ - 1` (attained by the line graph `pathGraph n`). -/
theorem thm_main_max {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t}
      (Nat.floor ((n : ℝ) ^ 2 / 2) - 1) ∧
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t} =
      Nat.floor ((n : ℝ) ^ 2 / 2) - 1 := by
  rw [nat_floor_sq_div_two]
  have hmem : n ^ 2 / 2 - 1 ∈
      {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t} :=
    ⟨pathGraph n, SimpleGraph.connected_pathGraph.mpr (by omega),
      maxCommTime_pathGraph (by omega)⟩
  have hub : ∀ t ∈ {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t},
      t ≤ n ^ 2 / 2 - 1 := by
    rintro _ ⟨G, hconn, rfl⟩
    simpa using maxCommTime_le_sq_div_two_sub_one hconn (by simpa using (by omega : 2 ≤ n))
  have hgr : IsGreatest
      {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t} (n ^ 2 / 2 - 1) :=
    ⟨hmem, hub⟩
  exact ⟨hgr, hgr.csSup_eq⟩

/-- **Theorem 1 (`thm:main`, `main.tex:195-203`)**: combined characterization of `max_G T_min(G)`
and `max_G T_max(G)` over all connected undirected graphs on `n ≥ 3` agents. -/
theorem thm_main {n : ℕ} (hn : 3 ≤ n) :
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ minCommTime G = t} = 2 * n - 4 ∧
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxCommTime G = t} =
      Nat.floor ((n : ℝ) ^ 2 / 2) - 1 :=
  ⟨(thm_main_min hn).2, (thm_main_max hn).2⟩

end PathGraphAndMain

end Papers.arxiv_2111_09154
