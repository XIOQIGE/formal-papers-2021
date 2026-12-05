module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionClusterDet
public import Papers.arxiv_2110_09394.ExclusionClusterWalks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster Coefficients and Bijective Enumeration

This module proves the main cluster-coefficient identities of Ouvry--Polychronakos
(`arXiv:2110.09394v3`, `OuvryPolychronakos.tex:330-334, 451-458`):

* `card_canonWalks_eq`: exact cardinality formula for canonical `g`-exclusion walks by loop-count
  deletion.
* `clusterCoeffB_eq` (``, `OuvryPolychronakos.tex:451-458`): bijective proof expressing
  the `g`-exclusion cluster coefficient `clusterCoeffB g s q n` (`g ≥ 2`, `n ≥ 1`) as a sum over
  `gCompositions g n` of `clusterCoeffC g l` times single-sum spectral products.
* `clusterCoeffB_two`, `clusterCoeffC_two_of_mem_posCompositions`, `clusterCoeffB_two_product`
  (``, `OuvryPolychronakos.tex:330-334`): specialization at `g = 2` over
  `Combinatorics.posCompositions n` with the explicit binomial-ratio product formula.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### Block splitting, cyclic step pairs, and loop interleaving -/

private def splitBlocks (v : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => (x :: xs.takeWhile (· ≠ v)) :: splitBlocks v (xs.dropWhile (· ≠ v))
termination_by L => L.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private theorem splitBlocks_flatten (v : ℕ) (L : List ℕ) : (splitBlocks v L).flatten = L := by
  match L with
  | [] => simp [splitBlocks]
  | x :: xs =>
    rw [splitBlocks, List.flatten_cons, List.cons_append,
      splitBlocks_flatten v (xs.dropWhile (· ≠ v)), List.takeWhile_append_dropWhile]
termination_by L.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private theorem dropWhile_eq_nil_or_head? (v : ℕ) (xs : List ℕ) :
    xs.dropWhile (· ≠ v) = [] ∨ (xs.dropWhile (· ≠ v)).head? = some v := by
  induction xs with
  | nil => left; rfl
  | cons x xs ih => by_cases hx : x = v <;> [exact Or.inr (by subst hx; simp); simpa [hx] using ih]

private theorem mem_splitBlocks (v : ℕ) :
    ∀ (L : List ℕ) (B : List ℕ), (L = [] ∨ L.head? = some v) → B ∈ splitBlocks v L →
      B ≠ [] ∧ B.head? = some v ∧ ∀ y ∈ B.tail, y ≠ v
  | [], B, _, hB => by simp [splitBlocks] at hB
  | x :: xs, B, hL, hB => by
    rw [splitBlocks, List.mem_cons] at hB
    have hxv : x = v := by
      rcases hL with h | h
      · exact (List.cons_ne_nil _ _ h).elim
      · simpa using h
    rcases hB with rfl | hB'
    · refine ⟨by simp, by simp [hxv], fun y hy ↦ ?_⟩
      simp only [List.tail_cons] at hy
      simpa using List.mem_takeWhile_imp hy
    · exact mem_splitBlocks v (xs.dropWhile (· ≠ v)) B (dropWhile_eq_nil_or_head? v xs) hB'
termination_by L _ _ _ => L.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private theorem takeWhile_append_of_forall_ne (v : ℕ) (t L : List ℕ) (ht : ∀ y ∈ t, y ≠ v)
    (hL : L = [] ∨ L.head? = some v) :
    (t ++ L).takeWhile (· ≠ v) = t ∧ (t ++ L).dropWhile (· ≠ v) = L := by
  induction t with
  | nil =>
    rcases hL with rfl | hL'
    · simp
    · cases L with
      | nil => simp
      | cons a as => simp only [List.head?_cons, Option.some.injEq] at hL'; subst hL'; simp
  | cons x xs ih =>
    have hx : x ≠ v := ht x (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun y hy ↦ ht y (by simp [hy])
    have hdec : decide (x ≠ v) = true := decide_eq_true hx
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, hdec, ↓reduceIte]
    exact ⟨congrArg (x :: ·) ih1, ih2⟩

private theorem splitBlocks_flatten_of_blocks (v : ℕ) (Bs : List (List ℕ))
    (hBs : ∀ B ∈ Bs, B ≠ [] ∧ B.head? = some v ∧ ∀ y ∈ B.tail, y ≠ v) :
    splitBlocks v Bs.flatten = Bs := by
  induction Bs with
  | nil => simp [splitBlocks]
  | cons B Bs ih =>
    have hB := hBs B (by simp)
    rcases List.exists_cons_of_ne_nil hB.1 with ⟨x, t, rfl⟩
    have hxv : x = v := by simpa using hB.2.1
    subst x
    have hrest : Bs.flatten = [] ∨ Bs.flatten.head? = some v := by
      cases Bs with
      | nil => left; rfl
      | cons B₂ Bs' =>
        right
        have hB₂ := hBs B₂ (by simp)
        rcases List.exists_cons_of_ne_nil hB₂.1 with ⟨x₂, t₂, hB₂_eq⟩
        have hx₂ : x₂ = v := by have := hB₂.2.1; rw [hB₂_eq] at this; simpa using this
        rw [List.flatten_cons, hB₂_eq, hx₂]; simp
    obtain ⟨htw, hdw⟩ := takeWhile_append_of_forall_ne v t Bs.flatten hB.2.2 hrest
    rw [List.flatten_cons, List.cons_append, splitBlocks, htw, hdw,
      ih (fun B' hB' ↦ hBs B' (by simp [hB']))]

private theorem length_splitBlocks_eq_count (v : ℕ) {L : List ℕ} (hL : L = [] ∨ L.head? = some v) :
    (splitBlocks v L).length = L.count v := by
  have hsum : ∀ Bs : List (List ℕ),
      (∀ B ∈ Bs, B ≠ [] ∧ B.head? = some v ∧ ∀ y ∈ B.tail, y ≠ v) →
        Bs.flatten.count v = Bs.length := by
    intro Bs hBs; induction Bs with
    | nil => simp
    | cons B Bs ih =>
      have hB := hBs B (by simp)
      rcases List.exists_cons_of_ne_nil hB.1 with ⟨x, t, rfl⟩
      have hxv : x = v := by simpa using hB.2.1
      subst x
      have ht0 : t.count v = 0 :=
        List.count_eq_zero.mpr (fun hm ↦ hB.2.2 v (by simpa using hm) rfl)
      rw [List.flatten_cons, List.count_append, List.count_cons_self, ht0, zero_add,
        ih (fun B' hB' ↦ hBs B' (by simp [hB'])), List.length_cons, Nat.add_comm]
  conv_rhs => rw [← splitBlocks_flatten v L]
  exact (hsum (splitBlocks v L) fun B hB ↦ mem_splitBlocks v L B hL hB).symm

private def cyclicPairs (L : List ℕ) : List (ℕ × ℕ) :=
  L.zip (L.tail ++ L.take 1)

private theorem cyclicPairs_flatten (v : ℕ) (Bs : List (List ℕ)) (hBs_ne : Bs ≠ [])
    (hBs : ∀ B ∈ Bs, B ≠ [] ∧ B.head? = some v) :
    cyclicPairs Bs.flatten = (Bs.map fun B ↦ B.zip (B.tail ++ [v])).flatten := by
  have haux : ∀ Bs : List (List ℕ), Bs ≠ [] → (∀ B ∈ Bs, B ≠ [] ∧ B.head? = some v) →
      Bs.flatten.zip (Bs.flatten.tail ++ [v]) =
        (Bs.map fun B ↦ B.zip (B.tail ++ [v])).flatten := by
    intro Bs hne hB; induction Bs with
    | nil => exact (hne rfl).elim
    | cons B Bs ih =>
      have hB0 := hB B (by simp)
      rcases List.exists_cons_of_ne_nil hB0.1 with ⟨x, t, rfl⟩
      have hxv : x = v := by simpa using hB0.2
      subst x
      cases Bs with
      | nil => simp
      | cons B₂ Bs' =>
        have hB₂ := hB B₂ (by simp)
        rcases List.exists_cons_of_ne_nil hB₂.1 with ⟨x₂, t₂, hB₂_eq⟩
        have hx₂ : x₂ = v := by have := hB₂.2; rw [hB₂_eq] at this; simpa using this
        have htail : (v :: t ++ (B₂ :: Bs').flatten).tail ++ [v] =
            (t ++ [v]) ++ ((B₂ :: Bs').flatten.tail ++ [v]) := by
          rw [List.cons_append, List.tail_cons, List.flatten_cons, hB₂_eq, hx₂]
          simp [List.append_assoc]
        have hlen_eq : (v :: t).length = (t ++ [v]).length := by simp
        rw [List.flatten_cons, htail, List.zip_append hlen_eq,
          ih (by simp) (fun B' hB' ↦ hB B' (by simp [hB']))]
        simp
  rcases List.exists_cons_of_ne_nil hBs_ne with ⟨B₀, Bs', rfl⟩
  have hB₀ := hBs B₀ (by simp)
  rcases List.exists_cons_of_ne_nil hB₀.1 with ⟨x₀, t₀, hB₀_eq⟩
  have hx₀ : x₀ = v := by have := hB₀.2; rw [hB₀_eq] at this; simpa using this
  have hrot : (B₀ ++ Bs'.flatten).take 1 = [v] := by
    rw [hB₀_eq, hx₀]; simp
  have h := haux (B₀ :: Bs') hBs_ne hBs
  simp only [List.flatten_cons] at h
  dsimp [cyclicPairs]
  rw [hrot]
  exact h

private def interleaveLoops (loop : List ℕ) : List (List ℕ) → List ℕ → List (List ℕ)
  | [], _ => []
  | C :: Cs, [] => C :: interleaveLoops loop Cs []
  | C :: Cs, k :: ks => C :: (List.replicate k loop ++ interleaveLoops loop Cs ks)

private def extractCounts (loop : List ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | _ :: rest =>
    (rest.takeWhile (· == loop)).length :: extractCounts loop (rest.dropWhile (· == loop))
termination_by Bs => Bs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private theorem takeWhile_replicate_eq {α : Type*} [BEq α] [LawfulBEq α] (a : α) (k : ℕ)
    (R : List α) (hR : R.head? ≠ some a) :
    (List.replicate k a ++ R).takeWhile (· == a) = List.replicate k a ∧
      (List.replicate k a ++ R).dropWhile (· == a) = R := by
  induction k with
  | zero =>
    cases R with
    | nil => simp
    | cons x xs =>
      have hx : (x == a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h ↦ hR (h ▸ rfl)
      simp [hx]
  | succ k ih => simp [List.replicate_succ, ih]

private theorem filter_ne_replicate {α : Type*} [BEq α] [LawfulBEq α] (k : ℕ) (a : α) :
    (List.replicate k a).filter (· != a) = [] := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private theorem interleaveLoops_props (loop : List ℕ) (Cs : List (List ℕ)) (d : List ℕ)
    (hCs : ∀ C ∈ Cs, C ≠ loop) (hd : d.length = Cs.length) :
    (interleaveLoops loop Cs d).filter (· != loop) = Cs ∧
      extractCounts loop (interleaveLoops loop Cs d) = d ∧
      ∀ {α : Type} (f : List ℕ → List α),
        ((interleaveLoops loop Cs d).map f).flatten.Perm
          ((Cs.map f).flatten ++ (List.replicate d.sum (f loop)).flatten) := by
  induction Cs generalizing d with
  | nil =>
    cases d with
    | nil =>
      exact ⟨rfl, by simp [interleaveLoops, extractCounts],
        fun f ↦ by simp [interleaveLoops, List.Perm.refl]⟩
    | cons _ _ => simp at hd
  | cons C Cs ih =>
    cases d with
    | nil => simp at hd
    | cons k ks =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hd
      obtain ⟨ih1, ih2, ih3⟩ := ih ks (fun C' hC' ↦ hCs C' (by simp [hC'])) hd
      have hC : C ≠ loop := hCs C (by simp)
      have hhead_ne : (interleaveLoops loop Cs ks).head? ≠ some loop := by
        cases hCs_eq : Cs with
        | nil => simp [interleaveLoops]
        | cons C₂ Cs₂ =>
          cases ks with
          | nil => rw [hCs_eq] at hd; simp at hd
          | cons k₂ ks₂ =>
            have hC₂ : C₂ ≠ loop := hCs C₂ (by simp [hCs_eq])
            simp [interleaveLoops, hC₂]
      obtain ⟨htw, hdw⟩ := takeWhile_replicate_eq loop k (interleaveLoops loop Cs ks) hhead_ne
      refine ⟨?_, ?_, ?_⟩
      · rw [interleaveLoops, List.filter_cons, List.filter_append, filter_ne_replicate,
          List.nil_append, ih1]; simp [hC]
      · rw [interleaveLoops, extractCounts, htw, hdw, List.length_replicate, ih2]
      · intro α f
        rw [interleaveLoops, List.map_cons, List.map_append, List.map_replicate,
          List.flatten_cons, List.flatten_append, List.map_cons, List.flatten_cons,
          List.sum_cons, List.replicate_add, List.flatten_append, List.append_assoc]
        refine List.Perm.append_left (f C) ?_
        refine List.Perm.trans (List.Perm.append_left _ (ih3 f)) ?_
        simp only [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm

private theorem interleaveLoops_filter_extractCounts (loop : List ℕ) :
    ∀ (Bs : List (List ℕ)), (Bs = [] ∨ Bs.head? ≠ some loop) →
      interleaveLoops loop (Bs.filter (· != loop)) (extractCounts loop Bs) = Bs ∧
        (extractCounts loop Bs).length = (Bs.filter (· != loop)).length ∧
        (extractCounts loop Bs).sum = Bs.count loop
  | [], _ => ⟨rfl, by simp [extractCounts], by simp [extractCounts]⟩
  | C :: rest, hBs => by
    have hC : C ≠ loop := by
      rcases hBs with h | h
      · exact (List.cons_ne_nil _ _ h).elim
      · simpa using h
    let k := (rest.takeWhile (· == loop)).length
    let rest' := rest.dropWhile (· == loop)
    have htw_rep : rest.takeWhile (· == loop) = List.replicate k loop :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by
        have h1 := List.mem_takeWhile_imp (p := fun y ↦ y == loop) hx
        simp only [beq_iff_eq] at h1
        exact h1⟩
    have hrest_split : List.replicate k loop ++ rest' = rest := by
      rw [← htw_rep]; exact List.takeWhile_append_dropWhile
    have hrest'_hd : rest' = [] ∨ rest'.head? ≠ some loop := by
      cases h : rest' with
      | nil => left; rfl
      | cons D Ds =>
        right
        have hfalse : (D == loop) = false := by
          have := List.head?_dropWhile_not (p := (· == loop)) (l := rest)
          simp only [rest', h, List.head?_cons] at this
          exact this
        simpa using (beq_eq_false_iff_ne.mp hfalse)
    obtain ⟨ih1, ih2, ih3⟩ := interleaveLoops_filter_extractCounts loop rest' hrest'_hd
    have hfilt_eq : (C :: rest).filter (· != loop) = C :: rest'.filter (· != loop) := by
      conv_lhs => rw [← hrest_split]
      rw [List.filter_cons, List.filter_append, filter_ne_replicate, List.nil_append]; simp [hC]
    have hcnt_eq : (C :: rest).count loop = k + rest'.count loop := by
      conv_lhs => rw [← hrest_split]
      simp [List.count_append, hC]
    have hex : extractCounts loop (C :: rest) = k :: extractCounts loop rest' := by
      rw [extractCounts]
    rw [hfilt_eq, hex, interleaveLoops, ih1, hrest_split]
    exact ⟨rfl, by simp [k, rest', ih2], by simp [k, rest', ih3, hcnt_eq]⟩
termination_by Bs _ => Bs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-! ### Loop-deletion bijection and exact `canonWalks` cardinality -/

private theorem cyclicPairs_ofFn {L : ℕ} (hL : 1 ≤ L) (w : Fin L → ℕ) :
    cyclicPairs (List.ofFn w) = List.ofFn fun t : Fin L ↦ (w t, w (stepSucc t)) := by
  have hlen_zip : (cyclicPairs (List.ofFn w)).length = L := by
    simp only [cyclicPairs, List.length_zip, List.length_ofFn, List.length_append, List.length_tail,
      List.length_take]
    omega
  dsimp only [cyclicPairs] at hlen_zip ⊢
  apply List.ext_getElem (by simpa using hlen_zip)
  intro i hi1 hi2
  have hiL : i < L := hlen_zip ▸ hi1
  rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  by_cases hilt : i + 1 < L
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_ofFn]
    have hss : stepSucc ⟨i, hiL⟩ = ⟨i + 1, hilt⟩ := by
      apply Fin.ext; simp [stepSucc_val, Nat.mod_eq_of_lt hilt]
    rw [hss]
  · have hieq : i + 1 = L := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_tail, List.length_ofFn, show i - (L - 1) = 0 by omega,
      List.getElem_take, List.getElem_ofFn]
    have hss : stepSucc ⟨i, hiL⟩ = ⟨0, hL⟩ := by
      apply Fin.ext; simp [stepSucc_val, hieq]
    rw [hss]

private theorem cyclicPairs_loop {g : ℕ} (hg : 2 ≤ g) :
    let loop := (g - 1) :: List.range (g - 1)
    cyclicPairs loop = (g - 1, 0) :: (List.range (g - 1)).map fun k ↦ (k, k + 1) := by
  intro loop
  have hlen : (cyclicPairs loop).length = g := by
    simp only [cyclicPairs, loop, List.length_zip, List.length_cons, List.length_range,
      List.length_append, List.length_tail, List.length_take]
    omega
  apply List.ext_getElem (by rw [hlen]; simp; omega)
  intro i hi1 hi2
  simp only [List.length_cons, List.length_map, List.length_range] at hi2
  rcases i with _ | j
  · simp [cyclicPairs, loop, List.getElem_append_left, show 0 < g - 1 by omega]
  · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    dsimp only [cyclicPairs] at hi1 ⊢
    rw [List.getElem_zip, List.getElem_cons_succ, List.getElem_range]
    congr 1
    by_cases hj : j + 1 < g - 1
    · rw [List.getElem_append_left (by simp [loop, hj]), List.getElem_tail,
        List.getElem_cons_succ, List.getElem_range]
    · have hjeq : j + 1 = g - 1 := by omega
      rw [List.getElem_append_right (by simp [loop]; omega)]
      simp [loop, hjeq]

private theorem countP_cyclicPairs_ofFn {g L : ℕ} (hL : 1 ≤ L) (w : Fin L → ℕ) (r : ℕ) :
    (cyclicPairs (List.ofFn w)).countP (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) =
      ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = r).card := by
  rw [cyclicPairs_ofFn hL w, List.countP_eq_length_filter]
  have h1 : (List.ofFn fun t : Fin L ↦ (w t, w (stepSucc t))).filter
      (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) =
      ((List.finRange L).filter fun t ↦ decide (w t = w (stepSucc t) + (g - 1) ∧
        w (stepSucc t) = r)).map (fun t ↦ (w t, w (stepSucc t))) := by
    rw [List.ofFn_eq_map, List.filter_map]; rfl
  rw [h1, List.length_map]
  have hnodup : ((List.finRange L).filter fun t ↦
      decide (w t = w (stepSucc t) + (g - 1) ∧ w (stepSucc t) = r)).Nodup :=
    (List.nodup_finRange L).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext t
  simp [mem_jumpSteps_iff, Finset.mem_filter]

private theorem walk_block_dichotomy {g z : ℕ} (hg : 2 ≤ g) (hz : z < g - 1) (B : List ℕ)
    (hBne : B ≠ []) (hBhd : B.head? = some (g - 1)) (hBtail : ∀ y ∈ B.tail, y ≠ g - 1)
    (hsteps : ∀ p ∈ B.zip (B.tail ++ [g - 1]), p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1))
    (hno_gap : ∀ p ∈ B.zip (B.tail ++ [g - 1]), p.1 = p.2 + (g - 1) → p.2 = 0 ∨ z + 1 ≤ p.2) :
    B = (g - 1) :: List.range (g - 1) ∨
      (B ≠ (g - 1) :: List.range (g - 1) ∧ ∀ y ∈ B, z + 1 ≤ y) := by
  rcases List.exists_cons_of_ne_nil hBne with ⟨x, t, rfl⟩
  have hxv : x = g - 1 := by simpa using hBhd
  subst x
  simp only [List.tail_cons] at hBtail hsteps hno_gap
  have htne : t ≠ [] := by
    rintro rfl
    have hmem : (g - 1, g - 1) ∈ ([g - 1] : List ℕ).zip [g - 1] := by simp
    rcases hsteps (g - 1, g - 1) hmem with h | h <;> omega
  rcases List.exists_cons_of_ne_nil htne with ⟨b, t', hteq⟩
  have hb_step' := hsteps (g - 1, b) (by rw [hteq]; simp)
  dsimp only at hb_step'
  have hb_step : b = g ∨ g - 1 = b + (g - 1) := by omega
  rcases eq_or_ne b 0 with hb0 | hbne0
  · left
    have hidx : ∀ r < g - 1, t[r]? = some r := by
      intro r hr; induction r with
      | zero => rw [hteq, hb0]; rfl
      | succ r ihr =>
        have htr := ihr (by omega)
        have hr_lt : r < t.length := by rw [List.getElem?_eq_some_iff] at htr; exact htr.1
        have htr_val : t[r] = r := by rw [List.getElem?_eq_some_iff] at htr; exact htr.2
        have hp_mem : (t[r], (t ++ [g - 1])[r + 1]'(by simp; omega)) ∈
            ((g - 1) :: t).zip (t ++ [g - 1]) := by
          have := List.getElem_mem (l := ((g - 1) :: t).zip (t ++ [g - 1]))
            (n := r + 1) (by simp; omega)
          rwa [List.getElem_zip, List.getElem_cons_succ] at this
        rcases hsteps _ hp_mem with hup | hjump
        · dsimp only at hup
          rw [htr_val] at hup
          by_cases hr1 : r + 1 < t.length
          · rw [List.getElem_append_left hr1] at hup
            rw [List.getElem?_eq_some_iff]; exact ⟨hr1, hup⟩
          · have hreq : r + 1 = t.length := by omega
            simp only [List.getElem_append_right (by omega : t.length ≤ r + 1),
              show r + 1 - t.length = 0 by omega, List.getElem_singleton] at hup
            omega
        · dsimp only at hjump; rw [htr_val] at hjump; omega
    have hge_len : g - 1 ≤ t.length := by
      obtain ⟨hlt, _⟩ := (List.getElem?_eq_some_iff).mp (hidx (g - 2) (by omega))
      omega
    have hle_len : t.length ≤ g - 1 := by
      by_contra hgt
      have hlen_gt : g - 1 < t.length := Nat.lt_of_not_ge hgt
      have hgm2 := hidx (g - 2) (by omega)
      rw [List.getElem?_eq_some_iff] at hgm2
      have hp_mem : (t[g - 2], t[g - 1]) ∈ ((g - 1) :: t).zip (t ++ [g - 1]) := by
        have hzip := List.getElem_mem (l := ((g - 1) :: t).zip (t ++ [g - 1]))
          (n := g - 1) (by simp; omega)
        rw [List.getElem_zip, List.getElem_append_left hlen_gt] at hzip
        have hfst : ((g - 1) :: t)[g - 1]'(by simp; omega) = t[g - 2]'(by omega) := by
          have h1 : ((g - 1) :: t)[g - 1]'(by simp; omega) =
              ((g - 1) :: t)[(g - 2) + 1]'(by simp; omega) := by
            congr 1; omega
          rw [h1, List.getElem_cons_succ]
        exact hfst ▸ hzip
      rcases hsteps _ hp_mem with hup | hjump
      · dsimp only at hup; rw [hgm2.2] at hup
        exact hBtail (t[g - 1]) (List.getElem_mem _) (by omega)
      · dsimp only at hjump; rw [hgm2.2] at hjump; omega
    have hteq_range : t = List.range (g - 1) := by
      apply List.ext_getElem (by simp; omega)
      intro r hr1 hr2
      have := hidx r (by simpa using hr2)
      rw [List.getElem?_eq_some_iff] at this
      simp [this.2]
    rw [hteq_range]
  · right
    have hb_eq : b = g := by omega
    have hneq_loop : (g - 1) :: t ≠ (g - 1) :: List.range (g - 1) := by
      intro heq
      have h1 := congrArg (·[1]?) heq
      rw [hteq, hb_eq] at h1
      simp [show 0 < g - 1 by omega] at h1
      omega
    refine ⟨hneq_loop, fun y hy ↦ ?_⟩
    rw [List.mem_cons] at hy
    rcases hy with rfl | hyt
    · omega
    · rcases List.mem_iff_getElem.mp hyt with ⟨i, hi, rfl⟩
      induction i with
      | zero =>
        have h0 := congrArg (·[0]?) hteq
        rw [List.getElem?_eq_getElem hi] at h0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        omega
      | succ i ihi =>
        have ihu := ihi (by omega) (List.getElem_mem _)
        have hp_mem : (t[i], t[i + 1]) ∈ ((g - 1) :: t).zip (t ++ [g - 1]) := by
          have := List.getElem_mem (l := ((g - 1) :: t).zip (t ++ [g - 1]))
            (n := i + 1) (by simp; omega)
          rwa [List.getElem_zip, List.getElem_cons_succ, List.getElem_append_left hi] at this
        rcases hsteps _ hp_mem with hup | hjump
        · dsimp only at hup
          have hti : z + 1 ≤ t[i] := ihu
          omega
        · rcases hno_gap _ hp_mem hjump with h0 | hle
          · exfalso
            dsimp only at hjump h0
            exact hBtail t[i] (List.getElem_mem _) (by omega)
          · exact hle

private theorem getD_cons_gaps {l₀ z : ℕ} (l' : List ℕ) (i : ℕ) :
    (l₀ :: (List.replicate z 0 ++ l')).getD i 0 =
      if i = 0 then l₀ else if i < z + 1 then 0 else l'.getD (i - (z + 1)) 0 := by
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD]
    by_cases hj : j < z
    · have hlt : j + 1 < z + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
        List.getElem?_append_left (by simp [hj]), List.getElem?_replicate]
      simp [hj]
    · have hnot : ¬j + 1 < z + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        List.getElem?_append_right (by simp; omega), List.length_replicate,
        ← List.getD_eq_getElem?_getD]
      congr 1; omega

private theorem isGComposition_cons_gaps {g n' l₀ z : ℕ} (hl₀ : 1 ≤ l₀)
    (hz : z < g - 1) {l' : List ℕ} (hl' : IsGComposition g n' l') :
    IsGComposition g (l₀ + n') (l₀ :: (List.replicate z 0 ++ l')) := by
  obtain ⟨hl'ne, hl'hd, hl'last, hl'sum, hl'win⟩ := (IsGComposition_def g n' l').mp hl'
  have hl'0 : l'.getD 0 0 ≠ 0 := by
    rcases List.exists_cons_of_ne_nil hl'ne with ⟨b, bs, rfl⟩
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at hl'hd
    simp [hl'hd]
  rw [IsGComposition_def]
  refine ⟨by simp, by simp; omega, ?_, ?_, ?_⟩
  · rw [show l₀ :: (List.replicate z 0 ++ l') = (l₀ :: List.replicate z 0) ++ l' from rfl,
      List.getLast?_append_of_ne_nil _ hl'ne]
    exact hl'last
  · simp [List.sum_append, List.sum_replicate, hl'sum]
  · intro i hi
    simp only [List.length_cons, List.length_append, List.length_replicate] at hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨0, by omega, by simp; omega⟩
    · by_cases hiz : i < z + 1
      · refine ⟨z + 1 - i, by omega, ?_⟩
        rw [getD_cons_gaps]
        have h1 : i + (z + 1 - i) = z + 1 := by omega
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), h1, Nat.sub_self]
        exact hl'0
      · have hi' : i - (z + 1) + (g - 1) ≤ l'.length := by omega
        obtain ⟨r, hr, hne⟩ := hl'win (i - (z + 1)) hi'
        refine ⟨r, hr, ?_⟩
        rw [getD_cons_gaps]
        have h1 : i + r ≠ 0 := by omega
        have h2 : ¬i + r < z + 1 := by omega
        have h3 : i + r - (z + 1) = i - (z + 1) + r := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), h3]
        exact hne

private theorem sum_Ico_cons_gaps {g l₀ z : ℕ} (hz : z < g - 1) (l' : List ℕ) :
    ∑ r ∈ Finset.Ico 1 g, (l₀ :: (List.replicate z 0 ++ l')).getD r 0 =
      ∑ r ∈ Finset.range (g - 1 - z), l'.getD r 0 := by
  let m := z + 1
  have hsplit : Finset.Ico 1 g = Finset.Ico 1 m ∪ Finset.Ico m g := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Finset.mem_Ico] at h1 h2; omega)]
  have hzero : ∑ r ∈ Finset.Ico 1 m, (l₀ :: (List.replicate z 0 ++ l')).getD r 0 = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    rw [getD_cons_gaps]
    simp [show r ≠ 0 by omega, show r < z + 1 by omega]
  rw [hzero, zero_add]
  refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
  · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
  · intro t ht; rw [Finset.mem_range] at ht
    exact ⟨m + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; rw [Finset.mem_Ico] at hr
    rw [getD_cons_gaps]
    simp [show r ≠ 0 by omega, show ¬r < z + 1 by omega, m]

private theorem mem_interleaveLoops_iff {loop : List ℕ} :
    ∀ {Cs : List (List ℕ)} {d : List ℕ} {B : List ℕ},
      B ∈ interleaveLoops loop Cs d → B ∈ Cs ∨ B = loop
  | [], _, _, hB => by simp [interleaveLoops] at hB
  | C :: Cs, [], B, hB => by
    rw [interleaveLoops, List.mem_cons] at hB
    rcases hB with rfl | hB'
    · exact Or.inl (by simp)
    · rcases mem_interleaveLoops_iff hB' with h | h <;> [exact Or.inl (by simp [h]); exact Or.inr h]
  | C :: Cs, k :: ks, B, hB => by
    rw [interleaveLoops, List.mem_cons, List.mem_append, List.mem_replicate] at hB
    rcases hB with rfl | ⟨_, rfl⟩ | hB'
    · exact Or.inl (by simp)
    · exact Or.inr rfl
    · rcases mem_interleaveLoops_iff hB' with h | h <;> [exact Or.inl (by simp [h]); exact Or.inr h]

private theorem interleaveLoops_head? (loop C₀ : List ℕ) (Cs : List (List ℕ)) (d : List ℕ) :
    (interleaveLoops loop (C₀ :: Cs) d).head? = some C₀ := by
  cases d <;> rfl

private theorem count_ofFn_eq_card_filter {L : ℕ} (f : Fin L → ℕ) (v : ℕ) :
    (List.ofFn f).count v = (Finset.univ.filter fun t : Fin L ↦ f t = v).card := by
  rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  have hnodup : ((List.finRange L).filter ((fun x ↦ x == v) ∘ f)).Nodup :=
    (List.nodup_finRange L).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext t; simp [Function.comp_apply]

private theorem countP_flatten_replicate {α : Type*} (k : ℕ) (l : List α) (p : α → Bool) :
    (List.replicate k l).flatten.countP p = k * l.countP p := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih, Nat.succ_mul,
      Nat.add_comm]

private theorem length_flatten_replicate {α : Type*} (k : ℕ) (l : List α) :
    (List.replicate k l).flatten.length = k * l.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm]

private theorem mem_cyclicPairs_of_mem_block {v : ℕ} {Bs : List (List ℕ)}
    (hBs_ne : Bs ≠ []) (hBs : ∀ B ∈ Bs, B ≠ [] ∧ B.head? = some v)
    {B : List ℕ} (hB : B ∈ Bs) {p : ℕ × ℕ} (hp : p ∈ B.zip (B.tail ++ [v])) :
    p ∈ cyclicPairs Bs.flatten := by
  rw [cyclicPairs_flatten v Bs hBs_ne hBs, List.mem_flatten]
  exact ⟨B.zip (B.tail ++ [v]), List.mem_map.mpr ⟨B, hB, rfl⟩, hp⟩

private theorem card_W_plus_eq {g n' l₀ z : ℕ} (hg : 2 ≤ g) (hn' : 1 ≤ n') (hl₀ : 1 ≤ l₀)
    (hz : z < g - 1) {l' : List ℕ} (hl' : IsGComposition g n' l') :
    let n := l₀ + n'
    let l := l₀ :: (List.replicate z 0 ++ l')
    let S := ∑ r ∈ Finset.Ico 1 g, l.getD r 0
    have hgn : 1 ≤ g * n := Nat.mul_pos (by omega) (by dsimp [n]; omega)
    have hgn' : 1 ≤ g * n' := Nat.mul_pos (by omega) (by omega)
    ((canonWalks g n l).filter fun w ↦ (w ⟨0, hgn⟩).val = g - 1 ∧
      (w ⟨1, by dsimp [n]; nlinarith⟩).val = g).card =
      ((canonWalks g n' l').filter fun w' ↦ (w' ⟨0, hgn'⟩).val = g - 2 - z).card *
        (Combinatorics.weakCompositions S l₀).card := by
  intro n l S hgn hgn'
  let loop := (g - 1) :: List.range (g - 1)
  have hgn0 : 0 < g * n := hgn
  have hgn2 : 2 ≤ g * n := by dsimp [n]; nlinarith
  have hgn1 : 1 < g * n := hgn2
  have hgn'0 : 0 < g * n' := hgn'
  have hgn'2 : 2 ≤ g * n' := by nlinarith
  have hgn'1 : 1 < g * n' := hgn'2
  have hloop_ne : loop ≠ [] := by simp [loop]
  have hloop_hd : loop.head? = some (g - 1) := by simp [loop]
  have hloop_len : loop.length = g := by simp [loop]; omega
  have hloop_tail : ∀ y ∈ loop.tail, y ≠ g - 1 := fun y hy ↦ by
    simp only [loop, List.tail_cons, List.mem_range] at hy; omega
  have hloop_lt : ∀ y ∈ loop, y < g := fun y hy ↦ by
    simp only [loop, List.mem_cons, List.mem_range] at hy; rcases hy with rfl | hy <;> omega
  have hloop_0 : 0 ∈ loop := by simp [loop]; omega
  have hloop_cp : loop.zip (loop.tail ++ [g - 1]) = cyclicPairs loop := by
    dsimp only [cyclicPairs, loop]
    have htake : ((g - 1) :: List.range (g - 1)).take 1 = [g - 1] := by simp
    rw [htake]
  have hloop_pairs : ∀ p ∈ cyclicPairs loop, p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1) := by
    intro p hp; rw [cyclicPairs_loop hg] at hp
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨k, hk, rfl⟩ <;> [right; left] <;> omega
  have hloop_jumps : ∀ r, (cyclicPairs loop).countP (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧
      p.2 = r)) = if r = 0 then 1 else 0 := by
    intro r; rw [cyclicPairs_loop hg, List.countP_cons]
    have htail0 : ((List.range (g - 1)).map fun k ↦ (k, k + 1)).countP
        (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) = 0 := by
      rw [List.countP_eq_zero]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, _, rfl⟩; simp; omega
    rw [htail0, zero_add]
    by_cases hr : r = 0 <;> simp [hr, eq_comm]
  have hl_comp : IsGComposition g n l := isGComposition_cons_gaps hl₀ hz hl'
  have hl_len : l.length = l'.length + (z + 1) := by simp [l]; omega
  have hS_eq : S = ∑ r ∈ Finset.range (g - 1 - z), l'.getD r 0 := sum_Ico_cons_gaps hz l'
  have hS_pos : 1 ≤ S := (clusterCoeffC_insertGaps_cons hg hl₀ hz hl').1
  let W_plus := (canonWalks g n l).filter fun w ↦
    (w ⟨0, hgn⟩).val = g - 1 ∧ (w ⟨1, hgn2⟩).val = g
  let W_prime := (canonWalks g n' l').filter fun w' ↦ (w' ⟨0, hgn'⟩).val = g - 2 - z
  have hstep1 : stepSucc (⟨0, hgn'⟩ : Fin (g * n')) = ⟨1, hgn'2⟩ := by
    ext; simp [stepSucc_val, Nat.mod_eq_of_lt hgn'1]
  have hlift_props : ∀ w' ∈ W_prime,
      let L' := List.ofFn fun t : Fin (g * n') ↦ (w' t).val + (z + 1)
      let Cs := splitBlocks (g - 1) L'
      L'.length = g * n' ∧ L'.head? = some (g - 1) ∧ L'[1]? = some g ∧
        Cs ≠ [] ∧ Cs.length = S ∧ (∀ C ∈ Cs, C ≠ loop) ∧
        (∀ C ∈ Cs, C ≠ [] ∧ C.head? = some (g - 1) ∧ ∀ y ∈ C.tail, y ≠ g - 1) ∧
        (∀ y ∈ L', z + 1 ≤ y ∧ y < l.length + g - 1) ∧
        (∀ p ∈ cyclicPairs L', p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1)) ∧
        (∀ r, (cyclicPairs L').countP (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) =
          if r < z + 1 then 0 else l'.getD (r - (z + 1)) 0) := by
    intro w' hw' L' Cs
    rw [Finset.mem_filter, mem_canonWalks_iff] at hw'
    rcases hw' with ⟨⟨hw'_c, hne', hmin', hjl'⟩, hw'0⟩
    have hw'_def := (IsClosedWalk_def _ _ _).mp hw'_c
    have hw'1 : (w' ⟨1, hgn'2⟩).val = g - 1 - z := by
      have h01 := hw'_def ⟨0, hgn'⟩
      rw [hstep1] at h01
      rcases h01 with hup | hdn
      · omega
      · omega
    have hL'_hd : L'.head? = some (g - 1) := by
      dsimp [L']
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      simp [hgn'0, hw'0]; omega
    have hL'_one : L'[1]? = some g := by
      dsimp [L']
      rw [List.getElem?_ofFn]
      simp [hgn'1, hw'1]; omega
    have hCs_len : Cs.length = S := by
      rw [length_splitBlocks_eq_count (g - 1) (Or.inr hL'_hd)]
      dsimp [L']; rw [count_ofFn_eq_card_filter]
      have hfilt_eq : (Finset.univ.filter fun t : Fin (g * n') ↦
          (w' t).val + (z + 1) = g - 1) =
          Finset.univ.filter fun t : Fin (g * n') ↦ (w' t).val = g - 2 - z := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt_eq, flow_conservation_lt hg hgn' hw'_c (g - 2 - z) (by omega)]
      rw [show g - 2 - z + 1 = g - 1 - z by omega, hS_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact jumpSteps_filter_card_eq_getD hne' hmin' hjl' r
    have hCs_ne : Cs ≠ [] := by intro h; rw [h] at hCs_len; simp at hCs_len; omega
    have hCs_blk : ∀ C ∈ Cs, C ≠ [] ∧ C.head? = some (g - 1) ∧ ∀ y ∈ C.tail, y ≠ g - 1 :=
      fun C hC ↦ mem_splitBlocks (g - 1) L' C (Or.inr hL'_hd) hC
    have hL'_bounds : ∀ y ∈ L', z + 1 ≤ y ∧ y < l.length + g - 1 := by
      intro y hy
      rw [List.mem_ofFn] at hy
      rcases hy with ⟨t, rfl⟩
      have hlt := (w' t).isLt
      omega
    have hCs_ne_loop : ∀ C ∈ Cs, C ≠ loop := by
      intro C hC heq
      have h0C : 0 ∈ C := heq ▸ hloop_0
      have h0L' : 0 ∈ L' := by
        rw [← splitBlocks_flatten (g - 1) L', List.mem_flatten]
        exact ⟨C, hC, h0C⟩
      have := (hL'_bounds 0 h0L').1; omega
    have hL'_pairs : ∀ p ∈ cyclicPairs L', p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1) := by
      intro p hp
      rw [cyclicPairs_ofFn hgn'] at hp
      rw [List.mem_ofFn] at hp
      rcases hp with ⟨t, rfl⟩
      rcases hw'_def t with hup | hdn
      · left; dsimp; omega
      · right; dsimp; omega
    have hL'_jumps : ∀ r, (cyclicPairs L').countP (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧
        p.2 = r)) = if r < z + 1 then 0 else l'.getD (r - (z + 1)) 0 := by
      intro r
      rw [cyclicPairs_ofFn hgn', List.ofFn_eq_map, List.countP_map]
      by_cases hr : r < z + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim), List.countP_eq_zero]
        intro t _
        simp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
        rw [← jumpSteps_filter_card_eq_getD hne' hmin' hjl' (r - (z + 1))]
        rw [← countP_cyclicPairs_ofFn hgn' (fun t ↦ (w' t).val) (r - (z + 1)),
          cyclicPairs_ofFn hgn', List.ofFn_eq_map, List.countP_map]
        congr 1; ext t
        simp only [Function.comp_apply, decide_eq_decide]
        omega
    exact ⟨by simp [L'], hL'_hd, hL'_one, hCs_ne, hCs_len, hCs_ne_loop, hCs_blk,
      hL'_bounds, hL'_pairs, hL'_jumps⟩
  have hstep01 : ∀ (w : Fin (g * n) → Fin (l.length + g - 1)),
      ((List.ofFn fun t ↦ (w t).val).head? = some (g - 1) ∧
        (List.ofFn fun t ↦ (w t).val)[1]? = some g) ↔
        ((w ⟨0, hgn⟩).val = g - 1 ∧ (w ⟨1, hgn2⟩).val = g) := by
    intro w
    simp [List.head?_eq_getElem?, hgn0, hgn1]
  have hwalk_of_list : ∀ (L : List ℕ) (hLen : L.length = g * n)
      (hBnd : ∀ y ∈ L, y < l.length + g - 1)
      (hPairs : ∀ p ∈ cyclicPairs L, p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1))
      (hJumps : ∀ r, (cyclicPairs L).countP (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧
        p.2 = r)) = l.getD r 0)
      (hHd : L.head? = some (g - 1)) (hOne : L[1]? = some g),
      ∃ w ∈ W_plus, List.ofFn (fun t ↦ (w t).val) = L := by
    intro L hLen hBnd hPairs hJumps hHd hOne
    let w : Fin (g * n) → Fin (l.length + g - 1) := fun t ↦
      ⟨L[t.val]'(hLen.symm ▸ t.isLt), hBnd _ (List.getElem_mem _)⟩
    have hL_eq : List.ofFn (fun t ↦ (w t).val) = L := by
      apply List.ext_getElem (by simp [hLen])
      intro i hi _; simp [w]
    have hw_c : IsClosedWalk g (g * n) (fun t ↦ (w t).val) := by
      rw [IsClosedWalk_def]; intro t
      have hp : ((w t).val, (w (stepSucc t)).val) ∈ cyclicPairs L := by
        rw [← hL_eq, cyclicPairs_ofFn hgn]
        exact List.mem_ofFn.mpr ⟨t, rfl⟩
      exact hPairs _ hp
    have hcnt : ∀ r, ((jumpSteps g (g * n) (fun t ↦ (w t).val)).filter fun t ↦
        (w (stepSucc t)).val = r).card = l.getD r 0 := by
      intro r
      rw [← countP_cyclicPairs_ofFn hgn (fun t ↦ (w t).val) r, hL_eq]
      exact hJumps r
    obtain ⟨hne, hmin, hjl⟩ := exists_minJumpSite_zero_jumpList_eq hg (by omega) hw_c hl_comp hcnt
    have hw01 := (hstep01 w).mp (hL_eq ▸ ⟨hHd, hOne⟩)
    exact ⟨w, Finset.mem_filter.mpr ⟨mem_canonWalks_iff.mpr ⟨hw_c, hne, hmin, hjl⟩, hw01⟩, hL_eq⟩
  let fwdList : (Fin (g * n') → Fin (l'.length + g - 1)) × List ℕ → List ℕ := fun p ↦
    let L' := List.ofFn fun t : Fin (g * n') ↦ (p.1 t).val + (z + 1)
    let Cs := splitBlocks (g - 1) L'
    (interleaveLoops loop Cs p.2).flatten
  have hfwdList_ok : ∀ p ∈ W_prime ×ˢ Combinatorics.weakCompositions S l₀,
      ∃ w ∈ W_plus, List.ofFn (fun t ↦ (w t).val) = fwdList p := by
    rintro ⟨w', d⟩ hp
    rw [Finset.mem_product, Combinatorics.mem_weakCompositions_iff] at hp
    rcases hp with ⟨hw', hd_len, hd_sum⟩
    obtain ⟨hL'len, hL'hd, hL'one, hCs_ne, hCs_len, hCs_ne_loop, hCs_blk, hL'bnd,
      hL'pairs, hL'jumps⟩ := hlift_props w' hw'
    set L' := List.ofFn fun t : Fin (g * n') ↦ (w' t).val + (z + 1)
    set Cs := splitBlocks (g - 1) L'
    set Bs := interleaveLoops loop Cs d
    have hprops := interleaveLoops_props loop Cs d hCs_ne_loop (hd_len.trans hCs_len.symm)
    have hpermL : Bs.flatten.Perm (L' ++ (List.replicate l₀ loop).flatten) := by
      have h := hprops.2.2 id
      simpa only [Bs, Cs, List.map_id, id_eq, splitBlocks_flatten, hd_sum] using h
    have hBs_blk : ∀ B ∈ Bs, B ≠ [] ∧ B.head? = some (g - 1) ∧ ∀ y ∈ B.tail, y ≠ g - 1 := by
      intro B hB
      rcases mem_interleaveLoops_iff hB with hC | rfl
      · exact hCs_blk B hC
      · exact ⟨hloop_ne, hloop_hd, hloop_tail⟩
    have hBs_ne : Bs ≠ [] := by
      rcases List.exists_cons_of_ne_nil hCs_ne with ⟨C₀, Cs', hCseq⟩
      intro h; have hhd := interleaveLoops_head? loop C₀ Cs' d
      rw [← hCseq, show interleaveLoops loop Cs d = Bs from rfl, h] at hhd
      simp at hhd
    have hpermP : (cyclicPairs Bs.flatten).Perm
        (cyclicPairs L' ++ (List.replicate l₀ (cyclicPairs loop)).flatten) := by
      rw [cyclicPairs_flatten (g - 1) Bs hBs_ne (fun B hB ↦ ⟨(hBs_blk B hB).1, (hBs_blk B hB).2.1⟩)]
      have h1 := hprops.2.2 (fun B ↦ B.zip (B.tail ++ [g - 1]))
      have h2 : (Cs.map fun B ↦ B.zip (B.tail ++ [g - 1])).flatten = cyclicPairs L' := by
        rw [← cyclicPairs_flatten (g - 1) Cs hCs_ne
            (fun B hB ↦ ⟨(hCs_blk B hB).1, (hCs_blk B hB).2.1⟩),
          splitBlocks_flatten]
      simpa only [Bs, Cs, h2, hloop_cp, hd_sum] using h1
    have hLen : Bs.flatten.length = g * n := by
      rw [hpermL.length_eq, List.length_append, hL'len, length_flatten_replicate, hloop_len]
      dsimp [n]; ring
    have hBnd : ∀ y ∈ Bs.flatten, y < l.length + g - 1 := by
      intro y hy
      rw [hpermL.mem_iff, List.mem_append, List.mem_flatten] at hy
      rcases hy with hy | ⟨B, hB, hy⟩
      · exact (hL'bnd y hy).2
      · rw [List.mem_replicate] at hB
        have hlt := hloop_lt y (hB.2 ▸ hy)
        omega
    have hPairs : ∀ p ∈ cyclicPairs Bs.flatten, p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1) := by
      intro p hp
      rw [hpermP.mem_iff, List.mem_append, List.mem_flatten] at hp
      rcases hp with hp | ⟨P, hP, hp⟩
      · exact hL'pairs p hp
      · rw [List.mem_replicate] at hP
        exact hloop_pairs p (hP.2 ▸ hp)
    have hJumps : ∀ r, (cyclicPairs Bs.flatten).countP (fun p ↦
        decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) = l.getD r 0 := by
      intro r
      have hcnt := (hpermP.filter fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)).length_eq
      simp only [← List.countP_eq_length_filter] at hcnt
      rw [hcnt, List.countP_append, hL'jumps r, countP_flatten_replicate, hloop_jumps r,
        getD_cons_gaps]
      by_cases hr0 : r = 0
      · subst hr0; simp [show 0 < z + 1 by omega]
      · simp [hr0]
    have hHd_One : Bs.flatten.head? = some (g - 1) ∧ Bs.flatten[1]? = some g := by
      rcases List.exists_cons_of_ne_nil hCs_ne with ⟨C₀, Cs', hCseq⟩
      rcases List.exists_cons_of_ne_nil (l := L')
          (by rintro h; rw [h] at hL'hd; simp at hL'hd) with ⟨x', xs', hL'eq⟩
      have hx' : x' = g - 1 := by rw [hL'eq] at hL'hd; simpa using hL'hd
      rcases List.exists_cons_of_ne_nil (l := xs')
          (by rintro h; rw [hL'eq, h] at hL'one; simp at hL'one) with ⟨b', xs'', hxs'_eq⟩
      have hb' : b' = g := by rw [hL'eq, hxs'_eq] at hL'one; simpa using hL'one
      have hsb : splitBlocks (g - 1) L' =
          ((g - 1) :: (g :: xs'').takeWhile (· ≠ g - 1)) ::
            splitBlocks (g - 1) ((g :: xs'').dropWhile (· ≠ g - 1)) := by
        rw [show L' = (g - 1) :: g :: xs'' by rw [hL'eq, hxs'_eq, hx', hb'], splitBlocks]
      change Cs = C₀ :: Cs' at hCseq
      change Cs = _ at hsb
      rw [hCseq] at hsb
      have hC₀_eq : C₀ = (g - 1) :: g :: xs''.takeWhile (· ≠ g - 1) := by
        injection hsb with hC₀' _
        rw [hC₀', List.takeWhile_cons]; simp [show g ≠ g - 1 by omega]
      have hBs_eq : ∃ BsTail, Bs = C₀ :: BsTail := by
        dsimp only [Bs]; rw [hCseq]; cases d <;> exact ⟨_, rfl⟩
      rcases hBs_eq with ⟨BsTail, hBs_eq⟩
      rw [hBs_eq, List.flatten_cons, hC₀_eq]; simp
    exact hwalk_of_list Bs.flatten hLen hBnd hPairs hJumps hHd_One.1 hHd_One.2
  have hfwd_blocks : ∀ p ∈ W_prime ×ˢ Combinatorics.weakCompositions S l₀,
      let L' := List.ofFn fun t : Fin (g * n') ↦ (p.1 t).val + (z + 1)
      let Cs := splitBlocks (g - 1) L'
      let Bs := interleaveLoops loop Cs p.2
      (∀ B ∈ Bs, B ≠ [] ∧ B.head? = some (g - 1) ∧ ∀ y ∈ B.tail, y ≠ g - 1) ∧
        (∀ C ∈ Cs, C ≠ loop) ∧ p.2.length = Cs.length := by
    rintro ⟨w', d⟩ hp
    rw [Finset.mem_product, Combinatorics.mem_weakCompositions_iff] at hp
    rcases hp with ⟨hw', hd_len, _⟩
    obtain ⟨_, _, _, _, hCs_len, hCs_ne_loop, hCs_blk, _, _, _⟩ := hlift_props w' hw'
    refine ⟨fun B hB ↦ ?_, hCs_ne_loop, hd_len.trans hCs_len.symm⟩
    rcases mem_interleaveLoops_iff hB with hC | rfl
    · exact hCs_blk B hC
    · exact ⟨hloop_ne, hloop_hd, hloop_tail⟩
  rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun p hp ↦ (hfwdList_ok p hp).choose)
    (fun p hp ↦ (hfwdList_ok p hp).choose_spec.1) ?_ ?_
  · rintro ⟨w₁', d₁⟩ hp₁ ⟨w₂', d₂⟩ hp₂ heq
    have hflat_eq : fwdList (w₁', d₁) = fwdList (w₂', d₂) := by
      rw [← (hfwdList_ok (w₁', d₁) hp₁).choose_spec.2,
        ← (hfwdList_ok (w₂', d₂) hp₂).choose_spec.2, heq]
    obtain ⟨hblk₁, hne₁, hlen₁⟩ := hfwd_blocks (w₁', d₁) hp₁
    obtain ⟨hblk₂, hne₂, hlen₂⟩ := hfwd_blocks (w₂', d₂) hp₂
    set L₁' := List.ofFn fun t : Fin (g * n') ↦ (w₁' t).val + (z + 1)
    set L₂' := List.ofFn fun t : Fin (g * n') ↦ (w₂' t).val + (z + 1)
    set Cs₁ := splitBlocks (g - 1) L₁'
    set Cs₂ := splitBlocks (g - 1) L₂'
    have hBs_eq : interleaveLoops loop Cs₁ d₁ = interleaveLoops loop Cs₂ d₂ := by
      rw [← splitBlocks_flatten_of_blocks (g - 1) (interleaveLoops loop Cs₁ d₁) hblk₁,
        ← splitBlocks_flatten_of_blocks (g - 1) (interleaveLoops loop Cs₂ d₂) hblk₂]
      exact congrArg (splitBlocks (g - 1)) hflat_eq
    have hp₁' := interleaveLoops_props loop Cs₁ d₁ hne₁ hlen₁
    have hp₂' := interleaveLoops_props loop Cs₂ d₂ hne₂ hlen₂
    have hCs_eq : Cs₁ = Cs₂ := by rw [← hp₁'.1, ← hp₂'.1, hBs_eq]
    have hd_eq : d₁ = d₂ := by rw [← hp₁'.2.1, ← hp₂'.2.1, hBs_eq]
    have hL'_eq : L₁' = L₂' := by
      rw [← splitBlocks_flatten (g - 1) L₁', ← splitBlocks_flatten (g - 1) L₂']
      change Cs₁.flatten = Cs₂.flatten; rw [hCs_eq]
    have hw'_eq : w₁' = w₂' := by
      funext t; apply Fin.ext
      have ht := congrArg (·[t.val]?) hL'_eq
      dsimp [L₁', L₂'] at ht
      simp only [List.getElem?_ofFn, t.isLt, ↓reduceDIte, Option.some.injEq] at ht
      exact Nat.add_right_cancel ht
    subst hw'_eq; subst hd_eq; rfl
  · intro w hw
    obtain ⟨hw_canon, hw0, hw1⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw_c, hne, hmin, hjl⟩ := mem_canonWalks_iff.mp hw_canon
    have hw_def := (IsClosedWalk_def _ _ _).mp hw_c
    set L := List.ofFn fun t : Fin (g * n) ↦ (w t).val
    set Bs := splitBlocks (g - 1) L
    have hL_len : L.length = g * n := by simp [L]
    have hL_hd : L.head? = some (g - 1) := by
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]; simp [hgn0, hw0]
    have hL_one : L[1]? = some g := by rw [List.getElem?_ofFn]; simp [hgn1, hw1]
    have hL_ne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len; omega
    have hBs_ne : Bs ≠ [] := by
      intro h; have hf := splitBlocks_flatten (g - 1) L; change Bs.flatten = L at hf
      rw [h] at hf; exact hL_ne hf.symm
    have hBs_blk : ∀ B ∈ Bs, B ≠ [] ∧ B.head? = some (g - 1) ∧ ∀ y ∈ B.tail, y ≠ g - 1 :=
      fun B hB ↦ mem_splitBlocks (g - 1) L B (Or.inr hL_hd) hB
    have hBs_hd : Bs.head? ≠ some loop := by
      rcases List.exists_cons_of_ne_nil hL_ne with ⟨x', xs', hL_eq⟩
      have hx' : x' = g - 1 := by rw [hL_eq] at hL_hd; simpa using hL_hd
      rcases List.exists_cons_of_ne_nil (l := xs')
          (by intro h; rw [hL_eq, h] at hL_one; simp at hL_one) with ⟨b', xs'', hxs'_eq⟩
      have hb' : b' = g := by rw [hL_eq, hxs'_eq] at hL_one; simpa using hL_one
      have hsb : Bs = ((g - 1) :: g :: xs''.takeWhile (· ≠ g - 1)) ::
          splitBlocks (g - 1) ((g :: xs'').dropWhile (· ≠ g - 1)) := by
        change splitBlocks (g - 1) L = _
        rw [show L = (g - 1) :: g :: xs'' by rw [hL_eq, hxs'_eq, hx', hb'], splitBlocks,
          List.takeWhile_cons]
        simp [show g ≠ g - 1 by omega]
      intro h; rw [hsb] at h
      have hB₀ : (g - 1) :: g :: xs''.takeWhile (· ≠ g - 1) = loop := by simpa using h
      have h1 := congrArg (·[1]?) hB₀
      have hloop1 : loop[1]? = some 0 := by simp [loop, show 0 < g - 1 by omega]
      rw [hloop1] at h1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      omega
    set Cs := Bs.filter (· != loop)
    set d := extractCounts loop Bs
    obtain ⟨hinter_eq, hd_len, hd_sum⟩ :=
      interleaveLoops_filter_extractCounts loop Bs (Or.inr hBs_hd)
    have hL_pairs : ∀ p ∈ cyclicPairs L, p.2 = p.1 + 1 ∨ p.1 = p.2 + (g - 1) := by
      intro p hp
      rw [cyclicPairs_ofFn hgn, List.mem_ofFn] at hp
      rcases hp with ⟨t, rfl⟩
      rcases hw_def t with hup | hdn
      · left; dsimp; omega
      · right; dsimp; omega
    have hL_jumps : ∀ r, (cyclicPairs L).countP (fun p ↦
        decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) = l.getD r 0 := by
      intro r
      rw [countP_cyclicPairs_ofFn hgn (fun t ↦ (w t).val) r]
      exact jumpSteps_filter_card_eq_getD hne hmin hjl r
    have hBs_dich : ∀ B ∈ Bs, B = loop ∨ (B ≠ loop ∧ ∀ y ∈ B, z + 1 ≤ y) := by
      intro B hB
      have hBb := hBs_blk B hB
      refine walk_block_dichotomy hg hz B hBb.1 hBb.2.1 hBb.2.2 ?_ ?_
      · intro p hp
        refine hL_pairs p ?_
        rw [← splitBlocks_flatten (g - 1) L]
        exact mem_cyclicPairs_of_mem_block hBs_ne
          (fun B' hB' ↦ ⟨(hBs_blk B' hB').1, (hBs_blk B' hB').2.1⟩) hB hp
      · intro p hp heq
        have hpL : p ∈ cyclicPairs L := by
          rw [← splitBlocks_flatten (g - 1) L]
          exact mem_cyclicPairs_of_mem_block hBs_ne
            (fun B' hB' ↦ ⟨(hBs_blk B' hB').1, (hBs_blk B' hB').2.1⟩) hB hp
        have hpos : 0 < (cyclicPairs L).countP (fun q ↦
            decide (q.1 = q.2 + (g - 1) ∧ q.2 = p.2)) :=
          List.countP_pos_iff.mpr ⟨p, hpL, by simp [heq]⟩
        rw [hL_jumps p.2, getD_cons_gaps] at hpos
        by_contra hbad
        push Not at hbad
        have hp2_ne : p.2 ≠ 0 := hbad.1
        have hp2_lt : p.2 < z + 1 := hbad.2
        simp [hp2_ne, hp2_lt] at hpos
    have hCs_ne_loop : ∀ C ∈ Cs, C ≠ loop := fun C hC ↦ by
      simp only [Cs, List.mem_filter, bne_iff_ne, ne_eq] at hC
      exact hC.2
    have hCs_bounds : ∀ C ∈ Cs, ∀ y ∈ C, z + 1 ≤ y := by
      intro C hC y hy
      have hCBs : C ∈ Bs := (List.mem_filter.mp hC).1
      rcases hBs_dich C hCBs with heq | ⟨_, hge⟩
      · exact (hCs_ne_loop C hC heq).elim
      · exact hge y hy
    have hCs_blk : ∀ C ∈ Cs, C ≠ [] ∧ C.head? = some (g - 1) ∧ ∀ y ∈ C.tail, y ≠ g - 1 :=
      fun C hC ↦ hBs_blk C (List.mem_filter.mp hC).1
    set L' := Cs.flatten
    have hL'_ge : ∀ y ∈ L', z + 1 ≤ y := by
      intro y hy
      rw [List.mem_flatten] at hy
      rcases hy with ⟨C, hC, hy⟩
      exact hCs_bounds C hC y hy
    have hinter_props :=
      interleaveLoops_props loop Cs d hCs_ne_loop hd_len
    rw [hinter_eq] at hinter_props
    have hpermL : L.Perm (L' ++ (List.replicate d.sum loop).flatten) := by
      rw [← splitBlocks_flatten (g - 1) L]
      simpa [L', List.map_id] using hinter_props.2.2 id
    have hpermP : (cyclicPairs L).Perm
        ((Cs.map fun C ↦ C.zip (C.tail ++ [g - 1])).flatten ++
          (List.replicate d.sum (cyclicPairs loop)).flatten) := by
      have hcf := cyclicPairs_flatten (g - 1) Bs hBs_ne
        (fun B hB ↦ ⟨(hBs_blk B hB).1, (hBs_blk B hB).2.1⟩)
      rw [splitBlocks_flatten] at hcf
      have h1 := hinter_props.2.2 (fun B ↦ B.zip (B.tail ++ [g - 1]))
      rw [← hcf, hloop_cp] at h1
      exact h1
    have hd_sum_eq : d.sum = l₀ := by
      have hcount0 := (hpermP.filter fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = 0)).length_eq
      simp only [← List.countP_eq_length_filter] at hcount0
      rw [List.countP_append, hL_jumps 0, getD_cons_gaps, countP_flatten_replicate, hloop_jumps 0]
        at hcount0
      have hCs_zero : ((Cs.map fun C ↦ C.zip (C.tail ++ [g - 1])).flatten).countP
          (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = 0)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        rw [List.mem_flatten] at hp
        rcases hp with ⟨P, hP, hp⟩
        rw [List.mem_map] at hP
        rcases hP with ⟨C, hC, rfl⟩
        have hp2 := (List.of_mem_zip hp).2
        simp only [List.mem_append, List.mem_singleton] at hp2
        have hne0 : p.2 ≠ 0 := by
          rcases hp2 with hy | heq
          · have hge := hCs_bounds C hC p.2 (List.mem_of_mem_tail hy)
            omega
          · rw [heq]; omega
        simp [hne0]
      simp only [↓reduceIte, hCs_zero, zero_add, mul_one] at hcount0
      exact hcount0.symm
    have hL_count_gm1 : L.count (g - 1) = S + l₀ := by
      rw [count_ofFn_eq_card_filter]
      have hsplit : (Finset.univ.filter fun t : Fin (g * n) ↦ (w t).val = g - 1) =
          (Finset.univ.filter fun t : Fin (g * n) ↦
            (w t).val = g - 1 ∧ (w (stepSucc t)).val = g) ∪
          ((jumpSteps g (g * n) (fun t ↦ (w t).val)).filter fun t ↦
            (w (stepSucc t)).val = 0) := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_jumpSteps_iff]
        constructor
        · intro ht
          rcases hw_def t with hup | hdn
          · left; exact ⟨ht, by omega⟩
          · right; exact ⟨hdn, by omega⟩
        · rintro (⟨ht, _⟩ | ⟨hdn, h0⟩) <;> [exact ht; omega]
      have hdisj : Disjoint
          (Finset.univ.filter fun t : Fin (g * n) ↦
            (w t).val = g - 1 ∧ (w (stepSucc t)).val = g)
          ((jumpSteps g (g * n) (fun t ↦ (w t).val)).filter fun t ↦
            (w (stepSucc t)).val = 0) := by
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter] at ht₁ ht₂
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, flow_conservation_vloop hg hgn hw_c]
      have hsum_S :
          (∑ r ∈ Finset.Ico 1 g, ((jumpSteps g (g * n) (fun t ↦ (w t).val)).filter
              fun t ↦ (w (stepSucc t)).val = r).card) = S := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact jumpSteps_filter_card_eq_getD hne hmin hjl r
      have hl0_eq :
          ((jumpSteps g (g * n) (fun t ↦ (w t).val)).filter fun t ↦
              (w (stepSucc t)).val = 0).card = l₀ := by
        rw [jumpSteps_filter_card_eq_getD hne hmin hjl 0, getD_cons_gaps]
        simp
      rw [hsum_S, hl0_eq]
    have hBs_len : Bs.length = Cs.length + Bs.count loop := by
      change Bs.length = (Bs.filter (· != loop)).length + Bs.count loop
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      clear hBs_hd hBs_dich hpermL hpermP hd_sum_eq hL_count_gm1
      induction Bs with
      | nil => simp
      | cons B Bs ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hB : B = loop
        · subst hB; simp [ih]; omega
        · simp [hB, ih]; omega
    have hCs_len : Cs.length = S := by
      have hcnt := length_splitBlocks_eq_count (g - 1) (Or.inr hL_hd)
      change Bs.length = L.count (g - 1) at hcnt
      have hloop_cnt : Bs.count loop = l₀ := hd_sum.symm.trans hd_sum_eq
      omega
    have hd_mem : d ∈ Combinatorics.weakCompositions S l₀ :=
      Combinatorics.mem_weakCompositions_iff.mpr ⟨hd_len.trans hCs_len, hd_sum_eq⟩
    have hCs_ne : Cs ≠ [] := by intro h; rw [h] at hCs_len; simp at hCs_len; omega
    have hL'_len : L'.length = g * n' := by
      have hlen := hpermL.length_eq
      rw [List.length_append, hL_len, hd_sum_eq, length_flatten_replicate, hloop_len] at hlen
      have hgn_eq : g * n = g * n' + l₀ * g := by dsimp [n]; ring
      omega
    have hL'_lt : ∀ y ∈ L', y < l'.length + (z + 1) + g - 1 := by
      intro y hy
      have hyL : y ∈ L := hpermL.mem_iff.mpr (List.mem_append_left _ hy)
      rw [List.mem_ofFn] at hyL
      rcases hyL with ⟨t, rfl⟩
      have hlt := (w t).isLt
      omega
    let w' : Fin (g * n') → Fin (l'.length + g - 1) := fun t ↦
      have ht_lt : t.val < L'.length := by omega
      ⟨L'[t.val]'ht_lt - (z + 1), by
        have hlt := hL'_lt _ (List.getElem_mem ht_lt)
        omega⟩
    have hL'_ofFn : (List.ofFn fun t : Fin (g * n') ↦ (w' t).val + (z + 1)) = L' := by
      apply List.ext_getElem (by simp [hL'_len])
      intro i hi _
      have hiL' : i < L'.length := by omega
      have hge := hL'_ge _ (List.getElem_mem hiL')
      simp [w']; omega
    have hL'_cp : cyclicPairs L' = (Cs.map fun C ↦ C.zip (C.tail ++ [g - 1])).flatten :=
      cyclicPairs_flatten (g - 1) Cs hCs_ne
        (fun C hC ↦ ⟨(hCs_blk C hC).1, (hCs_blk C hC).2.1⟩)
    have hw'_c : IsClosedWalk g (g * n') (fun t ↦ (w' t).val) := by
      rw [IsClosedWalk_def]
      intro t
      have ht_lt : t.val < L'.length := by omega
      have hst_lt : (stepSucc t).val < L'.length := by omega
      have hge1 := hL'_ge _ (List.getElem_mem ht_lt)
      have hge2 := hL'_ge _ (List.getElem_mem hst_lt)
      have hvt1 : (w' t).val + (z + 1) = L'[t.val]'ht_lt := by dsimp [w']; omega
      have hvt2 : (w' (stepSucc t)).val + (z + 1) = L'[(stepSucc t).val]'hst_lt := by
        dsimp [w']; omega
      have hp : (L'[t.val]'ht_lt, L'[(stepSucc t).val]'hst_lt) ∈ cyclicPairs L' := by
        rw [← hvt1, ← hvt2, ← hL'_ofFn, cyclicPairs_ofFn hgn']
        exact List.mem_ofFn.mpr ⟨t, rfl⟩
      have hpL : (L'[t.val]'ht_lt, L'[(stepSucc t).val]'hst_lt) ∈ cyclicPairs L := by
        rw [hpermP.mem_iff, List.mem_append, ← hL'_cp]
        exact Or.inl hp
      rcases hL_pairs _ hpL with hup | hdn
      · left; dsimp [w']; omega
      · right; dsimp [w']; omega
    have hw'_cnt : ∀ r, ((jumpSteps g (g * n') (fun t ↦ (w' t).val)).filter fun t ↦
        (w' (stepSucc t)).val = r).card = l'.getD r 0 := by
      intro r
      rw [← countP_cyclicPairs_ofFn hgn' (fun t ↦ (w' t).val) r]
      have hcp_eq : (cyclicPairs (List.ofFn fun t ↦ (w' t).val)).countP
          (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r)) =
          (cyclicPairs L').countP
            (fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r + (z + 1))) := by
        rw [cyclicPairs_ofFn hgn', List.ofFn_eq_map, List.countP_map]
        conv_rhs => rw [← hL'_ofFn, cyclicPairs_ofFn hgn', List.ofFn_eq_map, List.countP_map]
        congr 1; ext t
        simp only [Function.comp_apply, decide_eq_decide]
        have ht_lt : t.val < L'.length := by omega
        have hst_lt : (stepSucc t).val < L'.length := by omega
        have hge1 := hL'_ge _ (List.getElem_mem ht_lt)
        have hge2 := hL'_ge _ (List.getElem_mem hst_lt)
        have hvt1 : (w' t).val + (z + 1) = L'[t.val]'ht_lt := by dsimp [w']; omega
        have hvt2 : (w' (stepSucc t)).val + (z + 1) = L'[(stepSucc t).val]'hst_lt := by
          dsimp [w']; omega
        omega
      rw [hcp_eq]
      have hcount_r :=
        (hpermP.filter fun p ↦ decide (p.1 = p.2 + (g - 1) ∧ p.2 = r + (z + 1))).length_eq
      simp only [← List.countP_eq_length_filter] at hcount_r
      rw [List.countP_append, ← hL'_cp, countP_flatten_replicate, hloop_jumps (r + (z + 1)),
        hL_jumps (r + (z + 1)), getD_cons_gaps] at hcount_r
      have hne0 : r + (z + 1) ≠ 0 := by omega
      have hnotlt : ¬r + (z + 1) < z + 1 := by omega
      simp only [hne0, ↓reduceIte, hnotlt, mul_zero, add_zero, Nat.add_sub_cancel] at hcount_r
      exact hcount_r.symm
    obtain ⟨hne', hmin', hjl'⟩ :=
      exists_minJumpSite_zero_jumpList_eq hg hn' hw'_c hl' hw'_cnt
    have hw'0 : (w' ⟨0, hgn'⟩).val = g - 2 - z := by
      rcases List.exists_cons_of_ne_nil hCs_ne with ⟨C₀, Cs', hCseq⟩
      have hC₀_hd := (hCs_blk C₀ (hCseq ▸ by simp)).2.1
      rcases List.exists_cons_of_ne_nil (hCs_blk C₀ (hCseq ▸ by simp)).1 with ⟨y₀, ys₀, hC₀_eq⟩
      have hy₀ : y₀ = g - 1 := by rw [hC₀_eq] at hC₀_hd; simpa using hC₀_hd
      have hL'0 : L'[0]'(hL'_len.symm ▸ hgn') = g - 1 := by
        have h1 : L' = C₀ ++ Cs'.flatten := by simp [L', hCseq]
        have h2 : L'[0]? = some (g - 1) := by rw [h1, hC₀_eq, hy₀]; simp
        have h3 : L'[0]? = some (L'[0]'(hL'_len.symm ▸ hgn')) :=
          List.getElem?_eq_getElem (hL'_len.symm ▸ hgn')
        rw [h3] at h2; simpa using h2
      dsimp [w']; rw [hL'0]; omega
    have hw'_mem : w' ∈ W_prime :=
      Finset.mem_filter.mpr ⟨mem_canonWalks_iff.mpr ⟨hw'_c, hne', hmin', hjl'⟩, hw'0⟩
    have hp_mem : (w', d) ∈ W_prime ×ˢ Combinatorics.weakCompositions S l₀ :=
      Finset.mem_product.mpr ⟨hw'_mem, hd_mem⟩
    refine ⟨(w', d), hp_mem, ?_⟩
    have hsplit_L' : splitBlocks (g - 1) L' = Cs :=
      splitBlocks_flatten_of_blocks (g - 1) Cs hCs_blk
    have hfwd_eq : fwdList (w', d) = L := by
      dsimp only [fwdList]
      rw [hL'_ofFn, hsplit_L', hinter_eq, splitBlocks_flatten]
    have hchosen := (hfwdList_ok (w', d) hp_mem).choose_spec.2.trans hfwd_eq
    funext t; apply Fin.ext
    have ht := congrArg (·[t.val]?) hchosen
    simp only [L, List.getElem?_ofFn, t.isLt, ↓reduceDIte, Option.some.injEq] at ht
    exact ht

private theorem exists_cons_gaps_of_mem_gCompositions {g n : ℕ} (hn : 1 ≤ n)
    {l : List ℕ} (hl : l ∈ gCompositions g n) (hne_single : l ≠ [n]) :
    ∃ l₀ z l' n', 1 ≤ l₀ ∧ z < g - 1 ∧ 1 ≤ n' ∧ n = l₀ + n' ∧
      l' ∈ gCompositions g n' ∧ l = l₀ :: (List.replicate z 0 ++ l') := by
  rw [gCompositions_of_pos g hn, Finset.mem_biUnion] at hl
  rcases hl with ⟨K, hK, hlK⟩
  rw [Combinatorics.mem_posCompositions_iff] at hK
  rcases hK with ⟨hK_pos, hK_sum⟩
  cases K with
  | nil => simp at hK_sum; omega
  | cons l₀ tail =>
    cases tail with
    | nil =>
      simp only [insertGaps_singleton, Finset.mem_singleton] at hlK
      simp only [List.sum_cons, List.sum_nil, add_zero] at hK_sum
      exact (hne_single (hlK.trans (by rw [hK_sum]))).elim
    | cons b rest =>
      simp only [insertGaps_cons_cons, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image] at hlK
      rcases hlK with ⟨z, hz, l', hl', rfl⟩
      have hl₀ : 1 ≤ l₀ := hK_pos l₀ (by simp)
      have hb : 1 ≤ b := hK_pos b (by simp)
      let n' := (b :: rest).sum
      have hn' : 1 ≤ n' := by dsimp [n']; omega
      have hsum : n = l₀ + n' := by simpa [n'] using hK_sum.symm
      have hl'_mem : l' ∈ gCompositions g n' := by
        rw [gCompositions_of_pos g hn', Finset.mem_biUnion]
        refine ⟨b :: rest, Combinatorics.mem_posCompositions_iff.mpr
          ⟨fun x hx ↦ hK_pos x (by simp [hx]), rfl⟩, hl'⟩
      exact ⟨l₀, z, l', n', hl₀, hz, hn', hsum, hl'_mem, rfl⟩

private theorem card_canonWalks_shift_W_plus {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (l : List ℕ) :
    let S := ∑ r ∈ Finset.Ico 1 g, l.getD r 0
    have hgn : 1 ≤ g * n := by nlinarith
    have hgn2 : 2 ≤ g * n := by nlinarith
    S * (canonWalks g n l).card =
      (g * n) * ((canonWalks g n l).filter fun w ↦
        (w ⟨0, hgn⟩).val = g - 1 ∧ (w ⟨1, hgn2⟩).val = g).card := by
  intro S hgn hgn2
  let P : (Fin (g * n) → Fin (l.length + g - 1)) → Prop := fun w ↦ w ∈ canonWalks g n l
  let Q : (Fin (g * n) → Fin (l.length + g - 1)) → Prop := fun w ↦
    (w ⟨0, hgn⟩).val = g - 1 ∧ (w ⟨1, hgn2⟩).val = g
  have hP : ∀ c w, P w → P (fun t ↦ w (shiftIdx c t)) := fun c w hw ↦
    mem_canonWalks_iff.mpr (canonWalks_shift_invariant hg hn l c w (mem_canonWalks_iff.mp hw))
  have hQ : ∀ w, P w →
      (Finset.univ.filter fun c : Fin (g * n) ↦ Q (fun t ↦ w (shiftIdx c t))).card = S := by
    intro w hw
    obtain ⟨hw_c, hne, hmin, hjl⟩ := mem_canonWalks_iff.mp hw
    have hsh0 : ∀ c : Fin (g * n), shiftIdx c ⟨0, hgn⟩ = c := fun c ↦ by
      apply Fin.ext; simp [Nat.mod_eq_of_lt c.isLt]
    have hsh1 : ∀ c : Fin (g * n), shiftIdx c ⟨1, hgn2⟩ = stepSucc c := fun c ↦ by
      apply Fin.ext; simp [add_comm]
    have hfilt : (Finset.univ.filter fun c : Fin (g * n) ↦ Q (fun t ↦ w (shiftIdx c t))) =
        Finset.univ.filter fun c : Fin (g * n) ↦
          (w c).val = g - 1 ∧ (w (stepSucc c)).val = g := by
      ext c; simp [Q, hsh0 c, hsh1 c]
    rw [hfilt, flow_conservation_vloop hg hgn hw_c]
    exact Finset.sum_congr rfl fun r _ ↦ jumpSteps_filter_card_eq_getD hne hmin hjl r
  have hdc := cyclic_shift_double_count (L := g * n) S P Q hP hQ
  have hsetP : (Finset.univ.filter P) = canonWalks g n l := by ext w; simp [P]
  have hsetPQ : (Finset.univ.filter fun w ↦ P w ∧ Q w) =
      (canonWalks g n l).filter fun w ↦ (w ⟨0, hgn⟩).val = g - 1 ∧ (w ⟨1, hgn2⟩).val = g := by
    ext w; simp [P, Q, and_assoc]
  rwa [hsetP, hsetPQ] at hdc

private theorem card_canonWalks_shift_W_prime {g n' z : ℕ} (hg : 2 ≤ g) (hn' : 1 ≤ n')
    (hz : z < g - 1) (l' : List ℕ) :
    let S := ∑ r ∈ Finset.range (g - 1 - z), l'.getD r 0
    have hgn' : 1 ≤ g * n' := by nlinarith
    S * (canonWalks g n' l').card =
      (g * n') * ((canonWalks g n' l').filter fun w' ↦ (w' ⟨0, hgn'⟩).val = g - 2 - z).card := by
  intro S hgn'
  let P : (Fin (g * n') → Fin (l'.length + g - 1)) → Prop := fun w' ↦ w' ∈ canonWalks g n' l'
  let Q : (Fin (g * n') → Fin (l'.length + g - 1)) → Prop := fun w' ↦
    (w' ⟨0, hgn'⟩).val = g - 2 - z
  have hP : ∀ c w', P w' → P (fun t ↦ w' (shiftIdx c t)) := fun c w' hw' ↦
    mem_canonWalks_iff.mpr (canonWalks_shift_invariant hg hn' l' c w' (mem_canonWalks_iff.mp hw'))
  have hQ : ∀ w', P w' →
      (Finset.univ.filter fun c : Fin (g * n') ↦ Q (fun t ↦ w' (shiftIdx c t))).card = S := by
    intro w' hw'
    obtain ⟨hw'_c, hne', hmin', hjl'⟩ := mem_canonWalks_iff.mp hw'
    have hsh0 : ∀ c : Fin (g * n'), shiftIdx c ⟨0, hgn'⟩ = c := fun c ↦ by
      apply Fin.ext; simp [Nat.mod_eq_of_lt c.isLt]
    have hfilt : (Finset.univ.filter fun c : Fin (g * n') ↦ Q (fun t ↦ w' (shiftIdx c t))) =
        Finset.univ.filter fun c : Fin (g * n') ↦ (w' c).val = g - 2 - z := by
      ext c; simp [Q, hsh0 c]
    rw [hfilt, flow_conservation_lt hg hgn' hw'_c (g - 2 - z) (by omega),
      show g - 2 - z + 1 = g - 1 - z by omega]
    exact Finset.sum_congr rfl fun r _ ↦ jumpSteps_filter_card_eq_getD hne' hmin' hjl' r
  have hdc := cyclic_shift_double_count (L := g * n') S P Q hP hQ
  have hsetP : (Finset.univ.filter P) = canonWalks g n' l' := by ext w'; simp [P]
  have hsetPQ : (Finset.univ.filter fun w' ↦ P w' ∧ Q w') =
      (canonWalks g n' l').filter fun w' ↦ (w' ⟨0, hgn'⟩).val = g - 2 - z := by
    ext w'; simp [P, Q, and_assoc]
  rwa [hsetP, hsetPQ] at hdc

/-- **Exact canonical walk count**: for `g ≥ 2`, `n ≥ 1`, and any `g`-composition `l` of `n`,
`#(canonWalks g n l) = g * n * clusterCoeffC g l`. -/
theorem card_canonWalks_eq {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {l : List ℕ} (hl : l ∈ gCompositions g n) :
    ((canonWalks g n l).card : ℚ) = (g : ℚ) * n * clusterCoeffC g l := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hs : l = [n]
    · subst hs
      rw [card_canonWalks_singleton hg hn, clusterCoeffC_single hg hn]
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    · obtain ⟨l₀, z, l', n', hl₀, hz, hn', hsum, hl'_mem, rfl⟩ :=
        exists_cons_gaps_of_mem_gCompositions hn hl hs
      have hn'_lt : n' < n := by omega
      have ih' := ih n' hn'_lt hn' hl'_mem
      clear ih
      subst hsum
      have hl'_comp : IsGComposition g n' l' := (mem_gCompositions_iff hg hn').mp hl'_mem
      let S := ∑ r ∈ Finset.Ico 1 g, (l₀ :: (List.replicate z 0 ++ l')).getD r 0
      have hS_eq : S = ∑ r ∈ Finset.range (g - 1 - z), l'.getD r 0 := sum_Ico_cons_gaps hz l'
      have htele := clusterCoeffC_insertGaps_cons hg hl₀ hz hl'_comp
      dsimp only at htele
      change 1 ≤ S ∧ _ at htele
      have hS_pos : 1 ≤ S := htele.1
      have hS_ne : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hgn'_ne : ((g * n' : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hsh_plus := card_canonWalks_shift_W_plus hg hn (l₀ :: (List.replicate z 0 ++ l'))
      have hsh_prime := card_canonWalks_shift_W_prime hg hn' hz l'
      have hW_plus := card_W_plus_eq hg hn' hl₀ hz hl'_comp
      rw [← hS_eq] at hsh_prime
      dsimp only at hsh_plus hsh_prime hW_plus
      have hsh_plusQ :
          (S : ℚ) * ((canonWalks g (l₀ + n') (l₀ :: (List.replicate z 0 ++ l'))).card : ℚ) =
            ((g * (l₀ + n') : ℕ) : ℚ) *
              (((canonWalks g (l₀ + n') (l₀ :: (List.replicate z 0 ++ l'))).filter fun w ↦
                (w ⟨0, by nlinarith⟩).val = g - 1 ∧
                (w ⟨1, by nlinarith⟩).val = g).card : ℚ) := by
        exact_mod_cast hsh_plus
      have hsh_primeQ :
          (S : ℚ) * ((canonWalks g n' l').card : ℚ) =
            ((g * n' : ℕ) : ℚ) *
              (((canonWalks g n' l').filter fun w' ↦
                (w' ⟨0, by nlinarith⟩).val = g - 2 - z).card : ℚ) := by
        exact_mod_cast hsh_prime
      have hW_plusQ :
          (((canonWalks g (l₀ + n') (l₀ :: (List.replicate z 0 ++ l'))).filter fun w ↦
              (w ⟨0, by nlinarith⟩).val = g - 1 ∧ (w ⟨1, by nlinarith⟩).val = g).card : ℚ) =
            (((canonWalks g n' l').filter fun w' ↦
              (w' ⟨0, by nlinarith⟩).val = g - 2 - z).card : ℚ) *
              (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) := by
        rw [← card_weakCompositions hS_pos]
        exact_mod_cast hW_plus
      have hW_prime_val :
          (((canonWalks g n' l').filter fun w' ↦
              (w' ⟨0, by nlinarith⟩).val = g - 2 - z).card : ℚ) =
            (S : ℚ) * clusterCoeffC g l' := by
        rw [ih'] at hsh_primeQ
        have heq : ((g * n' : ℕ) : ℚ) * (((canonWalks g n' l').filter fun w' ↦
              (w' ⟨0, by nlinarith⟩).val = g - 2 - z).card : ℚ) =
            ((g * n' : ℕ) : ℚ) * ((S : ℚ) * clusterCoeffC g l') := by
          rw [← hsh_primeQ]; push_cast; ring
        exact mul_left_cancel₀ hgn'_ne heq
      rw [hW_plusQ, hW_prime_val] at hsh_plusQ
      have hc_eq : clusterCoeffC g (l₀ :: (List.replicate z 0 ++ l')) =
          (((S + l₀ - 1).choose l₀ : ℕ) : ℚ) * clusterCoeffC g l' := htele.2
      have hprod :
          (S : ℚ) * ((canonWalks g (l₀ + n') (l₀ :: (List.replicate z 0 ++ l'))).card : ℚ) =
            (S : ℚ) * ((g : ℚ) * ((l₀ + n' : ℕ) : ℚ) *
              clusterCoeffC g (l₀ :: (List.replicate z 0 ++ l'))) := by
        rw [hsh_plusQ, hc_eq]; push_cast; ring
      exact mul_left_cancel₀ hS_ne hprod

/-! ### Main cluster-coefficient formulas (`` and ``) -/

/-- **General `g`-exclusion cluster coefficient theorem (``,
`OuvryPolychronakos.tex:451-458`)**: for `g ≥ 2`, `n ≥ 1`, any `q : ℕ`, and any spectral
function `s : ℕ → A` over a commutative `ℚ`-algebra `A`,
`b(n) = ∑_{l ∈ gCompositions g n} c_g(l) ∑_{k=1}^{q-j+1} ∏_{r=0}^{j-1} s_{k+r}^{l_r}`. -/
theorem clusterCoeffB_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (s : ℕ → A) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffB g s q n =
      ∑ l ∈ gCompositions g n,
        algebraMap ℚ A (clusterCoeffC g l) *
          ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
            ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  have htr1 := trace_openExclusionMatrix_pow hg s q hn
  have htr2 := trace_openExclusionMatrix_eq_sum_canonWalks (q := q) hg hn s
  have hwalk :
      (∑ l ∈ gCompositions g n, ((canonWalks g n l).card : A) *
          ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
            ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)) =
        ((g * n : ℕ) : A) *
          ∑ l ∈ gCompositions g n,
            algebraMap ℚ A (clusterCoeffC g l) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hc := card_canonWalks_eq hg hn hl
    have hmap := congrArg (algebraMap ℚ A) hc
    simp only [map_natCast, map_mul] at hmap
    rw [hmap, ← Nat.cast_mul, mul_assoc]
  rw [htr1, hwalk] at htr2
  have hgn0 : ((g * n : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hinv : algebraMap ℚ A (((g * n : ℕ) : ℚ)⁻¹) * ((g * n : ℕ) : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ hgn0, map_one]
  let c := algebraMap ℚ A (((g * n : ℕ) : ℚ)⁻¹)
  have hscale := congrArg (c * ·) htr2
  calc
    clusterCoeffB g s q n
        = (algebraMap ℚ A (((g * n : ℕ) : ℚ)⁻¹) * ((g * n : ℕ) : A)) *
            clusterCoeffB g s q n := by
          rw [hinv, one_mul]
    _ = c * (((g * n : ℕ) : A) * clusterCoeffB g s q n) := by
          dsimp [c]; ring
    _ = c * (((g * n : ℕ) : A) * ∑ l ∈ gCompositions g n,
          algebraMap ℚ A (clusterCoeffC g l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)) := hscale
    _ = (algebraMap ℚ A (((g * n : ℕ) : ℚ)⁻¹) * ((g * n : ℕ) : A)) *
          ∑ l ∈ gCompositions g n, algebraMap ℚ A (clusterCoeffC g l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by dsimp [c]; ring
    _ = _ := by rw [hinv, one_mul]

/-- **`g = 2` cluster coefficient theorem (``, `OuvryPolychronakos.tex:330-334`)**:
specialization of `clusterCoeffB_eq` to `g = 2` summed over `Combinatorics.posCompositions n`. -/
theorem clusterCoeffB_two {A : Type*} [CommRing A] [Algebra ℚ A]
    (s : ℕ → A) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffB 2 s q n =
      ∑ l ∈ Combinatorics.posCompositions n,
        algebraMap ℚ A (clusterCoeffC 2 l) *
          ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
            ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  rw [clusterCoeffB_eq (by omega) s q hn, gCompositions_two_eq_posCompositions n hn]

/-- Explicit binomial-ratio product form of `clusterCoeffC 2 l` for
`l ∈ Combinatorics.posCompositions n` (`l = [n]` gives `n⁻¹`; `l.length ≥ 2` matches
`OuvryPolychronakos.tex:333`). -/
theorem clusterCoeffC_two_of_mem_posCompositions {n : ℕ} (hn : 1 ≤ n) {l : List ℕ}
    (hl : l ∈ Combinatorics.posCompositions n) :
    clusterCoeffC 2 l =
      if l.length = 1 then (n : ℚ)⁻¹
      else
        ((((l.getD 0 0 + l.getD 1 0).choose (l.getD 0 0) : ℕ) : ℚ) /
            ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ)) *
          ∏ i ∈ Finset.Ico 1 (l.length - 1),
            ((l.getD i 0 : ℚ) *
              (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
                ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ)) := by
  rw [Combinatorics.mem_posCompositions_iff] at hl
  rcases hl with ⟨hpos, hsum⟩
  have hne : l ≠ [] := by rintro rfl; simp at hsum; omega
  have hlen1 : 1 ≤ l.length := List.length_pos_of_ne_nil hne
  by_cases h1 : l.length = 1
  · rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    simp only [List.sum_singleton] at hsum
    subst hsum
    simp [clusterCoeffC_two_single hn]
  · simp only [h1, ↓reduceIte]
    exact clusterCoeffC_two_eq hpos (by omega)

/-- Explicit binomial-ratio product version of ``
(`OuvryPolychronakos.tex:330-334`). -/
theorem clusterCoeffB_two_product {A : Type*} [CommRing A] [Algebra ℚ A]
    (s : ℕ → A) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffB 2 s q n =
      ∑ l ∈ Combinatorics.posCompositions n,
        algebraMap ℚ A
          (if l.length = 1 then (n : ℚ)⁻¹
          else
            ((((l.getD 0 0 + l.getD 1 0).choose (l.getD 0 0) : ℕ) : ℚ) /
                ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ)) *
              ∏ i ∈ Finset.Ico 1 (l.length - 1),
                ((l.getD i 0 : ℚ) *
                  (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
                    ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ))) *
          ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
            ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  rw [clusterCoeffB_two s q hn]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [clusterCoeffC_two_of_mem_posCompositions hn hl]

end Papers.arxiv_2110_09394
