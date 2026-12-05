module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Rajit Datta, Utsab
   Ghosal, Partha Mukhopadhyay, "Monotone Complexity of Spanning Tree Polynomial Re-visited",
   arXiv:2109.06941, https://arxiv.org/abs/2109.06941. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2109_06941.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06941.MonotoneStructure

/-!
# Spanning Tree Communication Problem and Gadget Reduction from Inner Product

This module formalizes Problem 5.1, Remarks 5.1–5.3, Section 5.1 (`gadget reduction`), Claim 5.1
(`gadget-claim`), Lemma 5.1 (`lem:fixed-dist`), and the universal distribution definition
(`Section 5.2`, `Definition 5.1`) of `arXiv:2109.06941`:

- **Problem 5.1 & Remarks 5.1–5.2**: The spanning tree communication function `commSpanningTree`
  (`g_P`) and its characterization via `IsSpanningTreeMap hn ⊤`.
- **Section 5.1 & Claim 5.1 (`gadget-claim`)**: The rectangular gadget reduction `G_{x,y}`
  (`gadgetV1`, `gadgetParent`) from inner product modulo 2 (`IP_n`) to `commSpanningTree` on
  `4n + 3` vertices (`gadget_isSpanningTree_iff_dotProduct`) and **Lemma 5.1 (`lem:fixed-dist`)**
  (`exists_fixed_partition_dist_low_discrepancy`).
- **Section 5.2 & Remark 5.3**: The embedded gadget map `embedGadget`, universal distribution
  `universalDist`, sub-gadget honouring (`HonoursSubgadget`, `goodSubgadgets`), and factorization
  on honoured sub-gadgets (`good_perm_factorizes`).

## Main definitions

- `Papers.arxiv_2109_06941.commSpanningTree`
- `Papers.arxiv_2109_06941.gadgetV1`
- `Papers.arxiv_2109_06941.gadgetParent`
- `Papers.arxiv_2109_06941.embedGadget`
- `Papers.arxiv_2109_06941.universalDist`
- `Papers.arxiv_2109_06941.HonoursSubgadget`
- `Papers.arxiv_2109_06941.goodSubgadgets`

## Main results

- `Papers.arxiv_2109_06941.commSpanningTree_eq_true_iff`
- `Papers.arxiv_2109_06941.gadget_isSpanningTree_iff_dotProduct`
- `Papers.arxiv_2109_06941.exists_fixed_partition_dist_low_discrepancy`
- `Papers.arxiv_2109_06941.isSpanningTreeMap_embedGadget_iff`
- `Papers.arxiv_2109_06941.good_perm_factorizes`
-/

public section

namespace Papers.arxiv_2109_06941

open Finset Cslib.Communication

/-! ### 1. Problem 5.1 and General Discrepancy Pushforward -/

/-- **Problem 5.1**: The Boolean communication function `g_P` for the spanning tree problem on
`n` vertices (`0` = root, `Fin (n - 1)` = non-root vertices) under partition `(A, Aᶜ)`. -/
noncomputable def commSpanningTree {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1)))
    (τ : {i : Fin (n - 1) // i ∈ A} → Fin n)
    (θ : {i : Fin (n - 1) // i ∉ A} → Fin n) : Bool :=
  commFunc (completeSpanningTreePoly hn) A τ θ

/-- **Remarks 5.1 & 5.2**: `commSpanningTree hn A τ θ = true` iff `combineMaps A τ θ` defines a
directed spanning tree of `K_n` rooted at `0`. -/
theorem commSpanningTree_eq_true_iff {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1)))
    (τ : {i : Fin (n - 1) // i ∈ A} → Fin n)
    (θ : {i : Fin (n - 1) // i ∉ A} → Fin n) :
    commSpanningTree hn A τ θ = true ↔ IsSpanningTreeMap hn ⊤ (combineMaps A τ θ) := by
  unfold commSpanningTree
  rw [commFunc_eq_true_iff, completeSpanningTreePoly_eq]
  constructor
  · intro h1
    by_contra hnot
    rw [coeff_spanningTreePoly_of_not_isSpanningTreeMap hn ⊤ hnot] at h1
    norm_num at h1
  · intro htree
    exact coeff_spanningTreePoly_of_isSpanningTreeMap hn ⊤ htree

/-- `commSpanningTree hn A` coincides with `commFunc (completeSpanningTreePoly hn) A`. -/
theorem commSpanningTree_eq_commFunc {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    commSpanningTree hn A = commFunc (completeSpanningTreePoly hn) A := by
  rfl

section DiscrepancyPushforward

/-- Pushing a distribution forward through a product map `Prod.map fA fB` cannot increase
discrepancy when `g (fA x') (fB y')` equals `g' x' y'` up to a fixed sign flip `flip : Bool`. -/
private theorem discrepancy_map_prod_le {X Y X' Y' : Type*}
    [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (μ : PMF (X' × Y')) (fA : X' → X) (fB : Y' → Y)
    (g : X → Y → Bool) (g' : X' → Y' → Bool) (flip : Bool)
    (hcompat : ∀ x' y', g (fA x') (fB y') = xor flip (g' x' y')) :
    discrepancy (μ.map (Prod.map fA fB)) g ≤ discrepancy μ g' := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  cases nonempty_fintype X'
  cases nonempty_fintype Y'
  obtain ⟨RA, RB, hRA⟩ := exists_abs_sum_eq_discrepancy (μ.map (Prod.map fA fB)) g
  rw [← hRA]
  let RA' : Finset X' := Finset.univ.filter fun x' ↦ fA x' ∈ RA
  let RB' : Finset Y' := Finset.univ.filter fun y' ↦ fB y' ∈ RB
  have hsign : ∀ b : Bool, Cslib.BitString.signVal (xor flip b) =
      Cslib.BitString.signVal flip * Cslib.BitString.signVal b := fun b ↦ by
    cases flip <;> cases b <;> norm_num [Cslib.BitString.signVal]
  have hsum_eq : ∑ a ∈ RA, ∑ b ∈ RB,
        ((μ.map (Prod.map fA fB)) (a, b)).toReal * Cslib.BitString.signVal (g a b) =
      Cslib.BitString.signVal flip *
        ∑ x' ∈ RA', ∑ y' ∈ RB', (μ (x', y')).toReal * Cslib.BitString.signVal (g' x' y') := by
    have hmap_apply : ∀ a b, ((μ.map (Prod.map fA fB)) (a, b)).toReal =
        ∑ p ∈ Finset.univ.filter (fun p : X' × Y' ↦ fA p.1 = a ∧ fB p.2 = b),
          (μ p).toReal := by
      intro a b
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun p _ ↦ by
        split_ifs
        · exact μ.apply_ne_top p
        · exact ENNReal.zero_ne_top)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : (a, b) = Prod.map fA fB p ↔ fA p.1 = a ∧ fB p.2 = b := by
        simp [Prod.map, eq_comm]
      by_cases h : fA p.1 = a ∧ fB p.2 = b
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, ENNReal.toReal_zero]
    simp_rw [hmap_apply, Finset.sum_mul]
    rw [← Finset.sum_product']
    have hlhs : ∑ p ∈ RA ×ˢ RB,
          ∑ q ∈ Finset.univ.filter (fun q : X' × Y' ↦ fA q.1 = p.1 ∧ fB q.2 = p.2),
            (μ q).toReal * Cslib.BitString.signVal (g p.1 p.2) =
        ∑ q ∈ RA' ×ˢ RB', (μ q).toReal * Cslib.BitString.signVal (g (fA q.1) (fB q.2)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := RA' ×ˢ RB') (t := RA ×ˢ RB)
        (g := Prod.map fA fB)
        (f := fun q : X' × Y' ↦ (μ q).toReal * Cslib.BitString.signVal (g (fA q.1) (fB q.2)))
        (fun q hq ↦ by
          simp only [Finset.mem_product, RA', RB', Finset.mem_filter, Finset.mem_univ, true_and]
            at hq ⊢
          exact hq)
      rw [← hfib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hfilt : (RA' ×ˢ RB').filter (fun q ↦ Prod.map fA fB q = p) =
          Finset.univ.filter (fun q : X' × Y' ↦ fA q.1 = p.1 ∧ fB q.2 = p.2) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_product, RA', RB', Finset.mem_univ, true_and,
          Prod.map, Prod.ext_iff]
        constructor
        · exact fun h ↦ h.2
        · rintro ⟨h1, h2⟩
          rw [Finset.mem_product] at hp
          exact ⟨⟨h1.symm ▸ hp.1, h2.symm ▸ hp.2⟩, h1, h2⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
      rw [h1, h2]
    rw [hlhs, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [hcompat x' y', hsign]
    ring
  rw [hsum_eq, abs_mul, Cslib.BitString.abs_signVal, one_mul]
  exact abs_sum_le_discrepancy μ g' RA' RB'

end DiscrepancyPushforward

/-! ### 2. The Gadget Reduction `G_{x,y}` (Section 5.1, Claim 5.1, Lemma 5.1) -/

section GadgetReduction

/-- Alice's vertex set `V₁` in the `4n + 2` non-root gadget vertices: `a_{i,1}, a_{i,2}` for
`0 ≤ i < n` and `a_{n+1, 1}` (at index `4n`). -/
def gadgetV1 (n : ℕ) : Finset (Fin (4 * n + 2)) :=
  Finset.univ.filter fun k : Fin (4 * n + 2) ↦ (k.val < 4 * n ∧ k.val % 4 < 2) ∨ k.val = 4 * n

/-- `gadgetV1 n` has cardinality `2 * n + 1` (perfectly balanced). -/
theorem card_gadgetV1 (n : ℕ) : (gadgetV1 n).card = 2 * n + 1 := by
  let f : Fin (2 * n + 1) → Fin (4 * n + 2) := fun t ↦
    if h : t.val < 2 * n then ⟨4 * (t.val / 2) + t.val % 2, by omega⟩ else ⟨4 * n, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [f] at hval
    split_ifs at hval with ha hb hb <;> (simp only at hval; exact Fin.ext (by omega))
  have himg : gadgetV1 n = Finset.univ.image f := by
    ext k
    simp only [gadgetV1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (⟨hlt, hmod⟩ | heq)
      · refine ⟨⟨2 * (k.val / 4) + k.val % 4, by omega⟩, ?_⟩
        apply Fin.ext
        have hlt2 : 2 * (k.val / 4) + k.val % 4 < 2 * n := by omega
        simp [f, hlt2]
        omega
      · refine ⟨⟨2 * n, by omega⟩, ?_⟩
        apply Fin.ext
        simp [f, heq]
    · rintro ⟨t, rfl⟩
      dsimp [f]
      split_ifs with ht
      · left; simp only; constructor <;> omega
      · right; rfl
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- Top port vertex `a_{i+1, 1}` (`i < n`) or `a_{n+1, 1}` (`i = n`) in `Fin (4 * n + 3)`. -/
private def topPort (n : ℕ) (i : Fin (n + 1)) : Fin (4 * n + 3) :=
  if h : i.val < n then ⟨4 * i.val + 1, by omega⟩ else ⟨4 * n + 1, by omega⟩

/-- Bottom port vertex `a_{i+1, 2}` (`i < n`) or `b_{n+1, 1}` (`i = n`) in `Fin (4 * n + 3)`. -/
private def botPort (n : ℕ) (i : Fin (n + 1)) : Fin (4 * n + 3) :=
  if h : i.val < n then ⟨4 * i.val + 2, by omega⟩ else ⟨4 * n + 2, by omega⟩

/-- Port selector: `false ↦ topPort`, `true ↦ botPort`. -/
private def stagePort (n : ℕ) (i : Fin (n + 1)) (s : Bool) : Fin (4 * n + 3) :=
  if s then botPort n i else topPort n i

/-- The parent map of the gadget graph `G_{x,y}` on `Fin (4 * n + 3)` vertices (`0` = root).
Non-root vertex `k + 1` (`k : Fin (4 * n + 2)`) is mapped according to Section 5.1 and Figure 1. -/
def gadgetParent (n : ℕ) (x y : Cslib.BitString n) (k : Fin (4 * n + 2)) : Fin (4 * n + 3) :=
  if h : k.val < 4 * n then
    let i : Fin n := ⟨k.val / 4, by omega⟩
    let nextStage : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    match k.val % 4 with
    | 0 => if x i then ⟨4 * i.val + 3, by omega⟩ else topPort n nextStage
    | 1 => if x i then ⟨4 * i.val + 4, by omega⟩ else botPort n nextStage
    | 2 => if y i then botPort n nextStage else topPort n nextStage
    | _ => if y i then topPort n nextStage else botPort n nextStage
  else if k.val = 4 * n then
    topPort n ⟨0, Nat.succ_pos n⟩
  else
    ⟨0, by omega⟩

/-- On Alice's vertices (`k ∈ gadgetV1 n`), `gadgetParent n x y k` is independent of `y`. -/
theorem gadgetParent_eq_of_mem_V1 {n : ℕ} (x y₁ y₂ : Cslib.BitString n) {k : Fin (4 * n + 2)}
    (hk : k ∈ gadgetV1 n) : gadgetParent n x y₁ k = gadgetParent n x y₂ k := by
  simp only [gadgetV1, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  unfold gadgetParent
  rcases hk with ⟨hlt, hmod⟩ | heq
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    have hcases : k.val % 4 = 0 ∨ k.val % 4 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hnot : ¬ k.val < 4 * n := by omega
    rw [dite_eq_right hnot, dite_eq_right hnot]

/-- On Bob's vertices (`k ∉ gadgetV1 n`), `gadgetParent n x y k` is independent of `x`. -/
theorem gadgetParent_eq_of_notMem_V1 {n : ℕ} (x₁ x₂ y : Cslib.BitString n) {k : Fin (4 * n + 2)}
    (hk : k ∉ gadgetV1 n) : gadgetParent n x₁ y k = gadgetParent n x₂ y k := by
  simp only [gadgetV1, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt] at hk
  unfold gadgetParent
  by_cases hlt : k.val < 4 * n
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    have hge2 : 2 ≤ k.val % 4 := hk.1 hlt
    have hlt4 : k.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have hcases : k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases hcases with h2 | h3
    · simp [h2]
    · simp [h3]
  · rw [dite_eq_right hlt, dite_eq_right hlt]

/-- One-stage transition along `parentOfMap` in `G_{x,y}`: from `stagePort n i s`, iterating
`parentOfMap` reaches `stagePort n (i + 1) (s + x i * y i)` in `1` or `2` steps without visiting
the root `0`. -/
private theorem gadget_stage_step {n : ℕ} (x y : Cslib.BitString n) (i : Fin n) (s : Bool) :
    let p := parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y)
    ∃ t : ℕ, 1 ≤ t ∧
      p^[t] (stagePort n ⟨i.val, by omega⟩ s) =
        stagePort n ⟨i.val + 1, by omega⟩ (s + x i * y i) ∧
      ∀ j < t, p^[j] (stagePort n ⟨i.val, by omega⟩ s) ≠ ⟨0, by omega⟩ := by
  intro p
  have hbool : ∀ a b c : Bool, a + b * c = xor a (b && c) := by decide
  have hp_a1 : p ⟨4 * i.val + 1, by omega⟩ =
      if x i then ⟨4 * i.val + 3, by omega⟩ else topPort n ⟨i.val + 1, by omega⟩ := by
    change parentOfMap _ _ ⟨(⟨4 * i.val, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    unfold gadgetParent
    have hlt : 4 * i.val < 4 * n := by omega
    rw [dite_eq_left hlt]
    have hdiv : 4 * i.val / 4 = i.val := by omega
    have hmod : 4 * i.val % 4 = 0 := by omega
    simp [hmod, hdiv]
  have hp_a2 : p ⟨4 * i.val + 2, by omega⟩ =
      if x i then ⟨4 * i.val + 4, by omega⟩ else botPort n ⟨i.val + 1, by omega⟩ := by
    change parentOfMap _ _ ⟨(⟨4 * i.val + 1, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    unfold gadgetParent
    have hlt : 4 * i.val + 1 < 4 * n := by omega
    rw [dite_eq_left hlt]
    have hdiv : (4 * i.val + 1) / 4 = i.val := by omega
    have hmod : (4 * i.val + 1) % 4 = 1 := by omega
    simp [hmod, hdiv]
  have hp_b1 : p ⟨4 * i.val + 3, by omega⟩ =
      if y i then botPort n ⟨i.val + 1, by omega⟩ else topPort n ⟨i.val + 1, by omega⟩ := by
    change parentOfMap _ _ ⟨(⟨4 * i.val + 2, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    unfold gadgetParent
    have hlt : 4 * i.val + 2 < 4 * n := by omega
    rw [dite_eq_left hlt]
    have hdiv : (4 * i.val + 2) / 4 = i.val := by omega
    have hmod : (4 * i.val + 2) % 4 = 2 := by omega
    simp [hmod, hdiv]
  have hp_b2 : p ⟨4 * i.val + 4, by omega⟩ =
      if y i then topPort n ⟨i.val + 1, by omega⟩ else botPort n ⟨i.val + 1, by omega⟩ := by
    change parentOfMap _ _ ⟨(⟨4 * i.val + 3, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    unfold gadgetParent
    have hlt : 4 * i.val + 3 < 4 * n := by omega
    rw [dite_eq_left hlt]
    have hdiv : (4 * i.val + 3) / 4 = i.val := by omega
    have hmod : (4 * i.val + 3) % 4 = 3 := by omega
    simp [hmod, hdiv]
  have htop_i : topPort n ⟨i.val, by omega⟩ = ⟨4 * i.val + 1, by omega⟩ := by
    unfold topPort; exact dite_eq_left i.isLt
  have hbot_i : botPort n ⟨i.val, by omega⟩ = ⟨4 * i.val + 2, by omega⟩ := by
    unfold botPort; exact dite_eq_left i.isLt
  cases s with
  | false =>
    cases hx : x i with
    | false =>
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [hbool]; simp [stagePort, htop_i, hp_a1, hx]
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp [stagePort, htop_i, Fin.ext_iff]
    | true =>
      refine ⟨2, by omega, ?_, ?_⟩
      · cases hy : y i <;>
          (rw [hbool];
           simp [Function.iterate_succ_apply, stagePort, htop_i, hp_a1, hp_b1, hx, hy])
      · intro j hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [stagePort, htop_i, Fin.ext_iff]
        · simp [stagePort, htop_i, hp_a1, hx, Fin.ext_iff]
  | true =>
    cases hx : x i with
    | false =>
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [hbool]; simp [stagePort, hbot_i, hp_a2, hx]
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp [stagePort, hbot_i, Fin.ext_iff]
    | true =>
      refine ⟨2, by omega, ?_, ?_⟩
      · cases hy : y i <;>
          (rw [hbool];
           simp [Function.iterate_succ_apply, stagePort, hbot_i, hp_a2, hp_b2, hx, hy])
      · intro j hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [stagePort, hbot_i, Fin.ext_iff]
        · simp [stagePort, hbot_i, hp_a2, hx, Fin.ext_iff]

/-- Multi-stage transition from `stagePort n k s` to `stagePort n n (s + suffixDot)`. -/
private theorem gadget_multi_stage {n : ℕ} (x y : Cslib.BitString n) :
    ∀ (k : ℕ) (hk : k ≤ n) (s : Bool),
      let p := parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y)
      ∃ t : ℕ, (k < n → 1 ≤ t) ∧
        p^[t] (stagePort n ⟨k, by omega⟩ s) =
          stagePort n ⟨n, Nat.lt_succ_self n⟩
            (s + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), x j * y j) ∧
        ∀ m < t, p^[m] (stagePort n ⟨k, by omega⟩ s) ≠ ⟨0, by omega⟩ := by
  intro k
  induction hrem : n - k generalizing k with
  | zero =>
    intro hk s p
    have hkn : k = n := by omega
    subst hkn
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ k ≤ j.val) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    refine ⟨0, fun h ↦ absurd h (lt_irrefl _), ?_, fun m hm ↦ by omega⟩
    rw [hfilt, Finset.sum_empty]
    have h0 : s + 0 = s := by cases s <;> decide
    rw [h0]
    rfl
  | succ r ih =>
    intro hk s p
    have hlt : k < n := by omega
    obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_ne0⟩ := gadget_stage_step x y ⟨k, hlt⟩ s
    obtain ⟨t₂, _, ht₂_eq, ht₂_ne0⟩ :=
      ih (k + 1) (by omega) (by omega) (s + x ⟨k, hlt⟩ * y ⟨k, hlt⟩)
    refine ⟨t₁ + t₂, fun _ ↦ by omega, ?_, ?_⟩
    · rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply, ht₁_eq, ht₂_eq]
      congr 1
      have hsplit : Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) =
          insert ⟨k, hlt⟩ (Finset.univ.filter (fun j : Fin n ↦ k + 1 ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨k, hlt⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ k + 1 ≤ j.val) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, add_assoc]
    · intro m hm
      by_cases hm1 : m < t₁
      · exact ht₁_ne0 m hm1
      · have hsub : m = (m - t₁) + t₁ := by omega
        rw [hsub, Function.iterate_add_apply, ht₁_eq]
        exact ht₂_ne0 (m - t₁) (by omega)

/-- **Claim 5.1 (`gadget-claim`)**: For `n ≥ 1` and `x, y : Cslib.BitString n`, the gadget graph
`G_{x,y}` is a directed spanning tree rooted at `0` iff `x ⬝ᵥ y = true`. -/
theorem gadget_isSpanningTree_iff_dotProduct {n : ℕ} (hn : 0 < n) (x y : Cslib.BitString n) :
    IsSpanningTreeMap (by omega : 0 < 4 * n + 3) ⊤ (gadgetParent n x y) ↔ x ⬝ᵥ y = true := by
  rw [isSpanningTreeMap_top_iff]
  set p := parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y)
  have hp_aEnd : p (stagePort n ⟨n, Nat.lt_succ_self n⟩ false) =
      stagePort n ⟨0, Nat.succ_pos n⟩ false := by
    have hport : stagePort n ⟨n, Nat.lt_succ_self n⟩ false = ⟨4 * n + 1, by omega⟩ := by
      simp [stagePort, topPort]
    rw [hport]
    change parentOfMap _ _ ⟨(⟨4 * n, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    simp [gadgetParent, stagePort]
  have hp_bEnd : p (stagePort n ⟨n, Nat.lt_succ_self n⟩ true) = ⟨0, by omega⟩ := by
    have hport : stagePort n ⟨n, Nat.lt_succ_self n⟩ true = ⟨4 * n + 2, by omega⟩ := by
      simp [stagePort, botPort]
    rw [hport]
    change parentOfMap _ _ ⟨(⟨4 * n + 1, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ = _
    rw [parentOfMap_succ]
    simp [gadgetParent]
  have hsum_all : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.val), x j * y j = x ⬝ᵥ y := by
    have : Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.val) = Finset.univ := by ext j; simp
    rw [this]; rfl
  obtain ⟨t₀, ht₀_pos, ht₀_eq, ht₀_ne0⟩ := gadget_multi_stage x y 0 (Nat.zero_le n) false
  have hfalse_add : ∀ b : Bool, false + b = b := by decide
  rw [hsum_all, hfalse_add] at ht₀_eq
  constructor
  · intro hreach
    by_contra hne
    have hfalse : x ⬝ᵥ y = false := Bool.eq_false_iff.mpr hne
    rw [hfalse] at ht₀_eq
    -- `stagePort n 0 false` lies on a non-root cycle of length `t₀ + 1`.
    have hcyc : p^[t₀ + 1] (stagePort n ⟨0, Nat.succ_pos n⟩ false) =
        stagePort n ⟨0, Nat.succ_pos n⟩ false := by
      rw [Function.iterate_succ_apply', ht₀_eq, hp_aEnd]
    have hnever : ∀ m : ℕ, p^[m] (stagePort n ⟨0, Nat.succ_pos n⟩ false) ≠ ⟨0, by omega⟩ := by
      intro m
      have hmod : p^[m] (stagePort n ⟨0, Nat.succ_pos n⟩ false) =
          p^[m % (t₀ + 1)] (stagePort n ⟨0, Nat.succ_pos n⟩ false) := by
        have hq : ∀ q : ℕ, p^[q * (t₀ + 1)] (stagePort n ⟨0, Nat.succ_pos n⟩ false) =
            stagePort n ⟨0, Nat.succ_pos n⟩ false := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.succ_mul q (t₀ + 1), Function.iterate_add_apply, hcyc, ih]
        have hm_eq : m = m % (t₀ + 1) + (m / (t₀ + 1)) * (t₀ + 1) := by
          have := Nat.div_add_mod m (t₀ + 1); linarith
        conv_lhs => rw [hm_eq, Function.iterate_add_apply, hq (m / (t₀ + 1))]
      rw [hmod]
      have hlt : m % (t₀ + 1) < t₀ + 1 := Nat.mod_lt m (Nat.succ_pos t₀)
      by_cases hlast : m % (t₀ + 1) = t₀
      · rw [hlast, ht₀_eq]
        simp [stagePort, topPort, Fin.ext_iff]
      · exact ht₀_ne0 (m % (t₀ + 1)) (by omega)
    obtain ⟨m, hm⟩ := hreach (stagePort n ⟨0, Nat.succ_pos n⟩ false)
    exact hnever m hm
  · intro htrue
    rw [htrue] at ht₀_eq
    have hreach_bEnd : ∃ k, p^[k] (stagePort n ⟨n, Nat.lt_succ_self n⟩ true) = ⟨0, by omega⟩ :=
      ⟨1, by simpa using hp_bEnd⟩
    have hreach_top0 : ∃ k, p^[k] (stagePort n ⟨0, Nat.succ_pos n⟩ false) = ⟨0, by omega⟩ :=
      ⟨t₀ + 1, by rw [Function.iterate_succ_apply', ht₀_eq, hp_bEnd]⟩
    have hreach_aEnd : ∃ k, p^[k] (stagePort n ⟨n, Nat.lt_succ_self n⟩ false) = ⟨0, by omega⟩ := by
      obtain ⟨k, hk⟩ := hreach_top0
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hp_aEnd, hk]⟩
    have hreach_port : ∀ (k : Fin (n + 1)) (s : Bool),
        ∃ t, p^[t] (stagePort n k s) = ⟨0, by omega⟩ := by
      intro k s
      obtain ⟨t₁, _, ht₁_eq, _⟩ := gadget_multi_stage x y k.val (Nat.le_of_lt_succ k.isLt) s
      cases hb : (s + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.val ≤ j.val), x j * y j)
      · rw [hb] at ht₁_eq
        obtain ⟨t₂, ht₂⟩ := hreach_aEnd
        exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply, ht₁_eq, ht₂]⟩
      · rw [hb] at ht₁_eq
        obtain ⟨t₂, ht₂⟩ := hreach_bEnd
        exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply, ht₁_eq, ht₂]⟩
    intro v
    by_cases hv0 : v.val = 0
    · exact ⟨0, Fin.ext hv0⟩
    · let k : Fin (4 * n + 2) := ⟨v.val - 1, by omega⟩
      have hvk : v = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      by_cases hk : k.val < 4 * n
      · let i : Fin n := ⟨k.val / 4, by omega⟩
        have hmod : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2 | h3
        · have hv_eq : v = stagePort n ⟨i.val, by omega⟩ false :=
            Fin.ext (by simp [stagePort, topPort, i.isLt, hvk, i]; omega)
          rw [hv_eq]; exact hreach_port ⟨i.val, by omega⟩ false
        · have hv_eq : v = stagePort n ⟨i.val, by omega⟩ true :=
            Fin.ext (by simp [stagePort, botPort, i.isLt, hvk, i]; omega)
          rw [hv_eq]; exact hreach_port ⟨i.val, by omega⟩ true
        · have hpv : p v = stagePort n ⟨i.val + 1, by omega⟩ (y i) := by
            have hv1 : p v = gadgetParent n x y k := by
              rw [← parentOfMap_succ (by omega : 0 < 4 * n + 3) (gadgetParent n x y) k, ← hvk]
            rw [hv1]
            unfold gadgetParent
            rw [dite_eq_left hk]
            simp only [h2]
            cases y i <;> simp [stagePort, i]
          obtain ⟨t, ht⟩ := hreach_port ⟨i.val + 1, by omega⟩ (y i)
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, hpv, ht]⟩
        · have hpv : p v = stagePort n ⟨i.val + 1, by omega⟩ (!(y i)) := by
            have hv1 : p v = gadgetParent n x y k := by
              rw [← parentOfMap_succ (by omega : 0 < 4 * n + 3) (gadgetParent n x y) k, ← hvk]
            rw [hv1]
            unfold gadgetParent
            rw [dite_eq_left hk]
            simp only [h3]
            cases y i <;> simp [stagePort, i]
          obtain ⟨t, ht⟩ := hreach_port ⟨i.val + 1, by omega⟩ (!(y i))
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, hpv, ht]⟩
      · by_cases h4n : k.val = 4 * n
        · have hv_eq : v = stagePort n ⟨n, Nat.lt_succ_self n⟩ false :=
            Fin.ext (by simp [stagePort, topPort, hvk, h4n])
          rw [hv_eq]; exact hreach_aEnd
        · have hv_eq : v = stagePort n ⟨n, Nat.lt_succ_self n⟩ true :=
            Fin.ext (by simp [stagePort, botPort, hvk]; omega)
          rw [hv_eq]; exact hreach_bEnd

/-- **Lemma 5.1 (`lem:fixed-dist`)**: For every `n ≥ 1` and every perfectly balanced partition
`A ⊆ Fin (4n + 2)` (`|A| = 2n + 1`), there exists a distribution `𝒟_P` over `Tau × Theta`
(supported on `splitPMF A Δ`) such that the discrepancy of `commSpanningTree _ A` under `𝒟_P`
is at most `2 ^ (-(n : ℝ) / 2)`. -/
theorem exists_fixed_partition_dist_low_discrepancy {n : ℕ} (hn : 0 < n)
    (A : Finset (Fin (4 * n + 2))) (hA : A.card = 2 * n + 1) :
    ∃ Δ : PMF (Fin (4 * n + 2) → Fin (4 * n + 3)),
      discrepancy (splitPMF A Δ) (commSpanningTree (by omega : 0 < 4 * n + 3) A) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  classical
  -- Find a permutation `σ` of `Fin (4n + 2)` sending `gadgetV1 n` onto `A`.
  have hcard1 : Fintype.card {k : Fin (4 * n + 2) // k ∈ gadgetV1 n} =
      Fintype.card {k : Fin (4 * n + 2) // k ∈ A} := by
    simp only [Fintype.card_coe, card_gadgetV1, hA]
  have hcard2 : Fintype.card {k : Fin (4 * n + 2) // k ∉ gadgetV1 n} =
      Fintype.card {k : Fin (4 * n + 2) // k ∉ A} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, card_gadgetV1, hA]
  let e1 : {k : Fin (4 * n + 2) // k ∈ gadgetV1 n} ≃ {k : Fin (4 * n + 2) // k ∈ A} :=
    Fintype.equivOfCardEq hcard1
  let e2 : {k : Fin (4 * n + 2) // k ∉ gadgetV1 n} ≃ {k : Fin (4 * n + 2) // k ∉ A} :=
    Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin (4 * n + 2)) :=
    { toFun := fun k ↦ if h : k ∈ gadgetV1 n then (e1 ⟨k, h⟩).1 else (e2 ⟨k, h⟩).1
      invFun := fun k ↦ if h : k ∈ A then (e1.symm ⟨k, h⟩).1 else (e2.symm ⟨k, h⟩).1
      left_inv := fun k ↦ by
        by_cases h : k ∈ gadgetV1 n
        · simp [h, (e1 ⟨k, h⟩).2]
        · simp [h, (e2 ⟨k, h⟩).2]
      right_inv := fun k ↦ by
        by_cases h : k ∈ A
        · simp [h, (e1.symm ⟨k, h⟩).2]
        · simp [h, (e2.symm ⟨k, h⟩).2] }
  have hσ_mem : ∀ k : Fin (4 * n + 2), σ.symm k ∈ gadgetV1 n ↔ k ∈ A := fun k ↦ by
    by_cases h : k ∈ A
    · simp [σ, h, (e1.symm ⟨k, h⟩).2]
    · simp [σ, h, (e2.symm ⟨k, h⟩).2]
  -- Lift `σ` to `Fin (4n + 3)` fixing `0`.
  let liftσ : Equiv.Perm (Fin (4 * n + 3)) :=
    { toFun := fun v ↦ if hv : v.val = 0 then ⟨0, by omega⟩
        else ⟨(σ ⟨v.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun v ↦ if hv : v.val = 0 then ⟨0, by omega⟩
        else ⟨(σ.symm ⟨v.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun v ↦ by
        by_cases hv : v.val = 0
        · apply Fin.ext; simp [hv]
        · apply Fin.ext; simp [hv]; omega
      right_inv := fun v ↦ by
        by_cases hv : v.val = 0
        · apply Fin.ext; simp [hv]
        · apply Fin.ext; simp [hv]; omega }
  let conjMap : Cslib.BitString n × Cslib.BitString n → Fin (4 * n + 2) → Fin (4 * n + 3) :=
    fun p k ↦ liftσ (gadgetParent n p.1 p.2 (σ.symm k))
  let U := Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n × Cslib.BitString n)
  let Δ : PMF (Fin (4 * n + 2) → Fin (4 * n + 3)) := U.map conjMap
  refine ⟨Δ, ?_⟩
  let fA : Cslib.BitString n → {k : Fin (4 * n + 2) // k ∈ A} → Fin (4 * n + 3) :=
    fun x k ↦ liftσ (gadgetParent n x (fun _ ↦ false) (σ.symm k.1))
  let fB : Cslib.BitString n → {k : Fin (4 * n + 2) // k ∉ A} → Fin (4 * n + 3) :=
    fun y k ↦ liftσ (gadgetParent n (fun _ ↦ false) y (σ.symm k.1))
  have hsplit_eq : splitPMF A Δ = U.map (Prod.map fA fB) := by
    have hcomp : splitFunEquiv A ∘ conjMap = Prod.map fA fB := by
      funext ⟨x, y⟩
      ext ⟨k, hk⟩
      · simp only [Function.comp_apply, splitFunEquiv_apply, conjMap, Prod.map, fA]
        rw [gadgetParent_eq_of_mem_V1 x y (fun _ ↦ false) ((hσ_mem k).mpr hk)]
      · simp only [Function.comp_apply, splitFunEquiv_apply, conjMap, Prod.map, fB]
        rw [gadgetParent_eq_of_notMem_V1 x (fun _ ↦ false) y (mt (hσ_mem k).mp hk)]
    rw [splitPMF_eq_map, PMF.map_comp, hcomp]
  have hcompat : ∀ x y : Cslib.BitString n,
      commSpanningTree (by omega : 0 < 4 * n + 3) A (fA x) (fB y) = xor false (x ⬝ᵥ y) := by
    intro x y
    rw [Bool.false_xor]
    apply Bool.eq_iff_iff.mpr
    rw [commSpanningTree_eq_true_iff, ← gadget_isSpanningTree_iff_dotProduct hn x y]
    rw [isSpanningTreeMap_top_iff, isSpanningTreeMap_top_iff]
    have hcomb : combineMaps A (fA x) (fB y) = conjMap (x, y) := by
      funext k
      by_cases hk : k ∈ A
      · simp only [combineMaps_of_mem _ _ hk, fA, conjMap]
        rw [gadgetParent_eq_of_mem_V1 x (fun _ ↦ false) y ((hσ_mem k).mpr hk)]
      · simp only [combineMaps_of_notMem _ _ hk, fB, conjMap]
        rw [gadgetParent_eq_of_notMem_V1 (fun _ ↦ false) x y (mt (hσ_mem k).mp hk)]
    rw [hcomb]
    have hconj : ∀ v : Fin (4 * n + 3),
        parentOfMap (by omega : 0 < 4 * n + 3) (conjMap (x, y)) (liftσ v) =
          liftσ (parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y) v) := by
      intro v
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, by omega⟩ := Fin.ext hv
        have hl0 : liftσ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftσ])
        rw [hv0, hl0, parentOfMap_zero, parentOfMap_zero, hl0]
      · have hlv : liftσ v = ⟨(σ ⟨v.val - 1, by omega⟩).val + 1, by omega⟩ := by
          simp only [liftσ, Equiv.coe_fn_mk, dite_eq_right hv]
        rw [hlv, parentOfMap_succ]
        simp only [conjMap, Equiv.symm_apply_apply]
        have hveq : v = ⟨(⟨v.val - 1, by omega⟩ : Fin (4 * n + 2)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        conv_rhs => rw [hveq, parentOfMap_succ]
    have hiter : ∀ (t : ℕ) (v : Fin (4 * n + 3)),
        (parentOfMap (by omega : 0 < 4 * n + 3) (conjMap (x, y)))^[t] (liftσ v) =
          liftσ ((parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y))^[t] v) := by
      intro t v
      induction t generalizing v with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hconj, ih]
    have hl0 : liftσ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftσ])
    constructor
    · intro h v
      obtain ⟨t, ht⟩ := h (liftσ v)
      rw [hiter, ← hl0] at ht
      exact ⟨t, liftσ.injective ht⟩
    · intro h v
      obtain ⟨t, ht⟩ := h (liftσ.symm v)
      refine ⟨t, ?_⟩
      have h1 := hiter t (liftσ.symm v)
      rw [Equiv.apply_symm_apply, ht, hl0] at h1
      exact h1
  rw [hsplit_eq]
  exact (discrepancy_map_prod_le U fA fB _ (fun x y ↦ x ⬝ᵥ y) false hcompat).trans
    (ip_discrepancy_le n)

end GadgetReduction

/-! ### 3. The Universal Distribution, Honouring, and Lemma 5.3 -/

section UniversalDistribution

/-- Embed `G_{x,y}` (with `4 * n + 3 ≤ n'`) into `Fin n'` using a permutation `π` of the
non-root vertices `Fin (n' - 1)`, connecting all unused vertices directly to root `0`. -/
def embedGadget {n n' : ℕ} (hle : 4 * n + 3 ≤ n') (π : Equiv.Perm (Fin (n' - 1)))
    (x y : Cslib.BitString n) (v : Fin (n' - 1)) : Fin n' :=
  let u := π.symm v
  if hu : u.val < 4 * n + 2 then
    let w := gadgetParent n x y ⟨u.val, hu⟩
    if hw : w.val = 0 then ⟨0, by omega⟩
    else ⟨(π ⟨w.val - 1, by omega⟩).val + 1, by omega⟩
  else
    ⟨0, by omega⟩

/-- The embedded gadget map `embedGadget hle π x y` is a spanning tree of `K_{n'}` rooted at `0`
iff `x ⬝ᵥ y = true`. -/
theorem isSpanningTreeMap_embedGadget_iff {n n' : ℕ} (hn : 0 < n) (hle : 4 * n + 3 ≤ n')
    (π : Equiv.Perm (Fin (n' - 1))) (x y : Cslib.BitString n) :
    IsSpanningTreeMap (by omega : 0 < n') ⊤ (embedGadget hle π x y) ↔ x ⬝ᵥ y = true := by
  rw [← gadget_isSpanningTree_iff_dotProduct hn x y, isSpanningTreeMap_top_iff,
    isSpanningTreeMap_top_iff]
  let lift : Fin (4 * n + 3) → Fin n' := fun w ↦
    if hw : w.val = 0 then ⟨0, by omega⟩ else ⟨(π ⟨w.val - 1, by omega⟩).val + 1, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro w₁ w₂ h
    dsimp [lift] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by omega)
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · have hv := congrArg Fin.val h; dsimp at hv
      have hπ : π ⟨w₁.val - 1, by omega⟩ = π ⟨w₂.val - 1, by omega⟩ := Fin.ext (by omega)
      have hsub := congrArg Fin.val (π.injective hπ)
      dsimp at hsub
      exact Fin.ext (by omega)
  have hlift0 : lift ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [lift])
  have hconj : ∀ w : Fin (4 * n + 3),
      parentOfMap (by omega : 0 < n') (embedGadget hle π x y) (lift w) =
        lift (parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y) w) := by
    intro w
    by_cases hw : w.val = 0
    · have hw0 : w = ⟨0, by omega⟩ := Fin.ext hw
      rw [hw0, hlift0, parentOfMap_zero, parentOfMap_zero, hlift0]
    · have hlw : lift w = ⟨(π ⟨w.val - 1, by omega⟩).val + 1, by omega⟩ := by
        simp only [lift, dite_eq_right hw]
      rw [hlw, parentOfMap_succ]
      unfold embedGadget
      have hsymm : π.symm (π ⟨w.val - 1, by omega⟩) = ⟨w.val - 1, by omega⟩ :=
        π.symm_apply_apply _
      dsimp only
      simp only [hsymm]
      have hlt : w.val - 1 < 4 * n + 2 := by omega
      rw [dite_eq_left hlt]
      have hweq : w = ⟨(⟨w.val - 1, hlt⟩ : Fin (4 * n + 2)).val + 1, by dsimp; omega⟩ :=
        Fin.ext (by dsimp; omega)
      conv_rhs => rw [hweq, parentOfMap_succ]
  have hiter : ∀ (t : ℕ) (w : Fin (4 * n + 3)),
      (parentOfMap (by omega : 0 < n') (embedGadget hle π x y))^[t] (lift w) =
        lift ((parentOfMap (by omega : 0 < 4 * n + 3) (gadgetParent n x y))^[t] w) := by
    intro t w
    induction t generalizing w with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hconj, ih]
  constructor
  · intro h w
    obtain ⟨t, ht⟩ := h (lift w)
    rw [hiter, ← hlift0] at ht
    exact ⟨t, hlift_inj ht⟩
  · intro h v
    by_cases hv0 : v.val = 0
    · exact ⟨0, Fin.ext hv0⟩
    · let u := π.symm ⟨v.val - 1, by omega⟩
      by_cases hu : u.val < 4 * n + 2
      · have hveq : v = lift ⟨u.val + 1, by omega⟩ := by
          apply Fin.ext
          have hne : u.val + 1 ≠ 0 := by omega
          simp only [lift, dite_eq_right hne, Nat.add_sub_cancel]
          have : π ⟨u.val, by omega⟩ = ⟨v.val - 1, by omega⟩ := by
            simp [u]
          rw [this]; dsimp; omega
        obtain ⟨t, ht⟩ := h ⟨u.val + 1, by omega⟩
        refine ⟨t, ?_⟩
        rw [hveq, hiter, ht, hlift0]
      · refine ⟨1, ?_⟩
        have hveq : v = ⟨(⟨v.val - 1, by omega⟩ : Fin (n' - 1)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [Function.iterate_one, hveq, parentOfMap_succ]
        unfold embedGadget
        exact dite_eq_right hu

/-- The universal distribution `Δ` on `Fin (n' - 1) → Fin n'` from Section 5.2: sample a uniform
permutation `π` of `Fin (n' - 1)` and uniform `(x, y) ∈ BitString n × BitString n`, and output
`embedGadget hle π x y`. -/
noncomputable def universalDist {n n' : ℕ} (hle : 4 * n + 3 ≤ n') :
    PMF (Fin (n' - 1) → Fin n') :=
  (Cslib.Probability.PMF.uniformOfFintype
      (Equiv.Perm (Fin (n' - 1)) × Cslib.BitString n × Cslib.BitString n)).map
    fun t ↦ embedGadget hle t.1 t.2.1 t.2.2

/-- **Definition 5.1 (`honour`)**: Permutation `π` honours sub-gadget `i : Fin n` with respect to
partition `(A, Aᶜ)` when `π(4i), π(4i + 1) ∈ A` and `π(4i + 2), π(4i + 3) ∉ A`. -/
def HonoursSubgadget {n n' : ℕ} (hle : 4 * n + 3 ≤ n') (A : Finset (Fin (n' - 1)))
    (π : Equiv.Perm (Fin (n' - 1))) (i : Fin n) : Prop :=
  π ⟨4 * i.val, by omega⟩ ∈ A ∧
  π ⟨4 * i.val + 1, by omega⟩ ∈ A ∧
  π ⟨4 * i.val + 2, by omega⟩ ∉ A ∧
  π ⟨4 * i.val + 3, by omega⟩ ∉ A

/-- The set `Good_π` of sub-gadgets honoured by `π`. -/
noncomputable def goodSubgadgets {n n' : ℕ} (hle : 4 * n + 3 ≤ n') (A : Finset (Fin (n' - 1)))
    (π : Equiv.Perm (Fin (n' - 1))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (HonoursSubgadget hle A π)

/-- **Remark 5.3 (`good`)**: If `π` honours sub-gadget `i`, then on Alice's vertices `v ∈ A`,
`embedGadget hle π x y v` is unaffected by changing `y i`, and on Bob's vertices `v ∉ A`,
`embedGadget hle π x y v` is unaffected by changing `x i`. -/
theorem good_perm_factorizes {n n' : ℕ} (hle : 4 * n + 3 ≤ n') (A : Finset (Fin (n' - 1)))
    (π : Equiv.Perm (Fin (n' - 1))) (x₁ x₂ y₁ y₂ : Cslib.BitString n)
    (hx : ∀ i : Fin n, i ∉ goodSubgadgets hle A π → x₁ i = x₂ i)
    (hy : ∀ i : Fin n, i ∉ goodSubgadgets hle A π → y₁ i = y₂ i) :
    (∀ v ∈ A, embedGadget hle π x₁ y₁ v = embedGadget hle π x₁ y₂ v) ∧
    (∀ v ∉ A, embedGadget hle π x₁ y₁ v = embedGadget hle π x₂ y₁ v) := by
  classical
  constructor
  · intro v hv
    unfold embedGadget
    set u := π.symm v
    by_cases hu : u.val < 4 * n + 2
    · rw [dite_eq_left hu, dite_eq_left hu]
      have hpar : gadgetParent n x₁ y₁ ⟨u.val, hu⟩ = gadgetParent n x₁ y₂ ⟨u.val, hu⟩ := by
        unfold gadgetParent
        by_cases h4n : u.val < 4 * n
        · rw [dite_eq_left h4n, dite_eq_left h4n]
          let i : Fin n := ⟨u.val / 4, by omega⟩
          have hmod : u.val % 4 = 0 ∨ u.val % 4 = 1 ∨ u.val % 4 = 2 ∨ u.val % 4 = 3 := by omega
          rcases hmod with h0 | h1 | h2 | h3
          · simp [h0]
          · simp [h1]
          · have hnot : i ∉ goodSubgadgets hle A π := by
              intro hgood
              have hhon : HonoursSubgadget hle A π i := (Finset.mem_filter.mp hgood).2
              have hu_eq : u = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hπu : π ⟨4 * i.val + 2, by omega⟩ = v := by
                rw [← hu_eq]; exact π.apply_symm_apply v
              exact hhon.2.2.1 (hπu ▸ hv)
            have hyi := hy i hnot
            dsimp only [i] at hyi
            simp [h2, hyi]
          · have hnot : i ∉ goodSubgadgets hle A π := by
              intro hgood
              have hhon : HonoursSubgadget hle A π i := (Finset.mem_filter.mp hgood).2
              have hu_eq : u = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hπu : π ⟨4 * i.val + 3, by omega⟩ = v := by
                rw [← hu_eq]; exact π.apply_symm_apply v
              exact hhon.2.2.2 (hπu ▸ hv)
            have hyi := hy i hnot
            dsimp only [i] at hyi
            simp [h3, hyi]
        · rw [dite_eq_right h4n, dite_eq_right h4n]
      dsimp only [u] at hpar
      simp only [hpar]
    · rw [dite_eq_right hu, dite_eq_right hu]
  · intro v hv
    unfold embedGadget
    set u := π.symm v
    by_cases hu : u.val < 4 * n + 2
    · rw [dite_eq_left hu, dite_eq_left hu]
      have hpar : gadgetParent n x₁ y₁ ⟨u.val, hu⟩ = gadgetParent n x₂ y₁ ⟨u.val, hu⟩ := by
        unfold gadgetParent
        by_cases h4n : u.val < 4 * n
        · rw [dite_eq_left h4n, dite_eq_left h4n]
          let i : Fin n := ⟨u.val / 4, by omega⟩
          have hmod : u.val % 4 = 0 ∨ u.val % 4 = 1 ∨ u.val % 4 = 2 ∨ u.val % 4 = 3 := by omega
          rcases hmod with h0 | h1 | h2 | h3
          · have hnot : i ∉ goodSubgadgets hle A π := by
              intro hgood
              have hhon : HonoursSubgadget hle A π i := (Finset.mem_filter.mp hgood).2
              have hu_eq : u = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hπu : π ⟨4 * i.val, by omega⟩ = v := by
                rw [← hu_eq]; exact π.apply_symm_apply v
              exact hv (hπu ▸ hhon.1)
            have hxi := hx i hnot
            dsimp only [i] at hxi
            simp [h0, hxi]
          · have hnot : i ∉ goodSubgadgets hle A π := by
              intro hgood
              have hhon : HonoursSubgadget hle A π i := (Finset.mem_filter.mp hgood).2
              have hu_eq : u = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hπu : π ⟨4 * i.val + 1, by omega⟩ = v := by
                rw [← hu_eq]; exact π.apply_symm_apply v
              exact hv (hπu ▸ hhon.2.1)
            have hxi := hx i hnot
            dsimp only [i] at hxi
            simp [h1, hxi]
          · simp [h2]
          · simp [h3]
        · rw [dite_eq_right h4n, dite_eq_right h4n]
      dsimp only [u] at hpar
      simp only [hpar]
    · rw [dite_eq_right hu, dite_eq_right hu]

/-- Unfolding characterization of `universalDist`. -/
theorem universalDist_eq_map {n n' : ℕ} (hle : 4 * n + 3 ≤ n') :
    universalDist hle =
      (Cslib.Probability.PMF.uniformOfFintype
          (Equiv.Perm (Fin (n' - 1)) × Cslib.BitString n × Cslib.BitString n)).map
        (fun t ↦ embedGadget hle t.1 t.2.1 t.2.2) := by
  rfl

/-- Characterization of `HonoursSubgadget`. -/
theorem honoursSubgadget_iff {n n' : ℕ} {hle : 4 * n + 3 ≤ n'} {A : Finset (Fin (n' - 1))}
    {π : Equiv.Perm (Fin (n' - 1))} {i : Fin n} :
    HonoursSubgadget hle A π i ↔
      π ⟨4 * i.val, by omega⟩ ∈ A ∧
      π ⟨4 * i.val + 1, by omega⟩ ∈ A ∧
      π ⟨4 * i.val + 2, by omega⟩ ∉ A ∧
      π ⟨4 * i.val + 3, by omega⟩ ∉ A := by
  rfl

/-- Membership in `goodSubgadgets hle A π` is equivalent to `HonoursSubgadget hle A π`. -/
theorem mem_goodSubgadgets_iff {n n' : ℕ} {hle : 4 * n + 3 ≤ n'} {A : Finset (Fin (n' - 1))}
    {π : Equiv.Perm (Fin (n' - 1))} {i : Fin n} :
    i ∈ goodSubgadgets hle A π ↔ HonoursSubgadget hle A π i := by
  classical
  simp [goodSubgadgets]

end UniversalDistribution

end Papers.arxiv_2109_06941
