module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.Ladders

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Ladders $P_2 \square P_j$ and Cylinders $P_2 \square C_j$ (Theorem 9)

Formalizes **Theorem 9** (`paper.md:214–227`) of Devin C. Jean and Suk J. Seo, *Fault-tolerant
Identifying Codes in Special Classes of Graphs* (`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `redIcNum_finiteLadder`: $\mathrm{RED:IC}(P_2 \square P_j) = \lceil 4j/3 \rceil$ for $j \ge 4$.
* `redIcNum_cylinderGraph`: $\mathrm{RED:IC}(P_2 \square C_j) = \lceil 4j/3 \rceil$ for $j \ge 4$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

/-! ### 3. Theorem 9: Finite Ladders $P_2 \square P_j$ & Cylinders $P_2 \square C_j$ ($j \ge 4$) -/

/-- The finite ladder $P_2 \square P_j$ on `Fin 2 × Fin j`. -/
abbrev finiteLadder (j : ℕ) : SimpleGraph (Fin 2 × Fin j) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph j

/-- The finite cylinder $P_2 \square C_j$ on `Fin 2 × Fin j`. -/
abbrev cylinderGraph (j : ℕ) : SimpleGraph (Fin 2 × Fin j) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.cycleGraph j

/-- Helper: explicit adjacency in `finiteLadder j`. -/
private theorem finiteLadder_adj {j : ℕ} {u v : Fin 2 × Fin j} :
    (finiteLadder j).Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by
  simp only [finiteLadder, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  have hfin2 : ∀ a b : Fin 2, (a.val + 1 = b.val ∨ b.val + 1 = a.val) ↔ a ≠ b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  simp only [hfin2]
  tauto

/-- Helper: explicit adjacency in `cycleGraph j` for `j ≥ 3`. -/
private theorem cycleGraph_adj_iff_val {j : ℕ} (hj : 3 ≤ j) (a b : Fin j) :
    (SimpleGraph.cycleGraph j).Adj a b ↔
      (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∨
      ((a.val = 0 ∧ b.val = j - 1) ∨ (a.val = j - 1 ∧ b.val = 0)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have hsub : ∀ x y : Fin (m + 2), x - y = 1 ↔
      (y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = m + 1)) := fun x y ↦ by
    rw [Fin.ext_iff, Fin.val_sub]
    have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := by
      change 1 % (m + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have hx := x.isLt; have hy := y.isLt
    by_cases hyx : y.val ≤ x.val
    · have : (m + 2 - y.val + x.val) % (m + 2) = x.val - y.val := by
        have : m + 2 - y.val + x.val = (m + 2) + (x.val - y.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have : (m + 2 - y.val + x.val) % (m + 2) = m + 2 - y.val + x.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
  rw [hsub, hsub]
  omega

/-- Helper: verify `IsRedundantIdentifyingCode G S` on a finite graph via a computable boolean
adjacency predicate `adj`. -/
private theorem isRedIC_of_bool_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    {S : Finset V}
    (hdom : ∀ v : V, 2 ≤ (S.filter fun a ↦ decide (a = v) || adj v a).card)
    (hdist : ∀ u v : V, u ≠ v →
      2 ≤ (S.filter fun a ↦ (decide (a = u) || adj u a) != (decide (a = v) || adj v a)).card) :
    IsRedundantIdentifyingCode G (S : Set V) := by
  rw [isRedundantIdentifyingCode_iff_exists_two]
  have hcl : ∀ v a : V, (decide (a = v) || adj v a) = true ↔ a ∈ closedNeighborSet G v := by
    intro v a
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← hadj, mem_closedNeighborSet]
  constructor
  · intro v
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (by have := hdom v; omega : 1 < (S.filter fun a ↦ decide (a = v) || adj v a).card)
    rw [Finset.mem_filter] at ha hb
    exact ⟨a, ⟨(hcl v a).mp ha.2, Finset.mem_coe.mpr ha.1⟩,
      b, ⟨(hcl v b).mp hb.2, Finset.mem_coe.mpr hb.1⟩, hab⟩
  · intro u v huv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by
      have := hdist u v huv
      omega : 1 < (S.filter fun a ↦
        (decide (a = u) || adj u a) != (decide (a = v) || adj v a)).card)
    have hconv : ∀ w ∈ S.filter (fun a ↦
        (decide (a = u) || adj u a) != (decide (a = v) || adj v a)),
        w ∈ identifyingSet G (S : Set V) u ∆ identifyingSet G (S : Set V) v := fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      rw [Set.mem_symmDiff]
      simp only [mem_identifyingSet, Finset.mem_coe, ← mem_closedNeighborSet, ← hcl]
      cases hu : (decide (w = u) || adj u w) <;> cases hv : (decide (w = v) || adj v w) <;>
        simp_all [hw.1]
    exact ⟨a, hconv a ha, b, hconv b hb, hab⟩

private def ladderAdjBool (j : ℕ) (u v : Fin 2 × Fin j) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
    (u.1 == v.1 && (u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val))

private theorem finiteLadder_adj_bool {j : ℕ} (u v : Fin 2 × Fin j) :
    (finiteLadder j).Adj u v ↔ ladderAdjBool j u v = true := by
  rw [finiteLadder_adj]
  simp [ladderAdjBool]

private def cylAdjBool (j : ℕ) (u v : Fin 2 × Fin j) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
    (u.1 == v.1 && ((u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val) ||
      ((u.2.val == 0 && v.2.val == j - 1) || (u.2.val == j - 1 && v.2.val == 0))))

private theorem cylinderGraph_adj_bool {j : ℕ} (hj : 3 ≤ j) (u v : Fin 2 × Fin j) :
    (cylinderGraph j).Adj u v ↔ cylAdjBool j u v = true := by
  simp only [cylinderGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    cycleGraph_adj_iff_val hj, cylAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq]
  have hfin2 : ∀ a b : Fin 2, (a.val + 1 = b.val ∨ b.val + 1 = a.val) ↔ a ≠ b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [hfin2]; tauto

/-- Base tile `S3`: optimal 4-detector RED:IC on `finiteLadder 3` (`[(1,0), (1,1), (1,0)]`). -/
private def ladderTile3 : Finset (Fin 2 × Fin 3) :=
  {(0, 0), (0, 1), (1, 1), (0, 2)}

private theorem isRedIC_ladderTile3 :
    IsRedundantIdentifyingCode (finiteLadder 3) (ladderTile3 : Set (Fin 2 × Fin 3)) :=
  isRedIC_of_bool_adj finiteLadder_adj_bool (by decide) (by decide)

/-- Base tile `S4`: optimal 6-detector RED:IC on BOTH `finiteLadder 4` and `cylinderGraph 4`. -/
private def ladderTile4 : Finset (Fin 2 × Fin 4) :=
  {(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3)}

private theorem isRedIC_ladderTile4_path :
    IsRedundantIdentifyingCode (finiteLadder 4) (ladderTile4 : Set (Fin 2 × Fin 4)) :=
  isRedIC_of_bool_adj finiteLadder_adj_bool (by decide) (by decide)

private theorem isRedIC_ladderTile4_cycle :
    IsRedundantIdentifyingCode (cylinderGraph 4) (ladderTile4 : Set (Fin 2 × Fin 4)) :=
  isRedIC_of_bool_adj (cylinderGraph_adj_bool (by omega)) (by decide) (by decide)

/-- Base tile `S5`: optimal 7-detector RED:IC on BOTH `finiteLadder 5` and `cylinderGraph 5`. -/
private def ladderTile5 : Finset (Fin 2 × Fin 5) :=
  {(0, 0), (0, 1), (1, 1), (0, 2), (0, 3), (1, 3), (0, 4)}

private theorem isRedIC_ladderTile5_path :
    IsRedundantIdentifyingCode (finiteLadder 5) (ladderTile5 : Set (Fin 2 × Fin 5)) :=
  isRedIC_of_bool_adj finiteLadder_adj_bool (by decide) (by decide)

private theorem isRedIC_ladderTile5_cycle :
    IsRedundantIdentifyingCode (cylinderGraph 5) (ladderTile5 : Set (Fin 2 × Fin 5)) :=
  isRedIC_of_bool_adj (cylinderGraph_adj_bool (by omega)) (by decide) (by decide)

/-! Modular arithmetic helpers for variable modulus `j > 0`. -/

private theorem emod_toNat_lt {j : ℕ} (hj : 0 < j) (x : ℤ) :
    (x % (j : ℤ)).toNat < j := by
  have h0 : 0 ≤ x % (j : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos x (by omega)
  omega

private theorem ediv_mul_add_toNat_emod {j : ℕ} (hj : 0 < j) (x : ℤ) :
    (j : ℤ) * (x / (j : ℤ)) + ((x % (j : ℤ)).toNat : ℤ) = x := by
  have h0 : 0 ≤ x % (j : ℤ) := Int.emod_nonneg x (by omega)
  have hdiv := Int.mul_ediv_add_emod x (j : ℤ)
  omega

private theorem mul_add_ediv_eq {j : ℕ} (hj : 0 < j) (q : ℤ) (r : Fin j) :
    ((j : ℤ) * q + (r.val : ℤ)) / (j : ℤ) = q := by
  rw [Int.mul_add_ediv_left _ _ (by omega : (j : ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

private theorem mul_add_emod_toNat_eq {j : ℕ} (q : ℤ) (r : Fin j) :
    (((j : ℤ) * q + (r.val : ℤ)) % (j : ℤ)).toNat = r.val := by
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast r.val

private theorem ediv_eq_iff_mem_Icc {j : ℕ} (hj : 0 < j) (col q : ℤ) :
    col / (j : ℤ) = q ↔ (j : ℤ) * q ≤ col ∧ col ≤ (j : ℤ) * q + (j : ℤ) - 1 := by
  constructor
  · intro hq
    have h0 : 0 ≤ col % (j : ℤ) := Int.emod_nonneg col (by omega)
    have h1 : col % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos col (by omega)
    have hdiv := Int.mul_ediv_add_emod col (j : ℤ)
    rw [hq] at hdiv
    omega
  · rintro ⟨hlo, hhi⟩
    let r : Fin j := ⟨(col - (j : ℤ) * q).toNat, by omega⟩
    have hcol : col = (j : ℤ) * q + (r.val : ℤ) := by dsimp [r]; omega
    rw [hcol, mul_add_ediv_eq hj q r]

private theorem emod_add_one_eq {j : ℕ} (hj : 0 < j) (a : ℤ) :
    (a + 1) % (j : ℤ) = if a % (j : ℤ) + 1 = (j : ℤ) then 0 else a % (j : ℤ) + 1 := by
  have h0 : 0 ≤ a % (j : ℤ) := Int.emod_nonneg a (by omega)
  have h1 : a % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos a (by omega)
  have hmod : (a + 1) % (j : ℤ) = (a % (j : ℤ) + 1) % (j : ℤ) := by
    rw [Int.add_emod a 1, Int.add_emod (a % (j : ℤ)) 1, Int.emod_emod a]
  rw [hmod]
  split_ifs with h
  · rw [h, Int.emod_self]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private def geSixTile0 (L₀ : ℕ) (p : Fin 2 × ℕ) : Bool :=
  if L₀ = 3 then p.1 == 0 || p.2 == 1
  else if L₀ = 4 then p.1 == 0 || p.2 == 1 || p.2 == 2
  else p.1 == 0 || p.2 == 1 || p.2 == 3

private def geSixTile3 (p : Fin 2 × ℕ) : Bool :=
  p.1 == 0 || p.2 == 1

private def geSixPart (L₀ j : ℕ) (v : Fin 2 × Fin j) : ℕ :=
  if v.2.val < L₀ then 0 else 1 + (v.2.val - L₀) / 3

private def geSixCode (L₀ j : ℕ) : Finset (Fin 2 × Fin j) :=
  Finset.univ.filter fun v ↦
    (if v.2.val < L₀ then geSixTile0 L₀ (v.1, v.2.val)
    else geSixTile3 (v.1, (v.2.val - L₀) % 3)) = true

private theorem geSixCode_card {j L₀ k : ℕ}
    (hL0 : L₀ = 3 ∨ L₀ = 4 ∨ L₀ = 5) (hj : j = L₀ + 3 * k) :
    (geSixCode L₀ j).card = (if L₀ = 3 then 4 else if L₀ = 4 then 6 else 7) + 4 * k := by
  have hcol_sum : (geSixCode L₀ j).card = ∑ c : Fin j,
      (if c.val < L₀ then (if geSixTile0 L₀ (0, c.val) then 1 else 0) +
        (if geSixTile0 L₀ (1, c.val) then 1 else 0)
      else (if geSixTile3 (0, (c.val - L₀) % 3) then 1 else 0) +
        (if geSixTile3 (1, (c.val - L₀) % 3) then 1 else 0)) := by
    have h1 : (geSixCode L₀ j).card =
        ∑ c : Fin j, ∑ b : Fin 2, if (b, c) ∈ geSixCode L₀ j then 1 else 0 := by
      calc (geSixCode L₀ j).card
          = ∑ v : Fin 2 × Fin j, if v ∈ geSixCode L₀ j then 1 else 0 := by simp
        _ = ∑ b : Fin 2, ∑ c : Fin j, if (b, c) ∈ geSixCode L₀ j then 1 else 0 :=
            Fintype.sum_prod_type _
        _ = ∑ c : Fin j, ∑ b : Fin 2, if (b, c) ∈ geSixCode L₀ j then 1 else 0 :=
            Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [geSixCode, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  rw [hcol_sum]
  have hsplit : ∀ f : Fin j → ℕ, ∑ c : Fin j, f c =
      ∑ c ∈ Finset.univ.filter (fun c : Fin j ↦ c.val < L₀), f c +
      ∑ c ∈ Finset.univ.filter (fun c : Fin j ↦ ¬ c.val < L₀), f c := fun f ↦
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhead : ∑ c ∈ Finset.univ.filter (fun c : Fin j ↦ c.val < L₀),
      (if c.val < L₀ then (if geSixTile0 L₀ (0, c.val) then 1 else 0) +
        (if geSixTile0 L₀ (1, c.val) then 1 else 0)
      else (if geSixTile3 (0, (c.val - L₀) % 3) then 1 else 0) +
        (if geSixTile3 (1, (c.val - L₀) % 3) then 1 else 0)) =
      if L₀ = 3 then 4 else if L₀ = 4 then 6 else 7 := by
    let e0 : Fin L₀ ↪ Fin j :=
      ⟨fun x ↦ ⟨x.val, by omega⟩, fun a b h ↦ Fin.ext (congrArg (Fin.val (n := j)) h)⟩
    have himg : (Finset.univ : Finset (Fin L₀)).map e0 =
        Finset.univ.filter (fun c : Fin j ↦ c.val < L₀) := by
      ext c; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e0]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isLt, fun h ↦ ⟨⟨c.val, h⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.sum_map]
    have hclean : ∑ x : Fin L₀,
        (if (e0 x).val < L₀ then (if geSixTile0 L₀ (0, (e0 x).val) then 1 else 0) +
          (if geSixTile0 L₀ (1, (e0 x).val) then 1 else 0)
        else (if geSixTile3 (0, ((e0 x).val - L₀) % 3) then 1 else 0) +
          (if geSixTile3 (1, ((e0 x).val - L₀) % 3) then 1 else 0)) =
        ∑ x : Fin L₀, ((if geSixTile0 L₀ (0, x.val) then 1 else 0) +
          (if geSixTile0 L₀ (1, x.val) then 1 else 0)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx : (e0 x).val = x.val := rfl
        simp only [hx, x.isLt, ↓reduceIte]
    rw [hclean]
    rcases hL0 with rfl | rfl | rfl
    · rw [Fin.sum_univ_three]; simp [geSixTile0]
    · rw [Fin.sum_univ_four]; simp [geSixTile0]
    · rw [Fin.sum_univ_five]; simp [geSixTile0]
  have htail : ∑ c ∈ Finset.univ.filter (fun c : Fin j ↦ ¬ c.val < L₀),
      (if c.val < L₀ then (if geSixTile0 L₀ (0, c.val) then 1 else 0) +
        (if geSixTile0 L₀ (1, c.val) then 1 else 0)
      else (if geSixTile3 (0, (c.val - L₀) % 3) then 1 else 0) +
        (if geSixTile3 (1, (c.val - L₀) % 3) then 1 else 0)) = 4 * k := by
    let e1 : Fin k × Fin 3 ↪ Fin j :=
      ⟨fun p ↦ ⟨L₀ + 3 * p.1.val + p.2.val, by omega⟩, fun p₁ p₂ h ↦ by
        rcases p₁ with ⟨q₁, r₁⟩; rcases p₂ with ⟨q₂, r₂⟩
        have hv : L₀ + 3 * q₁.val + r₁.val = L₀ + 3 * q₂.val + r₂.val :=
          congrArg (Fin.val (n := j)) h
        have hr1 := r₁.isLt; have hr2 := r₂.isLt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (dsimp only; omega)⟩
    have himg : (Finset.univ : Finset (Fin k × Fin 3)).map e1 =
        Finset.univ.filter (fun c : Fin j ↦ ¬ c.val < L₀) := by
      ext c; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e1]
      constructor
      · rintro ⟨⟨q, r⟩, rfl⟩
        change ¬ (L₀ + 3 * q.val + r.val < L₀)
        omega
      · intro h
        refine ⟨(⟨(c.val - L₀) / 3, by omega⟩, ⟨(c.val - L₀) % 3, by omega⟩), Fin.ext ?_⟩
        change L₀ + 3 * ((c.val - L₀) / 3) + (c.val - L₀) % 3 = c.val
        omega
    rw [← himg, Finset.sum_map, Fintype.sum_prod_type]
    have hblock : ∀ q : Fin k, ∑ r : Fin 3,
        (if (e1 (q, r)).val < L₀ then (if geSixTile0 L₀ (0, (e1 (q, r)).val) then 1 else 0) +
          (if geSixTile0 L₀ (1, (e1 (q, r)).val) then 1 else 0)
        else (if geSixTile3 (0, ((e1 (q, r)).val - L₀) % 3) then 1 else 0) +
          (if geSixTile3 (1, ((e1 (q, r)).val - L₀) % 3) then 1 else 0)) = 4 := fun q ↦ by
      have h1 : ∀ r : Fin 3, ¬ (e1 (q, r)).val < L₀ := fun r ↦ by
        change ¬ (L₀ + 3 * q.val + r.val < L₀); omega
      have h2 : ∀ r : Fin 3, ((e1 (q, r)).val - L₀) % 3 = r.val := fun r ↦ by
        change (L₀ + 3 * q.val + r.val - L₀) % 3 = r.val; omega
      have hclean : ∑ r : Fin 3,
          (if (e1 (q, r)).val < L₀ then (if geSixTile0 L₀ (0, (e1 (q, r)).val) then 1 else 0) +
            (if geSixTile0 L₀ (1, (e1 (q, r)).val) then 1 else 0)
          else (if geSixTile3 (0, ((e1 (q, r)).val - L₀) % 3) then 1 else 0) +
            (if geSixTile3 (1, ((e1 (q, r)).val - L₀) % 3) then 1 else 0)) =
          ∑ r : Fin 3, ((if geSixTile3 (0, r.val) then 1 else 0) +
            (if geSixTile3 (1, r.val) then 1 else 0)) :=
        Finset.sum_congr rfl fun r _ ↦ by simp only [h1 r, ↓reduceIte, h2 r]
      rw [hclean, Fin.sum_univ_three]; simp [geSixTile3]
    rw [Finset.sum_congr rfl fun q _ ↦ hblock q, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hhead, htail]

private theorem geSixCode_isRedIC {j L₀ k : ℕ}
    (hL0 : L₀ = 3 ∨ L₀ = 4 ∨ L₀ = 5) (hk : 1 ≤ k) (hj : j = L₀ + 3 * k)
    (G : SimpleGraph (Fin 2 × Fin j)) (hG : G = finiteLadder j ∨ G = cylinderGraph j) :
    IsRedundantIdentifyingCode G (geSixCode L₀ j : Set (Fin 2 × Fin j)) := by
  have hadj_G : ∀ u v : Fin 2 × Fin j, G.Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∨
        (G = cylinderGraph j ∧
          ((u.2.val = 0 ∧ v.2.val = j - 1) ∨ (u.2.val = j - 1 ∧ v.2.val = 0))))) := by
    intro u v
    rcases hG with rfl | rfl
    · rw [finiteLadder_adj]
      have hne : finiteLadder j ≠ cylinderGraph j := fun h ↦ by
        have h0 : (cylinderGraph j).Adj (0, ⟨0, by omega⟩) (0, ⟨j - 1, by omega⟩) :=
          (cylinderGraph_adj_bool (by omega) _ _).mpr (by simp [cylAdjBool])
        rw [← h, finiteLadder_adj] at h0
        dsimp only at h0
        omega
      simp only [hne, false_and, or_false]
    · rw [cylinderGraph_adj_bool (by omega)]
      simp only [cylAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, true_and]
  refine isRedIC_of_partition_cross_deg_le_one (part := geSixPart L₀ j)
    (fun a ↦ ?_) (fun u b hub ↦ ?_)
  · by_cases ha0 : a = 0
    · subst ha0
      let emb : Fin 2 × Fin L₀ ≃ geSixPart L₀ j ⁻¹' {0} :=
        { toFun := fun p ↦ ⟨(p.1, ⟨p.2.val, by omega⟩), by
            change geSixPart L₀ j (p.1, ⟨p.2.val, by omega⟩) = 0
            simp only [geSixPart, p.2.isLt, ↓reduceIte]⟩
          invFun := fun x ↦ (x.1.1, ⟨x.1.2.val, by
            have hx : geSixPart L₀ j x.1 = 0 := x.2
            simp only [geSixPart] at hx
            split_ifs at hx with hlt <;> omega⟩)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Fin.ext rfl)
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext rfl)) }
      have hemb_val : ∀ x : Fin 2 × Fin L₀, (emb x).1 = (x.1, ⟨x.2.val, by omega⟩) :=
        fun _ ↦ rfl
      let hiso : finiteLadder L₀ ≃g G.induce (geSixPart L₀ j ⁻¹' {0}) :=
        { toEquiv := emb
          map_rel_iff' := by
            intro x y
            change G.Adj (emb x).1 (emb y).1 ↔ (finiteLadder L₀).Adj x y
            rw [hemb_val x, hemb_val y, hadj_G, finiteLadder_adj]
            have hx : x.2.val < L₀ := x.2.isLt
            have hy : y.2.val < L₀ := y.2.isLt
            have hne_end : ¬ ((x.2.val = 0 ∧ y.2.val = j - 1) ∨
                (x.2.val = j - 1 ∧ y.2.val = 0)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
            simp only [Fin.ext_iff, hne_end, and_false, or_false] }
      have himg : hiso '' {x : Fin 2 × Fin L₀ | geSixTile0 L₀ (x.1, x.2.val) = true} =
          {x : geSixPart L₀ j ⁻¹' {0} | x.1 ∈ (geSixCode L₀ j : Set _)} := by
        ext ⟨⟨c, col⟩, hcol⟩
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, geSixCode,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : col.val < L₀ := by
          change geSixPart L₀ j (c, col) = 0 at hcol
          simp only [geSixPart] at hcol; split_ifs at hcol <;> omega
        simp only [hlt, ↓reduceIte]
        constructor
        · rintro ⟨⟨c', r'⟩, hr', hEq⟩
          have h1 : (hiso (c', r')).1 = (c, col) := congrArg Subtype.val hEq
          change (c', ⟨r'.val, _⟩) = (c, col) at h1
          have hc : c' = c := (Prod.mk.inj h1).1
          have hr : r'.val = col.val := congrArg Fin.val (Prod.mk.inj h1).2
          rwa [← hc, ← hr]
        · intro h
          refine ⟨(c, ⟨col.val, hlt⟩), h, Subtype.ext (Prod.ext rfl (Fin.ext rfl))⟩
      rw [← himg]
      refine (iso_isRedundantIdentifyingCode_iff hiso _).mpr ?_
      rcases hL0 with rfl | rfl | rfl
      · have hEq : {x : Fin 2 × Fin 3 | geSixTile0 3 (x.1, x.2.val) = true} =
            (ladderTile3 : Set (Fin 2 × Fin 3)) := by
          ext ⟨c, r⟩; fin_cases c <;> fin_cases r <;> simp [geSixTile0, ladderTile3]
        exact hEq ▸ isRedIC_ladderTile3
      · have hEq : {x : Fin 2 × Fin 4 | geSixTile0 4 (x.1, x.2.val) = true} =
            (ladderTile4 : Set (Fin 2 × Fin 4)) := by
          ext ⟨c, r⟩; fin_cases c <;> fin_cases r <;> simp [geSixTile0, ladderTile4]
        exact hEq ▸ isRedIC_ladderTile4_path
      · have hEq : {x : Fin 2 × Fin 5 | geSixTile0 5 (x.1, x.2.val) = true} =
            (ladderTile5 : Set (Fin 2 × Fin 5)) := by
          ext ⟨c, r⟩; fin_cases c <;> fin_cases r <;> simp [geSixTile0, ladderTile5]
        exact hEq ▸ isRedIC_ladderTile5_path
    · by_cases hak : a ≤ k
      · let off := L₀ + 3 * (a - 1)
        have hoff : off + 3 ≤ j := by omega
        let emb : Fin 2 × Fin 3 ≃ geSixPart L₀ j ⁻¹' {a} :=
          { toFun := fun p ↦ ⟨(p.1, ⟨off + p.2.val, by omega⟩), by
              change geSixPart L₀ j (p.1, ⟨off + p.2.val, by omega⟩) = a
              simp only [geSixPart, off]
              have h1 : ¬ (L₀ + 3 * (a - 1) + p.2.val < L₀) := by omega
              simp only [h1, ↓reduceIte]; omega⟩
            invFun := fun x ↦ (x.1.1, ⟨x.1.2.val - off, by
              have hx : geSixPart L₀ j x.1 = a := x.2
              simp only [geSixPart] at hx
              split_ifs at hx with hlt
              · exact absurd hx.symm ha0
              · omega⟩)
            left_inv := fun ⟨_, r⟩ ↦ Prod.ext rfl (Fin.ext (by
              change off + r.val - off = r.val; omega))
            right_inv := fun ⟨⟨c, col⟩, hcol⟩ ↦ by
              apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
              change off + (col.val - off) = col.val
              change geSixPart L₀ j (c, col) = a at hcol
              simp only [geSixPart] at hcol
              split_ifs at hcol with hlt
              · exact absurd hcol.symm ha0
              · omega }
        have hemb_val : ∀ x : Fin 2 × Fin 3, (emb x).1 = (x.1, ⟨off + x.2.val, by omega⟩) :=
          fun _ ↦ rfl
        let hiso : finiteLadder 3 ≃g G.induce (geSixPart L₀ j ⁻¹' {a}) :=
          { toEquiv := emb
            map_rel_iff' := by
              intro x y
              change G.Adj (emb x).1 (emb y).1 ↔ (finiteLadder 3).Adj x y
              rw [hemb_val x, hemb_val y, hadj_G, finiteLadder_adj]
              have hne_end : ¬ ((off + x.2.val = 0 ∧ off + y.2.val = j - 1) ∨
                  (off + x.2.val = j - 1 ∧ off + y.2.val = 0)) := by
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
              have hadd1 : (off + x.2.val + 1 = off + y.2.val ∨
                  off + y.2.val + 1 = off + x.2.val) ↔
                  (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := by omega
              have heq_o : off + x.2.val = off + y.2.val ↔ x.2.val = y.2.val := by omega
              simp only [Fin.ext_iff, hne_end, and_false, or_false, hadd1, heq_o] }
        have himg : hiso '' (ladderTile3 : Set (Fin 2 × Fin 3)) =
            {x : geSixPart L₀ j ⁻¹' {a} | x.1 ∈ (geSixCode L₀ j : Set _)} := by
          ext ⟨⟨c, col⟩, hcol⟩
          have hcol_ge : L₀ ≤ col.val := by
            change geSixPart L₀ j (c, col) = a at hcol
            simp only [geSixPart] at hcol
            split_ifs at hcol with hlt
            · exact absurd hcol.symm ha0
            · omega
          have hcol_rng : off ≤ col.val ∧ col.val < off + 3 := by
            change geSixPart L₀ j (c, col) = a at hcol
            simp only [geSixPart] at hcol
            split_ifs at hcol with hlt
            · exact absurd hcol.symm ha0
            · omega
          simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, geSixCode,
            Finset.mem_filter, Finset.mem_univ, true_and, not_lt.mpr hcol_ge, ↓reduceIte]
          have hmod : (col.val - L₀) % 3 = col.val - off := by omega
          rw [hmod]
          constructor
          · rintro ⟨⟨c', r'⟩, hr', hEq⟩
            have h1 : (hiso (c', r')).1 = (c, col) := congrArg Subtype.val hEq
            change (c', ⟨off + r'.val, _⟩) = (c, col) at h1
            have hc : c' = c := (Prod.mk.inj h1).1
            have hr : off + r'.val = col.val := congrArg Fin.val (Prod.mk.inj h1).2
            subst hc
            have hreq : col.val - off = r'.val := by omega
            rw [hreq]
            fin_cases c' <;> fin_cases r' <;> simp [geSixTile3, ladderTile3] at hr' ⊢
          · intro h
            let r : Fin 3 := ⟨col.val - off, by omega⟩
            refine ⟨(c, r), ?_, ?_⟩
            · have hmem : ∀ (c' : Fin 2) (r' : Fin 3),
                  geSixTile3 (c', r'.val) = true → (c', r') ∈ ladderTile3 := by decide
              exact hmem c r h
            · apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
              change off + (col.val - off) = col.val; omega
        rw [← himg]
        exact (iso_isRedundantIdentifyingCode_iff hiso _).mpr isRedIC_ladderTile3
      · have hemp : IsEmpty (geSixPart L₀ j ⁻¹' {a}) := ⟨fun ⟨v, hv⟩ ↦ by
          change geSixPart L₀ j v = a at hv
          simp only [geSixPart] at hv
          have hvlt := v.2.isLt
          split_ifs at hv <;> omega⟩
        rw [isRedundantIdentifyingCode_iff_exists_two]
        exact ⟨fun x ↦ hemp.elim x, fun x ↦ hemp.elim x⟩
  · intro w₁ hw₁ w₂ hw₂
    have h1 := (hadj_G u w₁).mp hw₁.1
    have h2 := (hadj_G u w₂).mp hw₂.1
    have hb1 : geSixPart L₀ j w₁ = b := hw₁.2
    have hb2 : geSixPart L₀ j w₂ = b := hw₂.2
    have hrow1 : u.1 = w₁.1 := by
      rcases h1 with ⟨_, heq⟩ | ⟨hrow, _⟩
      · exfalso; apply hub; rw [← hb1]; simp [geSixPart, heq]
      · exact hrow
    have hrow2 : u.1 = w₂.1 := by
      rcases h2 with ⟨_, heq⟩ | ⟨hrow, _⟩
      · exfalso; apply hub; rw [← hb2]; simp [geSixPart, heq]
      · exact hrow
    have hcol1 : (u.2.val + 1 = w₁.2.val ∨ w₁.2.val + 1 = u.2.val) ∨
        ((u.2.val = 0 ∧ w₁.2.val = j - 1) ∨ (u.2.val = j - 1 ∧ w₁.2.val = 0)) := by
      rcases h1 with ⟨_, heq⟩ | ⟨_, hc⟩
      · exfalso; apply hub; rw [← hb1]; simp [geSixPart, heq]
      · rcases hc with hc | ⟨_, hc⟩ <;> [exact Or.inl hc; exact Or.inr hc]
    have hcol2 : (u.2.val + 1 = w₂.2.val ∨ w₂.2.val + 1 = u.2.val) ∨
        ((u.2.val = 0 ∧ w₂.2.val = j - 1) ∨ (u.2.val = j - 1 ∧ w₂.2.val = 0)) := by
      rcases h2 with ⟨_, heq⟩ | ⟨_, hc⟩
      · exfalso; apply hub; rw [← hb2]; simp [geSixPart, heq]
      · rcases hc with hc | ⟨_, hc⟩ <;> [exact Or.inl hc; exact Or.inr hc]
    apply Prod.ext (hrow1.symm.trans hrow2)
    apply Fin.ext
    by_contra hne_col
    have hp_u : geSixPart L₀ j u ≠ b := hub
    simp only [geSixPart] at hp_u hb1 hb2
    split_ifs at hp_u hb1 hb2 <;> omega

/-- Helper: build the optimal simultaneous RED:IC on `finiteLadder j` and `cylinderGraph j`
for `j = L₀ + 3 * k` (`L₀ ∈ {3, 4, 5}`, `k ≥ 1`). -/
private theorem exists_optimal_ladder_and_cylinder_code_ge_six {j L₀ k : ℕ}
    (hL0 : L₀ = 3 ∨ L₀ = 4 ∨ L₀ = 5) (hk : 1 ≤ k) (hj : j = L₀ + 3 * k) :
    ∃ S : Finset (Fin 2 × Fin j),
      S.card = (if L₀ = 3 then 4 else if L₀ = 4 then 6 else 7) + 4 * k ∧
      IsRedundantIdentifyingCode (finiteLadder j) (S : Set (Fin 2 × Fin j)) ∧
      IsRedundantIdentifyingCode (cylinderGraph j) (S : Set (Fin 2 × Fin j)) :=
  ⟨geSixCode L₀ j, geSixCode_card hL0 hj,
    geSixCode_isRedIC hL0 hk hj (finiteLadder j) (Or.inl rfl),
    geSixCode_isRedIC hL0 hk hj (cylinderGraph j) (Or.inr rfl)⟩

/-- Helper: given any `j ≥ 4`, build a single RED:IC of size `⌈(2/3)*(2j)⌉₊` that works
SIMULTANEOUSLY for `finiteLadder j` AND `cylinderGraph j`. -/
private theorem exists_optimal_ladder_and_cylinder_code {j : ℕ} (hj : 4 ≤ j) :
    ∃ S : Finset (Fin 2 × Fin j),
      S.card = ⌈(2 : ℝ) / 3 * ((2 * j : ℕ) : ℝ)⌉₊ ∧
      IsRedundantIdentifyingCode (finiteLadder j) (S : Set (Fin 2 × Fin j)) ∧
      IsRedundantIdentifyingCode (cylinderGraph j) (S : Set (Fin 2 × Fin j)) := by
  have hceil_formula : ∀ m : ℕ, ⌈(2 : ℝ) / 3 * ((2 * m : ℕ) : ℝ)⌉₊ =
      4 * (m / 3) + (if m % 3 = 0 then 0 else if m % 3 = 1 then 2 else 3) := fun m ↦ by
    let target := 4 * (m / 3) + (if m % 3 = 0 then 0 else if m % 3 = 1 then 2 else 3)
    have h1 : 4 * m ≤ 3 * target := by simp only [target]; split_ifs <;> omega
    have h2 : target = 0 ∨ 3 * (target - 1) < 4 * m := by
      simp only [target]; split_ifs <;> omega
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    refine le_antisymm ?_ ?_
    · refine Nat.ceil_le.mpr ?_
      change (2 : ℝ) / 3 * ((2 * m : ℕ) : ℝ) ≤ (target : ℝ)
      have h1r : (4 : ℝ) * (m : ℝ) ≤ 3 * (target : ℝ) := by exact_mod_cast h1
      rw [h2m]; linarith
    · rcases h2 with h0 | hlt
      · omega
      · by_contra hbad
        push Not at hbad
        have hle := Nat.ceil_le.mp (show ⌈(2 : ℝ) / 3 * ((2 * m : ℕ) : ℝ)⌉₊ ≤ target - 1 by omega)
        have h2r : (3 : ℝ) * ((target - 1 : ℕ) : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hlt
        rw [h2m] at hle; linarith
  by_cases hj4 : j = 4
  · subst hj4
    refine ⟨ladderTile4, ?_, isRedIC_ladderTile4_path, isRedIC_ladderTile4_cycle⟩
    rw [hceil_formula 4]; decide
  · by_cases hj5 : j = 5
    · subst hj5
      refine ⟨ladderTile5, ?_, isRedIC_ladderTile5_path, isRedIC_ladderTile5_cycle⟩
      rw [hceil_formula 5]; decide
    · let L₀ : ℕ := if j % 3 = 0 then 3 else if j % 3 = 1 then 4 else 5
      let k : ℕ := (j - L₀) / 3
      have hL0 : L₀ = 3 ∨ L₀ = 4 ∨ L₀ = 5 := by simp only [L₀]; split_ifs <;> omega
      have hk : 1 ≤ k := by simp only [k, L₀]; split_ifs <;> omega
      have hjeq : j = L₀ + 3 * k := by simp only [k, L₀]; split_ifs <;> omega
      obtain ⟨S, hScard, hP, hC⟩ := exists_optimal_ladder_and_cylinder_code_ge_six hL0 hk hjeq
      refine ⟨S, ?_, hP, hC⟩
      rw [hScard, hceil_formula j]
      simp only [L₀, k]; split_ifs <;> omega

/-- **Theorem 9** (`paper.md:222`, finite ladders): for all $j \ge 4$,
$\mathrm{RED:IC}(P_2 \square P_j) = \lceil \frac{2}{3} (2j) \rceil$. -/
theorem redIcNum_finiteLadder {j : ℕ} (hj : 4 ≤ j) :
    redIcNum (finiteLadder j) = ⌈(2 : ℝ) / 3 * ((2 * j : ℕ) : ℝ)⌉₊ := by
  obtain ⟨S₀, hS0_card, hS0_red, _⟩ := exists_optimal_ladder_and_cylinder_code hj
  refine le_antisymm ?_ ?_
  · exact hS0_card ▸ redIcNum_le_of_isRedIC hS0_red
  · refine le_redIcNum_of_forall ⟨(S₀ : Set _), hS0_red⟩ fun S hS ↦ ?_
    -- Tile copies of `S` end-to-end along `infLadder` using
    -- `isRedIC_of_partition_cross_deg_le_one`!
    have hj0 : 0 < j := by omega
    let S_inf : Set (Fin 2 × ℤ) := {v | (v.1, ⟨(v.2 % (j : ℤ)).toNat, emod_toNat_lt hj0 v.2⟩) ∈ S}
    let part : Fin 2 × ℤ → ℤ := fun v ↦ v.2 / (j : ℤ)
    have hS_inf_red : IsRedundantIdentifyingCode infLadder S_inf := by
      refine isRedIC_of_partition_cross_deg_le_one (part := part) (fun q ↦ ?_) (fun u q' hq ↦ ?_)
      · let emb : Fin 2 × Fin j ≃ part ⁻¹' {q} :=
          { toFun := fun ⟨c, r⟩ ↦ ⟨(c, (j : ℤ) * q + r.val), mul_add_ediv_eq hj0 q r⟩
            invFun := fun ⟨⟨c, col⟩, _⟩ ↦ (c, ⟨(col % (j : ℤ)).toNat, emod_toNat_lt hj0 col⟩)
            left_inv := fun ⟨c, r⟩ ↦ Prod.ext rfl (Fin.ext (mul_add_emod_toNat_eq q r))
            right_inv := fun ⟨⟨c, col⟩, hcol⟩ ↦ by
              apply Subtype.ext; refine Prod.ext rfl ?_
              change (j : ℤ) * q + ((col % (j : ℤ)).toNat : ℤ) = col
              change col / (j : ℤ) = q at hcol
              rw [← hcol, ediv_mul_add_toNat_emod hj0 col] }
        let hiso : finiteLadder j ≃g infLadder.induce (part ⁻¹' {q}) :=
          { toEquiv := emb
            map_rel_iff' := by
              intro x y
              change infLadder.Adj (emb x).1 (emb y).1 ↔ (finiteLadder j).Adj x y
              rw [infLadder_adj, finiteLadder_adj]
              simp only [emb, Equiv.coe_fn_mk, Fin.ext_iff]
              have h1 : (j : ℤ) * q + x.2.val = (j : ℤ) * q + y.2.val ↔ x.2.val = y.2.val := by
                omega
              have h2 : |((j : ℤ) * q + x.2.val) - ((j : ℤ) * q + y.2.val)| = 1 ↔
                  (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := by
                rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
              rw [h1, h2] }
        have himg : hiso '' (S : Set (Fin 2 × Fin j)) = {x : part ⁻¹' {q} | x.1 ∈ S_inf} := by
          ext ⟨⟨c, col⟩, hcol⟩
          simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, S_inf]
          constructor
          · rintro ⟨⟨c', r'⟩, hr', hEq⟩
            have hc : c' = c := by
              have := congrArg (fun t : part ⁻¹' {q} ↦ t.1.1) hEq; simpa [hiso, emb] using this
            have hr : (j : ℤ) * q + r'.val = col := by
              have := congrArg (fun t : part ⁻¹' {q} ↦ t.1.2) hEq; simpa [hiso, emb] using this
            subst hc
            have hrem : (col % (j : ℤ)).toNat = r'.val := by
              rw [← hr]; exact mul_add_emod_toNat_eq q r'
            have hfin : (⟨(col % (j : ℤ)).toNat, emod_toNat_lt hj0 col⟩ : Fin j) = r' :=
              Fin.ext hrem
            rwa [hfin]
          · intro h
            refine ⟨(c, ⟨(col % (j : ℤ)).toNat, emod_toNat_lt hj0 col⟩), h, ?_⟩
            apply Subtype.ext; refine Prod.ext rfl ?_
            change (j : ℤ) * q + ((col % (j : ℤ)).toNat : ℤ) = col
            change col / (j : ℤ) = q at hcol
            rw [← hcol, ediv_mul_add_toNat_emod hj0 col]
        rw [← himg]
        exact (iso_isRedundantIdentifyingCode_iff hiso _).mpr hS
      · intro w₁ hw₁ w₂ hw₂
        have h1 := infLadder_adj.mp hw₁.1
        have h2 := infLadder_adj.mp hw₂.1
        have hp1 : w₁.2 / (j : ℤ) = q' := hw₁.2
        have hp2 : w₂.2 / (j : ℤ) = q' := hw₂.2
        have hpu : u.2 / (j : ℤ) ≠ q' := hq
        have hrow1 : u.1 = w₁.1 ∧ |u.2 - w₁.2| = 1 := by
          rcases h1 with ⟨_, heq⟩ | h
          · exact absurd (heq ▸ hp1) hpu
          · exact h
        have hrow2 : u.1 = w₂.1 ∧ |u.2 - w₂.2| = 1 := by
          rcases h2 with ⟨_, heq⟩ | h
          · exact absurd (heq ▸ hp2) hpu
          · exact h
        have h1b := (ediv_eq_iff_mem_Icc hj0 w₁.2 q').mp hp1
        have h2b := (ediv_eq_iff_mem_Icc hj0 w₂.2 q').mp hp2
        have hub : ¬ ((j : ℤ) * q' ≤ u.2 ∧ u.2 ≤ (j : ℤ) * q' + (j : ℤ) - 1) :=
          fun h ↦ hpu ((ediv_eq_iff_mem_Icc hj0 u.2 q').mpr h)
        have ha1 := hrow1.2; have ha2 := hrow2.2
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at ha1 ha2
        apply Prod.ext (hrow1.1.symm.trans hrow2.1)
        omega
    -- Compute codeDensity infLadder S_inf = |S| / (2*j) via tile partition!
    let T : ℤ → Set (Fin 2 × ℤ) := fun q ↦ {v | v.2 / (j : ℤ) = q}
    have hdens : codeDensity infLadder S_inf = (S.card : ℝ) / ((2 * j : ℕ) : ℝ) := by
      refine hasSlowGrowth_infLadder.codeDensity_eq_of_tile_partition (Δ := 3) (T := T)
        (fun v ↦ by rw [infLadder_encard_neighborSet]; rfl)
        (fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun v h1 h2 ↦ hne (h1.symm.trans h2))
        (by ext v; simp only [Set.mem_iUnion, T, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact ⟨v.2 / (j : ℤ), rfl⟩) (d := j) (m := 2 * j) (a := S.card) (by omega)
        (fun q u hu v hv ↦ by
          rw [infLadder_dist]
          have hu' := (ediv_eq_iff_mem_Icc hj0 u.2 q).mp hu
          have hv' := (ediv_eq_iff_mem_Icc hj0 v.2 q).mp hv
          split_ifs <;> omega)
        (fun q ↦ ?_) (fun q ↦ ?_)
      · let F : Finset (Fin 2 × ℤ) :=
          (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc ((j : ℤ) * q) ((j : ℤ) * q + j - 1))
        have hEq : T q = (F : Set _) := by
          ext ⟨c, col⟩
          simp only [T, F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.mem_Icc, ediv_eq_iff_mem_Icc hj0]
        rw [hEq]
        refine ⟨F.finite_toSet, ?_⟩
        rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Int.card_Icc]; omega
      · let f : Fin 2 × Fin j ↪ Fin 2 × ℤ :=
          ⟨fun p ↦ (p.1, (j : ℤ) * q + p.2.val), fun p₁ p₂ h ↦ by
            rcases p₁ with ⟨c₁, r₁⟩; rcases p₂ with ⟨c₂, r₂⟩
            have h1 : c₁ = c₂ := (Prod.mk.inj h).1
            have h2 : (j : ℤ) * q + (r₁.val : ℤ) = (j : ℤ) * q + (r₂.val : ℤ) := (Prod.mk.inj h).2
            refine Prod.ext h1 (Fin.ext ?_); dsimp only; omega⟩
        have hEq : S_inf ∩ T q = ((S.map f : Finset _) : Set _) := by
          ext ⟨c, col⟩
          simp only [Set.mem_inter_iff, S_inf, T, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map,
            f]
          constructor
          · rintro ⟨hmem, hq⟩
            refine ⟨(c, ⟨(col % (j : ℤ)).toNat, emod_toNat_lt hj0 col⟩), hmem,
              Prod.ext rfl ?_⟩
            change (j : ℤ) * q + ((col % (j : ℤ)).toNat : ℤ) = col
            rw [← hq, ediv_mul_add_toNat_emod hj0 col]
          · rintro ⟨⟨c', r'⟩, hr', hEq'⟩
            rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
            refine ⟨?_, mul_add_ediv_eq hj0 q r'⟩
            have hfin : (⟨(((j : ℤ) * q + r'.val) % (j : ℤ)).toNat,
                emod_toNat_lt hj0 _⟩ : Fin j) = r' := Fin.ext (mul_add_emod_toNat_eq q r')
            rwa [hfin]
        rw [hEq, Set.ncard_coe_finset, Finset.card_map]
    have hge := two_thirds_le_codeDensity_infLadder hS_inf_red
    rw [hdens] at hge
    have hpos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Nat.ceil_le.mpr (by rw [le_div_iff₀ hpos] at hge; linarith)

/-- **Theorem 9** (`paper.md:222`, cylinders): for all $j \ge 4$,
$\mathrm{RED:IC}(P_2 \square C_j) = \lceil \frac{2}{3} (2j) \rceil$. -/
theorem redIcNum_cylinderGraph {j : ℕ} (hj : 4 ≤ j) :
    redIcNum (cylinderGraph j) = ⌈(2 : ℝ) / 3 * ((2 * j : ℕ) : ℝ)⌉₊ := by
  obtain ⟨S₀, hS0_card, _, hS0_red⟩ := exists_optimal_ladder_and_cylinder_code hj
  refine le_antisymm ?_ ?_
  · exact hS0_card ▸ redIcNum_le_of_isRedIC hS0_red
  · by_cases hj4 : j = 4
    · subst hj4
      classical
      have hceil6 : ⌈(2 : ℝ) / 3 * ((2 * 4 : ℕ) : ℝ)⌉₊ = 6 := by
        refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
        by_contra hlt; push Not at hlt
        have := Nat.ceil_le.mp (show ⌈(2 : ℝ) / 3 * ((2 * 4 : ℕ) : ℝ)⌉₊ ≤ 5 by omega)
        norm_num at this
      rw [hceil6]
      refine le_redIcNum_of_forall ⟨(S₀ : Set _), hS0_red⟩ fun S hS ↦ ?_
      by_contra hlt
      push Not at hlt
      have h4 : 4 ≤ S.card := four_le_card_of_isRedIC hS
      have hcl_card : ∀ v : Fin 2 × Fin 4, (Finset.univ.filter fun w ↦
          w = v ∨ (cylinderGraph 4).Adj v w).card = 4 := fun v ↦ by
        have hbool : ∀ u : Fin 2 × Fin 4, (Finset.univ.filter fun w ↦
            (decide (w = u) || cylAdjBool 4 u w) = true).card = 4 := by decide
        have heq : (Finset.univ.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w) =
            (Finset.univ.filter fun w ↦ (decide (w = v) || cylAdjBool 4 v w) = true) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
            decide_eq_true_eq, cylinderGraph_adj_bool (by omega : 3 ≤ 4)]
        rw [heq, hbool v]
      let dom : (Fin 2 × Fin 4) → ℕ := fun v ↦
        (S.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w).card
      have hdom_ge2 : ∀ v, 2 ≤ dom v := fun v ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom v)
        have hsub : ({a, b} : Finset _) ⊆ S.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha.2, ha.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hb.2, hb.1⟩
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      have hsum_dom : ∑ v : Fin 2 × Fin 4, dom v = 4 * S.card := by
        calc ∑ v : Fin 2 × Fin 4, dom v
            = ∑ v : Fin 2 × Fin 4, ∑ w ∈ S, if w = v ∨ (cylinderGraph 4).Adj v w then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ ↦ by simp [dom]
          _ = ∑ w ∈ S, ∑ v : Fin 2 × Fin 4, if w = v ∨ (cylinderGraph 4).Adj v w then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ w ∈ S, (Finset.univ.filter fun v ↦ v = w ∨ (cylinderGraph 4).Adj w v).card := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                have : (w = v ∨ (cylinderGraph 4).Adj v w) ↔
                  (v = w ∨ (cylinderGraph 4).Adj w v) := by
                  rw [eq_comm, SimpleGraph.adj_comm]
                exact if_congr this rfl rfl
          _ = ∑ _w ∈ S, 4 := Finset.sum_congr rfl fun w _ ↦ hcl_card w
          _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hdom_edge : ∀ u ∈ S, ∀ v ∈ S, (cylinderGraph 4).Adj u v →
          6 ≤ dom u + dom v := fun u hu v hv huv ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished huv.ne)
        let Au := S.filter fun w ↦ w = u ∨ (cylinderGraph 4).Adj u w
        let Av := S.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w
        have huv_inter : ({u, v} : Finset _) ⊆ Au ∩ Av := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩,
              Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩,
              Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩⟩
        have h2int : 2 ≤ (Au ∩ Av).card := (Finset.card_pair huv.ne).symm.trans_le
          (Finset.card_le_card huv_inter)
        have hsd_sub : ({a, b} : Finset _) ⊆ (Au \ Av) ∪ (Av \ Au) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h1.2, h1.1⟩, fun hm ↦
                  h2 ⟨(Finset.mem_filter.mp hm).2, Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h1.2, h1.1⟩, fun hm ↦
                  h2 ⟨(Finset.mem_filter.mp hm).2, Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1⟩⟩)
          · rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h1.2, h1.1⟩, fun hm ↦
                  h2 ⟨(Finset.mem_filter.mp hm).2, Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h1.2, h1.1⟩, fun hm ↦
                  h2 ⟨(Finset.mem_filter.mp hm).2, Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1⟩⟩)
        have hdisj : Disjoint (Au \ Av) (Av \ Au) := Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have h2sd : 2 ≤ (Au \ Av).card + (Av \ Au).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsd_sub)
        have hu_eq : (Au \ Av).card + (Au ∩ Av).card = Au.card :=
          Finset.card_sdiff_add_card_inter _ _
        have hv_eq : (Av \ Au).card + (Au ∩ Av).card = Av.card := by
          rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
        change 6 ≤ Au.card + Av.card
        omega
      have hsum_exc : ∑ v : Fin 2 × Fin 4, (dom v - 2) ≤ 4 := by
        have h1 : ∑ v : Fin 2 × Fin 4, (dom v - 2) + ∑ _v : Fin 2 × Fin 4, 2 =
            ∑ v : Fin 2 × Fin 4, dom v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdom_ge2 v)
        have h2 : ∑ _v : Fin 2 × Fin 4, 2 = 16 := by decide
        omega
      by_cases hex4 : ∃ v ∈ S, dom v = 4
      · obtain ⟨v, hvS, hdv4⟩ := hex4
        let Nv : Finset (Fin 2 × Fin 4) :=
          Finset.univ.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w
        have hNv_sub : Nv ⊆ S := by
          have hsub : S.filter (fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w) ⊆ Nv := fun w hw ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcl_card v]; exact hdv4.ge)
          exact heq ▸ Finset.filter_subset _ S
        let a : Fin 2 × Fin 4 := (v.1 + 1, v.2 + 2)
        have hdisj_a : ∀ w : Fin 2 × Fin 4,
            (w = a ∨ (cylinderGraph 4).Adj a w) → ¬ (w = v ∨ (cylinderGraph 4).Adj v w) := by
          have hdec : ∀ u w : Fin 2 × Fin 4,
              (decide (w = (u.1 + 1, u.2 + 2)) || cylAdjBool 4 (u.1 + 1, u.2 + 2) w) = true →
                (decide (w = u) || cylAdjBool 4 u w) = false := by decide
          intro w hwa hwv
          have h1 : (decide (w = a) || cylAdjBool 4 a w) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq,
              ← cylinderGraph_adj_bool (by omega : 3 ≤ 4)]; exact hwa
          have h2 : (decide (w = v) || cylAdjBool 4 v w) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq,
              ← cylinderGraph_adj_bool (by omega : 3 ≤ 4)]; exact hwv
          exact absurd (hdec v w h1) (by rw [h2]; decide)
        have hdom_a_le : dom a ≤ (S \ Nv).card := by
          dsimp only [dom]
          refine Finset.card_le_card fun w hw ↦ ?_
          rcases Finset.mem_filter.mp hw with ⟨hwS, hwa⟩
          exact Finset.mem_sdiff.mpr ⟨hwS, fun hwN ↦ hdisj_a w hwa (Finset.mem_filter.mp hwN).2⟩
        have hsdiff : (S \ Nv).card = S.card - 4 := by
          rw [Finset.card_sdiff_of_subset hNv_sub, hcl_card v]
        have ha2 := hdom_ge2 a
        omega
      · have hdom_le3 : ∀ v ∈ S, dom v ≤ 3 := fun v hv ↦ by
          have hle4 : dom v ≤ 4 := by
            calc dom v ≤ (Finset.univ.filter fun w ↦ w = v ∨ (cylinderGraph 4).Adj v w).card :=
                  Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hw).2⟩
              _ = 4 := hcl_card v
          have hne4 : dom v ≠ 4 := fun h ↦ hex4 ⟨v, hv, h⟩
          omega
        have hdom_eq3 : ∀ u ∈ S, dom u = 3 := fun u hu ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom u)
          obtain ⟨v, hvS, huv⟩ : ∃ v ∈ S, (cylinderGraph 4).Adj u v := by
            by_cases hau : a = u
            · exact ⟨b, Finset.mem_coe.mp hb.2, hb.1.resolve_left fun h ↦ hab (hau.trans h.symm)⟩
            · exact ⟨a, Finset.mem_coe.mp ha.2, ha.1.resolve_left hau⟩
          have h6 := hdom_edge u hu v hvS huv
          have h3u := hdom_le3 u hu
          have h3v := hdom_le3 v hvS
          omega
        have hS_le4 : S.card ≤ 4 := by
          have hsub_exc : S.card ≤ ∑ v : Fin 2 × Fin 4, (dom v - 2) := by
            calc S.card = ∑ _v ∈ S, 1 := by simp
              _ = ∑ v ∈ S, (dom v - 2) := Finset.sum_congr rfl fun v hv ↦ by rw [hdom_eq3 v hv]
              _ ≤ ∑ v : Fin 2 × Fin 4, (dom v - 2) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          omega
        have hS_eq4 : S.card = 4 := by omega
        have hsum_split : ∑ v ∈ S, dom v + ∑ v ∈ Finset.univ \ S, dom v = 16 := by
          have h1 := Finset.sum_union (f := dom)
            (s₁ := S) (s₂ := Finset.univ \ S) Finset.disjoint_sdiff
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ S)] at h1
          rw [← h1, hsum_dom, hS_eq4]
        have hsum_S : ∑ v ∈ S, dom v = 12 := by
          rw [Finset.sum_congr rfl fun v hv ↦ hdom_eq3 v hv, Finset.sum_const, smul_eq_mul, hS_eq4]
        have hsum_Sc : 8 ≤ ∑ v ∈ Finset.univ \ S, dom v := by
          have hcard_Sc : (Finset.univ \ S).card = 4 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS_eq4]
          calc 8 = ∑ _v ∈ Finset.univ \ S, 2 := by rw [Finset.sum_const, hcard_Sc]; decide
            _ ≤ ∑ v ∈ Finset.univ \ S, dom v := Finset.sum_le_sum fun v _ ↦ hdom_ge2 v
        omega
    · -- General case j ≥ 5: lift S periodically to infLadder via the covering map!
      have hj5 : 5 ≤ j := by omega
      have hj0 : 0 < j := by omega
      refine le_redIcNum_of_forall ⟨(S₀ : Set _), hS0_red⟩ fun S hS ↦ ?_
      let π : Fin 2 × ℤ → Fin 2 × Fin j :=
        fun v ↦ (v.1, ⟨(v.2 % (j : ℤ)).toNat, emod_toNat_lt hj0 v.2⟩)
      let S_inf : Set (Fin 2 × ℤ) := {v | π v ∈ S}
      have hπ_succ : ∀ a : ℤ,
          ((π (0, a + 1)).2.val = (π (0, a)).2.val + 1) ∨
          ((π (0, a)).2.val = j - 1 ∧ (π (0, a + 1)).2.val = 0) := fun a ↦ by
        simp only [π]
        have h0 : 0 ≤ a % (j : ℤ) := Int.emod_nonneg a (by omega)
        have h1 : a % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos a (by omega)
        rw [emod_add_one_eq hj0 a]
        split_ifs with hw
        · right; omega
        · left; omega
      have hπ_adj : ∀ u v : Fin 2 × ℤ, infLadder.Adj u v → (cylinderGraph j).Adj (π u) (π v) := by
        intro u v huv
        rw [cylinderGraph_adj_bool (by omega : 3 ≤ j)]
        simp only [cylAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        rcases infLadder_adj.mp huv with ⟨hb, hcol⟩ | ⟨hb, hdist⟩
        · left; exact ⟨hb, by simp [π, hcol]⟩
        · right
          refine ⟨hb, ?_⟩
          rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdist
          have hcases : u.2 = v.2 + 1 ∨ v.2 = u.2 + 1 := by omega
          rcases hcases with h1 | h2
          · have hs := hπ_succ v.2
            simp only [π] at hs ⊢
            rw [h1]; rcases hs with hs | ⟨hs1, hs2⟩ <;> [exact Or.inl (Or.inr hs.symm);
              exact Or.inr (Or.inl ⟨hs2, hs1⟩)]
          · have hs := hπ_succ u.2
            simp only [π] at hs ⊢
            rw [h2]; rcases hs with hs | ⟨hs1, hs2⟩ <;> [exact Or.inl (Or.inl hs.symm);
              exact Or.inr (Or.inr ⟨hs1, hs2⟩)]
      have hπ_nb_bij : ∀ u : Fin 2 × ℤ, Set.BijOn π (closedNeighborSet infLadder u)
          (closedNeighborSet (cylinderGraph j) (π u)) := by
        intro u
        refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun y hy ↦ ?_⟩
        · rcases hw with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr (hπ_adj u w hadj)
        · have hd1 : |u.2 - w₁.2| ≤ 1 := by
            rcases hw₁ with rfl | hadj
            · simp
            · rcases infLadder_adj.mp hadj with ⟨_, hcol⟩ | ⟨_, h⟩
              · rw [hcol]; simp
              · rw [h]
          have hd2 : |u.2 - w₂.2| ≤ 1 := by
            rcases hw₂ with rfl | hadj
            · simp
            · rcases infLadder_adj.mp hadj with ⟨_, hcol⟩ | ⟨_, h⟩
              · rw [hcol]; simp
              · rw [h]
          have hr1 : w₁.1 = w₂.1 := (Prod.mk.inj heq).1
          have hc1 : (w₁.2 % (j : ℤ)).toNat = (w₂.2 % (j : ℤ)).toNat :=
            congrArg Fin.val (Prod.mk.inj heq).2
          have hmod : w₁.2 % (j : ℤ) = w₂.2 % (j : ℤ) := by
            have := Int.emod_nonneg w₁.2 (by omega : (j : ℤ) ≠ 0)
            have := Int.emod_nonneg w₂.2 (by omega : (j : ℤ) ≠ 0)
            omega
          rw [abs_le] at hd1 hd2
          obtain ⟨t, ht⟩ := Int.ModEq.dvd hmod.symm
          have ht0 : t = 0 := by nlinarith
          rw [ht0, mul_zero] at ht
          exact Prod.ext hr1 (by omega)
        · rcases hy with rfl | hadj
          · exact ⟨u, Or.inl rfl, rfl⟩
          · rw [SimpleGraph.mem_neighborSet, cylinderGraph_adj_bool (by omega : 3 ≤ j)] at hadj
            simp only [cylAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
              beq_iff_eq] at hadj
            rcases hadj with ⟨hb, hcol⟩ | ⟨hb, hcyc⟩
            · exact ⟨(y.1, u.2), Or.inr (infLadder_adj.mpr (Or.inl ⟨hb, rfl⟩)),
                Prod.ext rfl hcol⟩
            · have hpu : (π (u.1, u.2)).2 = (π u).2 := rfl
              have hsucc_eq : ∀ a : ℤ,
                  (π (u.1, a + 1)).2.val =
                    if (π (u.1, a)).2.val + 1 = j then 0 else (π (u.1, a)).2.val + 1 := fun a ↦ by
                have h0 : 0 ≤ a % (j : ℤ) := Int.emod_nonneg a (by omega)
                have h1 : a % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos a (by omega)
                simp only [π]
                rw [emod_add_one_eq hj0 a]
                split_ifs <;> omega
              rcases hcyc with (hinc | hdec) | (⟨h0, hm⟩ | ⟨hm, h0⟩)
              · refine ⟨(u.1, u.2 + 1), Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
                  Prod.ext hb (Fin.ext ?_)⟩
                have hs := hsucc_eq u.2; rw [hpu] at hs
                have hy := y.2.isLt; split_ifs at hs <;> omega
              · refine ⟨(u.1, u.2 - 1), Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
                  Prod.ext hb (Fin.ext ?_)⟩
                have hs := hsucc_eq (u.2 - 1)
                have h2 : u.2 - 1 + 1 = u.2 := by omega
                rw [h2, hpu] at hs
                have hlt := (π (u.1, u.2 - 1)).2.isLt
                split_ifs at hs <;> omega
              · refine ⟨(u.1, u.2 - 1), Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
                  Prod.ext hb (Fin.ext ?_)⟩
                have hs := hsucc_eq (u.2 - 1)
                have h2 : u.2 - 1 + 1 = u.2 := by omega
                rw [h2, hpu] at hs
                have hlt := (π (u.1, u.2 - 1)).2.isLt
                split_ifs at hs <;> omega
              · refine ⟨(u.1, u.2 + 1), Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
                  Prod.ext hb (Fin.ext ?_)⟩
                have hs := hsucc_eq u.2; rw [hpu] at hs
                split_ifs at hs <;> omega
      have hS_inf_red : IsRedundantIdentifyingCode infLadder S_inf := by
        refine isRedundantIdentifyingCode_of_edist_le_two (fun u ↦ ?_) (fun u v huv hed ↦ ?_)
        · obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom (π u))
          obtain ⟨ua, hua_nb, hua_eq⟩ := (hπ_nb_bij u).surjOn ha.1
          obtain ⟨ub, hub_nb, hub_eq⟩ := (hπ_nb_bij u).surjOn hb.1
          rw [isAtLeastKDominated_two_iff]
          exact ⟨ua, ⟨hua_nb, by change π ua ∈ S; rw [hua_eq]; exact Finset.mem_coe.mp ha.2⟩,
            ub, ⟨hub_nb, by change π ub ∈ S; rw [hub_eq]; exact Finset.mem_coe.mp hb.2⟩,
            fun heq ↦ hab (hua_eq.symm.trans (heq ▸ hub_eq))⟩
        · have hd_col : |u.2 - v.2| ≤ 2 := by
            rw [infLadder_edist] at hed
            have hle := Nat.cast_le.mp hed
            rw [abs_le]; split_ifs at hle <;> omega
          have hπ_ne : π u ≠ π v := fun heq ↦ by
            have hr := (Prod.mk.inj heq).1
            have hc : (u.2 % (j : ℤ)).toNat = (v.2 % (j : ℤ)).toNat :=
              congrArg Fin.val (Prod.mk.inj heq).2
            have hmod : u.2 % (j : ℤ) = v.2 % (j : ℤ) := by
              have := Int.emod_nonneg u.2 (by omega : (j : ℤ) ≠ 0)
              have := Int.emod_nonneg v.2 (by omega : (j : ℤ) ≠ 0)
              omega
            rw [abs_le] at hd_col
            obtain ⟨t, ht⟩ := Int.ModEq.dvd hmod.symm
            have ht0 : t = 0 := by nlinarith
            rw [ht0, mul_zero] at ht
            exact huv (Prod.ext hr (by omega))
          obtain ⟨a, ha, b, hb, hab⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished hπ_ne)
          have hlift : ∀ z : Fin 2 × Fin j,
              z ∈ identifyingSet (cylinderGraph j) (S : Set _) (π u) ∆
                  identifyingSet (cylinderGraph j) (S : Set _) (π v) →
              ∃ w : Fin 2 × ℤ, π w = z ∧
                w ∈ identifyingSet infLadder S_inf u ∆ identifyingSet infLadder S_inf v := by
            intro z hz
            rcases hz with ⟨⟨hzu, hzS⟩, hznv⟩ | ⟨⟨hzv, hzS⟩, hznu⟩
            · obtain ⟨w, hwu, hwz⟩ := (hπ_nb_bij u).surjOn hzu
              refine ⟨w, hwz, Or.inl ⟨⟨hwu, by
                  change π w ∈ S; rw [hwz]; exact Finset.mem_coe.mp hzS⟩, fun ⟨hwv, _⟩ ↦ ?_⟩⟩
              exact hznv ⟨hwz ▸ (hπ_nb_bij v).mapsTo hwv, hzS⟩
            · obtain ⟨w, hwv, hwz⟩ := (hπ_nb_bij v).surjOn hzv
              refine ⟨w, hwz, Or.inr ⟨⟨hwv, by
                  change π w ∈ S; rw [hwz]; exact Finset.mem_coe.mp hzS⟩, fun ⟨hwu, _⟩ ↦ ?_⟩⟩
              exact hznu ⟨hwz ▸ (hπ_nb_bij u).mapsTo hwu, hzS⟩
          obtain ⟨wa, hwa_eq, hwa⟩ := hlift a ha
          obtain ⟨wb, hwb_eq, hwb⟩ := hlift b hb
          rw [isKDistinguished_two_iff]
          exact ⟨wa, hwa, wb, hwb, fun h ↦ hab (hwa_eq.symm.trans (h ▸ hwb_eq))⟩
      -- Compute density of S_inf = |S| / (2*j) via the same tile partition T q = {v | v.2 / j = q}!
      let T : ℤ → Set (Fin 2 × ℤ) := fun q ↦ {v | v.2 / (j : ℤ) = q}
      have hdens : codeDensity infLadder S_inf = (S.card : ℝ) / ((2 * j : ℕ) : ℝ) := by
        refine hasSlowGrowth_infLadder.codeDensity_eq_of_tile_partition (Δ := 3) (T := T)
          (fun v ↦ by rw [infLadder_encard_neighborSet]; rfl)
          (fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun v h1 h2 ↦ hne (h1.symm.trans h2))
          (by ext v; simp only [Set.mem_iUnion, T, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact ⟨v.2 / (j : ℤ), rfl⟩) (d := j) (m := 2 * j) (a := S.card) (by omega)
          (fun q u hu v hv ↦ by
            rw [infLadder_dist]
            have hu' := (ediv_eq_iff_mem_Icc hj0 u.2 q).mp hu
            have hv' := (ediv_eq_iff_mem_Icc hj0 v.2 q).mp hv
            split_ifs <;> omega)
          (fun q ↦ ?_) (fun q ↦ ?_)
        · let F : Finset (Fin 2 × ℤ) :=
            (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc ((j : ℤ) * q) ((j : ℤ) * q + j - 1))
          have hEq : T q = (F : Set _) := by
            ext ⟨c, col⟩
            simp only [T, F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
              true_and, Finset.mem_Icc, ediv_eq_iff_mem_Icc hj0]
          rw [hEq]
          refine ⟨F.finite_toSet, ?_⟩
          rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            Int.card_Icc]; omega
        · let f : Fin 2 × Fin j ↪ Fin 2 × ℤ :=
            ⟨fun p ↦ (p.1, (j : ℤ) * q + p.2.val), fun p₁ p₂ h ↦ by
              rcases p₁ with ⟨c₁, r₁⟩; rcases p₂ with ⟨c₂, r₂⟩
              have h1 : c₁ = c₂ := (Prod.mk.inj h).1
              have h2 : (j : ℤ) * q + (r₁.val : ℤ) = (j : ℤ) * q + (r₂.val : ℤ) :=
                (Prod.mk.inj h).2
              refine Prod.ext h1 (Fin.ext ?_); dsimp only; omega⟩
          have hEq : S_inf ∩ T q = ((S.map f : Finset _) : Set _) := by
            ext ⟨c, col⟩
            simp only [Set.mem_inter_iff, S_inf, π, T, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_map, f]
            constructor
            · rintro ⟨hmem, hq⟩
              refine ⟨(c, ⟨(col % (j : ℤ)).toNat, emod_toNat_lt hj0 col⟩), hmem,
                Prod.ext rfl ?_⟩
              change (j : ℤ) * q + ((col % (j : ℤ)).toNat : ℤ) = col
              rw [← hq, ediv_mul_add_toNat_emod hj0 col]
            · rintro ⟨⟨c', r'⟩, hr', hEq'⟩
              rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
              refine ⟨?_, mul_add_ediv_eq hj0 q r'⟩
              have hfin : (⟨(((j : ℤ) * q + r'.val) % (j : ℤ)).toNat,
                  emod_toNat_lt hj0 _⟩ : Fin j) = r' := Fin.ext (mul_add_emod_toNat_eq q r')
              rwa [hfin]
          rw [hEq, Set.ncard_coe_finset, Finset.card_map]
      have hge := two_thirds_le_codeDensity_infLadder hS_inf_red
      rw [hdens] at hge
      have hpos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Nat.ceil_le.mpr (by rw [le_div_iff₀ hpos] at hge; linarith)


end Papers.arxiv_2112_01685
