module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import Papers.arxiv_2108_12879.Caterpillar
public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.DiamondChains

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# `#P`-Hardness of Counting Perfect Matchings in Unweighted 3-Regular Graphs (Theorem 2)

Combines `Caterpillar` and `DiamondChains` into a polynomial-time metric reduction from
`BipartitePerfectMatchingCount` to `perfMatchTable` on `ThreeRegularGraph`, proving
**Theorem 2** (`thm:Counting-perfect-matchings` in `per-hadw.tex`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 3. Explicit Flat Table Constructions and Polynomial-Time Certificates -/

section PolyTimeTables

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Adjacency predicate on `ℕ` for `caterpillarTable A` (`n = A.length ≥ 1`, `m = 2 * n - 1`). -/
def catAdjBool (A : List (List Bool)) (u v : ℕ) : Bool :=
  let n := A.length
  let m := 2 * n - 1
  let su := u / (n * m)
  let iu := (u / m) % n
  let pu := u % m
  let sv := v / (n * m)
  let iv := (v / m) % n
  let pv := v % m
  (su == sv && iu == iv && (pu + 1 == pv || pv + 1 == pu)) ||
  (su == 0 && sv == 1 && pu == 2 * iv && pv == 2 * iu && (A.getD iu []).getD iv false) ||
  (sv == 0 && su == 1 && pv == 2 * iu && pu == 2 * iv && (A.getD iv []).getD iu false)

/-- Dense Boolean adjacency table of `caterpillarGraph A` on `2 * n * (2 * n - 1)` vertices. -/
def caterpillarTable (A : List (List Bool)) : UnweightedGraph :=
  let N := 2 * A.length * (2 * A.length - 1)
  (List.range N).map fun u ↦ (List.range N).map fun v ↦ catAdjBool A u v

/-- Degree of vertex `u` in `toSimpleGraph H` computed directly on `H : UnweightedGraph`. -/
def tableDeg (H : UnweightedGraph) (u : ℕ) : ℕ :=
  (List.range H.length).countP fun v ↦
    u != v && ((H.getD u []).getD v false || (H.getD v []).getD u false)

/-- List of deficit half-edge endpoints for `H`: vertex `u` appears `3 - tableDeg H u` times. -/
def tableDeficits (H : UnweightedGraph) : List ℕ :=
  (List.range H.length).flatMap fun u ↦ List.replicate (3 - tableDeg H u) u

/-- Adjacency predicate on `ℕ` for the `3`-regular diamond-chain extension of `H` using deficit
list `L = tableDeficits H`, chain count `M = L.length / 2`, and chain length `k =
  4 * H.length + 1`. -/
def threeRegAdjBool (H : UnweightedGraph) (L : List ℕ) (u v : ℕ) : Bool :=
  let V₁ := H.length
  let k := 4 * V₁ + 1
  if u < V₁ then
    if v < V₁ then
      u != v && ((H.getD u []).getD v false || (H.getD v []).getD u false)
    else
      let q := v - V₁
      let r := q / (4 * k)
      let t := (q / 4) % k
      let c := q % 4
      (t == 0 && c == 0 && L.getD (2 * r) 0 == u) ||
      (t + 1 == k && c == 3 && L.getD (2 * r + 1) 0 == u)
  else if v < V₁ then
    let q := u - V₁
    let r := q / (4 * k)
    let t := (q / 4) % k
    let c := q % 4
    (t == 0 && c == 0 && L.getD (2 * r) 0 == v) ||
    (t + 1 == k && c == 3 && L.getD (2 * r + 1) 0 == v)
  else
    let q₁ := u - V₁
    let r₁ := q₁ / (4 * k)
    let t₁ := (q₁ / 4) % k
    let c₁ := q₁ % 4
    let q₂ := v - V₁
    let r₂ := q₂ / (4 * k)
    let t₂ := (q₂ / 4) % k
    let c₂ := q₂ % 4
    r₁ == r₂ && (
      (t₁ == t₂ && c₁ != c₂ && !((c₁ == 0 && c₂ == 3) || (c₁ == 3 && c₂ == 0))) ||
      (t₁ + 1 == t₂ && c₁ == 3 && c₂ == 0) ||
      (t₂ + 1 == t₁ && c₂ == 3 && c₁ == 0))

/-- Dense Boolean adjacency table of the `3`-regular diamond-chain extension of `H`. -/
def threeRegExtTable (H : UnweightedGraph) : UnweightedGraph :=
  let V₁ := H.length
  let L := tableDeficits H
  let M := L.length / 2
  let k := 4 * V₁ + 1
  let N := V₁ + 4 * k * M
  (List.range N).map fun u ↦ (List.range N).map fun v ↦ threeRegAdjBool H L u v

/-- Complete graph `K_4` as a `4 × 4` Boolean adjacency table (used for the `n = 0` base case). -/
def k4Table : UnweightedGraph :=
  (List.range 4).map fun u ↦ (List.range 4).map fun v ↦ u != v

/-- Complete polynomial-time reduction map from `List (List Bool)` to `UnweightedGraph` producing
a `3`-regular simple graph. -/
def bipartiteToThreeRegRaw (A : List (List Bool)) : UnweightedGraph :=
  if A.length = 0 then k4Table else threeRegExtTable (caterpillarTable A)

/-- Polynomial-time recovery function from `(A, perfMatchTable (bipartiteToThreeRegRaw A))` back
to `BipartitePerfectMatchingCount A`. -/
def recoverBipartiteFromThreeReg (p : List (List Bool) × ℕ) : ℕ :=
  let A := p.1
  let y := p.2
  if A.length = 0 then 1
  else
    let H := caterpillarTable A
    let V₁ := H.length
    let M := (tableDeficits H).length / 2
    let k := 4 * V₁ + 1
    y / 2 ^ (k * M)

/-! #### Graph Isomorphisms Between Abstract Graphs and Flat Tables -/

private def catVertEquiv (n : ℕ) (hn : 0 < n) :
    CatVert n ≃ Fin (2 * n * (2 * n - 1)) where
  toFun x :=
    ⟨((if x.1 then n else 0) + x.2.1.1) * (2 * n - 1) + x.2.2.1, by
      have h1 := x.2.1.2
      have h2 := x.2.2.2
      cases x.1 <;> simp <;> nlinarith⟩
  invFun u :=
    let m := 2 * n - 1
    have hm : 0 < m := by omega
    have hnm : 0 < n * m := Nat.mul_pos hn hm
    (decide (n * m ≤ u.1),
     ⟨(u.1 / m) % n, Nat.mod_lt _ hn⟩,
     ⟨u.1 % m, Nat.mod_lt _ hm⟩)
  left_inv := by
    rintro ⟨s, ⟨i, hi⟩, ⟨p, hp⟩⟩
    have hm : 0 < 2 * n - 1 := by omega
    set m := 2 * n - 1
    have hdiv : (((if s then n else 0) + i) * m + p) / m = (if s then n else 0) + i := by
      rw [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hp, add_zero]
    have hmod : (((if s then n else 0) + i) * m + p) % m = p := by
      rw [mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    apply Prod.ext
    · cases s <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      · exact decide_eq_false (by nlinarith)
      · exact decide_eq_true (by nlinarith)
    · apply Prod.ext
      · apply Fin.ext
        dsimp only
        rw [hdiv]
        cases s <;> simp [Nat.mod_eq_of_lt hi]
      · exact Fin.ext hmod
  right_inv := by
    rintro ⟨u, hu⟩
    have hm : 0 < 2 * n - 1 := by omega
    set m := 2 * n - 1
    apply Fin.ext
    change ((if decide (n * m ≤ u) then n else 0) + (u / m) % n) * m + u % m = u
    have hdiv_lt : u / m < 2 * n := by
      rw [Nat.div_lt_iff_lt_mul hm]
      linarith
    have hlt_iff : n * m ≤ u ↔ n ≤ u / m := by
      rw [Nat.le_div_iff_mul_le hm]
    by_cases hle : n * m ≤ u
    · have h1 : decide (n * m ≤ u) = true := decide_eq_true hle
      have h2 : n ≤ u / m := hlt_iff.mp hle
      have h3 : (u / m) % n = u / m - n := by
        have : u / m = n + (u / m - n) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [h1, ↓reduceIte, h3]
      have h4 : n + (u / m - n) = u / m := by omega
      rw [h4, mul_comm (u / m) m, Nat.div_add_mod]
    · have h1 : decide (n * m ≤ u) = false := decide_eq_false hle
      have h2 : u / m < n := Nat.lt_of_not_ge (mt hlt_iff.mpr hle)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mod_eq_of_lt h2]
      rw [mul_comm (u / m) m, Nat.div_add_mod]

private lemma caterpillarTable_length (A : List (List Bool)) :
    (caterpillarTable A).length = 2 * A.length * (2 * A.length - 1) := by
  simp [caterpillarTable]

private lemma caterpillarGraph_iso_table (A : List (List Bool)) (hn : 0 < A.length) :
    Nonempty (caterpillarGraph A ≃g toSimpleGraph (caterpillarTable A)) := by
  let eFin : Fin (2 * A.length * (2 * A.length - 1)) ≃ Fin (caterpillarTable A).length :=
    finCongr (caterpillarTable_length A).symm
  let e : CatVert A.length ≃ Fin (caterpillarTable A).length :=
    (catVertEquiv A.length hn).trans eFin
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  let n := A.length
  let m := 2 * n - 1
  have hm : 0 < m := by omega
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hget : ∀ a b : Fin (caterpillarTable A).length,
      (caterpillarTable A)[a].getD b false = catAdjBool A a.1 b.1 := by
    intro a b
    have hb : b.1 < 2 * A.length * (2 * A.length - 1) := by
      rw [← caterpillarTable_length A]; exact b.2
    change (caterpillarTable A)[a.1].getD b.1 false = catAdjBool A a.1 b.1
    unfold caterpillarTable
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
  have hsym : ∀ a b, catAdjBool A a b = catAdjBool A b a := by
    intro a b
    unfold catAdjBool
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ((⟨⟨h1, h2⟩, h3 | h3⟩ | h) | h)
      · exact Or.inl (Or.inl ⟨⟨h1.symm, h2.symm⟩, Or.inr h3⟩)
      · exact Or.inl (Or.inl ⟨⟨h1.symm, h2.symm⟩, Or.inl h3⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((⟨⟨h1, h2⟩, h3 | h3⟩ | h) | h)
      · exact Or.inl (Or.inl ⟨⟨h1.symm, h2.symm⟩, Or.inr h3⟩)
      · exact Or.inl (Or.inl ⟨⟨h1.symm, h2.symm⟩, Or.inl h3⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  have hloopless : ∀ a, catAdjBool A a a = false := by
    intro a
    unfold catAdjBool
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · right; exact ⟨by omega, by omega⟩
    · left; left; left; by_cases h : a / (A.length * (2 * A.length - 1)) = 0
      · right; omega
      · left; exact h
    · left; left; left; by_cases h : a / (A.length * (2 * A.length - 1)) = 0
      · right; omega
      · left; exact h
  have hdecomp : ∀ z : CatVert A.length,
      (e z).1 / (n * m) = (if z.1 then 1 else 0) ∧
      ((e z).1 / m) % n = z.2.1.1 ∧
      (e z).1 % m = z.2.2.1 := by
    rintro ⟨s, ⟨i, hi⟩, ⟨p, hp⟩⟩
    have hval : (e (s, ⟨i, hi⟩, ⟨p, hp⟩)).1 = ((if s then n else 0) + i) * m + p := rfl
    rw [hval]
    have hdiv_m : (((if s then n else 0) + i) * m + p) / m = (if s then n else 0) + i := by
      rw [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hp, add_zero]
    have hmod_m : (((if s then n else 0) + i) * m + p) % m = p := by
      rw [mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    refine ⟨?_, ?_, hmod_m⟩
    · cases s <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      · exact Nat.div_eq_of_lt (by nlinarith)
      · have : (n + i) * m + p = (n * m) * 1 + (i * m + p) := by ring
        rw [this, Nat.mul_add_div hnm, Nat.div_eq_of_lt (by nlinarith), add_zero]
    · rw [hdiv_m]; cases s <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add,
        Nat.add_mod_left] <;> exact Nat.mod_eq_of_lt hi
  -- Now compare `toSimpleGraph (caterpillarTable A)` with `caterpillarGraph A`.
  change (e x ≠ e y ∧ ((caterpillarTable A)[e x].getD (e y) false = true ∨
      (caterpillarTable A)[e y].getD (e x) false = true)) ↔ (caterpillarGraph A).Adj x y
  rw [hget (e x) (e y), hget (e y) (e x), hsym (e y).1 (e x).1, or_self]
  have hcat_iff : (e x ≠ e y ∧ catAdjBool A (e x).1 (e y).1 = true) ↔
      catAdjBool A (e x).1 (e y).1 = true :=
    ⟨And.right, fun h ↦ ⟨fun heq ↦ by rw [heq, hloopless] at h; exact Bool.false_ne_true h, h⟩⟩
  rw [hcat_iff]
  obtain ⟨hx1, hx2, hx3⟩ := hdecomp x
  obtain ⟨hy1, hy2, hy3⟩ := hdecomp y
  dsimp only [n, m] at hx1 hx2 hx3 hy1 hy2 hy3
  rcases x with ⟨sx, ix, px⟩; rcases y with ⟨sy, iy, py⟩
  dsimp only at hx1 hx2 hx3 hy1 hy2 hy3
  unfold catAdjBool
  dsimp only
  rw [hx1, hx2, hx3, hy1, hy2, hy3]
  cases sx <;> cases sy <;>
    simp [caterpillarGraph_adj, caterpillarAdj_eq, Fin.ext_iff, and_assoc]

private lemma list_sum_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private lemma tableDeg_eq_degree (H : UnweightedGraph) (u : Fin H.length) :
    tableDeg H u.1 = (toSimpleGraph H).degree u := by
  classical
  have hgetD : ∀ i : Fin H.length, H.getD i.1 [] = H[i] := fun i ↦ by
    simp [List.getD_eq_getElem?_getD, i.2]
  unfold tableDeg
  rw [List.countP_eq_length_filter]
  change ((List.range H.length).filter _).length = ((toSimpleGraph H).neighborFinset u).card
  rw [← Finset.card_map (Fin.valEmbedding (n := H.length))]
  have hnd : ((List.range H.length).filter (fun v ↦
      u.1 != v && ((H.getD u.1 []).getD v false || (H.getD v []).getD u.1 false))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    Bool.or_eq_true, Finset.mem_map, mem_neighborFinset, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hv, hne, hadj⟩
    refine ⟨⟨v, hv⟩, ⟨fun h ↦ hne (congrArg Fin.val h), ?_⟩, rfl⟩
    rwa [hgetD u, hgetD ⟨v, hv⟩] at hadj
  · rintro ⟨w, hadj, rfl⟩
    refine ⟨w.2, fun h ↦ hadj.1 (Fin.ext h), ?_⟩
    rw [hgetD u, hgetD w]
    exact hadj.2

private lemma tableDeficits_spec (H : UnweightedGraph)
    (heven : Even H.length) (hdeg : ∀ u : Fin H.length, (toSimpleGraph H).degree u ≤ 3) :
    Even (tableDeficits H).length ∧
    (∀ x ∈ tableDeficits H, x < H.length) ∧
    (∀ u : Fin H.length, (tableDeficits H).count u.1 = 3 - (toSimpleGraph H).degree u) ∧
    (tableDeficits H).length / 2 ≤ 2 * H.length := by
  classical
  have hlen : (tableDeficits H).length = ∑ u : Fin H.length, (3 - (toSimpleGraph H).degree u) := by
    unfold tableDeficits
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [list_sum_map_range]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [tableDeg_eq_degree]
  have hev : Even (tableDeficits H).length := by
    rw [hlen]
    have hsum : (∑ u : Fin H.length, (3 - (toSimpleGraph H).degree u)) +
        (∑ u : Fin H.length, (toSimpleGraph H).degree u) = 3 * H.length := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u : Fin H.length, (3 - (toSimpleGraph H).degree u + (toSimpleGraph H).degree u)
          = ∑ _u : Fin H.length, 3 := Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg u)
        _ = 3 * H.length := by simp [mul_comm]
    rw [(toSimpleGraph H).sum_degrees_eq_twice_card_edges] at hsum
    obtain ⟨m, hm⟩ := heven
    refine ⟨3 * m - (toSimpleGraph H).edgeFinset.card, ?_⟩
    omega
  have hlt : ∀ x ∈ tableDeficits H, x < H.length := by
    intro x hx
    unfold tableDeficits at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    rw [List.mem_range] at hu
    rw [List.mem_replicate] at hxu
    omega
  have hcnt : ∀ u : Fin H.length, (tableDeficits H).count u.1 = 3 - (toSimpleGraph H).degree u := by
    intro u
    unfold tableDeficits
    rw [List.count_flatMap, list_sum_map_range, Finset.sum_eq_single u]
    · simp [tableDeg_eq_degree]
    · intro v _ hvu
      have hne : v.1 ≠ u.1 := fun h ↦ hvu (Fin.ext h)
      simp [List.count_replicate, hne]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hMle : (tableDeficits H).length / 2 ≤ 2 * H.length := by
    have : (tableDeficits H).length ≤ 3 * H.length := by
      rw [hlen]
      calc ∑ u : Fin H.length, (3 - (toSimpleGraph H).degree u)
          ≤ ∑ _u : Fin H.length, 3 := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
        _ = 3 * H.length := by simp [mul_comm]
    omega
  exact ⟨hev, hlt, hcnt, hMle⟩

private def threeRegVertEquiv (V₁ M k : ℕ) (hk : 0 < k) :
    ThreeRegVert V₁ M k ≃ Fin (V₁ + 4 * k * M) where
  toFun x := match x with
    | .inl u => ⟨u.1, by omega⟩
    | .inr (r, t, c) =>
        ⟨V₁ + (r.1 * k + t.1) * 4 + c.1, by
          have hr := r.2; have ht := t.2; have hc := c.2
          nlinarith⟩
  invFun u :=
    if h : u.1 < V₁ then .inl ⟨u.1, h⟩
    else
      let q := u.1 - V₁
      have hq : q < 4 * k * M := by omega
      have h4k : 0 < 4 * k := by omega
      .inr (⟨q / (4 * k), by rw [Nat.div_lt_iff_lt_mul h4k]; linarith⟩,
            ⟨(q / 4) % k, Nat.mod_lt _ hk⟩,
            ⟨q % 4, Nat.mod_lt _ (by omega)⟩)
  left_inv := by
    rintro (⟨u, hu⟩ | ⟨⟨r, hr⟩, ⟨t, ht⟩, ⟨c, hc⟩⟩)
    · simp [hu]
    · have hnot : ¬ (V₁ + (r * k + t) * 4 + c < V₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hq : V₁ + (r * k + t) * 4 + c - V₁ = (r * k + t) * 4 + c := by omega
      have hdiv4 : ((r * k + t) * 4 + c) / 4 = r * k + t := by
        rw [mul_comm _ 4, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
      have hmod4 : ((r * k + t) * 4 + c) % 4 = c := by
        rw [mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hdiv4k : ((r * k + t) * 4 + c) / (4 * k) = r := by
        rw [show (r * k + t) * 4 + c = (4 * k) * r + (t * 4 + c) by ring,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by nlinarith), add_zero]
      have hmodk : (r * k + t) % k = t := by
        rw [mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      simp only [hq, hdiv4, hmod4, hdiv4k, hmodk]
  right_inv := by
    rintro ⟨u, hu⟩
    by_cases h : u < V₁
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      set q := u - V₁
      have hq4 : q = (q / 4) * 4 + q % 4 := by
        have := Nat.div_add_mod q 4; linarith
      have hq4k : q / 4 = (q / (4 * k)) * k + (q / 4) % k := by
        have h1 : q / (4 * k) = (q / 4) / k := by rw [Nat.div_div_eq_div_mul]
        rw [h1]
        have := Nat.div_add_mod (q / 4) k; linarith
      rw [← hq4k]
      omega

private lemma threeRegExtTable_length (H : UnweightedGraph) :
    (threeRegExtTable H).length =
      H.length + 4 * (4 * H.length + 1) * ((tableDeficits H).length / 2) := by
  simp [threeRegExtTable]

/-- Graph isomorphism between the abstract `threeRegGraph` and `toSimpleGraph (threeRegExtTable H)`
for any even-order max-degree-`≤ 3` table `H`. -/
private lemma threeRegGraph_iso_extTable (H : UnweightedGraph)
    (heven : Even H.length) (hdeg : ∀ u : Fin H.length, (toSimpleGraph H).degree u ≤ 3) :
    let L := tableDeficits H
    let M := L.length / 2
    let k := 4 * H.length + 1
    have hk : 0 < k := by omega
    let hspec := tableDeficits_spec H heven hdeg
    let leftEnd : Fin M → Fin H.length := fun r ↦
      ⟨L.getD (2 * r.1) 0, by
        have h2r : 2 * r.1 < L.length := by have := r.2; obtain ⟨m, _⟩ := hspec.1; omega
        rw [List.getD_eq_getElem _ _ h2r]
        exact hspec.2.1 _ (List.getElem_mem h2r)⟩
    let rightEnd : Fin M → Fin H.length := fun r ↦
      ⟨L.getD (2 * r.1 + 1) 0, by
        have h2r : 2 * r.1 + 1 < L.length := by have := r.2; obtain ⟨m, _⟩ := hspec.1; omega
        rw [List.getD_eq_getElem _ _ h2r]
        exact hspec.2.1 _ (List.getElem_mem h2r)⟩
    Nonempty (threeRegGraph hk (toSimpleGraph H) leftEnd rightEnd ≃g
      toSimpleGraph (threeRegExtTable H)) := by
  intro L M k hk hspec leftEnd rightEnd
  let eFin : Fin (H.length + 4 * k * M) ≃ Fin (threeRegExtTable H).length :=
    finCongr (threeRegExtTable_length H).symm
  let e : ThreeRegVert H.length M k ≃ Fin (threeRegExtTable H).length :=
    (threeRegVertEquiv H.length M k hk).trans eFin
  have hget : ∀ a b : Fin (threeRegExtTable H).length,
      (threeRegExtTable H)[a].getD b false = threeRegAdjBool H L a.1 b.1 := by
    intro a b
    have hb : b.1 < H.length + 4 * (4 * H.length + 1) * ((tableDeficits H).length / 2) := by
      rw [← threeRegExtTable_length H]; exact b.2
    change (threeRegExtTable H)[a.1].getD b.1 false = threeRegAdjBool H L a.1 b.1
    unfold threeRegExtTable
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
    rfl
  have hsym : ∀ a b, threeRegAdjBool H L a b = threeRegAdjBool H L b a := by
    intro a b
    unfold threeRegAdjBool
    dsimp only
    split_ifs with ha hb hb'
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · rfl
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne]
      constructor
      · rintro ⟨hr, (⟨⟨ht, hc⟩, h1, h2⟩ | h) | h⟩
        · exact ⟨hr.symm, Or.inl (Or.inl ⟨⟨ht.symm, hc.symm⟩, h2.symm, h1.symm⟩)⟩
        · exact ⟨hr.symm, Or.inr h⟩
        · exact ⟨hr.symm, Or.inl (Or.inr h)⟩
      · rintro ⟨hr, (⟨⟨ht, hc⟩, h1, h2⟩ | h) | h⟩
        · exact ⟨hr.symm, Or.inl (Or.inl ⟨⟨ht.symm, hc.symm⟩, h2.symm, h1.symm⟩)⟩
        · exact ⟨hr.symm, Or.inr h⟩
        · exact ⟨hr.symm, Or.inl (Or.inr h)⟩
  have hloopless : ∀ a, threeRegAdjBool H L a a = false := by
    intro a
    unfold threeRegAdjBool
    dsimp only
    split_ifs
    · simp
    · simp only [beq_self_eq_true, Bool.true_and, bne_self_eq_false, Bool.false_and,
        Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hdecomp : ∀ (r : Fin M) (t : Fin k) (c : Fin 4),
      let z := (e (.inr (r, t, c))).1
      ¬ (z < H.length) ∧
      (z - H.length) / (4 * (4 * H.length + 1)) = r.1 ∧
      ((z - H.length) / 4) % (4 * H.length + 1) = t.1 ∧
      (z - H.length) % 4 = c.1 := by
    intro r t c
    have hz : (e (.inr (r, t, c))).1 = H.length + (r.1 * k + t.1) * 4 + c.1 := rfl
    have hq : (e (.inr (r, t, c))).1 - H.length = (r.1 * k + t.1) * 4 + c.1 := by omega
    have hr := r.2; have ht := t.2; have hc := c.2
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hq, show (r.1 * k + t.1) * 4 + c.1 = (4 * k) * r.1 + (t.1 * 4 + c.1) by ring,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by nlinarith), add_zero]
    · rw [hq, mul_comm _ 4, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero,
        mul_comm r.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    · rw [hq, mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hgetD : ∀ u : Fin H.length, H.getD u.1 [] = H[u] := fun u ↦ by
    simp [List.getD_eq_getElem?_getD, u.2]
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  change (e x ≠ e y ∧ ((threeRegExtTable H)[e x].getD (e y) false = true ∨
      (threeRegExtTable H)[e y].getD (e x) false = true)) ↔
    (threeRegGraph hk (toSimpleGraph H) leftEnd rightEnd).Adj x y
  rw [hget (e x) (e y), hget (e y) (e x), hsym (e y).1 (e x).1, or_self]
  have hiff : (e x ≠ e y ∧ threeRegAdjBool H L (e x).1 (e y).1 = true) ↔
      threeRegAdjBool H L (e x).1 (e y).1 = true :=
    ⟨And.right, fun h ↦ ⟨fun heq ↦ by rw [heq, hloopless] at h; exact Bool.false_ne_true h, h⟩⟩
  rw [hiff]
  rcases x with u | ⟨r₁, t₁, c₁⟩ <;> rcases y with v | ⟨r₂, t₂, c₂⟩
  · have hu : (e (.inl u)).1 = u.1 := rfl
    have hv : (e (.inl v)).1 = v.1 := rfl
    simp only [threeRegAdjBool, hu, hv, u.2, v.2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
      Bool.or_eq_true, hgetD, toSimpleGraph_adj, threeRegGraph_adj_inl_inl, ne_eq, Fin.ext_iff]
  · obtain ⟨hnot, hr, ht, hc⟩ := hdecomp r₂ t₂ c₂
    have hu : (e (.inl u)).1 = u.1 := rfl
    simp only [threeRegAdjBool, hu, u.2, ↓reduceIte, hnot, hr, ht, hc, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, threeRegGraph_adj_inl_inr, leftEnd, rightEnd, Fin.ext_iff]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl ⟨h3.symm, h1, h2⟩
      · exact Or.inr ⟨h3.symm, h1, h2⟩
    · rintro (⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, h3.symm⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h3.symm⟩
  · obtain ⟨hnot, hr, ht, hc⟩ := hdecomp r₁ t₁ c₁
    have hv : (e (.inl v)).1 = v.1 := rfl
    simp only [threeRegAdjBool, hv, v.2, ↓reduceIte, hnot, hr, ht, hc, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, threeRegGraph_adj_inr_inl, leftEnd, rightEnd, Fin.ext_iff]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl ⟨h3.symm, h1, h2⟩
      · exact Or.inr ⟨h3.symm, h1, h2⟩
    · rintro (⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, h3.symm⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h3.symm⟩
  · obtain ⟨hnot₁, hr₁, ht₁, hc₁⟩ := hdecomp r₁ t₁ c₁
    obtain ⟨hnot₂, hr₂, ht₂, hc₂⟩ := hdecomp r₂ t₂ c₂
    simp only [threeRegAdjBool, hnot₁, hnot₂, ↓reduceIte, hr₁, ht₁, hc₁, hr₂, ht₂, hc₂,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne,
      threeRegGraph_adj_inr_inr, diamondAdj_iff, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hr, (h | h) | h⟩
      · refine ⟨hr, Or.inl ⟨h.1.1, h.1.2, ?_⟩⟩
        rintro (⟨h0, h3⟩ | ⟨h3, h0⟩)
        · exact (h.2.1.elim (fun ha ↦ ha h0) (fun hb ↦ hb h3))
        · exact (h.2.2.elim (fun ha ↦ ha h3) (fun hb ↦ hb h0))
      · exact ⟨hr, Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)⟩
      · exact ⟨hr, Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)⟩
    · rintro ⟨hr, ⟨ht, hne, hnot⟩ | ⟨hs, h3, h0⟩ | ⟨hs, h3, h0⟩⟩
      · refine ⟨hr, Or.inl (Or.inl ⟨⟨ht, hne⟩, ?_, ?_⟩)⟩
        · by_cases h0 : c₁.1 = 0
          · right; intro h3; exact hnot (Or.inl ⟨h0, h3⟩)
          · left; exact h0
        · by_cases h3 : c₁.1 = 3
          · right; intro h0; exact hnot (Or.inr ⟨h3, h0⟩)
          · left; exact h3
      · exact ⟨hr, Or.inl (Or.inr ⟨⟨hs, h3⟩, h0⟩)⟩
      · exact ⟨hr, Or.inr ⟨⟨hs, h3⟩, h0⟩⟩

/-- Every vertex of `toSimpleGraph (bipartiteToThreeRegRaw A)` has degree exactly `3`. -/
theorem bipartiteToThreeRegRaw_threeRegular (A : List (List Bool)) :
    ∀ v : Fin (bipartiteToThreeRegRaw A).length,
      (toSimpleGraph (bipartiteToThreeRegRaw A)).degree v = 3 := by
  classical
  by_cases h0 : A.length = 0
  · have hraw : bipartiteToThreeRegRaw A = k4Table := by simp [bipartiteToThreeRegRaw, h0]
    rw [hraw]
    intro v
    have hlen : k4Table.length = 4 := by simp [k4Table]
    have hK4 : (toSimpleGraph k4Table).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [mem_neighborFinset, Finset.mem_erase]
      have hv4 : v.1 < 4 := by rw [← hlen]; exact v.2
      have hw4 : w.1 < 4 := by rw [← hlen]; exact w.2
      have hget : ∀ i j : ℕ, i < 4 → j < 4 → (k4Table.getD i []).getD j false = (i != j) := by
        intro i j hi hj
        interval_cases i <;> interval_cases j <;> rfl
      have h1 : k4Table[v].getD w.1 false = (v.1 != w.1) := by
        have hv : k4Table.getD v.1 [] = k4Table[v] := List.getD_eq_getElem k4Table [] v.2
        rw [← hv]; exact hget v.1 w.1 hv4 hw4
      have h2 : k4Table[w].getD v.1 false = (w.1 != v.1) := by
        have hw : k4Table.getD w.1 [] = k4Table[w] := List.getD_eq_getElem k4Table [] w.2
        rw [← hw]; exact hget w.1 v.1 hw4 hv4
      change (v ≠ w ∧ (k4Table[v].getD w.1 false = true ∨ k4Table[w].getD v.1 false = true)) ↔
        w ≠ v ∧ w ∈ Finset.univ
      rw [h1, h2]
      simp [bne_iff_ne, Fin.ext_iff, ne_comm]
    change ((toSimpleGraph k4Table).neighborFinset v).card = 3
    rw [hK4, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hlen]
  · have hraw : bipartiteToThreeRegRaw A = threeRegExtTable (caterpillarTable A) := by
      simp [bipartiteToThreeRegRaw, h0]
    rw [hraw]
    have hn : 0 < A.length := Nat.pos_of_ne_zero h0
    set H := caterpillarTable A
    have hHlen : H.length = 2 * A.length * (2 * A.length - 1) := caterpillarTable_length A
    have heven : Even H.length := by rw [hHlen, mul_assoc]; exact even_two_mul _
    obtain ⟨eCat⟩ := caterpillarGraph_iso_table A hn
    have hdeg : ∀ u : Fin H.length, (toSimpleGraph H).degree u ≤ 3 := fun u ↦ by
      have h1 : (toSimpleGraph H).degree u = (caterpillarGraph A).degree (eCat.symm u) := by
        have hd := eCat.degree_eq (eCat.symm u)
        rw [eCat.apply_symm_apply] at hd
        convert hd
      rw [h1]
      exact caterpillarGraph_degree_le_three A (eCat.symm u)
    obtain ⟨eReg⟩ := threeRegGraph_iso_extTable H heven hdeg
    have hspec := tableDeficits_spec H heven hdeg
    set L := tableDeficits H
    set M := L.length / 2
    set k := 4 * H.length + 1
    intro v
    have hdv := eReg.degree_eq (eReg.symm v)
    rw [eReg.apply_symm_apply] at hdv
    rw [show (toSimpleGraph (threeRegExtTable H)).degree v = _ from hdv]
    rcases eReg.symm v with u | ⟨r, t, c⟩
    · rw [threeRegGraph_degree_inl]
      have hcnt := hspec.2.2.1 u
      have hLlen : L.length = 2 * M := by obtain ⟨m, hm⟩ := hspec.1; omega
      have hcount_split :
          (Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1) 0 = u.1).card +
          (Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1 + 1) 0 = u.1).card = L.count u.1 := by
        rw [List.count_eq_length_filter]
        let ev : Fin M ↪ Fin L.length :=
          ⟨fun r ↦ ⟨2 * r.1, by have := r.2; omega⟩, fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)⟩
        let od : Fin M ↪ Fin L.length :=
          ⟨fun r ↦ ⟨2 * r.1 + 1, by have := r.2; omega⟩, fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hdisj : Disjoint ((Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1) 0 = u.1).map ev)
            ((Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1 + 1) 0 = u.1).map od) := by
          rw [Finset.disjoint_left]
          intro idx h1 h2
          rcases Finset.mem_map.mp h1 with ⟨r₁, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨r₂, _, hEq⟩
          have hval : 2 * r₂.1 + 1 = 2 * r₁.1 := congrArg Fin.val hEq
          omega
        have hunion : ((Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1) 0 = u.1).map ev) ∪
            ((Finset.univ.filter fun r : Fin M ↦ L.getD (2 * r.1 + 1) 0 = u.1).map od) =
            Finset.univ.filter (fun idx : Fin L.length ↦ L[idx] = u.1) := by
          ext idx
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, ev, od]
          constructor
          · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
            · change L[2 * r.1]'(by have := r.2; omega) = u.1
              rwa [← List.getD_eq_getElem L 0 (by have := r.2; omega)]
            · change L[2 * r.1 + 1]'(by have := r.2; omega) = u.1
              rwa [← List.getD_eq_getElem L 0 (by have := r.2; omega)]
          · intro hidx
            rcases Nat.even_or_odd idx.1 with ⟨r, hr⟩ | ⟨r, hr⟩
            · left
              have hrM : r < M := by have := idx.2; omega
              refine ⟨⟨r, hrM⟩, ?_, Fin.ext (by change 2 * r = idx.1; omega)⟩
              have h2r : 2 * r < L.length := by omega
              rw [List.getD_eq_getElem _ _ h2r]
              have heq : 2 * r = idx.1 := by omega
              simpa [heq] using hidx
            · right
              have hrM : r < M := by have := idx.2; omega
              refine ⟨⟨r, hrM⟩, ?_, Fin.ext (by change 2 * r + 1 = idx.1; omega)⟩
              have h2r : 2 * r + 1 < L.length := by omega
              rw [List.getD_eq_getElem _ _ h2r]
              have heq : 2 * r + 1 = idx.1 := by omega
              simpa [heq] using hidx
        have hcard_union : (Finset.univ.filter (fun idx : Fin L.length ↦ L[idx] = u.1)).card =
            (L.filter (· == u.1)).length := by
          rw [← List.count_eq_length_filter, List.count_eq_countP, List.countP_eq_length_filter]
          have hidx_eq : ∀ (l : List ℕ) (x : ℕ),
              (Finset.univ.filter (fun i : Fin l.length ↦ l[i] = x)).card =
              (l.filter (· == x)).length := by
            intro l x
            induction l with
            | nil => simp
            | cons a l ih =>
              rw [List.filter_cons]
              have hsplit : (Finset.univ.filter (fun i : Fin (a :: l).length ↦ (a :: l)[i] =
                x)).card =
                  (if a = x then 1 else 0) +
                  (Finset.univ.filter (fun i : Fin l.length ↦ l[i] = x)).card := by
                rw [Finset.card_filter, Finset.card_filter]
                exact Fin.sum_univ_succ (n := l.length) _
              rw [hsplit, ih]
              by_cases hax : a = x <;> simp [hax, add_comm]
          exact hidx_eq L u.1
        rw [← Finset.card_map ev, ← Finset.card_map od, ← Finset.card_union_of_disjoint hdisj,
          hunion, hcard_union]
      have hfin_eq : ∀ (f : Fin M → Fin H.length),
          (Finset.univ.filter fun r : Fin M ↦ f r = u).card =
          (Finset.univ.filter fun r : Fin M ↦ (f r).1 = u.1).card := fun f ↦
        congrArg Finset.card (by ext r; simp [Fin.ext_iff])
      rw [hfin_eq, hfin_eq]
      dsimp only
      have h1 : (toSimpleGraph H).degree u +
          (Finset.univ.filter fun r : Fin M ↦ (tableDeficits H).getD (2 * r.1) 0 = u.1).card +
          (Finset.univ.filter fun r : Fin M ↦ (tableDeficits H).getD (2 * r.1 + 1) 0 = u.1).card =
          3 := by
        dsimp only [L] at hcount_split hcnt
        have hdeg_u := hdeg u
        omega
      convert h1
    · exact threeRegGraph_degree_inr _ _ _ _ r t c

/-- Correctness of `recoverBipartiteFromThreeReg`: exact recovery of
`BipartitePerfectMatchingCount A`. -/
theorem bipartitePerfectMatchingCount_eq_recover (A : List (List Bool)) :
    BipartitePerfectMatchingCount A =
      recoverBipartiteFromThreeReg (A, perfMatchTable (bipartiteToThreeRegRaw A)) := by
  classical
  unfold recoverBipartiteFromThreeReg bipartiteToThreeRegRaw
  dsimp only
  split_ifs with h0
  · have hA : A = [] := List.eq_nil_of_length_eq_zero h0
    subst hA
    rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
    simp
  · have hn : 0 < A.length := Nat.pos_of_ne_zero h0
    set H := caterpillarTable A
    have hHlen : H.length = 2 * A.length * (2 * A.length - 1) := caterpillarTable_length A
    have heven : Even H.length := by rw [hHlen, mul_assoc]; exact even_two_mul _
    obtain ⟨eCat⟩ := caterpillarGraph_iso_table A hn
    have hdeg : ∀ u : Fin H.length, (toSimpleGraph H).degree u ≤ 3 := fun u ↦ by
      have h1 : (toSimpleGraph H).degree u = (caterpillarGraph A).degree (eCat.symm u) := by
        have hd := eCat.degree_eq (eCat.symm u)
        rw [eCat.apply_symm_apply] at hd
        convert hd
      rw [h1]
      exact caterpillarGraph_degree_le_three A (eCat.symm u)
    obtain ⟨eReg⟩ := threeRegGraph_iso_extTable H heven hdeg
    have hspec := tableDeficits_spec H heven hdeg
    have hcount_cat : perfMatchCount (toSimpleGraph H) = BipartitePerfectMatchingCount A := by
      rw [← perfMatchCount_iso eCat, perfMatchCount_caterpillarGraph A hn]
    change BipartitePerfectMatchingCount A =
      perfMatchTable (threeRegExtTable H) /
        2 ^ ((4 * H.length + 1) * ((tableDeficits H).length / 2))
    rw [perfMatchTable_eq, ← perfMatchCount_iso eReg,
      perfMatchCount_threeRegGraph_div (by omega) (toSimpleGraph H) _ _
        (fun u ↦ by convert hdeg u) hspec.2.2.2 le_rfl,
      hcount_cat]

/-- Packaged reduction `List (List Bool) → ThreeRegularGraph`. -/
def bipartiteToThreeReg (A : List (List Bool)) : ThreeRegularGraph :=
  ⟨bipartiteToThreeRegRaw A, bipartiteToThreeRegRaw_threeRegular A⟩

/-! #### Polynomial-Time Certificates -/

private theorem computableInPolyTime_catAdjBool :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ catAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool := by
  let enc := encPair (encPair encBoolTable encUnary) encUnary
  have hA : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1) enc encBoolTable :=
    by fun_prop
  have hu : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.2) enc encUnary :=
    by fun_prop
  have hv : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2) enc encUnary :=
    by fun_prop
  have hn : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1.length) enc
      encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ 2 * p.1.1.length - 1) enc
      encUnary := by fun_prop
  have hnm : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1.length * (2 * p.1.1.length - 1)) enc encUnary :=
    unary_mul' hn hm
  have hsu : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.2 / (p.1.1.length * (2 * p.1.1.length - 1)))
      enc encUnary := unary_div' hu hnm
  have hsv : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2 / (p.1.1.length * (2 * p.1.1.length - 1)))
      enc encUnary := unary_div' hv hnm
  have hiu : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ (p.1.2 / (2 * p.1.1.length - 1)) % p.1.1.length)
      enc encUnary := unary_mod' (unary_div' hu hm) hn
  have hiv : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ (p.2 / (2 * p.1.1.length - 1)) % p.1.1.length)
      enc encUnary := unary_mod' (unary_div' hv hm) hn
  have hpu : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.2 % (2 * p.1.1.length - 1))
      enc encUnary := unary_mod' hu hm
  have hpv : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2 % (2 * p.1.1.length - 1))
      enc encUnary := unary_mod' hv hm
  have hgetRow : ComputableInPolyTime (fun q : List (List Bool) × ℕ ↦ q.1.getD q.2 [])
      (encPair encBoolTable encUnary) (encList encBool) := by fun_prop
  have hgetBool : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.getD q.2 false)
      (encPair (encList encBool) encUnary) encBool := by fun_prop
  have hget1 : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦
        (p.1.1.getD ((p.1.2 / (2 * p.1.1.length - 1)) % p.1.1.length) []).getD
          ((p.2 / (2 * p.1.1.length - 1)) % p.1.1.length) false) enc encBool :=
    hgetBool.comp ((hgetRow.comp (hA.prod hiu)).prod hiv)
  have hget2 : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦
        (p.1.1.getD ((p.2 / (2 * p.1.1.length - 1)) % p.1.1.length) []).getD
          ((p.1.2 / (2 * p.1.1.length - 1)) % p.1.1.length) false) enc encBool :=
    hgetBool.comp ((hgetRow.comp (hA.prod hiv)).prod hiu)
  have hc1 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦
      let n := p.1.1.length; let m := 2 * n - 1
      let su := p.1.2 / (n * m); let iu := (p.1.2 / m) % n; let pu := p.1.2 % m
      let sv := p.2 / (n * m); let iv := (p.2 / m) % n; let pv := p.2 % m
      (su == sv && iu == iv && (pu + 1 == pv || pv + 1 == pu))) enc encBool := by
    have b1 := unary_beq' hsu hsv
    have b2 := unary_beq' hiu hiv
    have b3 := unary_beq' (unary_add' hpu (const 1)) hpv
    have b4 := unary_beq' (unary_add' hpv (const 1)) hpu
    exact bool_and' (bool_and' b1 b2) (bool_or' b3 b4)
  have hc2 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦
      let n := p.1.1.length; let m := 2 * n - 1
      let su := p.1.2 / (n * m); let iu := (p.1.2 / m) % n; let pu := p.1.2 % m
      let sv := p.2 / (n * m); let iv := (p.2 / m) % n; let pv := p.2 % m
      (su == 0 && sv == 1 && pu == 2 * iv && pv == 2 * iu &&
        (p.1.1.getD iu []).getD iv false)) enc encBool := by
    have b1 := unary_beq' hsu (const 0)
    have b2 := unary_beq' hsv (const 1)
    have b3 := unary_beq' hpu (unary_mul' (const 2) hiv)
    have b4 := unary_beq' hpv (unary_mul' (const 2) hiu)
    exact bool_and' (bool_and' (bool_and' (bool_and' b1 b2) b3) b4) hget1
  have hc3 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦
      let n := p.1.1.length; let m := 2 * n - 1
      let su := p.1.2 / (n * m); let iu := (p.1.2 / m) % n; let pu := p.1.2 % m
      let sv := p.2 / (n * m); let iv := (p.2 / m) % n; let pv := p.2 % m
      (sv == 0 && su == 1 && pv == 2 * iu && pu == 2 * iv &&
        (p.1.1.getD iv []).getD iu false)) enc encBool := by
    have b1 := unary_beq' hsv (const 0)
    have b2 := unary_beq' hsu (const 1)
    have b3 := unary_beq' hpv (unary_mul' (const 2) hiu)
    have b4 := unary_beq' hpu (unary_mul' (const 2) hiv)
    exact bool_and' (bool_and' (bool_and' (bool_and' b1 b2) b3) b4) hget2
  exact bool_or' (bool_or' hc1 hc2) hc3

theorem computableInPolyTime_caterpillarTable :
    ComputableInPolyTime caterpillarTable encBoolTable encBoolTable := by
  unfold caterpillarTable
  refine mapWithInput (range.comp (by fun_prop)) ?_
  refine mapWithInput (range.comp (by fun_prop)) ?_
  exact computableInPolyTime_catAdjBool

private theorem computableInPolyTime_tableDeg :
    ComputableInPolyTime (fun p : UnweightedGraph × ℕ ↦ tableDeg p.1 p.2)
      (encPair encBoolTable encUnary) encUnary := by
  unfold tableDeg
  refine countPWithInput (range.comp (by fun_prop)) ?_
  fun_prop

theorem computableInPolyTime_tableDeficits :
    ComputableInPolyTime tableDeficits encBoolTable (encList encUnary) := by
  unfold tableDeficits
  refine flatMapWithInput (range.comp (by fun_prop)) ?_
  refine replicate (by
    have hdeg := computableInPolyTime_tableDeg
    fun_prop) (by fun_prop)

private abbrev ThreeRegArg := ((UnweightedGraph × List ℕ) × ℕ) × ℕ

private theorem computableInPolyTime_threeRegAdjBool :
    ComputableInPolyTime
      (fun p : ThreeRegArg ↦ threeRegAdjBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBoolTable (encList encUnary)) encUnary) encUnary) encBool := by
  let enc := encPair (encPair (encPair encBoolTable (encList encUnary)) encUnary) encUnary
  have hH : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.1.1.1) enc encBoolTable := by fun_prop
  have hL : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.1.1.2) enc (encList encUnary) := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.1.2) enc encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.2) enc encUnary := by fun_prop
  have hV : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.1.1.1.length) enc encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : ThreeRegArg ↦ 4 * p.1.1.1.length + 1) enc encUnary :=
    unary_add' (unary_mul' (const 4) hV) (const 1)
  have h4k : ComputableInPolyTime (fun p : ThreeRegArg ↦ 4 * (4 * p.1.1.1.length + 1)) enc
      encUnary := unary_mul' (const 4) hk
  have hqu : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.1.2 - p.1.1.1.length) enc encUnary :=
    unary_sub' hu hV
  have hqv : ComputableInPolyTime (fun p : ThreeRegArg ↦ p.2 - p.1.1.1.length) enc encUnary :=
    unary_sub' hv hV
  have hru := unary_div' hqu h4k
  have htu := unary_mod' (unary_div' hqu (const 4)) hk
  have hcu := unary_mod' hqu (const 4)
  have hrv := unary_div' hqv h4k
  have htv := unary_mod' (unary_div' hqv (const 4)) hk
  have hcv := unary_mod' hqv (const 4)
  have hgetRow : ComputableInPolyTime (fun q : UnweightedGraph × ℕ ↦ q.1.getD q.2 [])
      (encPair encBoolTable encUnary) (encList encBool) := by fun_prop
  have hgetBool : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.getD q.2 false)
      (encPair (encList encBool) encUnary) encBool := by fun_prop
  have hgetNat : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by fun_prop
  have hbranchHH : ComputableInPolyTime (fun p : ThreeRegArg ↦
      p.1.2 != p.2 && ((p.1.1.1.getD p.1.2 []).getD p.2 false ||
        (p.1.1.1.getD p.2 []).getD p.1.2 false)) enc encBool := by
    have g1 := hgetBool.comp ((hgetRow.comp (hH.prod hu)).prod hv)
    have g2 := hgetBool.comp ((hgetRow.comp (hH.prod hv)).prod hu)
    exact bool_and' (bool_not.comp (unary_beq' hu hv)) (bool_or' g1 g2)
  have hbranchHV : ComputableInPolyTime (fun p : ThreeRegArg ↦
      let V₁ := p.1.1.1.length; let k := 4 * V₁ + 1; let q := p.2 - V₁
      let r := q / (4 * k); let t := (q / 4) % k; let c := q % 4
      (t == 0 && c == 0 && p.1.1.2.getD (2 * r) 0 == p.1.2) ||
      (t + 1 == k && c == 3 && p.1.1.2.getD (2 * r + 1) 0 == p.1.2)) enc encBool := by
    have gL := hgetNat.comp (hL.prod (unary_mul' (const 2) hrv))
    have gR := hgetNat.comp (hL.prod (unary_add' (unary_mul' (const 2) hrv) (const 1)))
    exact bool_or'
      (bool_and' (bool_and' (unary_beq' htv (const 0)) (unary_beq' hcv (const 0)))
        (unary_beq' gL hu))
      (bool_and' (bool_and' (unary_beq' (unary_add' htv (const 1)) hk) (unary_beq' hcv (const 3)))
        (unary_beq' gR hu))
  have hbranchVH : ComputableInPolyTime (fun p : ThreeRegArg ↦
      let V₁ := p.1.1.1.length; let k := 4 * V₁ + 1; let q := p.1.2 - V₁
      let r := q / (4 * k); let t := (q / 4) % k; let c := q % 4
      (t == 0 && c == 0 && p.1.1.2.getD (2 * r) 0 == p.2) ||
      (t + 1 == k && c == 3 && p.1.1.2.getD (2 * r + 1) 0 == p.2)) enc encBool := by
    have gL := hgetNat.comp (hL.prod (unary_mul' (const 2) hru))
    have gR := hgetNat.comp (hL.prod (unary_add' (unary_mul' (const 2) hru) (const 1)))
    exact bool_or'
      (bool_and' (bool_and' (unary_beq' htu (const 0)) (unary_beq' hcu (const 0)))
        (unary_beq' gL hv))
      (bool_and' (bool_and' (unary_beq' (unary_add' htu (const 1)) hk) (unary_beq' hcu (const 3)))
        (unary_beq' gR hv))
  have hbranchVV : ComputableInPolyTime (fun p : ThreeRegArg ↦
      let V₁ := p.1.1.1.length; let k := 4 * V₁ + 1
      let q₁ := p.1.2 - V₁; let r₁ := q₁ / (4 * k); let t₁ := (q₁ / 4) % k; let c₁ := q₁ % 4
      let q₂ := p.2 - V₁; let r₂ := q₂ / (4 * k); let t₂ := (q₂ / 4) % k; let c₂ := q₂ % 4
      r₁ == r₂ && (
        (t₁ == t₂ && c₁ != c₂ && !((c₁ == 0 && c₂ == 3) || (c₁ == 3 && c₂ == 0))) ||
        (t₁ + 1 == t₂ && c₁ == 3 && c₂ == 0) ||
        (t₂ + 1 == t₁ && c₂ == 3 && c₁ == 0))) enc encBool := by
    have d1 := bool_and' (bool_and' (unary_beq' htu htv) (bool_not.comp (unary_beq' hcu hcv)))
      (bool_not.comp (bool_or'
        (bool_and' (unary_beq' hcu (const 0)) (unary_beq' hcv (const 3)))
        (bool_and' (unary_beq' hcu (const 3)) (unary_beq' hcv (const 0)))))
    have d2 := bool_and' (bool_and' (unary_beq' (unary_add' htu (const 1)) htv)
      (unary_beq' hcu (const 3))) (unary_beq' hcv (const 0))
    have d3 := bool_and' (bool_and' (unary_beq' (unary_add' htv (const 1)) htu)
      (unary_beq' hcv (const 3))) (unary_beq' hcu (const 0))
    exact bool_and' (unary_beq' hru hrv) (bool_or' (bool_or' d1 d2) d3)
  have hcu_lt : ComputableInPolyTime (fun p : ThreeRegArg ↦ decide (p.1.2 < p.1.1.1.length))
      enc encBool := unary_lt' hu hV
  have hcv_lt : ComputableInPolyTime (fun p : ThreeRegArg ↦ decide (p.2 < p.1.1.1.length))
      enc encBool := unary_lt' hv hV
  unfold threeRegAdjBool
  exact ite_decide hcu_lt (ite_decide hcv_lt hbranchHH hbranchHV)
    (ite_decide hcv_lt hbranchVH hbranchVV)

theorem computableInPolyTime_threeRegExtTable :
    ComputableInPolyTime threeRegExtTable encBoolTable encBoolTable := by
  have hbase : ComputableInPolyTime (fun H : UnweightedGraph ↦ (H, tableDeficits H))
      encBoolTable (encPair encBoolTable (encList encUnary)) :=
    ComputableInPolyTime.id'.prod computableInPolyTime_tableDeficits
  have hbuild : ComputableInPolyTime
      (fun p : UnweightedGraph × List ℕ ↦
        let V₁ := p.1.length
        let M := p.2.length / 2
        let k := 4 * V₁ + 1
        let N := V₁ + 4 * k * M
        (List.range N).map fun u ↦ (List.range N).map fun v ↦ threeRegAdjBool p.1 p.2 u v)
      (encPair encBoolTable (encList encUnary)) encBoolTable := by
    refine mapWithInput (range.comp (by fun_prop)) ?_
    refine mapWithInput (range.comp (by fun_prop)) ?_
    exact computableInPolyTime_threeRegAdjBool
  exact hbuild.comp hbase

theorem computableInPolyTime_bipartiteToThreeRegRaw :
    ComputableInPolyTime bipartiteToThreeRegRaw encBoolTable encBoolTable := by
  have hcat := computableInPolyTime_caterpillarTable
  have hext := computableInPolyTime_threeRegExtTable
  unfold bipartiteToThreeRegRaw
  fun_prop

theorem computableInPolyTime_bipartiteToThreeReg :
    ComputableInPolyTime bipartiteToThreeReg encBoolTable encThreeRegularGraph :=
  computableInPolyTime_bipartiteToThreeRegRaw.of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_recoverBipartiteFromThreeReg :
    ComputableInPolyTime recoverBipartiteFromThreeReg
      (encPair encBoolTable encNat) encNat := by
  have hcat := computableInPolyTime_caterpillarTable
  have hdef := computableInPolyTime_tableDeficits
  unfold recoverBipartiteFromThreeReg
  have hH : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ caterpillarTable p.1)
      (encPair encBoolTable encNat) encBoolTable := hcat.comp (fst _ _)
  have hV₁ : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ (caterpillarTable p.1).length)
      (encPair encBoolTable encNat) encUnary := (length_list (encList encBool)).comp hH
  have hL : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ tableDeficits (caterpillarTable p.1))
      (encPair encBoolTable encNat) (encList encUnary) := hdef.comp hH
  have hM : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ (tableDeficits (caterpillarTable p.1)).length / 2)
      (encPair encBoolTable encNat) encUnary :=
    unary_div' ((length_list encUnary).comp hL) (const 2)
  have hk : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ 4 * (caterpillarTable p.1).length + 1)
      (encPair encBoolTable encNat) encUnary :=
    unary_add' (unary_mul' (const 4) hV₁) (const 1)
  have hexp : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (4 * (caterpillarTable p.1).length + 1) *
          ((tableDeficits (caterpillarTable p.1)).length / 2))
      (encPair encBoolTable encNat) encUnary := unary_mul' hk hM
  have hpow : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        2 ^ ((4 * (caterpillarTable p.1).length + 1) *
          ((tableDeficits (caterpillarTable p.1)).length / 2)))
      (encPair encBoolTable encNat) encNat :=
    binary_pow' (const 2) hexp
  have hdiv : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        p.2 / 2 ^ ((4 * (caterpillarTable p.1).length + 1) *
          ((tableDeficits (caterpillarTable p.1)).length / 2)))
      (encPair encBoolTable encNat) encNat :=
    binary_div' (snd _ _) hpow
  exact ite_decide (unary_eq' ((length_list (encList encBool)).comp (fst _ _)) (const 0))
    (const 1) hdiv

end PolyTimeTables

/-! ### 4. Theorem 2 (`thm:Counting-perfect-matchings`) -/

section TheoremTwo

/-- Metric reduction from counting perfect matchings in bipartite graphs to counting perfect
matchings in unweighted `3`-regular graphs. -/
theorem metricReducible_bipartite_threeRegular :
    MetricReducible encBoolTable encThreeRegularGraph encNat encNat
      BipartitePerfectMatchingCount (fun G ↦ perfMatchTable G.1) :=
  ⟨bipartiteToThreeReg, recoverBipartiteFromThreeReg,
    computableInPolyTime_bipartiteToThreeReg,
    computableInPolyTime_recoverBipartiteFromThreeReg,
    bipartitePerfectMatchingCount_eq_recover⟩

/-- **Theorem 2** (`thm:Counting-perfect-matchings`, Dagum–Luby 1992): counting perfect matchings
in unweighted `3`-regular graphs is `#P`-hard under metric reductions (one-query reductions). -/
theorem thm_countingPerfectMatchings_threeRegular_metric :
    SharpPMetricHard encThreeRegularGraph encNat (fun G ↦ perfMatchTable G.1) :=
  bipartitePerfectMatchingCount_sharpPMetricComplete.2.trans
    metricReducible_bipartite_threeRegular

/-- Composing a metric reduction with a counting Turing reduction yields a counting Turing
reduction. -/
theorem metricReducible_comp_countingTuringReducible
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → ℕ} {h : β → ℕ} {g : γ → ℕ}
    (hfh : MetricReducible encA encB encNat encNat f h)
    (hhg : CountingTuringReducible encB encC h g) :
    CountingTuringReducible encA encC f g := by
  obtain ⟨r, post, hr, hpost, hspec1⟩ := hfh
  obtain ⟨prog, hprog, hspec2⟩ := hhg
  refine ⟨fun a ↦ (fun y ↦ post (a, y)) <$> prog (r a), ?_,
    fun A hA ↦ funext fun a ↦ ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using
      (hprog.preprocess hr).map_with (f := fun a y ↦ post (a, y)) hpost
  · simp only [Cslib.OracleComp.interpret_map]
    rw [congrFun (hspec2 A hA) (r a)]
    exact (hspec1 a).symm

/-- Transferring `#P`-hardness from metric `#P`-hardness across a counting Turing reduction. -/
theorem sharpPMetricHard_trans_countingTuring
    {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {h : β → ℕ} {g : γ → ℕ}
    (hh : SharpPMetricHard encB encNat h)
    (hhg : CountingTuringReducible encB encC h g) :
    CountingTuringHard encC g :=
  fun _ encA f hf ↦ metricReducible_comp_countingTuringReducible (hh encA f hf) hhg

/-- **Theorem 2** (`thm:Counting-perfect-matchings`) in counting Turing reduction form: counting
perfect matchings in unweighted `3`-regular graphs is `#P`-hard under counting Turing reductions. -/
theorem thm_countingPerfectMatchings_threeRegular :
    CountingTuringHard encThreeRegularGraph (fun G ↦ perfMatchTable G.1) := by
  refine sharpPMetricHard_trans_countingTuring thm_countingPerfectMatchings_threeRegular_metric ?_
  -- Every graph on `n` vertices has at most `n!` (hence `< 2^(n*n + 1)`) perfect matchings.
  refine (MetricReducible.refl encThreeRegularGraph encNat
    (fun G ↦ perfMatchTable G.1)).polyTimeOracleProgram
    (p := Polynomial.X ^ 2 + 1) fun G ↦ ?_
  have hlen : G.1.length ≤ (encThreeRegularGraph G).length := by
    change G.1.length ≤ (encBoolTable G.1).length
    have h1 := Turing.MultiTapeTM.length_le_length_encList (encList encBool) G.1
    exact h1
  have hcard : perfMatchTable G.1 ≤ 2 ^ (G.1.length * G.1.length) := by
    classical
    rw [perfMatchTable_eq, perfMatchCount_eq]
    rw [Nat.card_eq_fintype_card]
    let f : {M : (toSimpleGraph G.1).Subgraph // M.IsPerfectMatching} →
        (Fin G.1.length × Fin G.1.length → Bool) :=
      fun M p ↦ decide (M.1.Adj p.1 p.2)
    have hfinj : Function.Injective f := by
      rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ h
      apply Subtype.ext
      ext u v
      · simp [hM₁.2 u, hM₂.2 u]
      · exact decide_eq_decide.mp (congrFun h (u, v))
    calc Fintype.card {M : (toSimpleGraph G.1).Subgraph // M.IsPerfectMatching}
        ≤ Fintype.card (Fin G.1.length × Fin G.1.length → Bool) :=
          Fintype.card_le_of_injective f hfinj
      _ = 2 ^ (G.1.length * G.1.length) := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have heval : (Polynomial.X ^ 2 + 1 : Polynomial ℕ).eval (encThreeRegularGraph G).length =
      (encThreeRegularGraph G).length ^ 2 + 1 := by simp
  rw [heval]
  calc perfMatchTable G.1
      ≤ 2 ^ (G.1.length * G.1.length) := hcard
    _ < 2 ^ ((encThreeRegularGraph G).length ^ 2 + 1) := by
        apply Nat.pow_lt_pow_right (by omega)
        rw [sq]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul hlen hlen)

end TheoremTwo

end Papers.arxiv_2108_12879
