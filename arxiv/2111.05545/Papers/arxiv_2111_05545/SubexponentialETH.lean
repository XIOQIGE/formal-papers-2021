module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
public import Papers.arxiv_2111_05545.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Section 4: `Defensive Alliance` Has No Subexponential Algorithm Under ETH

Formalizes Section 4 (Theorem 5 `` and the embedded Claim, `L1132–1216`) of Ajinkya
Gaikwad and Soumen Maity, *"Defensive Alliances in Graphs"* (`arXiv:2111.05545`), proving under
standard Lean axioms:

1. The verbatim polynomial-time linear reduction `vertexCoverToDefensiveAlliance` from
   `VertexCover` `(G, k)` to `DefensiveAlliance` `(G', k')` (`k' = 5 m + k`) with vertex sets
   `X = V(G)`, `Y = E(G)`, four-cycles `C₁, …, C_m`, blocker set `F = {f₁, …, f₈}` with `V_f` of
   size `4 k'`, and apex `a`, satisfying
   `|V(G')| ≤ 198 (|V(G)| + |E(G)|) + 9` (and `|V(G')| ≤ 330 |V(G)| + 9` on graphs of maximum
   degree at most `3`, where `|E(G)| ≤ 3 |V(G)| / 2`).
2. The Section 4 **Claim** (`L1187–1206`, `section4_claim_contains_edges_and_cycles`): every
   defensive alliance `D` of `G'` of size at most `k'` contains `Y ∪ ⋃_{i=1}^m V(C_i)`.
3. Unconditional subexponential-time transfer `subexpTime_vertexCover_of_defensiveAlliance`: if
   `DefensiveAlliance` is solvable in time `2^{o(n)}` (`n = |V(G')|`), then `VertexCover` is
   solvable in time `2^{o(|V| + |E|)}`.
4. **Theorem 5** (``, `L1146–1148`, `theorem5_no_subexpTime_defensiveAlliance`): assuming
   the Exponential Time Hypothesis (`ETH`), `DefensiveAlliance` admits no `2^{o(n)}` algorithm where
   `n` is the number of vertices of the input graph — derived directly by composing
   `ETH.not_decidableInSubexpTime_VertexCover` with `subexpTime_vertexCover_of_defensiveAlliance`,
   plus the analogous fixed-power lower bound under the Satisfiability Hypothesis (`SH`).
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Typed Section 4 gadget graph and the Section 4 Claim (`L1155–1215`) -/

/-- Vertex type of the Section 4 gadget graph `G'` (`L1156–1170`), with `n` active vertices `X`,
`m ≥ 2` edges `Y`, `m` four-cycles `C_i`, `8` blockers `F = {f₀, …, f₇}`, `4 k'` pendants `V_f` per
`f ∈ F`, and apex `a`. -/
inductive Sec4Vert (n m kp : ℕ) : Type
  /-- Vertex `v_u ∈ X` representing the `u`-th active vertex of `G`. -/
  | vx (u : Fin n)
  /-- Vertex `e_i ∈ Y` representing the `i`-th edge of `G`. -/
  | vy (i : Fin m)
  /-- Vertex `r ∈ Fin 4` of the `4`-cycle `C_i`. -/
  | vc (i : Fin m) (r : Fin 4)
  /-- Blocker vertex `f_j ∈ F` (`j ∈ Fin 8`; `j < 5` attaches to all `C_i`, all `8` to `Y`). -/
  | vf (j : Fin 8)
  /-- High-degree guard vertex `t ∈ V_{f_j}` (`t ∈ Fin (4 * kp)`). -/
  | vguard (j : Fin 8) (t : Fin (4 * kp))
  /-- Apex vertex `a` adjacent to all of `X ∪ ⋃_{f ∈ F} V_f`. -/
  | va
  deriving DecidableEq

private instance instFintypeSec4Vert (n m kp : ℕ) : Fintype (Sec4Vert n m kp) := by
  let S := Fin n ⊕ Fin m ⊕ (Fin m × Fin 4) ⊕ Fin 8 ⊕ (Fin 8 × Fin (4 * kp)) ⊕ Unit
  refine Fintype.ofEquiv S
    { toFun := fun
        | .inl u => .vx u
        | .inr (.inl i) => .vy i
        | .inr (.inr (.inl ir)) => .vc ir.1 ir.2
        | .inr (.inr (.inr (.inl j))) => .vf j
        | .inr (.inr (.inr (.inr (.inl jt)))) => .vguard jt.1 jt.2
        | .inr (.inr (.inr (.inr (.inr ())))) => .va
      invFun := fun
        | .vx u => .inl u
        | .vy i => .inr (.inl i)
        | .vc i r => .inr (.inr (.inl (i, r)))
        | .vf j => .inr (.inr (.inr (.inl j)))
        | .vguard j t => .inr (.inr (.inr (.inr (.inl (j, t)))))
        | .va => .inr (.inr (.inr (.inr (.inr ()))))
      left_inv := fun z ↦ by rcases z with _ | _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨⟩ <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Directed edge predicate of the Section 4 gadget graph `G'` (`L1156–1170`). -/
private def sec4DirAdj {n m kp : ℕ} (ep : Fin m → Fin n × Fin n) :
    Sec4Vert n m kp → Sec4Vert n m kp → Bool
  | .vx u, .vy i => decide (u = (ep i).1 ∨ u = (ep i).2)
  | .vc i r₁, .vc i' r₂ => decide (i = i' ∧ (r₁.1 + 1) % 4 = r₂.1)
  | .vc i _, .vy i' => decide (i' = i ∨ i'.1 = (i.1 + 1) % m)
  | .vf j, .vc _ _ => decide (j.1 < 5)
  | .vf _, .vy _ => true
  | .vf j, .vguard j' _ => decide (j = j')
  | .va, .vx _ => true
  | .va, .vguard _ _ => true
  | _, _ => false

private lemma sec4DirAdj_irrefl {n m kp : ℕ} (ep : Fin m → Fin n × Fin n) (v : Sec4Vert n m kp) :
    sec4DirAdj ep v v = false := by
  cases v <;> simp [sec4DirAdj]; omega

/-- Simple graph `G'` of the Section 4 reduction from `VertexCover` to `DefensiveAlliance`. -/
def sec4SimpleGraph {n m kp : ℕ} (ep : Fin m → Fin n × Fin n) :
    SimpleGraph (Sec4Vert n m kp) where
  Adj u v := sec4DirAdj ep u v = true ∨ sec4DirAdj ep v u = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by simp [sec4DirAdj_irrefl] at h⟩

/-- Forbidden-set exclusion (`L1183–1185`): no defensive alliance `D` of `sec4SimpleGraph ep` of
size at most `kp` contains any vertex of `Q = {a} ∪ F ∪ ⋃_{f ∈ F} V_f`. -/
private lemma sec4_forbidden {n m kp : ℕ} {ep : Fin m → Fin n × Fin n}
    {D : Set (Sec4Vert n m kp)} (hDA : IsDefensiveAlliance (sec4SimpleGraph ep) D)
    (hDle : D.ncard ≤ kp) :
    Sec4Vert.va ∉ D ∧ (∀ j : Fin 8, Sec4Vert.vf j ∉ D) ∧
      (∀ (j : Fin 8) (t : Fin (4 * kp)), Sec4Vert.vguard j t ∉ D) := by
  have hbig {v : Sec4Vert n m kp} (f : Fin (4 * kp) → Sec4Vert n m kp)
      (hf : Function.Injective f) (hadj : ∀ t, (sec4SimpleGraph ep).Adj v (f t)) : v ∉ D := by
    refine hDA.notMem_of_two_mul_le_neighborSet_ncard hDle ?_
    have hsub : Set.range f ⊆ (sec4SimpleGraph ep).neighborSet v := by
      rintro _ ⟨t, rfl⟩; exact hadj t
    have hcard : (Set.range f).ncard = 4 * kp := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have ha : Sec4Vert.va ∉ D :=
    hbig (Sec4Vert.vguard 0) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ .inl rfl)
  have hf (j : Fin 8) : Sec4Vert.vf j ∉ D :=
    hbig (Sec4Vert.vguard j) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ .inl (by simp [sec4DirAdj]))
  refine ⟨ha, hf, fun j t ↦ hDA.notMem_of_neighborSet_eq_pair (u := .va) (w := .vf j) ?_
    (fun h ↦ by cases h) ha (hf j)⟩
  ext w; change (sec4DirAdj ep (.vguard j t) w = true ∨ sec4DirAdj ep w (.vguard j t) = true) ↔
    w = .va ∨ w = .vf j
  cases w <;> simp [sec4DirAdj, eq_comm]

/-- **Section 4 Claim** (`October2021DA.tex`, L1187–1206): for any edge family `ep` with `m ≥ 2`
proper edges covering every vertex of `X`, every defensive alliance `D` of `G'` of size at most
`k'` contains `Y ∪ ⋃_{i=1}^m V(C_i)`. -/
theorem section4_claim_contains_edges_and_cycles {n m kp : ℕ} (hm : 2 ≤ m)
    (ep : Fin m → Fin n × Fin n) (hproper : ∀ i : Fin m, (ep i).1 ≠ (ep i).2)
    (hactive : ∀ u : Fin n, ∃ i : Fin m, u = (ep i).1 ∨ u = (ep i).2)
    {D : Set (Sec4Vert n m kp)} (hDA : IsDefensiveAlliance (sec4SimpleGraph ep) D)
    (hDle : D.ncard ≤ kp) :
    (∀ i : Fin m, Sec4Vert.vy i ∈ D) ∧ (∀ (i : Fin m) (r : Fin 4), Sec4Vert.vc i r ∈ D) := by
  set G := sec4SimpleGraph (kp := kp) ep
  obtain ⟨ha_not, hf_not, hg_not⟩ := sec4_forbidden hDA hDle
  let nextIdx (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prevIdx (i : Fin m) : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_ne (i : Fin m) : nextIdx i ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
    by_cases hlast : i.1 + 1 = m
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hprev_ne (i : Fin m) : prevIdx i ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [prevIdx] at hv
    by_cases h0 : i.1 = 0
    · simp only [h0, zero_add] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have heq : i.1 + m - 1 = m + (i.1 - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hnext_prev (i : Fin m) : nextIdx (prevIdx i) = i := by
    apply Fin.ext; dsimp [nextIdx, prevIdx]
    by_cases h0 : i.1 = 0
    · simp only [h0, zero_add]
      have hlt : m - 1 < m := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hlt, hm1, Nat.mod_self]
    · have hip : 1 ≤ i.1 := Nat.pos_of_ne_zero h0
      have heq : i.1 + m - 1 = m + (i.1 - 1) := by omega
      have hlt : i.1 - 1 < m := by have := i.2; omega
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, h1, Nat.mod_eq_of_lt i.2]
  -- Neighbor partition of `c_{i, r}`: 4 neighbors in `{c_{i, r+1}, c_{i, r+3}, e_i, e_{i+1}}` and
  -- 5 outside neighbors `{f₀, …, f₄}`, so `c_{i, r} ∈ D` forces all 4 non-`F` neighbors into `D`!
  have hvc_step (i : Fin m) (r : Fin 4) (hcD : .vc i r ∈ D) :
      Sec4Vert.vc i ⟨(r.1 + 1) % 4, by omega⟩ ∈ D ∧
      Sec4Vert.vy i ∈ D ∧ Sec4Vert.vy (nextIdx i) ∈ D := by
    let rNext : Fin 4 := ⟨(r.1 + 1) % 4, by omega⟩
    let rPrev : Fin 4 := ⟨(r.1 + 3) % 4, by omega⟩
    let inF : Finset (Sec4Vert n m kp) := {.vc i rNext, .vc i rPrev, .vy i, .vy (nextIdx i)}
    let outF : Finset (Sec4Vert n m kp) := {.vf 0, .vf 1, .vf 2, .vf 3, .vf 4}
    have hpart : G.neighborSet (.vc i r) = (inF : Set _) ∪ (outF : Set _) := by
      ext w; cases w with
      | vx _ => simp [G, sec4SimpleGraph, sec4DirAdj, inF, outF]
      | vy i' =>
          simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
            decide_eq_true_eq, Bool.false_eq_true, or_false, inF, outF, Set.mem_union,
            Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            Sec4Vert.vy.injEq, false_or]
          exact ⟨fun h ↦ h.imp_right fun h' ↦ Fin.ext h',
            fun h ↦ h.imp_right fun h' ↦ congrArg Fin.val h'⟩
      | vc i' r' =>
          simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
            decide_eq_true_eq, inF, outF, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, Sec4Vert.vc.injEq, or_false]
          constructor
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
            · exact .inl ⟨rfl, Fin.ext h.symm⟩
            · exact .inr ⟨rfl, Fin.ext (by dsimp [rPrev]; omega)⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> subst h1 <;> subst h2
            · exact .inl ⟨rfl, rfl⟩
            · exact .inr ⟨rfl, by have := r.2; dsimp [rPrev]; omega⟩
      | vf j =>
          simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
            decide_eq_true_eq, Bool.false_eq_true, false_or, inF, outF, Set.mem_union,
            Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            Sec4Vert.vf.injEq]
          fin_cases j <;> decide
      | vguard _ _ => simp [G, sec4SimpleGraph, sec4DirAdj, inF, outF]
      | va => simp [G, sec4SimpleGraph, sec4DirAdj, inF, outF]
    have hsub := hDA.subset_of_neighborSet_partition hcD hpart
      (Set.disjoint_left.mpr fun w h1 h2 ↦ by
        simp only [inF, outF, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;> cases h)
      (fun w hw ↦ by
        simp only [outF, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact hf_not _)
      (by
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
        have cin : inF.card ≤ 4 :=
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
        have cout' : outF.card = 5 := by
          dsimp [outF]
          repeat (rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Sec4Vert.vf.injEq, Fin.ext_iff]
            dsimp; omega)])
          simp
        omega)
    exact ⟨hsub (Finset.mem_insert_self _ _), hsub (by simp [inF]), hsub (by simp [inF])⟩
  have hvc_full (i : Fin m) {r : Fin 4} (hcD : .vc i r ∈ D) :
      (∀ r' : Fin 4, Sec4Vert.vc i r' ∈ D) ∧ Sec4Vert.vy (nextIdx i) ∈ D := by
    have h1 := (hvc_step i r hcD).1
    have h2 := (hvc_step i _ h1).1
    have h3 := (hvc_step i _ h2).1
    refine ⟨fun r' ↦ ?_, (hvc_step i r hcD).2.2⟩
    fin_cases r <;> fin_cases r' <;> dsimp at h1 h2 h3 ⊢ <;>
      first | exact hcD | exact h1 | exact h2 | exact h3
  -- Neighbor characterization of `e_i ∈ Y` (`deg(e_i) = 18`: 2 in `X`, 4 in `C_i`, 4 in `C_{i-1}`,
  -- 8 in `F`): if `e_i ∈ D`, since `2 + 4 = 6 < 9`, `D` must hit `C_i`!
  have hN_vy (i : Fin m) : G.neighborSet (.vy i) =
      ({Sec4Vert.vx (ep i).1, .vx (ep i).2} : Set _) ∪
      (Set.range (Sec4Vert.vc i)) ∪ (Set.range (Sec4Vert.vc (prevIdx i))) ∪
      (Set.range Sec4Vert.vf) := by
    ext w; cases w with
    | vx u => simp [G, sec4SimpleGraph, sec4DirAdj]
    | vy _ => simp [G, sec4SimpleGraph, sec4DirAdj]
    | vc i' r' =>
        simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj, decide_eq_true_eq,
          Bool.false_eq_true, false_or, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_range, reduceCtorEq, Sec4Vert.vc.injEq, exists_false, or_false]
        constructor
        · rintro (rfl | hmod)
          · exact .inl ⟨r', rfl, rfl⟩
          · refine .inr ⟨r', ?_, rfl⟩
            apply Fin.ext; dsimp [prevIdx]
            by_cases hlast : i'.1 + 1 = m
            · rw [hlast, Nat.mod_self] at hmod
              rw [hmod, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega
            · rw [Nat.mod_eq_of_lt (show i'.1 + 1 < m by have := i'.2; omega)] at hmod
              have heq : i'.1 + 1 + m - 1 = m + i'.1 := by omega
              rw [hmod, heq, Nat.add_mod_left, Nat.mod_eq_of_lt i'.2]
        · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
          · exact .inl rfl
          · exact .inr (by have h := congrArg Fin.val (hnext_prev i); dsimp [nextIdx] at h; omega)
    | vf j => simp [G, sec4SimpleGraph, sec4DirAdj]
    | vguard _ _ => simp [G, sec4SimpleGraph, sec4DirAdj]
    | va => simp [G, sec4SimpleGraph, sec4DirAdj]
  have hvy_deg (i : Fin m) : (G.neighborSet (.vy i)).ncard = 18 := by
    let AX : Set (Sec4Vert n m kp) := {.vx (ep i).1, .vx (ep i).2}
    let AC : Set (Sec4Vert n m kp) := Set.range (Sec4Vert.vc i)
    let AP : Set (Sec4Vert n m kp) := Set.range (Sec4Vert.vc (prevIdx i))
    let AF : Set (Sec4Vert n m kp) := Set.range Sec4Vert.vf
    have hd1 : Disjoint AX AC := Set.disjoint_left.mpr fun _ h1 ⟨_, h2⟩ ↦ by
      rcases h1 with rfl | rfl <;> cases h2
    have hd2 : Disjoint (AX ∪ AC) AP := Set.disjoint_left.mpr fun _ h1 ⟨_, h2⟩ ↦ by
      rcases h1 with (rfl | rfl) | ⟨_, rfl⟩
      · cases h2
      · cases h2
      · exact hprev_ne i (Sec4Vert.vc.inj h2).1
    have hd3 : Disjoint (AX ∪ AC ∪ AP) AF := Set.disjoint_left.mpr fun _ h1 ⟨_, h2⟩ ↦ by
      rcases h1 with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> cases h2
    rw [hN_vy i]
    change (AX ∪ AC ∪ AP ∪ AF).ncard = 18
    rw [Set.ncard_union_eq hd3 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_pair (fun h ↦ hproper i (Sec4Vert.vx.inj h))]
    have hc4 (idx : Fin m) : (Set.range (Sec4Vert.vc idx : Fin 4 → Sec4Vert n m kp)).ncard = 4 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Sec4Vert.vc.inj h).2),
        Set.ncard_univ, Nat.card_fin]
    have hf8 : AF.ncard = 8 := by
      dsimp only [AF]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ Sec4Vert.vf.inj h),
        Set.ncard_univ, Nat.card_fin]
    rw [hf8, hc4 i, hc4 (prevIdx i)]
  have hvy_forces_C (i : Fin m) (hyD : .vy i ∈ D) :
      (∀ r : Fin 4, Sec4Vert.vc i r ∈ D) ∧ Sec4Vert.vy (nextIdx i) ∈ D := by
    have h9 : 9 ≤ (G.neighborSet (.vy i) ∩ D).ncard := by
      have hle := ((isProtectedIn_iff_neighborSet_ncard_le G D (.vy i)).mp
        (hDA.isProtectedIn hyD)).2
      rw [hvy_deg i] at hle; omega
    have hhit : ∃ r : Fin 4, Sec4Vert.vc i r ∈ D := by
      by_contra hno; push Not at hno
      let B : Set (Sec4Vert n m kp) :=
        ({.vx (ep i).1, .vx (ep i).2} : Set _) ∪ Set.range (Sec4Vert.vc (prevIdx i))
      have hsub : G.neighborSet (.vy i) ∩ D ⊆ B := by
        rintro w ⟨hwN, hwD⟩
        rw [hN_vy i] at hwN
        rcases hwN with ((hx | ⟨r, rfl⟩) | hp') | ⟨j, rfl⟩
        · exact .inl hx
        · exact (hno r hwD).elim
        · exact .inr hp'
        · exact (hf_not j hwD).elim
      have hB : B.ncard ≤ 6 := by
        refine (Set.ncard_union_le _ _).trans ?_
        have h1 : ({Sec4Vert.vx (ep i).1, .vx (ep i).2} : Set (Sec4Vert n m kp)).ncard = 2 :=
          Set.ncard_pair fun h ↦ hproper i (Sec4Vert.vx.inj h)
        have h2 : (Set.range (Sec4Vert.vc (prevIdx i) : Fin 4 → Sec4Vert n m kp)).ncard = 4 := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
            Set.ncard_univ, Nat.card_fin]
        omega
      have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hB
      omega
    obtain ⟨r, hr⟩ := hhit
    exact hvc_full i hr
  -- Any single `e_{i₀} ∈ D` propagates around the cyclic ring `0 → 1 → … → m - 1 → 0`!
  have hex_vy : ∃ i : Fin m, Sec4Vert.vy i ∈ D := by
    obtain ⟨w, hwD⟩ := hDA.nonempty
    cases w with
    | vx u =>
        by_contra hno; push Not at hno
        obtain ⟨i, hi⟩ := hactive u
        have h2 : 2 ≤ (G.neighborSet (.vx u)).ncard := by
          have hsub : ({Sec4Vert.va, .vy i} : Set _) ⊆ G.neighborSet (.vx u) := by
            rintro z (rfl | rfl)
            · exact .inr rfl
            · exact .inl (by simp [sec4DirAdj, hi])
          exact Set.ncard_pair (fun h : (Sec4Vert.va : Sec4Vert n m kp) = .vy i ↦ by cases h) ▸
            Set.ncard_le_ncard hsub (Set.toFinite _)
        refine hDA.notMem_of_neighborSet_subset_compl (fun z hz ↦ ?_) h2 hwD
        cases z <;> simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
          Bool.false_eq_true, or_false, false_or] at hz
        · exact hno _
        · exact ha_not
    | vy i => exact ⟨i, hwD⟩
    | vc i r => exact ⟨i, (hvc_step i r hwD).2.1⟩
    | vf j => exact (hf_not j hwD).elim
    | vguard j t => exact (hg_not j t hwD).elim
    | va => exact (ha_not hwD).elim
  obtain ⟨i₀, hi₀⟩ := hex_vy
  have hstep (s : ℕ) : Sec4Vert.vy ⟨(i₀.1 + s) % m, Nat.mod_lt _ (by omega)⟩ ∈ D := by
    induction s with
    | zero =>
        exact (show (⟨(i₀.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ from
          Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2])).symm ▸ hi₀
    | succ s ih =>
        have hnxt := (hvy_forces_C _ ih).2
        have heq : nextIdx ⟨(i₀.1 + s) % m, Nat.mod_lt _ (by omega)⟩ =
            ⟨(i₀.1 + (s + 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp [nextIdx]; rw [Nat.add_mod ((i₀.1 + s) % m) 1 m, Nat.mod_mod,
            ← Nat.add_mod, Nat.add_assoc])
        rw [← heq]; exact hnxt
  have hall_vy (i : Fin m) : Sec4Vert.vy i ∈ D := by
    let s := i.1 + m - i₀.1
    have heq : (⟨(i₀.1 + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      apply Fin.ext; dsimp only
      have hs : i₀.1 + s = m + i.1 := by have := i₀.2; dsimp [s]; omega
      rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    rw [← heq]; exact hstep s
  exact ⟨hall_vy, fun i r ↦ (hvy_forces_C i (hall_vy i)).1 r⟩

/-- Exact equivalence of the Section 4 gadget (`L1178–1215`): `sec4SimpleGraph ep` admits a
defensive alliance of size at most `k' = 5 m + k₀` iff there is a subset `S ⊆ Fin n` of size at
most `k₀` hitting every edge `ep i` (`i : Fin m`). -/
private lemma sec4SimpleGraph_da_iff {n m k₀ : ℕ} (hm : 2 ≤ m)
    (ep : Fin m → Fin n × Fin n) (hproper : ∀ i : Fin m, (ep i).1 ≠ (ep i).2)
    (hactive : ∀ u : Fin n, ∃ i : Fin m, u = (ep i).1 ∨ u = (ep i).2) :
    let kp := 5 * m + k₀
    (∃ D : Set (Sec4Vert n m kp), IsDefensiveAlliance (sec4SimpleGraph ep) D ∧ D.ncard ≤ kp) ↔
      (∃ S : Finset (Fin n), S.card ≤ k₀ ∧ ∀ i : Fin m, (ep i).1 ∈ S ∨ (ep i).2 ∈ S) := by
  classical
  intro kp
  set G := sec4SimpleGraph (kp := kp) ep
  let prevIdx (i : Fin m) : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hprev_ne (i : Fin m) : prevIdx i ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [prevIdx] at hv
    by_cases h0 : i.1 = 0
    · simp only [h0, zero_add] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have heq : i.1 + m - 1 = m + (i.1 - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hprev_mod (i : Fin m) : ((prevIdx i).1 + 1) % m = i.1 := by
    dsimp [prevIdx]
    by_cases h0 : i.1 = 0
    · simp only [h0, zero_add]
      have hlt : m - 1 < m := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hlt, hm1, Nat.mod_self]
    · have hip : 1 ≤ i.1 := Nat.pos_of_ne_zero h0
      have heq : i.1 + m - 1 = m + (i.1 - 1) := by omega
      have hlt : i.1 - 1 < m := by have := i.2; omega
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, h1, Nat.mod_eq_of_lt i.2]
  have hinj_vx : Function.Injective (Sec4Vert.vx (n := n) (m := m) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_vy : Function.Injective (Sec4Vert.vy (n := n) (m := m) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_vc : Function.Injective
      (fun p : Fin m × Fin 4 ↦ (Sec4Vert.vc p.1 p.2 : Sec4Vert n m kp)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hcard_YC :
      ((Finset.univ.image (Sec4Vert.vy (n := n) (m := m) (kp := kp))) ∪
       ((Finset.univ : Finset (Fin m × Fin 4)).image fun p ↦ Sec4Vert.vc p.1 p.2)).card =
         5 * m := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨_, _⟩, _, h⟩ := Finset.mem_image.mp h2; cases h),
      Finset.card_image_of_injective _ hinj_vy, Finset.card_image_of_injective _ hinj_vc,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  constructor
  · -- Reverse direction (`L1182–1215`): apply the Section 4 Claim!
    rintro ⟨D, hDA, hDle⟩
    obtain ⟨_, hf_not, _⟩ := sec4_forbidden hDA hDle
    obtain ⟨hall_vy, hall_vc⟩ :=
      section4_claim_contains_edges_and_cycles hm ep hproper hactive hDA hDle
    let S : Finset (Fin n) := Finset.univ.filter fun u ↦ Sec4Vert.vx u ∈ D
    have hScard : S.card ≤ k₀ := by
      let YC := (Finset.univ.image (Sec4Vert.vy (n := n) (m := m) (kp := kp))) ∪
        ((Finset.univ : Finset (Fin m × Fin 4)).image fun p ↦ Sec4Vert.vc p.1 p.2)
      let allF := YC ∪ S.image Sec4Vert.vx
      have hsub : (allF : Set _) ⊆ D := by
        intro w hw
        simp only [allF, YC, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, S, Finset.mem_filter, Prod.exists] at hw
        rcases hw with (⟨i, rfl⟩ | ⟨i, r, rfl⟩) | ⟨u, huD, rfl⟩
        exacts [hall_vy i, hall_vc i r, huD]
      have hd : Disjoint YC (S.image Sec4Vert.vx) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp h1 with h | h <;>
          (obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h; cases hc)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite D)
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hd, hcard_YC,
        Finset.card_image_of_injective _ hinj_vx] at hle
      dsimp [kp] at hDle; omega
    refine ⟨S, hScard, fun i ↦ ?_⟩
    by_contra hnc; rw [not_or] at hnc
    have hq := ((isProtectedIn_iff_ncard G D (.vy i)).mp (hDA.isProtectedIn (hall_vy i))).2
    -- All 8 vertices of `F` plus BOTH endpoints `(ep i).1, (ep i).2` (10 attackers) lie outside D,
    -- while only the 8 cycle vertices `C_i ∪ C_{i-1}` lie inside D (`10 ≤ 8 + 1`, contradiction!)
    let out10 : Set (Sec4Vert n m kp) :=
      ({.vx (ep i).1, .vx (ep i).2} : Set _) ∪ Set.range Sec4Vert.vf
    have hout_sub : out10 ⊆ G.neighborSet (.vy i) \ D := by
      rintro w ((rfl | rfl) | ⟨j, rfl⟩)
      · exact ⟨.inr (by simp [sec4DirAdj]), fun h ↦ hnc.1 (Finset.mem_filter.mpr ⟨by simp, h⟩)⟩
      · exact ⟨.inr (by simp [sec4DirAdj]), fun h ↦ hnc.2 (Finset.mem_filter.mpr ⟨by simp, h⟩)⟩
      · exact ⟨.inr rfl, hf_not j⟩
    let in8 : Set (Sec4Vert n m kp) :=
      Set.range (Sec4Vert.vc i) ∪ Set.range (Sec4Vert.vc (prevIdx i))
    have hin_sub : G.neighborSet (.vy i) ∩ D ⊆ in8 := by
      rintro w ⟨hwN, hwD⟩
      cases w with
      | vx u =>
          simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
            decide_eq_true_eq, Bool.false_eq_true, false_or] at hwN
          rcases hwN with rfl | rfl
          · exact (hnc.1 (Finset.mem_filter.mpr ⟨by simp, hwD⟩)).elim
          · exact (hnc.2 (Finset.mem_filter.mpr ⟨by simp, hwD⟩)).elim
      | vy _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hwN
      | vc i' r' =>
          simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
            decide_eq_true_eq, Bool.false_eq_true, false_or] at hwN
          rcases hwN with rfl | hmod
          · exact .inl ⟨r', rfl⟩
          · refine .inr ⟨r', ?_⟩
            have hi' : i' = prevIdx i := by
              apply Fin.ext; dsimp [prevIdx]
              by_cases hlast : i'.1 + 1 = m
              · rw [hlast, Nat.mod_self] at hmod
                rw [hmod, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hmod
                have heq : i'.1 + 1 + m - 1 = m + i'.1 := by omega
                rw [hmod, heq, Nat.add_mod_left, Nat.mod_eq_of_lt i'.2]
            rw [hi']
      | vf j => exact (hf_not j hwD).elim
      | vguard _ _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hwN
      | va => simp [G, sec4SimpleGraph, sec4DirAdj] at hwN
    have hc10 : out10.ncard = 10 := by
      have hd10 : Disjoint ({Sec4Vert.vx (ep i).1, .vx (ep i).2} : Set (Sec4Vert n m kp))
          (Set.range Sec4Vert.vf) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, h2⟩ := h2; rcases h1 with rfl | rfl <;> cases h2
      rw [Set.ncard_union_eq hd10 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_pair (fun h ↦ hproper i (Sec4Vert.vx.inj h)), ← Set.image_univ,
        Set.ncard_image_of_injective _ (fun _ _ h ↦ Sec4Vert.vf.inj h),
        Set.ncard_univ, Nat.card_fin]
    have hc8 : in8.ncard ≤ 8 := by
      refine (Set.ncard_union_le _ _).trans ?_
      have hc4 (idx : Fin m) : (Set.range (Sec4Vert.vc idx : Fin 4 →
        Sec4Vert n m kp)).ncard = 4 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Set.ncard_univ, Nat.card_fin]
      rw [hc4 i, hc4 (prevIdx i)]
    have h1 := Set.ncard_le_ncard hout_sub (Set.toFinite _)
    have h2 := (Set.ncard_le_ncard hin_sub (Set.toFinite _)).trans hc8
    rw [hc10] at h1; omega
  · -- Forward direction (`L1178–1180`): `D = S ∪ Y ∪ ⋃ C_i` is a DA of size `5m + |S| ≤ kp`!
    rintro ⟨S, hScard, hScov⟩
    let YC := (Finset.univ.image (Sec4Vert.vy (n := n) (m := m) (kp := kp))) ∪
      ((Finset.univ : Finset (Fin m × Fin 4)).image fun p ↦ Sec4Vert.vc p.1 p.2)
    let Df : Finset (Sec4Vert n m kp) := YC ∪ S.image Sec4Vert.vx
    let D : Set (Sec4Vert n m kp) := (Df : Set _)
    have hmem_vy (i : Fin m) : Sec4Vert.vy i ∈ D :=
      Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_image_of_mem _ (by simp)
    have hmem_vc (i : Fin m) (r : Fin 4) : Sec4Vert.vc i r ∈ D :=
      Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_image_of_mem (fun p : Fin m × Fin 4 ↦ Sec4Vert.vc p.1 p.2)
          (Finset.mem_univ (i, r))
    have hmem_vx (u : Fin n) (hu : u ∈ S) : Sec4Vert.vx u ∈ D :=
      Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hu
    have hDcard : D.ncard ≤ kp := by
      rw [Set.ncard_coe_finset]
      refine (Finset.card_union_le _ _).trans ?_
      rw [hcard_YC, Finset.card_image_of_injective _ hinj_vx]
      dsimp [kp]; omega
    refine ⟨D, (isDefensiveAlliance_iff G D).mpr ⟨⟨.vy ⟨0, by omega⟩, hmem_vy _⟩, fun w hwD ↦ ?_⟩,
      hDcard⟩
    simp only [D, Df, YC, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists] at hwD
    rcases hwD with (⟨i, rfl⟩ | ⟨i, r, rfl⟩) | ⟨u, huS, rfl⟩
    · -- `e_i ∈ Y`: ≥ 9 defenders (`8` in `C_i ∪ C_{i-1}` + ≥ 1 in `S`), ≤ 9 attackers (`8` in `F`
      -- + ≤ 1 uncovered endpoint in `X`)
      have ⟨uCov, uOther, hcovS, hep_set⟩ :
          ∃ uCov uOther : Fin n, uCov ∈ S ∧
            ({(ep i).1, (ep i).2} : Set (Fin n)) = {uCov, uOther} := by
        rcases hScov i with h1 | h2
        · exact ⟨(ep i).1, (ep i).2, h1, rfl⟩
        · exact ⟨(ep i).2, (ep i).1, h2, Set.pair_comm _ _⟩
      let in9 : Set (Sec4Vert n m kp) :=
        insert (.vx uCov) (Set.range (Sec4Vert.vc i) ∪ Set.range (Sec4Vert.vc (prevIdx i)))
      let out9 : Set (Sec4Vert n m kp) := insert (.vx uOther) (Set.range Sec4Vert.vf)
      refine isProtectedIn_of_neighborSet_subset (hmem_vy i) (inPart := in9) (outPart := out9)
        (fun z hz ↦ by
          rcases hz with rfl | (⟨r, rfl⟩ | ⟨r, rfl⟩)
          · have hmem : uCov = (ep i).1 ∨ uCov = (ep i).2 := by
              simpa using hep_set.symm.subset (.inl rfl)
            exact ⟨.inr (by simp [sec4DirAdj, hmem]), hmem_vx uCov hcovS⟩
          · exact ⟨.inr (by simp [sec4DirAdj]), hmem_vc i r⟩
          · exact ⟨.inr (by simp [sec4DirAdj, hprev_mod i]), hmem_vc (prevIdx i) r⟩)
        (fun z ⟨hzN, hzD⟩ ↦ by
          cases z with
          | vx u =>
              simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
                decide_eq_true_eq, Bool.false_eq_true, false_or] at hzN
              have hu2 : u = uCov ∨ u = uOther := by simpa using hep_set.subset hzN
              rcases hu2 with rfl | rfl
              · exact (hzD (hmem_vx _ hcovS)).elim
              · exact .inl rfl
          | vy _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN
          | vc i' r' => exact (hzD (hmem_vc i' r')).elim
          | vf j => exact .inr ⟨j, rfl⟩
          | vguard _ _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN
          | va => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN)
        (by
          have hdC : Disjoint (Set.range (Sec4Vert.vc i : Fin 4 → Sec4Vert n m kp))
              (Set.range (Sec4Vert.vc (prevIdx i))) :=
            Set.disjoint_left.mpr (by
              rintro _ ⟨_, rfl⟩ ⟨_, h⟩
              exact hprev_ne i (Sec4Vert.vc.inj h).1)
          have hc4 (idx : Fin m) :
              (Set.range (Sec4Vert.vc idx : Fin 4 → Sec4Vert n m kp)).ncard = 4 := by
            rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Set.ncard_univ, Nat.card_fin]
          have cin : in9.ncard = 9 := by
            dsimp [in9]
            rw [Set.ncard_insert_of_notMem
                (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h) (Set.toFinite _),
              Set.ncard_union_eq hdC (Set.toFinite _) (Set.toFinite _), hc4 i, hc4 (prevIdx i)]
          have cout : out9.ncard ≤ 9 := by
            refine (Set.ncard_insert_le _ _).trans ?_
            rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Set.ncard_univ, Nat.card_fin]
          omega)
    · -- `c_{i, r} ∈ V(C_i)`: 4 defenders `{c_{i, r+1}, c_{i, r+3}, e_i, e_{i+1}}`, 5 attackers
      -- `{f₀..f₄}` (`5 ≤ 4 + 1`)
      let r1 : Fin 4 := ⟨(r.1 + 1) % 4, by omega⟩
      let r3 : Fin 4 := ⟨(r.1 + 3) % 4, by omega⟩
      let nxt : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hnxt : nxt ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [nxt] at hv
        by_cases hl : i.1 + 1 = m
        · rw [hl, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      let in4 : Finset (Sec4Vert n m kp) := {.vc i r1, .vc i r3, .vy i, .vy nxt}
      let out5 : Finset (Sec4Vert n m kp) := {.vf 0, .vf 1, .vf 2, .vf 3, .vf 4}
      refine isProtectedIn_of_neighborSet_subset (hmem_vc i r)
        (inPart := (in4 : Set _)) (outPart := (out5 : Set _))
        (fun z hz ↦ by
          simp only [in4, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact ⟨.inl (by simp [sec4DirAdj, r1]), hmem_vc i r1⟩
          · exact ⟨.inr (by simp [sec4DirAdj, r3]; omega), hmem_vc i r3⟩
          · exact ⟨.inl (by simp [sec4DirAdj]), hmem_vy i⟩
          · exact ⟨.inl (by simp [sec4DirAdj, nxt]), hmem_vy nxt⟩)
        (fun z ⟨hzN, hzD⟩ ↦ by
          cases z with
          | vx _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN
          | vy i' => exact (hzD (hmem_vy i')).elim
          | vc i' r' => exact (hzD (hmem_vc i' r')).elim
          | vf j =>
              simp only [SimpleGraph.mem_neighborSet, G, sec4SimpleGraph, sec4DirAdj,
                decide_eq_true_eq, Bool.false_eq_true, false_or] at hzN
              simp only [out5, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              fin_cases j <;> simp_all
          | vguard _ _ => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN
          | va => simp [G, sec4SimpleGraph, sec4DirAdj] at hzN)
        (by
          rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
          have hr13 : r1 ≠ r3 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [r1, r3] at hv; omega
          have c4 : in4.card = 4 := by simp [in4, hr13, hnxt.symm]
          have c5 : out5.card = 5 := by
            dsimp only [out5]
            repeat (rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Sec4Vert.vf.injEq, Fin.ext_iff]
              dsimp; omega)])
            simp
          omega)
    · -- `v_u ∈ S ⊆ X`: ≥ 1 defender in `Y` (all `Y ⊆ D`), 1 attacker `{a}` (`1 ≤ 1 + 1`)
      obtain ⟨i, hi⟩ := hactive u
      refine isProtectedIn_of_neighborSet_subset (hmem_vx u huS)
        (inPart := {.vy i}) (outPart := {.va})
        (fun _ hz ↦ by
          obtain rfl : _ = Sec4Vert.vy i := hz
          exact ⟨.inl (by simp [sec4DirAdj, hi]), hmem_vy i⟩)
        (fun z ⟨hzN, hzD⟩ ↦ by
          cases z <;> simp [G, sec4SimpleGraph, sec4DirAdj] at hzN
          · exact (hzD (hmem_vy _)).elim
          · rfl)
        (by simp)

/-! ### 2. Explicit polynomial-time `Graph` reduction and linear vertex-count bound -/

/-- Canonical undirected deduplicated active edge list of `G : Graph`: pairs `(min u v, max u v)`
with `u ≠ v` and `u, v ∈ G.vertices`. -/
private def canonicalEdges (G : Graph) : List (ℕ × ℕ) :=
  ((G.edges.filter fun e ↦
      decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)).map
    fun e ↦ if decide (e.1 ≤ e.2) then (e.1, e.2) else (e.2, e.1)).eraseDups

/-- Deduplicated active vertices of `G` (vertices incident to at least one edge in
`canonicalEdges G`). -/
private def activeVertices (G : Graph) : List ℕ :=
  G.distinctVertices.filter fun v ↦ (canonicalEdges G).any fun e ↦ decide (v = e.1 ∨ v = e.2)

private lemma mem_canonicalEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ canonicalEdges G ↔
      e.1 < e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.toSimpleGraph.Adj e.1 e.2 := by
  simp only [canonicalEdges, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.toSimpleGraph_adj, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, ⟨ha, hb⟩, hne⟩, heq⟩
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte] at heq; subst heq
      exact ⟨by omega, ha, hb, hne, .inl hab⟩
    · simp only [hle, ↓reduceIte] at heq; subst heq
      exact ⟨by omega, hb, ha, hne.symm, .inr hab⟩
  · rintro ⟨hlt, h1, h2, _, h | h⟩
    · exact ⟨e.1, e.2, ⟨h, ⟨h1, h2⟩, by omega⟩, by simp [hlt.le]⟩
    · exact ⟨e.2, e.1, ⟨h, ⟨h2, h1⟩, by omega⟩, by simp [show ¬ e.2 ≤ e.1 by omega]⟩

private lemma length_canonicalEdges_le (G : Graph) :
    (canonicalEdges G).length ≤ G.edges.length := by
  unfold canonicalEdges
  exact (List.eraseDups_sublist _).length_le.trans
    ((List.length_map _).trans_le (List.length_filter_le _ _))

private lemma length_activeVertices_le (G : Graph) :
    (activeVertices G).length ≤ G.distinctVertices.length :=
  List.length_filter_le _ _

/-- Disjoint `ℕ` vertex coding for `Sec4Vert n m kp` via `tag + 6 * idx`. -/
private def sec4Code {n m kp : ℕ} : Sec4Vert n m kp → ℕ
  | .vx u => 6 * u.1
  | .vy i => 1 + 6 * i.1
  | .vc i r => 2 + 6 * (4 * i.1 + r.1)
  | .vf j => 3 + 6 * j.1
  | .vguard j t => 4 + 6 * (j.1 * (4 * kp) + t.1)
  | .va => 5

private lemma sec4Code_injective (n m kp : ℕ) :
    Function.Injective (sec4Code (n := n) (m := m) (kp := kp)) := by
  have hpair {d : ℕ} {a₁ a₂ : ℕ} {b₁ b₂ : Fin d}
      (h : a₁ * d + b₁.1 = a₂ * d + b₂.1) : a₁ = a₂ ∧ b₁ = b₂ := by
    have ha : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · have := Nat.mul_le_mul_right d hlt; rw [Nat.add_one_mul] at this; omega
      · rfl
      · have := Nat.mul_le_mul_right d hgt; rw [Nat.add_one_mul] at this; omega
    subst ha; exact ⟨rfl, Fin.ext (by omega)⟩
  intro u v h
  cases u <;> cases v <;> dsimp [sec4Code] at h <;> try omega
  · exact congrArg Sec4Vert.vx (Fin.ext (by omega))
  · exact congrArg Sec4Vert.vy (Fin.ext (by omega))
  · rename_i i₁ r₁ i₂ r₂
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hr : r₁ = r₂ := Fin.ext (by omega)
    rw [hi, hr]
  · exact congrArg Sec4Vert.vf (Fin.ext (by omega))
  · rename_i j1 t1 j2 t2; obtain ⟨hj, ht⟩ := hpair (a₁ := j1.1) (a₂ := j2.1) (b₁ := t1) (b₂ := t2)
      (by omega); cases (Fin.ext hj : j1 = j2); subst ht; rfl
  · rfl

/-- Explicit `Graph` produced by the Section 4 linear reduction (`L1156–1170`). -/
private def sec4BuildGraph (X : List ℕ) (E : List (ℕ × ℕ)) (kp : ℕ) : Graph :=
  let n := X.length
  let m := E.length
  let L := 4 * kp
  let verts :=
    ((List.range n).map fun u ↦ 6 * u) ++
    ((List.range m).map fun i ↦ 1 + 6 * i) ++
    ((List.range m).flatMap fun i ↦ (List.range 4).map fun r ↦ 2 + 6 * (4 * i + r)) ++
    ((List.range 8).map fun j ↦ 3 + 6 * j) ++
    ((List.range 8).flatMap fun j ↦ (List.range L).map fun t ↦ 4 + 6 * (j * L + t)) ++
    [5]
  let xyEdges :=
    X.zipIdx.flatMap fun xu ↦
      E.zipIdx.flatMap fun ei ↦
        if decide (xu.1 = ei.1.1 ∨ xu.1 = ei.1.2) then [(6 * xu.2, 1 + 6 * ei.2)] else []
  let cycEdges :=
    (List.range m).flatMap fun i ↦
      let nxt := if decide (i + 1 = m) then 0 else i + 1
      (List.range 4).flatMap fun r ↦
        let c := 2 + 6 * (4 * i + r)
        let cNxt := 2 + 6 * (4 * i + (r + 1) % 4)
        [(c, cNxt), (c, 1 + 6 * i), (c, 1 + 6 * nxt)]
  let fcEdges :=
    (List.range 5).flatMap fun j ↦
      (List.range m).flatMap fun i ↦
        (List.range 4).map fun r ↦ (3 + 6 * j, 2 + 6 * (4 * i + r))
  let fyEdges :=
    (List.range 8).flatMap fun j ↦ (List.range m).map fun i ↦ (3 + 6 * j, 1 + 6 * i)
  let fgEdges :=
    (List.range 8).flatMap fun j ↦
      (List.range L).flatMap fun t ↦
        let g := 4 + 6 * (j * L + t)
        [(3 + 6 * j, g), (5, g)]
  let axEdges := (List.range n).map fun u ↦ (5, 6 * u)
  ⟨verts, xyEdges ++ cycEdges ++ fcEdges ++ fyEdges ++ fgEdges ++ axEdges⟩

private lemma sec4BuildGraph_vertices_length (X : List ℕ) (E : List (ℕ × ℕ)) (kp : ℕ) :
    (sec4BuildGraph X E kp).vertices.length = X.length + 5 * E.length + 32 * kp + 9 := by
  simp only [sec4BuildGraph, List.length_append, List.length_map, List.length_range,
    List.length_flatMap, List.length_singleton]
  have h1 : ((List.range E.length).map fun _ ↦ 4).sum = 4 * E.length := by simp [Nat.mul_comm]
  have h2 : ((List.range 8).map fun _ ↦ 4 * kp).sum = 32 * kp := by
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega
  rw [h1, h2]; omega

private noncomputable def sec4BuildGraph_iso (X : List ℕ) (E : List (ℕ × ℕ)) (kp : ℕ)
    (hXnd : X.Nodup) (hm : 2 ≤ E.length)
    (hepX : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) :
    let ep : Fin E.length → Fin X.length × Fin X.length := fun i ↦
      (⟨X.idxOf E[i.1].1, List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).1⟩,
       ⟨X.idxOf E[i.1].2, List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).2⟩)
    sec4SimpleGraph (kp := kp) ep ≃g (sec4BuildGraph X E kp).induced := by
  intro ep
  have hidx_eq (u : Fin X.length) (x : ℕ) (hx : x ∈ X) :
      X[u.1] = x ↔ u = ⟨X.idxOf x, List.idxOf_lt_length_of_mem hx⟩ := by
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by
      obtain rfl := h; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)⟩
    subst h
    exact ((List.Nodup.getElem_inj_iff hXnd).mp
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx))).symm
  refine isoInducedOfCode sec4Code (sec4Code_injective _ _ _) (fun x ↦ ?_) (fun u v ↦ ?_)
  · simp only [sec4BuildGraph, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_singleton]
    constructor
    · rintro (((((⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, r, hr, rfl⟩) | ⟨j, hj, rfl⟩) |
        ⟨j, hj, t, ht, rfl⟩) | rfl)
      · exact ⟨.vx ⟨u, hu⟩, rfl⟩
      · exact ⟨.vy ⟨i, hi⟩, rfl⟩
      · exact ⟨.vc ⟨i, hi⟩ ⟨r, hr⟩, rfl⟩
      · exact ⟨.vf ⟨j, hj⟩, rfl⟩
      · exact ⟨.vguard ⟨j, hj⟩ ⟨t, ht⟩, rfl⟩
      · exact ⟨.va, rfl⟩
    · rintro ⟨w, rfl⟩
      cases w with
      | vx u => exact .inl (.inl (.inl (.inl (.inl ⟨u.1, u.2, rfl⟩))))
      | vy i => exact .inl (.inl (.inl (.inl (.inr ⟨i.1, i.2, rfl⟩))))
      | vc i r => exact .inl (.inl (.inl (.inr ⟨i.1, i.2, r.1, r.2, rfl⟩)))
      | vf j => exact .inl (.inl (.inr ⟨j.1, j.2, rfl⟩))
      | vguard j t => exact .inl (.inr ⟨j.1, j.2, t.1, t.2, rfl⟩)
      | va => exact .inr rfl
  · have hnxt_mod {i : ℕ} (hi : i < E.length) :
        (if decide (i + 1 = E.length) then 0 else i + 1) = (i + 1) % E.length := by
      by_cases hl : i + 1 = E.length
      · simp [hl]
      · simp [hl, Nat.mod_eq_of_lt (by omega : i + 1 < E.length)]
    have hmemE (a b : Sec4Vert X.length E.length kp) :
        (sec4Code a, sec4Code b) ∈ (sec4BuildGraph X E kp).edges ↔
          sec4DirAdj ep a b = true := by
      simp only [sec4BuildGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_zipIdx_iff_getElem?, Prod.exists]
      constructor
      · rintro (((((⟨xv, u, hu, e1, e2, i, hi, hif⟩ | ⟨i, hi, r, hr, h3⟩) |
            ⟨j, hj, i, hi, r, hr, h⟩) | ⟨j, hj, i, hi, h⟩) | ⟨j, hj, t, ht, h2⟩) | ⟨u, hu, h⟩)
        · obtain ⟨huL, rfl⟩ := List.getElem?_eq_some_iff.mp hu
          obtain ⟨hiL, he⟩ := List.getElem?_eq_some_iff.mp hi
          split_ifs at hif with hend
          · simp only [List.mem_singleton] at hif
            obtain ⟨ha, hb⟩ := Prod.mk.inj hif
            obtain rfl := sec4Code_injective _ _ _ (ha.trans (rfl : _ = sec4Code (.vx ⟨u, huL⟩)))
            obtain rfl := sec4Code_injective _ _ _ (hb.trans (rfl : _ = sec4Code (.vy ⟨i, hiL⟩)))
            have hE1 : E[i].1 = e1 := congrArg Prod.fst he
            have hE2 : E[i].2 = e2 := congrArg Prod.snd he
            have hep := hepX E[i] (List.getElem_mem hiL)
            have hend' := of_decide_eq_true hend
            simp only [sec4DirAdj, ep, decide_eq_true_eq]
            exact hend'.imp (fun h1 ↦ (hidx_eq ⟨u, huL⟩ E[i].1 hep.1).mp (h1.trans hE1.symm))
              (fun h2 ↦ (hidx_eq ⟨u, huL⟩ E[i].2 hep.2).mp (h2.trans hE2.symm))
          · simp at hif
        · rcases h3 with h | h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
          · obtain rfl := sec4Code_injective _ _ _
              (ha.trans (rfl : _ = sec4Code (.vc ⟨i, hi⟩ ⟨r, hr⟩)))
            have hb' := sec4Code_injective _ _ _
              (hb.trans (rfl : _ = sec4Code (.vc ⟨i, hi⟩ ⟨(r + 1) % 4, by omega⟩)))
            rw [hb']; simp [sec4DirAdj]
          · obtain rfl := sec4Code_injective _ _ _
              (ha.trans (rfl : _ = sec4Code (.vc ⟨i, hi⟩ ⟨r, hr⟩)))
            obtain rfl := sec4Code_injective _ _ _ (hb.trans (rfl : _ = sec4Code (.vy ⟨i, hi⟩)))
            simp [sec4DirAdj]
          · obtain rfl := sec4Code_injective _ _ _
              (ha.trans (rfl : _ = sec4Code (.vc ⟨i, hi⟩ ⟨r, hr⟩)))
            rw [hnxt_mod hi] at hb
            have hb' := sec4Code_injective _ _ _ (hb.trans
              (rfl : _ = sec4Code (.vy ⟨(i + 1) % E.length, Nat.mod_lt _ (by omega)⟩)))
            rw [hb']; simp [sec4DirAdj]
        · obtain ⟨ha, hb⟩ := Prod.mk.inj h
          have ha' : a = .vf ⟨j, by omega⟩ :=
            sec4Code_injective _ _ _ (ha.symm.trans (rfl : _ = sec4Code (.vf ⟨j, by omega⟩)))
          have hb' : b = .vc ⟨i, hi⟩ ⟨r, hr⟩ :=
            sec4Code_injective _ _ _ (hb.symm.trans (rfl : _ = sec4Code (.vc ⟨i, hi⟩ ⟨r, hr⟩)))
          rw [ha', hb']; simp [sec4DirAdj, hj]
        · obtain ⟨ha, hb⟩ := Prod.mk.inj h
          have ha' : a = .vf ⟨j, hj⟩ :=
            sec4Code_injective _ _ _ (ha.symm.trans (rfl : _ = sec4Code (.vf ⟨j, hj⟩)))
          have hb' : b = .vy ⟨i, hi⟩ :=
            sec4Code_injective _ _ _ (hb.symm.trans (rfl : _ = sec4Code (.vy ⟨i, hi⟩)))
          rw [ha', hb']; rfl
        · rcases h2 with h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
          · have ha' : a = .vf ⟨j, hj⟩ :=
              sec4Code_injective _ _ _ (ha.trans (rfl : _ = sec4Code (.vf ⟨j, hj⟩)))
            have hb' : b = .vguard ⟨j, hj⟩ ⟨t, ht⟩ :=
              sec4Code_injective _ _ _ (hb.trans (rfl : _ = sec4Code (.vguard ⟨j, hj⟩ ⟨t, ht⟩)))
            rw [ha', hb']; simp [sec4DirAdj]
          · have ha' : a = .va := sec4Code_injective _ _ _ (ha.trans (rfl : _ = sec4Code .va))
            have hb' : b = .vguard ⟨j, hj⟩ ⟨t, ht⟩ :=
              sec4Code_injective _ _ _ (hb.trans (rfl : _ = sec4Code (.vguard ⟨j, hj⟩ ⟨t, ht⟩)))
            rw [ha', hb']; rfl
        · obtain ⟨ha, hb⟩ := Prod.mk.inj h
          have ha' : a = .va := sec4Code_injective _ _ _ (ha.symm.trans (rfl : _ = sec4Code .va))
          have hb' : b = .vx ⟨u, hu⟩ :=
            sec4Code_injective _ _ _ (hb.symm.trans (rfl : _ = sec4Code (.vx ⟨u, hu⟩)))
          rw [ha', hb']; rfl
      · intro hd
        cases a <;> cases b <;>
          simp only [sec4DirAdj, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq,
            Bool.false_eq_true] at hd
        · rename_i u i
          have hep := hepX E[i.1] (List.getElem_mem i.2)
          have hend : X[u.1] = E[i.1].1 ∨ X[u.1] = E[i.1].2 :=
            hd.imp (hidx_eq u _ hep.1).mpr (hidx_eq u _ hep.2).mpr
          exact .inl (.inl (.inl (.inl (.inl ⟨X[u.1], u.1, List.getElem?_eq_getElem u.2,
            E[i.1].1, E[i.1].2, i.1, List.getElem?_eq_getElem i.2,
            by simp [hend, sec4Code]⟩))))
        · rename_i i r i'
          refine .inl (.inl (.inl (.inl (.inr ⟨i.1, i.2, r.1, r.2, ?_⟩))))
          rcases hd with rfl | hmod
          · exact .inr (.inl rfl)
          · exact .inr (.inr (by rw [hnxt_mod i.2, ← hmod]; rfl))
        · rename_i i r₁ i' r₂
          obtain ⟨rfl, hmod⟩ := hd
          exact .inl (.inl (.inl (.inl (.inr ⟨i.1, i.2, r₁.1, r₁.2,
            .inl (by simp [sec4Code, hmod])⟩))))
        · rename_i j i
          exact .inl (.inl (.inr ⟨j.1, j.2, i.1, i.2, rfl⟩))
        · rename_i j i r
          exact .inl (.inl (.inl (.inr ⟨j.1, hd, i.1, i.2, r.1, r.2, rfl⟩)))
        · rename_i j j' t
          subst hd
          exact .inl (.inr ⟨j.1, j.2, t.1, t.2, .inl rfl⟩)
        · rename_i u
          exact .inr ⟨u.1, u.2, rfl⟩
        · rename_i j t
          exact .inl (.inr ⟨j.1, j.2, t.1, t.2, .inr rfl⟩)
    rw [Graph.toSimpleGraph_adj, hmemE u v, hmemE v u]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hc ↦ ?_, h⟩⟩
    obtain rfl := sec4Code_injective _ _ _ hc
    rcases h with h | h <;> exact Bool.false_ne_true ((sec4DirAdj_irrefl _ u).symm.trans h)

/-- **Section 4 Linear Reduction** (`October2021DA.tex`, L1149–1170): polynomial-time reduction
from `VertexCover` `(G, k)` to `DefensiveAlliance` `(G', k')` with `|V(G')| =
  O(|V(G)| + |E(G)|)`. -/
def vertexCoverToDefensiveAlliance (x : VertexCoverInstance) : DefensiveAllianceInstance :=
  let nAll := x.graph.distinctVertices.length
  if !decide (x.k ≤ nAll) then daNoInstance
  else
    let E := canonicalEdges x.graph
    if E.isEmpty then daYesInstance
    else if E.length == 1 then
      if decide (1 ≤ x.k) then daYesInstance else daNoInstance
    else
      let X := activeVertices x.graph
      let k₀ := if decide (X.length ≤ x.k) then X.length else x.k
      let kp := 5 * E.length + k₀
      ⟨sec4BuildGraph X E kp, kp⟩

/-- Exact linear vertex-count upper bound:
`vertexCountMeasure (vertexCoverToDefensiveAlliance x) ≤ 33 * x.graph.vertices.length +
165 * x.graph.edges.length + 9` (`O(|V| + |E|)`, and `O(n)` whenever `|E| = O(n)`, e.g. on graphs
of maximum degree `3`, `October2021DA.tex`, L1149–1152). -/
theorem vertexCoverToDefensiveAlliance_vertexCount_le (x : VertexCoverInstance) :
    vertexCountMeasure (vertexCoverToDefensiveAlliance x) ≤
      33 * x.graph.vertices.length + 165 * x.graph.edges.length + 9 := by
  unfold vertexCoverToDefensiveAlliance
  have hdv_le (G : Graph) : G.distinctVertices.length ≤ G.vertices.length := by
    rw [G.length_distinctVertices]; exact List.toFinset_card_le G.vertices
  have hXle : (activeVertices x.graph).length ≤ x.graph.vertices.length :=
    (length_activeVertices_le x.graph).trans (hdv_le x.graph)
  have hEle : (canonicalEdges x.graph).length ≤ x.graph.edges.length :=
    length_canonicalEdges_le x.graph
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · rw [daNoInstance_vertexCount]; omega
  · rw [daYesInstance_vertexCount]; omega
  · rw [daYesInstance_vertexCount]; omega
  · rw [daNoInstance_vertexCount]; omega
  · refine (hdv_le _).trans ?_
    rw [sec4BuildGraph_vertices_length]; omega
  · have hlt : x.k < (activeVertices x.graph).length := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr h5); omega
    refine (hdv_le _).trans ?_
    rw [sec4BuildGraph_vertices_length]; omega

/-- Max-degree-`d` specialization (`October2021DA.tex`, L1149–1152): on any graph with
`|E(G)| ≤ c · |V(G)|` (in particular `c = 2` covers all graphs of maximum degree `3`, where
`|E| ≤ 3 |V| / 2`), the output vertex count is strictly `O(|V(G)|)`. -/
theorem vertexCoverToDefensiveAlliance_vertexCount_le_linear (x : VertexCoverInstance) {c : ℕ}
    (hsparse : x.graph.edges.length ≤ c * x.graph.vertices.length) :
    vertexCountMeasure (vertexCoverToDefensiveAlliance x) ≤
      (33 + 165 * c) * x.graph.vertices.length + 9 := by
  refine (vertexCoverToDefensiveAlliance_vertexCount_le x).trans ?_
  calc 33 * x.graph.vertices.length + 165 * x.graph.edges.length + 9
      ≤ 33 * x.graph.vertices.length + 165 * (c * x.graph.vertices.length) + 9 := by
        have := Nat.mul_le_mul_left 165 hsparse; omega
    _ = (33 + 165 * c) * x.graph.vertices.length + 9 := by ring

/-- Exact membership equivalence of the Section 4 reduction (`October2021DA.tex`, L1178–1215):
`x ∈ VertexCover ↔ vertexCoverToDefensiveAlliance x ∈ DefensiveAlliance`. -/
theorem vertexCoverToDefensiveAlliance_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToDefensiveAlliance x ∈ DefensiveAlliance := by
  classical
  have hnAll : x.graph.distinctVertices.length = x.graph.vertices.toFinset.card := by
    rw [← List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
    congr 1; ext v; simp [Graph.mem_distinctVertices]
  have hvc_edges : x ∈ VertexCover ↔
      x.k ≤ x.graph.distinctVertices.length ∧
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧ S.card ≤ x.k ∧
        ∀ e ∈ canonicalEdges x.graph, e.1 ∈ S ∨ e.2 ∈ S := by
    rw [mem_VertexCover_iff_exists_card_le, hnAll]
    refine and_congr_right fun _ ↦ ⟨fun ⟨S, hSV, hcov, hle⟩ ↦ ⟨S, hSV, hle, fun e he ↦ ?_⟩,
      fun ⟨S, hSV, hle, hcov⟩ ↦ ⟨S, hSV, fun u hu v hv hadj ↦ ?_, hle⟩⟩
    · obtain ⟨_, h1, h2, hadj⟩ := mem_canonicalEdges.mp he
      exact hcov e.1 h1 e.2 h2 hadj
    · rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact hcov (u, v) (mem_canonicalEdges.mpr ⟨hlt, hu, hv, hadj⟩)
      · exact (hadj.ne rfl).elim
      · exact (hcov (v, u) (mem_canonicalEdges.mpr ⟨hgt, hv, hu, hadj.symm⟩)).symm
  unfold vertexCoverToDefensiveAlliance
  set E := canonicalEdges x.graph
  set X := activeVertices x.graph
  have hmemX (v : ℕ) : v ∈ X ↔ v ∈ x.graph.vertices ∧ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
    simp [X, activeVertices, E, Graph.mem_distinctVertices]
  have hepX : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := fun e he ↦ by
    obtain ⟨_, h1, h2, _⟩ := mem_canonicalEdges.mp he
    exact ⟨(hmemX e.1).mpr ⟨h1, e, he, .inl rfl⟩, (hmemX e.2).mpr ⟨h2, e, he, .inr rfl⟩⟩
  have hXnd : X.Nodup := x.graph.nodup_distinctVertices.filter _
  dsimp only
  by_cases h1 : (!decide (x.k ≤ x.graph.distinctVertices.length)) = true
  · simp only [h1, ↓reduceIte, hvc_edges]
    have hgt : ¬ x.k ≤ x.graph.distinctVertices.length := by simpa using h1
    exact ⟨fun h ↦ (hgt h.1).elim, fun h ↦ (daNoInstance_not_mem h).elim⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hkle : x.k ≤ x.graph.distinctVertices.length := by simpa using h1
    by_cases h2 : E.isEmpty = true
    · have hEnil : E = [] := List.isEmpty_iff.mp h2
      simp only [h2, ↓reduceIte, hvc_edges]; refine ⟨fun _ ↦ daYesInstance_mem, fun _ ↦ ?_⟩
      exact ⟨hkle, ∅, by simp, Nat.zero_le _, by simp [E, hEnil]⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hEpos : 1 ≤ E.length :=
        List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h2))
      by_cases h3 : (E.length == 1) = true
      · have hE1 : E.length = 1 := beq_iff_eq.mp h3
        obtain ⟨e₀, he₀⟩ : ∃ e₀, E = [e₀] := List.length_eq_one_iff.mp hE1
        obtain ⟨_, he01, _, _⟩ := mem_canonicalEdges.mp (show e₀ ∈ E by simp [he₀])
        simp only [h3, ↓reduceIte, hvc_edges]
        by_cases h4 : decide (1 ≤ x.k) = true
        · have hk1 : 1 ≤ x.k := of_decide_eq_true h4
          simp only [h4, ↓reduceIte]; refine ⟨fun _ ↦ daYesInstance_mem, fun _ ↦ ⟨hkle, ?_⟩⟩
          exact ⟨{e₀.1}, by simpa using he01, by simpa using hk1, fun e he ↦ by
            have : e = e₀ := by simpa [he₀] using he
            subst this; simp⟩
        · have hnk1 : ¬ 1 ≤ x.k := of_decide_eq_false (Bool.eq_false_iff.mpr h4)
          have hk0 : x.k = 0 := by omega
          simp only [h4, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun ⟨_, S, _, hSc, hcov⟩ ↦ ?_, fun h ↦ (daNoInstance_not_mem h).elim⟩
          have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
          have := hcov e₀ (by simp [he₀]); simp [hemp] at this
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hEne1 : E.length ≠ 1 := fun h ↦ h3 (beq_iff_eq.mpr h)
        have hm : 2 ≤ E.length := by omega
        set k₀ := if decide (X.length ≤ x.k) then X.length else x.k
        set kp := 5 * E.length + k₀
        let ep : Fin E.length → Fin X.length × Fin X.length := fun i ↦
          (⟨X.idxOf E[i.1].1, List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).1⟩,
           ⟨X.idxOf E[i.1].2, List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).2⟩)
        have hval1 (i : Fin E.length) : X[(ep i).1.1] = E[i.1].1 :=
          List.getElem_idxOf (List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).1)
        have hval2 (i : Fin E.length) : X[(ep i).2.1] = E[i.1].2 :=
          List.getElem_idxOf (List.idxOf_lt_length_of_mem (hepX _ (List.getElem_mem i.2)).2)
        have hproper (i : Fin E.length) : (ep i).1 ≠ (ep i).2 := fun h ↦ by
          have hlt := (mem_canonicalEdges.mp (List.getElem_mem i.2)).1
          have heq : E[i.1].1 = E[i.1].2 := by rw [← hval1 i, ← hval2 i, h]
          omega
        have hactive (u : Fin X.length) : ∃ i : Fin E.length, u = (ep i).1 ∨ u = (ep i).2 := by
          obtain ⟨_, e, heE, hend⟩ := (hmemX X[u.1]).mp (List.getElem_mem u.2)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heE
          refine ⟨⟨i, hi⟩, hend.imp (fun h1 ↦ Fin.ext ?_) (fun h2 ↦ Fin.ext ?_)⟩
          · exact (List.Nodup.getElem_inj_iff hXnd).mp (h1.trans (hval1 ⟨i, hi⟩).symm)
          · exact (List.Nodup.getElem_inj_iff hXnd).mp (h2.trans (hval2 ⟨i, hi⟩).symm)
        have hda := sec4SimpleGraph_da_iff (k₀ := k₀) hm ep hproper hactive
        dsimp only at hda
        rw [mem_defensiveAlliance_iff_of_iso (sec4BuildGraph_iso X E kp hXnd hm hepX),
          hda, hvc_edges]
        simp only [hkle, true_and]
        have hinjX : Function.Injective (fun u : Fin X.length ↦ X[u.1]) :=
          fun a b h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hXnd).mp h)
        constructor
        · rintro ⟨S, _, hSc, hcov⟩
          let Sf : Finset (Fin X.length) := Finset.univ.filter fun u ↦ X[u.1] ∈ S
          have hSf_le_X : Sf.card ≤ X.length :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hSf_le_k : Sf.card ≤ x.k := by
            rw [← Finset.card_image_of_injective Sf hinjX]
            refine (Finset.card_le_card fun v hv ↦ ?_).trans hSc
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp hu).2
          have hSf_k0 : Sf.card ≤ k₀ := by dsimp [k₀]; split_ifs <;> assumption
          refine ⟨Sf, hSf_k0, fun i ↦ ?_⟩
          rcases hcov E[i.1] (List.getElem_mem i.2) with h1 | h2
          · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hval1 i).symm ▸ h1⟩)
          · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hval2 i).symm ▸ h2⟩)
        · rintro ⟨Sf, hSfc, hcov⟩
          have hk0_le : k₀ ≤ x.k := by
            dsimp [k₀]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
          refine ⟨Sf.image fun u : Fin X.length ↦ X[u.1],
            fun v hv ↦ by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
              exact ((hmemX _).mp (List.getElem_mem u.2)).1,
            Finset.card_image_le.trans (hSfc.trans hk0_le), fun e he ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          rcases hcov ⟨i, hi⟩ with h1 | h2
          · exact .inl (hval1 ⟨i, hi⟩ ▸ Finset.mem_image_of_mem (fun u : Fin X.length ↦ X[u.1]) h1)
          · exact .inr (hval2 ⟨i, hi⟩ ▸ Finset.mem_image_of_mem (fun u : Fin X.length ↦ X[u.1]) h2)

/-- `vertexCoverToDefensiveAlliance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToDefensiveAlliance :
    ComputableInPolyTime vertexCoverToDefensiveAlliance
      encVertexCoverInstance encDefensiveAlliance := by
  let encV := encVertexCoverInstance
  let encE := encPair encNat encNat
  have hgv : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.vertices)
      encV (encList encNat) :=
        encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id')
  have hge : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.edges)
      encV (encList encE) := encGraph_edges_polyTime (encVertexCoverInstance_graph_polyTime id')
  have hdv : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encV (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' (encVertexCoverInstance_graph_polyTime id')
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance ↦ canonicalEdges x.graph)
      encV (encList encE) := by
    have hf : ComputableInPolyTime
        (fun x : VertexCoverInstance ↦ x.graph.edges.filter fun e ↦
          decide (e.1 ∈ x.graph.vertices) && decide (e.2 ∈ x.graph.vertices) && decide (e.1 ≠ e.2))
        encV (encList encE) :=
      filterWithInput hge <| by
        have hv1 := hgv.comp' (fst encV encE)
        have he1 := (fst encNat encNat).comp' (snd encV encE)
        have he2 := (snd encNat encNat).comp' (snd encV encE)
        have := decide_mem hv1 he1; have := decide_mem hv1 he2
        have : ComputableInPolyTime (fun p : VertexCoverInstance × (ℕ × ℕ) ↦ decide (p.2.1 ≠ p.2.2))
            (encPair encV encE) encBool := by
          have h := bool_not.comp' (decide_eq' he1 he2)
          simpa only [← _root_.decide_not] using h
        fun_prop
    have hm := mapWithInput
      (f := fun _ (e : ℕ × ℕ) ↦ if decide (e.1 ≤ e.2) then (e.1, e.2) else (e.2, e.1)) hf <| by
      have he1 := (fst encNat encNat).comp' (snd encV encE)
      have he2 := (snd encNat encNat).comp' (snd encV encE)
      exact ite' (binary_le' he1 he2) (he1.prod he2) (he2.prod he1)
    have hbeq : ComputableInPolyTime
        (fun p : (VertexCoverInstance × (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.1.2 == p.2)
        (encPair (encPair encV encE) encE) encBool := by
      have : (fun p : (VertexCoverInstance × (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.1.2 == p.2) =
          fun p ↦ decide (p.1.2.1 = p.2.1) && decide (p.1.2.2 = p.2.2) := by
        funext ⟨⟨_, a, b⟩, c, d⟩; by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
      rw [this]
      let encVE := encPair encV encE
      have h12 := (snd encV encE).comp' (fst encVE encE)
      have h2 := snd encVE encE
      exact bool_and' (decide_eq' ((fst encNat encNat).comp' h12) ((fst encNat encNat).comp' h2))
        (decide_eq' ((snd encNat encNat).comp' h12) ((snd encNat encNat).comp' h2))
    exact eraseDupsByWithInput hm hbeq
  have hX : ComputableInPolyTime (fun x : VertexCoverInstance ↦ activeVertices x.graph)
      encV (encList encNat) :=
    filterWithInput hdv (anyWithInput (hE.comp' (fst encV encNat)) (by
      have heq : (fun q : (VertexCoverInstance × ℕ) × (ℕ × ℕ) ↦
            decide (q.1.2 = q.2.1 ∨ q.1.2 = q.2.2)) =
          fun q ↦ decide (q.1.2 = q.2.1) || decide (q.1.2 = q.2.2) := by
        funext q; by_cases h1 : q.1.2 = q.2.1 <;> by_cases h2 : q.1.2 = q.2.2 <;> simp [h1, h2]
      rw [heq]; fun_prop))
  have hnU : ComputableInPolyTime (fun x : VertexCoverInstance ↦ (activeVertices x.graph).length)
      encV encUnary := (length_list encNat).comp' hX
  have hmU : ComputableInPolyTime (fun x : VertexCoverInstance ↦ (canonicalEdges x.graph).length)
      encV encUnary := (length_list encE).comp' hE
  let k0Fn (x : VertexCoverInstance) : ℕ := min (activeVertices x.graph).length x.k
  have hk0U : ComputableInPolyTime k0Fn encV encUnary :=
    binary_min_unary' hnU (encVertexCoverInstance_k_polyTime id')
  let kpFn (x : VertexCoverInstance) : ℕ := 5 * (canonicalEdges x.graph).length + k0Fn x
  have hkpU : ComputableInPolyTime kpFn encV encUnary :=
    unary_add' (unary_mul' (const 5) hmU) hk0U
  have hu2bL : ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encNat) := by
    have h := mapWithInput (f := fun _ n ↦ n) (id' (encIn := encList encUnary))
      (unary_to_binary.comp' (snd (encList encUnary) encUnary))
    simpa only [List.map_id'] using h
  have hbuild : ∀ (fX : VertexCoverInstance → List ℕ) (fE : VertexCoverInstance → List (ℕ × ℕ))
      (fkp : VertexCoverInstance → ℕ),
      ComputableInPolyTime fX encV (encList encNat) →
      ComputableInPolyTime fE encV (encList encE) →
      ComputableInPolyTime fkp encV encUnary →
      ComputableInPolyTime (fun x ↦ sec4BuildGraph (fX x) (fE x) (fkp x)) encV encGraph := by
    intro fX fE fkp hfX hfE hfkp
    let encVN := encPair encV encNat
    let encQ := encPair encVN encNat
    let encVE := encPair encV encE
    let encEN := encPair encE encNat
    let encXY := encPair encVE encEN
    have hnU' := (length_list encNat).comp' hfX
    have hmU' := (length_list encE).comp' hfE
    have hmB' := unary_to_binary.comp' hmU'
    have hrN' := hu2bL.comp' (range.comp' hnU')
    have hrM' := hu2bL.comp' (range.comp' hmU')
    have hr4 : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ List.range 4)
        encV (encList encNat) := const (List.range 4)
    have hr5 : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ List.range 5)
        encV (encList encNat) := const (List.range 5)
    have hr8 : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ List.range 8)
        encV (encList encNat) := const (List.range 8)
    have hbuildL : ∀ (fL : VertexCoverInstance → ℕ),
        ComputableInPolyTime fL encV encUnary →
        ComputableInPolyTime (fun x ↦
          let n := (fX x).length; let m := (fE x).length; let L := fL x
          Graph.mk
            (((List.range n).map fun u ↦ 6 * u) ++ ((List.range m).map fun i ↦ 1 + 6 * i) ++
             ((List.range m).flatMap fun i ↦ (List.range 4).map fun r ↦ 2 + 6 * (4 * i + r)) ++
             ((List.range 8).map fun j ↦ 3 + 6 * j) ++
             ((List.range 8).flatMap fun j ↦ (List.range L).map fun t ↦ 4 + 6 * (j * L + t)) ++ [5])
            (((fX x).zipIdx.flatMap fun xu ↦ (fE x).zipIdx.flatMap fun ei ↦
                if decide (xu.1 = ei.1.1 ∨ xu.1 = ei.1.2) then [(6 * xu.2, 1 + 6 * ei.2)] else [])
             ++ ((List.range m).flatMap fun i ↦
                  let nxt := if decide (i + 1 = m) then 0 else i + 1
                  (List.range 4).flatMap fun r ↦
                    let c := 2 + 6 * (4 * i + r); let cNxt := 2 + 6 * (4 * i + (r + 1) % 4)
                    [(c, cNxt), (c, 1 + 6 * i), (c, 1 + 6 * nxt)])
             ++ ((List.range 5).flatMap fun j ↦ (List.range m).flatMap fun i ↦
                  (List.range 4).map fun r ↦ (3 + 6 * j, 2 + 6 * (4 * i + r)))
             ++ ((List.range 8).flatMap fun j ↦ (List.range m).map fun i ↦ (3 + 6 * j, 1 + 6 * i))
             ++ ((List.range 8).flatMap fun j ↦ (List.range L).flatMap fun t ↦
                  let g := 4 + 6 * (j * L + t); [(3 + 6 * j, g), (5, g)])
             ++ ((List.range n).map fun u ↦ (5, 6 * u)))) encV encGraph := by
      intro fL hfLU
      have hrL' := hu2bL.comp' (range.comp' hfLU)
      have hLB' := unary_to_binary.comp' hfLU
      have hp6 := binary_mul' (const 6) (snd encV encNat)
      have hv1 := mapWithInput (f := fun _ u ↦ 6 * u) hrN' hp6
      have hv2 := mapWithInput (f := fun _ i ↦ 1 + 6 * i) hrM' (binary_add' (const 1) hp6)
      have hv3b := binary_add' (const 2) (binary_mul' (const 6) (binary_add'
        (binary_mul' (const 4) ((snd encV encNat).comp' (fst encVN encNat))) (snd encVN encNat)))
      have hv3i := mapWithInput (f := fun (p : VertexCoverInstance × ℕ) r ↦ 2 + 6 * (4 * p.2 + r))
        (hr4.comp' (fst encV encNat)) hv3b
      have hv3 := flatMapWithInput
        (f := fun _ i ↦ (List.range 4).map fun r ↦ 2 + 6 * (4 * i + r)) hrM' hv3i
      have hv4 := mapWithInput (f := fun _ b ↦ 3 + 6 * b) hr8 (binary_add' (const 3) hp6)
      have hgQ := binary_add' (const 4) (binary_mul' (const 6) (binary_add'
        (binary_mul' ((snd encV encNat).comp' (fst encVN encNat))
          (hLB'.comp' ((fst encV encNat).comp' (fst encVN encNat)))) (snd encVN encNat)))
      have hv5i := mapWithInput
        (f := fun (p : VertexCoverInstance × ℕ) t ↦ 4 + 6 * (p.2 * fL p.1 + t))
        (hrL'.comp' (fst encV encNat)) hgQ
      have hv5 := flatMapWithInput
        (f := fun x b ↦ (List.range (fL x)).map fun t ↦ 4 + 6 * (b * fL x + t)) hr8 hv5i
      have hverts := listAppend' (listAppend' (listAppend' (listAppend' (listAppend' hv1 hv2) hv3)
        hv4) hv5) (const [5])
      have hzX : ComputableInPolyTime (fun x ↦ (fX x).zipIdx) encV (encList encE) := by
        have h := (ComputableInPolyTime.zip encNat encNat).comp' (hfX.prod hrN')
        convert h using 1; funext x; rw [List.zipIdx_eq_zip_range', List.range_eq_range']
      have hzE : ComputableInPolyTime (fun x ↦ (fE x).zipIdx) encV (encList encEN) := by
        have h := (ComputableInPolyTime.zip encE encNat).comp' (hfE.prod hrM')
        convert h using 1; funext x; rw [List.zipIdx_eq_zip_range', List.range_eq_range']
      have hxyi := flatMapWithInput
        (f := fun (p : VertexCoverInstance × (ℕ × ℕ)) (ei : (ℕ × ℕ) × ℕ) ↦
          if decide (p.2.1 = ei.1.1 ∨ p.2.1 = ei.1.2) then [(6 * p.2.2, 1 + 6 * ei.2)] else [])
        (hzE.comp' (fst encV encE)) <| by
        have hvu := (snd encV encE).comp' (fst encVE encEN)
        have hv := (fst encNat encNat).comp' hvu
        have hu := (snd encNat encNat).comp' hvu
        have hei := snd encVE encEN
        have he := (fst encE encNat).comp' hei
        have hi := (snd encE encNat).comp' hei
        have hcond : ComputableInPolyTime
            (fun q : (VertexCoverInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
              decide (q.1.2.1 = q.2.1.1 ∨ q.1.2.1 = q.2.1.2)) encXY encBool := by
          have h := bool_or' (decide_eq' hv ((fst encNat encNat).comp' he))
            (decide_eq' hv ((snd encNat encNat).comp' he))
          simpa only [← Bool.decide_or] using h
        exact ite' hcond
          (cons' ((binary_mul' (const 6) hu).prod
            (binary_add' (const 1) (binary_mul' (const 6) hi))) (const [])) (const [])
      have hxy := flatMapWithInput
        (f := fun x (vu : ℕ × ℕ) ↦ (fE x).zipIdx.flatMap fun ei ↦
          if decide (vu.1 = ei.1.1 ∨ vu.1 = ei.1.2) then [(6 * vu.2, 1 + 6 * ei.2)] else [])
        hzX hxyi
      have hcyci := flatMapWithInput
        (f := fun (p : VertexCoverInstance × ℕ) r ↦
          let nxt := if decide (p.2 + 1 = (fE p.1).length) then 0 else p.2 + 1
          let c := 2 + 6 * (4 * p.2 + r)
          let cNxt := 2 + 6 * (4 * p.2 + if decide (r = 3) then 0 else r + 1)
          [(c, cNxt), (c, 1 + 6 * p.2), (c, 1 + 6 * nxt)])
        (hr4.comp' (fst encV encNat)) <| by
        have hi := (snd encV encNat).comp' (fst encVN encNat)
        have hr := snd encVN encNat
        have hmQ := hmB'.comp' ((fst encV encNat).comp' (fst encVN encNat))
        have hnxt := ite' (decide_eq' (binary_add' hi (const 1)) hmQ) (const 0)
          (binary_add' hi (const 1))
        have hrNxt := ite' (decide_eq' hr (const 3)) (const 0) (binary_add' hr (const 1))
        have hcN := binary_add' (const 2) (binary_mul' (const 6)
          (binary_add' (binary_mul' (const 4) hi) hrNxt))
        exact cons' (hv3b.prod hcN) <| cons' (hv3b.prod (binary_add' (const 1)
          (binary_mul' (const 6) hi))) <|
          cons' (hv3b.prod (binary_add' (const 1) (binary_mul' (const 6) hnxt))) (const [])
      have hcyc0 := flatMapWithInput
        (f := fun x i ↦
          let nxt := if decide (i + 1 = (fE x).length) then 0 else i + 1
          (List.range 4).flatMap fun r ↦
            let c := 2 + 6 * (4 * i + r)
            let cNxt := 2 + 6 * (4 * i + if decide (r = 3) then 0 else r + 1)
            [(c, cNxt), (c, 1 + 6 * i), (c, 1 + 6 * nxt)]) hrM' hcyci
      have hcyc : ComputableInPolyTime (fun x ↦ (List.range (fE x).length).flatMap fun i ↦
          let nxt := if decide (i + 1 = (fE x).length) then 0 else i + 1
          (List.range 4).flatMap fun r ↦
            let c := 2 + 6 * (4 * i + r); let cNxt := 2 + 6 * (4 * i + (r + 1) % 4)
            [(c, cNxt), (c, 1 + 6 * i), (c, 1 + 6 * nxt)]) encV (encList encE) := by
        convert hcyc0 using 1; funext x; refine List.flatMap_congr fun i _ ↦ ?_
        refine List.flatMap_congr fun r hr ↦ ?_
        have hr4' : r < 4 := List.mem_range.mp hr
        have h3eq : (r + 1) % 4 = if decide (r = 3) then 0 else r + 1 := by
          by_cases h3 : r = 3
          · simp [h3]
          · simp [h3, Nat.mod_eq_of_lt (show r + 1 < 4 by omega)]
        rw [h3eq]
      have hfc2 := mapWithInput
        (f := fun (q : (VertexCoverInstance × ℕ) × ℕ) r ↦
          (3 + 6 * q.1.2, 2 + 6 * (4 * q.2 + r)))
        (hr4.comp' ((fst encV encNat).comp' (fst encVN encNat))) <| by
        have hq1 := fst encQ encNat
        have hb := (snd encV encNat).comp' ((fst encVN encNat).comp' hq1)
        have hi := (snd encVN encNat).comp' hq1
        have hr := snd encQ encNat
        exact (binary_add' (const 3) (binary_mul' (const 6) hb)).prod
          (binary_add' (const 2) (binary_mul' (const 6)
            (binary_add' (binary_mul' (const 4) hi) hr)))
      have hfc1 := flatMapWithInput
        (f := fun (p : VertexCoverInstance × ℕ) i ↦
          (List.range 4).map fun r ↦ (3 + 6 * p.2, 2 + 6 * (4 * i + r)))
        (hrM'.comp' (fst encV encNat)) hfc2
      have hfc := flatMapWithInput
        (f := fun x b ↦ (List.range (fE x).length).flatMap fun i ↦
          (List.range 4).map fun r ↦ (3 + 6 * b, 2 + 6 * (4 * i + r))) hr5 hfc1
      have hq3 := binary_add' (const 3)
        (binary_mul' (const 6) ((snd encV encNat).comp' (fst encVN encNat)))
      have hfyi := mapWithInput
        (f := fun (p : VertexCoverInstance × ℕ) i ↦ (3 + 6 * p.2, 1 + 6 * i))
        (hrM'.comp' (fst encV encNat))
        (hq3.prod (binary_add' (const 1) (binary_mul' (const 6) (snd encVN encNat))))
      have hfy := flatMapWithInput
        (f := fun x b ↦ (List.range (fE x).length).map fun i ↦ (3 + 6 * b, 1 + 6 * i)) hr8 hfyi
      have hfgi := flatMapWithInput
        (f := fun (p : VertexCoverInstance × ℕ) t ↦
          let g := 4 + 6 * (p.2 * fL p.1 + t); [(3 + 6 * p.2, g), (5, g)])
        (hrL'.comp' (fst encV encNat))
        (cons' (hq3.prod hgQ) (cons' ((const 5).prod hgQ) (const [])))
      have hfg := flatMapWithInput
        (f := fun x b ↦ (List.range (fL x)).flatMap fun t ↦
          let g := 4 + 6 * (b * fL x + t); [(3 + 6 * b, g), (5, g)]) hr8 hfgi
      have c5 : ComputableInPolyTime (fun _ : VertexCoverInstance × ℕ ↦ 5) encVN encNat := const 5
      have hax := mapWithInput (f := fun _ u ↦ (5, 6 * u)) hrN' (c5.prod hp6)
      exact encGraph_mk_polyTime hverts
        (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' hxy hcyc) hfc) hfy) hfg)
          hax)
    exact hbuildL (fun x ↦ 4 * fkp x) (unary_mul' (const 4) hfkp)
  have hmain : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨sec4BuildGraph (activeVertices x.graph) (canonicalEdges x.graph) (kpFn x), kpFn x⟩ :
          DefensiveAllianceInstance)) encV encDefensiveAlliance :=
    encDefensiveAlliance_mk_polyTime (hbuild _ _ kpFn hX hE hkpU) (unary_to_binary.comp' hkpU)
  have hc1 := bool_not.comp' <| binary_le' (encVertexCoverInstance_k_polyTime id')
    (unary_to_binary.comp' ((length_list encNat).comp' hdv))
  have hc2 := (listIsEmpty' encE).comp' hE
  have hc3 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (canonicalEdges x.graph).length == 1) encV encBool :=
    unary_beq hmU (const 1)
  have hc4 := binary_le' (const 1) (encVertexCoverInstance_k_polyTime id')
  have heq : vertexCoverToDefensiveAlliance = fun x : VertexCoverInstance ↦
      if !decide (x.k ≤ x.graph.distinctVertices.length) then daNoInstance
      else if (canonicalEdges x.graph).isEmpty then daYesInstance
      else if (canonicalEdges x.graph).length == 1 then
        if decide (1 ≤ x.k) then daYesInstance else daNoInstance
      else ⟨sec4BuildGraph (activeVertices x.graph) (canonicalEdges x.graph) (kpFn x), kpFn x⟩ := by
    funext x; unfold vertexCoverToDefensiveAlliance; dsimp only [kpFn, k0Fn]
    by_cases h : (activeVertices x.graph).length ≤ x.k
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
  rw [heq]
  exact ite' hc1 (const daNoInstance) <| ite' hc2 (const daYesInstance) <|
    ite' hc3 (ite' hc4 (const daYesInstance) (const daNoInstance)) hmain

/-! ### 3. Unconditional subexponential-time transfer and Theorem 5 (``, L1146–1148) -/

/-- `VertexCover` reduces in polynomial time to `DefensiveAlliance` (confirming NP-completeness of
`DefensiveAlliance` alongside `defensiveAlliance_mem_NP`). -/
theorem polyTimeReducible_vertexCover_defensiveAlliance :
    PolyTimeReducible encVertexCoverInstance encDefensiveAlliance
      VertexCover DefensiveAlliance :=
  ⟨vertexCoverToDefensiveAlliance, computableInPolyTime_vertexCoverToDefensiveAlliance,
   vertexCoverToDefensiveAlliance_mem_iff⟩

/-- `DefensiveAlliance` is NP-complete. -/
theorem defensiveAlliance_npComplete : NPComplete encDefensiveAlliance DefensiveAlliance :=
  ⟨defensiveAlliance_mem_NP,
   VertexCover_npHard.trans polyTimeReducible_vertexCover_defensiveAlliance⟩

/-- **Unconditional subexponential-time transfer**: if `Defensive Alliance` admits a `2^{o(n)}`
algorithm (`n = |V(G)|`), then `Vertex Cover` admits a `2^{o(|V| + |E|)}` algorithm. -/
theorem subexpTime_vertexCover_of_defensiveAlliance
    (hDA : DecidableInSubexpTime DefensiveAlliance encDefensiveAlliance vertexCountMeasure) :
    DecidableInSubexpTime VertexCover encVertexCoverInstance
      (fun x ↦ x.graph.vertices.length + x.graph.edges.length) :=
  hDA.of_reduction (c := 165) computableInPolyTime_vertexCoverToDefensiveAlliance
    vertexCoverToDefensiveAlliance_mem_iff
    fun x ↦ (vertexCoverToDefensiveAlliance_vertexCount_le x).trans (by omega)

/-- **Theorem 5** (`October2021DA.tex`, ``, L1146–1148): **Unless ETH fails,
`Defensive Alliance` does not admit a `2^{o(n)}` algorithm** where `n` is the number of vertices of
the input graph. -/
theorem theorem5_no_subexpTime_defensiveAlliance (hETH : ETH) :
    ¬ DecidableInSubexpTime DefensiveAlliance encDefensiveAlliance vertexCountMeasure :=
  fun hDA ↦ hETH.not_decidableInSubexpTime_VertexCover
    (subexpTime_vertexCover_of_defensiveAlliance hDA)

/-- **Theorem 5 (Satisfiability Hypothesis Form)**: under the Satisfiability Hypothesis (`SH`),
`Defensive Alliance` does not admit a `2^{O(n^p)}` algorithm for any fixed `0 < p < 1`, where `n`
is the number of vertices of the input graph. -/
theorem theorem5_no_powerExpTime_defensiveAlliance_of_SH (hSH : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime DefensiveAlliance encDefensiveAlliance vertexCountMeasure p := by
  intro hDA
  refine hSH.not_decidableInPowerExpTime_VertexCover hp hp1 ?_
  simpa only [one_mul] using hDA.of_polyTime_reduction
    computableInPolyTime_vertexCoverToDefensiveAlliance
    vertexCoverToDefensiveAlliance_mem_iff (K := 165) (b := 1)
    (fun x ↦ by
      rw [Real.rpow_one]
      have := vertexCoverToDefensiveAlliance_vertexCount_le x
      exact_mod_cast (by omega :
        vertexCountMeasure (vertexCoverToDefensiveAlliance x) + 1 ≤
          (165 + 1) * (x.graph.vertices.length + x.graph.edges.length + 1)))
    zero_le_one hp.le

end Papers.arxiv_2111_05545
