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

public import PaperLib.Computability.ParameterizedComplexity.ParamTransform
public import PaperLib.Computability.ParameterizedComplexity.RedBlueDomination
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
# Section 3: No Polynomial Compression Parameterized by Vertex Cover Number

Formalizes Section 3 (Theorem 4 `` and Theorem 3 ``, L858–1130) of Ajinkya
Gaikwad and Soumen Maity, *"Defensive Alliances in Graphs"* (`arXiv:2111.05545`), proving under
standard Lean axioms that **`Defensive Alliance` parameterized by the vertex cover number of the
input graph does not admit a polynomial compression (or polynomial kernel) unless
`coNP ⊆ NP/poly`** (which collapses the polynomial hierarchy to `Σ₃^p`).

The proof constructs the verbatim polynomial parameter transformation (`rbdsToDefensiveAlliance`)
from `RBDS` parameterized by `|T|` to `Defensive Alliance` parameterized by `vertexCoverParam`:
three copies `T₀, T₁, T₂` of `T`, two copies `S₀, S₁` of `S`, vertices `a, b, c, x*`, and blocker
sets `V_t` of cardinality `4ℓ = 16 k'` (`k' = |T| + |S| + k + 1`) for every `t ∈ T₁ ∪ T₂`, yielding
the vertex cover `C = T₀ ∪ T₁ ∪ T₂ ∪ {a, b, c, x*}` of size `3 |T| + 4`.

## Main results

* `Papers.arxiv_2111_05545.theorem4_rbds_no_poly_compression`: **Theorem 4** (``,
  `L870–872`) — `RBDS` parameterized by `|T|` admits no polynomial compression unless
  `coNP ⊆ NP/poly`.
* `Papers.arxiv_2111_05545.rbdsToDefensiveAlliance`,
  `Papers.arxiv_2111_05545.rbdsToDefensiveAlliance_mem_iff`,
  `Papers.arxiv_2111_05545.rbdsToDefensiveAlliance_vertexCover_le`,
  `Papers.arxiv_2111_05545.polyParamTransformable_rbds_defensiveAlliance`: the polynomial
  parameter transformation from `(RBDS, |T|)` to `(DefensiveAlliance, vc)` with `vc(G') ≤ 3|T| + 4`.
* `Papers.arxiv_2111_05545.theorem3_no_poly_compression_vertexCover`: **Theorem 3**
  (``, `L858–861`) — `Defensive Alliance` parameterized by vertex cover number admits no
  polynomial compression unless `coNP ⊆ NP/poly`.
* `Papers.arxiv_2111_05545.theorem3_no_poly_kernel_vertexCover`,
  `Papers.arxiv_2111_05545.theorem3_coNP_subset_NPPoly_of_hasPolyCompression`,
  `Papers.arxiv_2111_05545.theorem3_no_poly_compression_of_PH_ne_SigmaP_three`: polynomial-kernel
  and polynomial-hierarchy collapse corollaries of Theorem 3.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Theorem 4 (``, L870–872): `RBDS` parameterized by `|T|` -/

/-- **Theorem 4** (`October2021DA.tex`, ``, L870–872): `Red-Blue Dominating Set`
parameterized by the number of terminals `|T|` does not admit a polynomial compression into any
classical language unless `coNP ⊆ NP/poly`. -/
theorem theorem4_rbds_no_poly_compression {δ : Type} {encC : δ ↪ List Bool}
    (hCollapse : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS :=
  PaperLib.Computability.not_hasPolyCompression_rbds hCollapse

/-! ### 2. Typed Section 3 gadget graph (`October2021DA.tex`, L880–1129) -/

/-- Vertex type of the Section 3 gadget graph `G'` (`L880–892`), with `p = |T|`, `q = |S|`,
`k' = p + q + k + 1`, and `|V_t| = 4ℓ = 16 k'` for each `t ∈ T₁ ∪ T₂`. -/
private inductive Sec3Vert (p q kp : ℕ) : Type
  | t0 (t : Fin p)
  | t1 (t : Fin p)
  | t2 (t : Fin p)
  | s0 (s : Fin q)
  | s1 (s : Fin q)
  | va
  | vb
  | vc
  | xStar
  | vt1 (t : Fin p) (j : Fin (16 * kp))
  | vt2 (t : Fin p) (j : Fin (16 * kp))
  deriving DecidableEq

private instance instFintypeSec3Vert (p q kp : ℕ) : Fintype (Sec3Vert p q kp) := by
  let S := Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin q ⊕ Fin q ⊕ Fin 4 ⊕
    (Fin p × Fin (16 * kp)) ⊕ (Fin p × Fin (16 * kp))
  refine Fintype.ofEquiv S
    { toFun := fun
        | .inl t => .t0 t
        | .inr (.inl t) => .t1 t
        | .inr (.inr (.inl t)) => .t2 t
        | .inr (.inr (.inr (.inl s))) => .s0 s
        | .inr (.inr (.inr (.inr (.inl s)))) => .s1 s
        | .inr (.inr (.inr (.inr (.inr (.inl 0))))) => .va
        | .inr (.inr (.inr (.inr (.inr (.inl 1))))) => .vb
        | .inr (.inr (.inr (.inr (.inr (.inl 2))))) => .vc
        | .inr (.inr (.inr (.inr (.inr (.inl ⟨_ + 3, _⟩))))) => .xStar
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl tj)))))) => .vt1 tj.1 tj.2
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr tj)))))) => .vt2 tj.1 tj.2
      invFun := fun
        | .t0 t => .inl t
        | .t1 t => .inr (.inl t)
        | .t2 t => .inr (.inr (.inl t))
        | .s0 s => .inr (.inr (.inr (.inl s)))
        | .s1 s => .inr (.inr (.inr (.inr (.inl s))))
        | .va => .inr (.inr (.inr (.inr (.inr (.inl 0)))))
        | .vb => .inr (.inr (.inr (.inr (.inr (.inl 1)))))
        | .vc => .inr (.inr (.inr (.inr (.inr (.inl 2)))))
        | .xStar => .inr (.inr (.inr (.inr (.inr (.inl 3)))))
        | .vt1 t j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (t, j)))))))
        | .vt2 t j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (t, j)))))))
      left_inv := fun z ↦ by
        rcases z with t | t | t | s | s | i | ⟨t, j⟩ | ⟨t, j⟩ <;> try rfl
        fin_cases i <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Directed edge predicate of `G'` (`L882–890`): `x*` is adjacent to the first `q` vertices of
`V_{(t₁)_0}` (`j.1 < q`). -/
private def sec3DirAdj {p q kp : ℕ} (adj : Fin p → Fin q → Bool) :
    Sec3Vert p q kp → Sec3Vert p q kp → Bool
  | .t1 t, .vt1 t' _ => decide (t = t')
  | .t2 t, .vt2 t' _ => decide (t = t')
  | .va, .vt1 _ _ => true
  | .va, .vt2 _ _ => true
  | .vb, .vt1 _ _ => true
  | .vb, .vt2 _ _ => true
  | .vc, .vt1 _ _ => true
  | .vc, .vt2 _ _ => true
  | .va, .t0 _ => true
  | .vb, .t0 _ => true
  | .va, .s1 _ => true
  | .t0 t, .s0 s => adj t s
  | .t0 t, .s1 s => adj t s
  | .t1 t, .s1 s => adj t s
  | .t2 t, .s0 s => adj t s
  | .xStar, .s1 _ => true
  | .xStar, .vt1 t j => decide (t.1 = 0 ∧ j.1 < q)
  | _, _ => false

private lemma sec3DirAdj_irrefl {p q kp : ℕ} (adj : Fin p → Fin q → Bool) (v : Sec3Vert p q kp) :
    sec3DirAdj adj v v = false := by
  cases v <;> rfl

/-- Typed simple graph `G'` of the Section 3 PPT construction. -/
private def sec3SimpleGraph {p q kp : ℕ} (adj : Fin p → Fin q → Bool) :
    SimpleGraph (Sec3Vert p q kp) where
  Adj u v := sec3DirAdj adj u v = true ∨ sec3DirAdj adj v u = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by simp [sec3DirAdj_irrefl] at h⟩

/-- Vertex-cover bound `C = T₀ ∪ T₁ ∪ T₂ ∪ {a, b, c, x*}` of size `3 p + 4` (`L891–892`). -/
private lemma sec3SimpleGraph_vertexCover {p q kp : ℕ} (adj : Fin p → Fin q → Bool) :
    ∃ C : Set (Sec3Vert p q kp),
      (sec3SimpleGraph adj).IsVertexCover C ∧ C.ncard ≤ 3 * p + 4 := by
  let Cf : Finset (Sec3Vert p q kp) :=
    (Finset.univ.image Sec3Vert.t0) ∪ (Finset.univ.image Sec3Vert.t1) ∪
    (Finset.univ.image Sec3Vert.t2) ∪ {.va, .vb, .vc, .xStar}
  refine ⟨(Cf : Set _), fun u v hadj ↦ ?_, ?_⟩
  · have hdir {x y : Sec3Vert p q kp} (h : sec3DirAdj adj x y = true) : x ∈ Cf := by
      cases x <;> cases y <;> simp [sec3DirAdj] at h <;> simp [Cf]
    exact hadj.elim (fun h ↦ .inl (hdir h)) (fun h ↦ .inr (hdir h))
  · rw [Set.ncard_coe_finset]
    calc Cf.card
        ≤ ((Finset.univ.image Sec3Vert.t0) ∪ (Finset.univ.image Sec3Vert.t1) ∪
            (Finset.univ.image Sec3Vert.t2)).card +
          ({Sec3Vert.va, .vb, .vc, .xStar} : Finset (Sec3Vert p q kp)).card :=
            Finset.card_union_le _ _
      _ ≤ ((Finset.univ.image (Sec3Vert.t0 (q := q) (kp := kp))).card +
            (Finset.univ.image (Sec3Vert.t1 (q := q) (kp := kp))).card +
            (Finset.univ.image (Sec3Vert.t2 (q := q) (kp := kp))).card) + 4 := by
            let a0 : Finset (Sec3Vert p q kp) := Finset.univ.image Sec3Vert.t0
            let a1 : Finset (Sec3Vert p q kp) := Finset.univ.image Sec3Vert.t1
            let a2 : Finset (Sec3Vert p q kp) := Finset.univ.image Sec3Vert.t2
            have h1 : (a0 ∪ a1 ∪ a2).card ≤ (a0 ∪ a1).card + a2.card := Finset.card_union_le _ _
            have h2 : (a0 ∪ a1).card ≤ a0.card + a1.card := Finset.card_union_le _ _
            have h4 : ({Sec3Vert.va, .vb, .vc, .xStar} : Finset (Sec3Vert p q kp)).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
            exact Nat.add_le_add (h1.trans (Nat.add_le_add_right h2 _)) h4
      _ ≤ (p + p + p) + 4 := by
            have c0 := Finset.card_image_le (f := Sec3Vert.t0 (p := p) (q := q) (kp := kp))
              (s := Finset.univ)
            have c1 := Finset.card_image_le (f := Sec3Vert.t1 (p := p) (q := q) (kp := kp))
              (s := Finset.univ)
            have c2 := Finset.card_image_le (f := Sec3Vert.t2 (p := p) (q := q) (kp := kp))
              (s := Finset.univ)
            simp only [Finset.card_univ, Fintype.card_fin] at c0 c1 c2
            omega
      _ = 3 * p + 4 := by omega

/-- Exact equivalence of the Section 3 gadget (`L1060–1129`): `sec3SimpleGraph adj` contains a
defensive alliance of size at most `k' = p + q + k + 1` if and only if there exists `X ⊆ Fin q` of
size at most `k` dominating every `t : Fin p`. -/
private lemma sec3SimpleGraph_da_iff {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (adj : Fin p → Fin q → Bool)
    (hdomT : ∀ t : Fin p, ∃ s : Fin q, adj t s = true)
    (hdomS : ∀ s : Fin q, ∃ t : Fin p, adj t s = true) :
    let kp := p + q + k + 1
    (∃ R : Set (Sec3Vert p q kp), IsDefensiveAlliance (sec3SimpleGraph adj) R ∧ R.ncard ≤ kp) ↔
      (∃ X : Finset (Fin q), X.card ≤ k ∧ ∀ t : Fin p, ∃ s ∈ X, adj t s = true) := by
  classical
  intro kp
  set G := sec3SimpleGraph (kp := kp) adj
  let N_S (t : Fin p) : Finset (Fin q) := Finset.univ.filter fun s ↦ adj t s = true
  let N_T (s : Fin q) : Finset (Fin p) := Finset.univ.filter fun t ↦ adj t s = true
  have hNS_pos (t : Fin p) : 1 ≤ (N_S t).card := by
    obtain ⟨s, hs⟩ := hdomT t
    exact Finset.one_le_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hNT_pos (s : Fin q) : 1 ≤ (N_T s).card := by
    obtain ⟨t, ht⟩ := hdomS s
    exact Finset.one_le_card.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  -- Explicit neighbor-set formulas for the 4 active vertex classes
  have hN_xStar : G.neighborSet .xStar =
      (Set.range Sec3Vert.s1) ∪
      Set.range (fun j : Fin q ↦ Sec3Vert.vt1 ⟨0, hp⟩ ⟨j.1, by omega⟩) := by
    ext v; change (sec3DirAdj adj .xStar v = true ∨ sec3DirAdj adj v .xStar = true) ↔ _
    cases v
    case s1 s =>
      simp only [sec3DirAdj, Bool.false_eq_true, Set.mem_union, Set.mem_range,
        Sec3Vert.s1.injEq, exists_eq, true_or]
    case vt1 t j =>
      simp only [sec3DirAdj, Bool.false_eq_true, or_false, Bool.decide_and, Bool.and_eq_true,
        decide_eq_true_eq, Set.mem_union, Set.mem_range, reduceCtorEq, exists_false, false_or,
        Sec3Vert.vt1.injEq, exists_and_left, Fin.ext_iff]
      exact ⟨fun ⟨ht, hj⟩ ↦ ⟨ht.symm, ⟨j.1, hj⟩, rfl⟩, fun ⟨ht, x, hx⟩ ↦ ⟨ht.symm, hx ▸ x.2⟩⟩
    all_goals simp [sec3DirAdj]
  have hN_s1 (s : Fin q) : G.neighborSet (.s1 s) =
      (insert Sec3Vert.xStar (Sec3Vert.t0 '' (N_T s : Set (Fin p)))) ∪
      (insert Sec3Vert.va (Sec3Vert.t1 '' (N_T s : Set (Fin p)))) := by
    ext v; change (sec3DirAdj adj (.s1 s) v = true ∨ sec3DirAdj adj v (.s1 s) = true) ↔ _
    cases v <;> simp [sec3DirAdj, N_T]
  have hN_s0 (s : Fin q) : G.neighborSet (.s0 s) =
      (Sec3Vert.t0 '' (N_T s : Set (Fin p))) ∪ (Sec3Vert.t2 '' (N_T s : Set (Fin p))) := by
    ext v; change (sec3DirAdj adj (.s0 s) v = true ∨ sec3DirAdj adj v (.s0 s) = true) ↔ _
    cases v <;> simp [sec3DirAdj, N_T]
  have hN_t0 (t : Fin p) : G.neighborSet (.t0 t) =
      (Sec3Vert.s1 '' (N_S t : Set (Fin q))) ∪ (Sec3Vert.s0 '' (N_S t : Set (Fin q))) ∪
      {Sec3Vert.va, Sec3Vert.vb} := by
    ext v; change (sec3DirAdj adj (.t0 t) v = true ∨ sec3DirAdj adj v (.t0 t) = true) ↔ _
    cases v <;> simp [sec3DirAdj, N_S]
  have hinj_vt0 : Function.Injective
      (fun j : Fin q ↦ (Sec3Vert.vt1 ⟨0, hp⟩ ⟨j.1, by omega⟩ : Sec3Vert p q kp)) :=
    fun _ _ h ↦ Fin.ext (by have := (Sec3Vert.vt1.inj h).2; simpa [Fin.ext_iff] using this)
  have hinj_t0 : Function.Injective (Sec3Vert.t0 (p := p) (q := q) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_t1 : Function.Injective (Sec3Vert.t1 (p := p) (q := q) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_t2 : Function.Injective (Sec3Vert.t2 (p := p) (q := q) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_s0 : Function.Injective (Sec3Vert.s0 (p := p) (q := q) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinj_s1 : Function.Injective (Sec3Vert.s1 (p := p) (q := q) (kp := kp)) :=
    fun _ _ h ↦ by cases h; rfl
  constructor
  · -- Reverse direction (`L1084–1129`): DA `R` of size `≤ kp` → RBDS solution `X` of size `≤ k`
    rintro ⟨R, hDA, hRle⟩
    -- Step 1: High-degree vertices `T₁, T₂, a, b, c` each have ≥ 16 kp ≥ 2 kp neighbors → `∉ R`
    have hbig_deg {v : Sec3Vert p q kp} (f : Fin (16 * kp) → Sec3Vert p q kp)
        (hf : Function.Injective f) (hadj : ∀ j, G.Adj v (f j)) : v ∉ R := by
      refine hDA.notMem_of_two_mul_le_neighborSet_ncard hRle ?_
      have hsub : Set.range f ⊆ G.neighborSet v := by rintro _ ⟨j, rfl⟩; exact hadj j
      have hcard : (Set.range f).ncard = 16 * kp := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have ht1_not (t : Fin p) : .t1 t ∉ R :=
      hbig_deg (Sec3Vert.vt1 t) (fun _ _ h ↦ by cases h; rfl)
        (fun j ↦ .inl (by simp [sec3DirAdj]))
    have ht2_not (t : Fin p) : .t2 t ∉ R :=
      hbig_deg (Sec3Vert.vt2 t) (fun _ _ h ↦ by cases h; rfl)
        (fun j ↦ .inl (by simp [sec3DirAdj]))
    let tZero : Fin p := ⟨0, hp⟩
    have ha_not : Sec3Vert.va ∉ R :=
      hbig_deg (Sec3Vert.vt1 tZero) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ .inl rfl)
    have hb_not : Sec3Vert.vb ∉ R :=
      hbig_deg (Sec3Vert.vt1 tZero) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ .inl rfl)
    have hc_not : Sec3Vert.vc ∉ R :=
      hbig_deg (Sec3Vert.vt1 tZero) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ .inl rfl)
    -- Step 2: Every `z ∈ V_t` has 4 neighbors `{t_i, a, b, c}` outside `R` and ≤ 1 inside (`x*`)
    have hvt1_not (t : Fin p) (j : Fin (16 * kp)) : .vt1 t j ∉ R := fun hzR ↦ by
      have hq := ((isProtectedIn_iff_ncard G R (.vt1 t j)).mp (hDA.isProtectedIn hzR)).2
      let out4 : Finset (Sec3Vert p q kp) := {.t1 t, .va, .vb, .vc}
      have hout_sub : (out4 : Set _) ⊆ G.neighborSet (.vt1 t j) \ R := by
        intro w hw; simp only [out4, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨.inr (by simp [sec3DirAdj]), ht1_not t⟩
        · exact ⟨.inr rfl, ha_not⟩
        · exact ⟨.inr rfl, hb_not⟩
        · exact ⟨.inr rfl, hc_not⟩
      have hin_sub : G.neighborSet (.vt1 t j) ∩ R ⊆ {.xStar} := by
        rintro w ⟨hadj, hwR⟩
        change sec3DirAdj adj (.vt1 t j) w = true ∨ sec3DirAdj adj w (.vt1 t j) = true at hadj
        cases w <;> simp only [sec3DirAdj, decide_eq_true_eq, Bool.false_eq_true,
          or_false, false_or] at hadj
        · subst hadj; exact (ht1_not _ hwR).elim
        · exact (ha_not hwR).elim
        · exact (hb_not hwR).elim
        · exact (hc_not hwR).elim
        · exact Set.mem_singleton _
      have h4 : (out4 : Set (Sec3Vert p q kp)).ncard = 4 := by
        rw [Set.ncard_coe_finset]; dsimp [out4]
        repeat (rw [Finset.card_insert_of_notMem (by simp)])
        simp
      have hle1 := Set.ncard_le_ncard hout_sub (Set.toFinite _)
      have hle2 := Set.ncard_le_ncard hin_sub (Set.toFinite _)
      rw [h4] at hle1; rw [Set.ncard_singleton] at hle2; omega
    have hvt2_not (t : Fin p) (j : Fin (16 * kp)) : .vt2 t j ∉ R := fun hzR ↦ by
      have hq := ((isProtectedIn_iff_ncard G R (.vt2 t j)).mp (hDA.isProtectedIn hzR)).2
      let out4 : Finset (Sec3Vert p q kp) := {.t2 t, .va, .vb, .vc}
      have hout_sub : (out4 : Set _) ⊆ G.neighborSet (.vt2 t j) \ R := by
        intro w hw; simp only [out4, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        exacts [⟨.inr (by simp [sec3DirAdj]), ht2_not t⟩, ⟨.inr rfl, ha_not⟩,
          ⟨.inr rfl, hb_not⟩, ⟨.inr rfl, hc_not⟩]
      have hin_sub : G.neighborSet (.vt2 t j) ∩ R ⊆ ∅ := fun w ⟨hadj, hwR⟩ ↦ by
        change sec3DirAdj adj (.vt2 t j) w = true ∨ sec3DirAdj adj w (.vt2 t j) = true at hadj
        cases w <;> simp only [sec3DirAdj, decide_eq_true_eq, Bool.false_eq_true,
          or_false, false_or] at hadj
        exacts [ht2_not _ (hadj ▸ hwR), ha_not hwR, hb_not hwR, hc_not hwR]
      have h4 : (out4 : Set (Sec3Vert p q kp)).ncard = 4 := by
        rw [Set.ncard_coe_finset]; dsimp [out4]
        repeat (rw [Finset.card_insert_of_notMem (by simp)])
        simp
      have hle1 := Set.ncard_le_ncard hout_sub (Set.toFinite _)
      have hle2 := Set.ncard_le_ncard hin_sub (Set.toFinite _)
      rw [h4] at hle1; rw [Set.ncard_empty] at hle2; omega
    -- Step 3: Forcing chain `S₀ → T₀ → S₁ → x* → S₁ ∪ T₀ ⊆ R` (`Cases 1–4`, L1090–1127)
    have hs1_forces (s : Fin q) (hsR : .s1 s ∈ R) :
        Sec3Vert.xStar ∈ R ∧ ∀ t ∈ N_T s, Sec3Vert.t0 t ∈ R := by
      let inP : Set (Sec3Vert p q kp) := insert .xStar (Sec3Vert.t0 '' (N_T s : Set (Fin p)))
      let outP : Set (Sec3Vert p q kp) := insert .va (Sec3Vert.t1 '' (N_T s : Set (Fin p)))
      have hsub := hDA.subset_of_neighborSet_partition hsR (hN_s1 s)
        (Set.disjoint_left.mpr fun w h1 h2 ↦ by
          rcases h1 with rfl | ⟨_, _, rfl⟩ <;> (rcases h2 with h | ⟨_, _, h⟩ <;> cases h))
        (fun w hw ↦ by
          rcases hw with rfl | ⟨t, _, rfl⟩
          exacts [ha_not, ht1_not t])
        (by
          have c1 : inP.ncard = (N_T s).card + 1 := by
            rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h) (Set.toFinite _),
              Set.ncard_image_of_injective _ hinj_t0, Set.ncard_coe_finset]
          have c2 : outP.ncard = (N_T s).card + 1 := by
            rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h) (Set.toFinite _),
              Set.ncard_image_of_injective _ hinj_t1, Set.ncard_coe_finset]
          change inP.ncard ≤ outP.ncard; omega)
      exact ⟨hsub (.inl rfl), fun t ht ↦ hsub (.inr ⟨t, ht, rfl⟩)⟩
    have ht0_count (t : Fin p) (htR : .t0 t ∈ R) :
        (N_S t).card + 1 ≤ (G.neighborSet (.t0 t) ∩ R).ncard := by
      have hle := ((isProtectedIn_iff_neighborSet_ncard_le G R (.t0 t)).mp
        (hDA.isProtectedIn htR)).2
      let A1 : Set (Sec3Vert p q kp) := Sec3Vert.s1 '' (N_S t : Set (Fin q))
      let A0 : Set (Sec3Vert p q kp) := Sec3Vert.s0 '' (N_S t : Set (Fin q))
      let Aab : Set (Sec3Vert p q kp) := {.va, .vb}
      have hd10 : Disjoint A1 A0 :=
        Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
      have hdab : Disjoint (A1 ∪ A0) Aab := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rcases h2 with h | h <;> cases h)
      have htot : (G.neighborSet (.t0 t)).ncard = 2 * (N_S t).card + 2 := by
        rw [hN_t0 t]; change (A1 ∪ A0 ∪ Aab).ncard = _
        rw [Set.ncard_union_eq hdab (Set.toFinite _) (Set.toFinite _),
          Set.ncard_union_eq hd10 (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ hinj_s1, Set.ncard_image_of_injective _ hinj_s0,
          Set.ncard_coe_finset, Set.ncard_pair (fun h ↦ by cases h)]; omega
      omega
    have ht0_forces_s1 (t : Fin p) (htR : .t0 t ∈ R) : ∃ s : Fin q, .s1 s ∈ R := by
      by_contra hno; push Not at hno
      have hsub : G.neighborSet (.t0 t) ∩ R ⊆ Sec3Vert.s0 '' (N_S t : Set (Fin q)) := by
        rintro w ⟨hwN, hwR⟩
        rw [hN_t0 t] at hwN
        rcases hwN with (⟨s, _, rfl⟩ | h0) | (rfl | rfl)
        · exact (hno s hwR).elim
        · exact h0
        · exact (ha_not hwR).elim
        · exact (hb_not hwR).elim
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ hinj_s0, Set.ncard_coe_finset] at h1
      have h2 := ht0_count t htR
      omega
    have hs0_forces_t0 (s : Fin q) (hsR : .s0 s ∈ R) : ∃ t : Fin p, .t0 t ∈ R := by
      have hsub := hDA.subset_of_neighborSet_partition hsR (hN_s0 s)
        (Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h))
        (by rintro _ ⟨t, _, rfl⟩; exact ht2_not t)
        (by rw [Set.ncard_image_of_injective _ hinj_t0,
            Set.ncard_image_of_injective _ hinj_t2])
      obtain ⟨t, ht⟩ := hdomS s
      exact ⟨t, hsub ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩⟩
    -- Since `R` is nonempty, `x* ∈ R`
    have hxStar_mem : Sec3Vert.xStar ∈ R := by
      obtain ⟨w, hwR⟩ := hDA.nonempty
      cases w with
      | t0 t => obtain ⟨s, hs⟩ := ht0_forces_s1 t hwR; exact (hs1_forces s hs).1
      | t1 t => exact (ht1_not t hwR).elim
      | t2 t => exact (ht2_not t hwR).elim
      | s0 s =>
          obtain ⟨t, ht⟩ := hs0_forces_t0 s hwR
          obtain ⟨s', hs'⟩ := ht0_forces_s1 t ht
          exact (hs1_forces s' hs').1
      | s1 s => exact (hs1_forces s hwR).1
      | va => exact (ha_not hwR).elim
      | vb => exact (hb_not hwR).elim
      | vc => exact (hc_not hwR).elim
      | xStar => exact hwR
      | vt1 t j => exact (hvt1_not t j hwR).elim
      | vt2 t j => exact (hvt2_not t j hwR).elim
    -- `x* ∈ R` forces all `S₁ ⊆ R`
    have hS1_sub (s : Fin q) : Sec3Vert.s1 s ∈ R := by
      have hsub := hDA.subset_of_neighborSet_partition hxStar_mem hN_xStar
        (Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h))
        (by rintro _ ⟨j, rfl⟩; exact hvt1_not _ _)
        (by
          simp only [← Set.image_univ, Set.ncard_image_of_injective _ hinj_s1,
            Set.ncard_image_of_injective _ hinj_vt0, Set.ncard_univ, Nat.card_fin, le_refl])
      exact hsub ⟨s, rfl⟩
    -- `S₁ ⊆ R` and `∀ t, d_G(t) ≥ 1` force all `T₀ ⊆ R`
    have hT0_sub (t : Fin p) : Sec3Vert.t0 t ∈ R := by
      obtain ⟨s, hs⟩ := hdomT t
      exact (hs1_forces s (hS1_sub s)).2 t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    -- Extract `X = {s : Fin q | s0 s ∈ R}` of size `≤ k` dominating every `t : Fin p`
    let X : Finset (Fin q) := Finset.univ.filter fun s ↦ Sec3Vert.s0 s ∈ R
    have hXcard : X.card ≤ k := by
      let core : Finset (Sec3Vert p q kp) :=
        insert .xStar
          ((Finset.univ.image Sec3Vert.s1) ∪ (Finset.univ.image Sec3Vert.t0) ∪
           (X.image Sec3Vert.s0))
      have hcore_sub : (core : Set _) ⊆ R := by
        intro w hw
        simp only [core, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, X, Finset.mem_filter] at hw
        rcases hw with rfl | ((⟨s, rfl⟩ | ⟨t, rfl⟩) | ⟨s, hsR, rfl⟩)
        exacts [hxStar_mem, hS1_sub s, hT0_sub t, hsR]
      have hcore_card : core.card = 1 + q + p + X.card := by
        have hd1 : Disjoint (Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp)))
            (Finset.univ.image Sec3Vert.t0) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
        have hd2 : Disjoint ((Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp))) ∪
              Finset.univ.image Sec3Vert.t0) (X.image Sec3Vert.s0) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
            rcases Finset.mem_union.mp h1 with h | h <;>
              (obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h; cases hc)
        have hnx : Sec3Vert.xStar ∉
            ((Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp))) ∪
              Finset.univ.image Sec3Vert.t0 ∪ X.image Sec3Vert.s0) := by
          simp [Finset.mem_union, Finset.mem_image]
        simp only [core, Finset.card_insert_of_notMem hnx, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ hinj_s1,
          Finset.card_image_of_injective _ hinj_t0, Finset.card_image_of_injective _ hinj_s0,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hle := Set.ncard_le_ncard hcore_sub (Set.toFinite R)
      rw [Set.ncard_coe_finset, hcore_card] at hle
      dsimp [kp] at hRle; omega
    refine ⟨X, hXcard, fun t ↦ ?_⟩
    by_contra hnd; push Not at hnd
    have hsub : G.neighborSet (.t0 t) ∩ R ⊆ Sec3Vert.s1 '' (N_S t : Set (Fin q)) := by
      rintro w ⟨hwN, hwR⟩
      rw [hN_t0 t] at hwN
      rcases hwN with (h1 | ⟨s, hsN, rfl⟩) | (rfl | rfl)
      · exact h1
      · have hsX : s ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR⟩
        have hadj_ts : adj t s = true := (Finset.mem_filter.mp hsN).2
        exact (hnd s hsX hadj_ts).elim
      · exact (ha_not hwR).elim
      · exact (hb_not hwR).elim
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hinj_s1, Set.ncard_coe_finset] at h1
    have h2 := ht0_count t (hT0_sub t)
    omega
  · -- Forward direction (`L1060–1081`): RBDS solution `X` → DA `R = {x*} ∪ S₁ ∪ T₀ ∪ s₀(X)`
    rintro ⟨X, hXcard, hXdom⟩
    let Rf : Finset (Sec3Vert p q kp) :=
      insert .xStar
        ((Finset.univ.image Sec3Vert.s1) ∪ (Finset.univ.image Sec3Vert.t0) ∪
         (X.image Sec3Vert.s0))
    let R : Set (Sec3Vert p q kp) := (Rf : Set _)
    have hmem_xStar : Sec3Vert.xStar ∈ R := Finset.mem_insert_self _ _
    have hmem_s1 (s : Fin q) : Sec3Vert.s1 s ∈ R :=
      Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_image_of_mem _ (Finset.mem_univ s)
    have hmem_t0 (t : Fin p) : Sec3Vert.t0 t ∈ R :=
      Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have hmem_s0 (s : Fin q) : Sec3Vert.s0 s ∈ R ↔ s ∈ X := by
      simp [R, Rf, hinj_s0.eq_iff]
    have hRcard : R.ncard ≤ kp := by
      rw [Set.ncard_coe_finset]
      have h0 : Rf.card ≤
          ((Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp))) ∪
           Finset.univ.image Sec3Vert.t0 ∪ X.image Sec3Vert.s0).card + 1 :=
        Finset.card_insert_le _ _
      have h1 := Finset.card_union_le
        ((Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp))) ∪
         Finset.univ.image Sec3Vert.t0) (X.image Sec3Vert.s0)
      have h2 := Finset.card_union_le
        (Finset.univ.image (Sec3Vert.s1 (p := p) (q := q) (kp := kp)))
        (Finset.univ.image Sec3Vert.t0)
      rw [Finset.card_image_of_injective _ hinj_s0] at h1
      rw [Finset.card_image_of_injective _ hinj_s1, Finset.card_image_of_injective _ hinj_t0,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h2
      have hkp : kp = p + q + k + 1 := rfl
      omega
    refine ⟨R, (isDefensiveAlliance_iff G R).mpr ⟨⟨.xStar, hmem_xStar⟩, fun v hvR ↦ ?_⟩, hRcard⟩
    have hv' : v = .xStar ∨ (∃ s, v = .s1 s) ∨ (∃ t, v = .t0 t) ∨ (∃ s ∈ X, v = .s0 s) := by
      simp only [R, Rf, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hvR
      rcases hvR with rfl | ((⟨s, rfl⟩ | ⟨t, rfl⟩) | ⟨s, hsX, rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl ⟨s, rfl⟩)
      · exact .inr (.inr (.inl ⟨t, rfl⟩))
      · exact .inr (.inr (.inr ⟨s, hsX, rfl⟩))
    rcases hv' with rfl | ⟨s, rfl⟩ | ⟨t, rfl⟩ | ⟨s, hsX, rfl⟩
    · -- Case 4 (`L1080`): `v = x*` (`q` defenders in `S₁`, `q` attackers in `V_{(t₁)_0}`)
      refine isProtectedIn_of_neighborSet_subset hmem_xStar
        (inPart := Set.range Sec3Vert.s1)
        (outPart := Set.range fun j : Fin q ↦ Sec3Vert.vt1 ⟨0, hp⟩ ⟨j.1, by omega⟩)
        (by rintro _ ⟨s, rfl⟩; exact ⟨by rw [hN_xStar]; exact .inl ⟨s, rfl⟩, hmem_s1 s⟩)
        (by rintro w ⟨hwN, hwR⟩; rw [hN_xStar] at hwN
            exact hwN.resolve_left fun ⟨s, hs⟩ ↦ hwR (hs ▸ hmem_s1 s))
        (by simp only [← Set.image_univ, Set.ncard_image_of_injective _ hinj_s1,
              Set.ncard_image_of_injective _ hinj_vt0, Set.ncard_univ, Nat.card_fin]; omega)
    · -- Case 1 (`L1063`): `v = s₁ ∈ S₁` (`d(s) + 1` defenders, `d(s) + 1` attackers)
      refine isProtectedIn_of_neighborSet_subset (hmem_s1 s)
        (inPart := insert .xStar (Sec3Vert.t0 '' (N_T s : Set (Fin p))))
        (outPart := insert .va (Sec3Vert.t1 '' (N_T s : Set (Fin p))))
        (fun w hw ↦ by
          rw [hN_s1 s]
          rcases hw with rfl | ⟨t, ht, rfl⟩
          · exact ⟨.inl (.inl rfl), hmem_xStar⟩
          · exact ⟨.inl (.inr ⟨t, ht, rfl⟩), hmem_t0 t⟩)
        (fun w ⟨hwN, hwR⟩ ↦ by
          rw [hN_s1 s] at hwN
          exact hwN.resolve_left fun hi ↦ hwR <| by
            rcases hi with rfl | ⟨t, _, rfl⟩; exacts [hmem_xStar, hmem_t0 t])
        (by
          rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h) (Set.toFinite _),
            Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h) (Set.toFinite _),
            Set.ncard_image_of_injective _ hinj_t0, Set.ncard_image_of_injective _ hinj_t1]
          omega)
    · -- Case 3 (`L1074`): `v = t₀ ∈ T₀` (`d(t) + c_t` defenders with `c_t ≥ 1`, `d(t) + 2 - c_t`
      -- attackers)
      obtain ⟨sStar, hsStarX, hadjStar⟩ := hXdom t
      have hsStarN : sStar ∈ N_S t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjStar⟩
      let hit : Finset (Fin q) := (N_S t) ∩ X
      let miss : Finset (Fin q) := (N_S t) \ X
      have hhit_pos : 1 ≤ hit.card :=
        Finset.one_le_card.mpr ⟨sStar, Finset.mem_inter.mpr ⟨hsStarN, hsStarX⟩⟩
      have hpart : hit.card + miss.card = (N_S t).card := by
        have := Finset.card_sdiff_add_card_inter (N_S t) X; dsimp only [hit, miss]; omega
      let inP : Set (Sec3Vert p q kp) :=
        (Sec3Vert.s1 '' (N_S t : Set (Fin q))) ∪ (Sec3Vert.s0 '' (hit : Set (Fin q)))
      let outP : Set (Sec3Vert p q kp) :=
        (Sec3Vert.s0 '' (miss : Set (Fin q))) ∪ {.va, .vb}
      refine isProtectedIn_of_neighborSet_subset (hmem_t0 t) (inPart := inP) (outPart := outP)
        (fun w hw ↦ by
          rw [hN_t0 t]
          rcases hw with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · exact ⟨.inl (.inl ⟨s, hs, rfl⟩), hmem_s1 s⟩
          · obtain ⟨hsN, hsX⟩ := Finset.mem_inter.mp hs
            exact ⟨.inl (.inr ⟨s, hsN, rfl⟩), (hmem_s0 s).mpr hsX⟩)
        (fun w ⟨hwN, hwR⟩ ↦ by
          rw [hN_t0 t] at hwN
          rcases hwN with (⟨s, _, rfl⟩ | ⟨s, hsN, rfl⟩) | hab
          · exact (hwR (hmem_s1 s)).elim
          · have hsNotX : s ∉ X := fun hsX ↦ hwR ((hmem_s0 s).mpr hsX)
            exact .inl ⟨s, Finset.mem_sdiff.mpr ⟨hsN, hsNotX⟩, rfl⟩
          · exact .inr hab)
        (by
          have hdIn : Disjoint (Sec3Vert.s1 (p := p) (kp := kp) '' (N_S t : Set (Fin q)))
              (Sec3Vert.s0 (p := p) (kp := kp) '' (hit : Set (Fin q))) :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
          have hdOut : Disjoint (Sec3Vert.s0 (p := p) (kp := kp) '' (miss : Set (Fin q)))
              {.va, .vb} :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ (h | h) <;> cases h)
          have cin : inP.ncard = (N_S t).card + hit.card := by
            dsimp [inP]
            rw [Set.ncard_union_eq hdIn (Set.toFinite _) (Set.toFinite _),
              Set.ncard_image_of_injective _ hinj_s1, Set.ncard_image_of_injective _ hinj_s0,
              Set.ncard_coe_finset, Set.ncard_coe_finset]
          have cout : outP.ncard = miss.card + 2 := by
            dsimp [outP]
            rw [Set.ncard_union_eq hdOut (Set.toFinite _) (Set.toFinite _),
              Set.ncard_image_of_injective _ hinj_s0, Set.ncard_coe_finset,
              Set.ncard_pair (fun h ↦ by cases h)]
          change outP.ncard ≤ inP.ncard + 1; omega)
    · -- Case 2 (`L1069`): `v = s₀` (`s ∈ X`: `d(s)` defenders in `T₀`, `d(s)` attackers in `T₂`)
      refine isProtectedIn_of_neighborSet_subset ((hmem_s0 s).mpr hsX)
        (inPart := Sec3Vert.t0 '' (N_T s : Set (Fin p)))
        (outPart := Sec3Vert.t2 '' (N_T s : Set (Fin p)))
        (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by rw [hN_s0 s]; exact .inl ⟨t, ht, rfl⟩, hmem_t0 t⟩)
        (fun w ⟨hwN, hwR⟩ ↦ by
          rw [hN_s0 s] at hwN
          exact hwN.resolve_left fun ⟨t, _, ht⟩ ↦ hwR (ht ▸ hmem_t0 t))
        (by rw [Set.ncard_image_of_injective _ hinj_t0, Set.ncard_image_of_injective _ hinj_t2]
            omega)

/-! ### 3. Explicit polynomial-time `Graph` realization of the Section 3 PPT -/

/-- Disjoint `ℕ` vertex coding for `Sec3Vert p q kp` via `tag + 11 * idx`. -/
private def sec3Code {p q kp : ℕ} : Sec3Vert p q kp → ℕ
  | .t0 t => 11 * t.1
  | .t1 t => 1 + 11 * t.1
  | .t2 t => 2 + 11 * t.1
  | .s0 s => 3 + 11 * s.1
  | .s1 s => 4 + 11 * s.1
  | .va => 5
  | .vb => 6
  | .vc => 7
  | .xStar => 8
  | .vt1 t j => 9 + 11 * (t.1 * (16 * kp) + j.1)
  | .vt2 t j => 10 + 11 * (t.1 * (16 * kp) + j.1)

private lemma sec3Code_injective (p q kp : ℕ) :
    Function.Injective (sec3Code (p := p) (q := q) (kp := kp)) := by
  have hpair {m : ℕ} {a₁ a₂ : ℕ} {b₁ b₂ : Fin m}
      (h : a₁ * m + b₁.1 = a₂ * m + b₂.1) : a₁ = a₂ ∧ b₁ = b₂ := by
    have ha : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · have := Nat.mul_le_mul_right m hlt; rw [Nat.add_one_mul] at this; omega
      · rfl
      · have := Nat.mul_le_mul_right m hgt; rw [Nat.add_one_mul] at this; omega
    subst ha; exact ⟨rfl, Fin.ext (by omega)⟩
  intro u v h
  cases u <;> cases v <;> dsimp [sec3Code] at h <;> try omega
  · exact congrArg Sec3Vert.t0 (Fin.ext (by omega))
  · exact congrArg Sec3Vert.t1 (Fin.ext (by omega))
  · exact congrArg Sec3Vert.t2 (Fin.ext (by omega))
  · exact congrArg Sec3Vert.s0 (Fin.ext (by omega))
  · exact congrArg Sec3Vert.s1 (Fin.ext (by omega))
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i t1 j1 t2 j2; obtain ⟨ht, hj⟩ := hpair (a₁ := t1.1) (a₂ := t2.1) (b₁ := j1) (b₂ := j2)
      (by omega); cases (Fin.ext ht : t1 = t2); subst hj; rfl
  · rename_i t1 j1 t2 j2; obtain ⟨ht, hj⟩ := hpair (a₁ := t1.1) (a₂ := t2.1) (b₁ := j1) (b₂ := j2)
      (by omega); cases (Fin.ext ht : t1 = t2); subst hj; rfl

/-- Explicit `Graph` constructed by the Section 3 PPT for deduplicated terminals `T`, active
sources `S`, instance `I`, and budget `kp`. -/
private def sec3BuildGraph (I : RBDSInstance) (T S : List ℕ) (kp : ℕ) : Graph :=
  let p := T.length
  let q := S.length
  let L := 16 * kp
  let verts :=
    ((List.range p).map fun t ↦ 11 * t) ++
    ((List.range p).map fun t ↦ 1 + 11 * t) ++
    ((List.range p).map fun t ↦ 2 + 11 * t) ++
    ((List.range q).map fun s ↦ 3 + 11 * s) ++
    ((List.range q).map fun s ↦ 4 + 11 * s) ++
    [5, 6, 7, 8] ++
    ((List.range p).flatMap fun t ↦ (List.range L).map fun j ↦ 9 + 11 * (t * L + j)) ++
    ((List.range p).flatMap fun t ↦ (List.range L).map fun j ↦ 10 + 11 * (t * L + j))
  let vtEdges :=
    (List.range p).flatMap fun t ↦
      (List.range L).flatMap fun j ↦
        let z1 := 9 + 11 * (t * L + j)
        let z2 := 10 + 11 * (t * L + j)
        [(1 + 11 * t, z1), (2 + 11 * t, z2),
         (5, z1), (6, z1), (7, z1), (5, z2), (6, z2), (7, z2)]
  let abT0 := (List.range p).flatMap fun t ↦ [(5, 11 * t), (6, 11 * t)]
  let axS1 := (List.range q).flatMap fun s ↦ [(5, 4 + 11 * s), (8, 4 + 11 * s)]
  let xVt := (List.range q).map fun j ↦ (8, 9 + 11 * j)
  let bipEdges :=
    T.zipIdx.flatMap fun ti ↦
      S.zipIdx.flatMap fun sj ↦
        if I.adjBool ti.1 sj.1 then
          [(11 * ti.2, 3 + 11 * sj.2), (11 * ti.2, 4 + 11 * sj.2),
           (1 + 11 * ti.2, 4 + 11 * sj.2), (2 + 11 * ti.2, 3 + 11 * sj.2)]
        else []
  ⟨verts, vtEdges ++ abT0 ++ axS1 ++ xVt ++ bipEdges⟩

private noncomputable def sec3BuildGraph_iso (I : RBDSInstance) (T S : List ℕ) {kp : ℕ}
    (hp : 1 ≤ T.length) (hqkp : S.length < 16 * kp) :
    sec3SimpleGraph (p := T.length) (q := S.length) (kp := kp)
      (fun t s ↦ I.adjBool T[t.1] S[s.1]) ≃g
      (sec3BuildGraph I T S kp).induced := by
  refine isoInducedOfCode sec3Code (sec3Code_injective _ _ _) (fun x ↦ ?_) (fun u v ↦ ?_)
  · simp only [sec3BuildGraph, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩) |
          ⟨s, hs, rfl⟩) | (rfl | rfl | rfl | rfl)) | ⟨t, ht, j, hj, rfl⟩) | ⟨t, ht, j, hj, rfl⟩)
      · exact ⟨.t0 ⟨t, ht⟩, rfl⟩
      · exact ⟨.t1 ⟨t, ht⟩, rfl⟩
      · exact ⟨.t2 ⟨t, ht⟩, rfl⟩
      · exact ⟨.s0 ⟨s, hs⟩, rfl⟩
      · exact ⟨.s1 ⟨s, hs⟩, rfl⟩
      · exact ⟨.va, rfl⟩
      · exact ⟨.vb, rfl⟩
      · exact ⟨.vc, rfl⟩
      · exact ⟨.xStar, rfl⟩
      · exact ⟨.vt1 ⟨t, ht⟩ ⟨j, hj⟩, rfl⟩
      · exact ⟨.vt2 ⟨t, ht⟩ ⟨j, hj⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      cases v with
      | t0 t => exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨t.1, t.2, rfl⟩))))))
      | t1 t => exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨t.1, t.2, rfl⟩))))))
      | t2 t => exact .inl (.inl (.inl (.inl (.inl (.inr ⟨t.1, t.2, rfl⟩)))))
      | s0 s => exact .inl (.inl (.inl (.inl (.inr ⟨s.1, s.2, rfl⟩))))
      | s1 s => exact .inl (.inl (.inl (.inr ⟨s.1, s.2, rfl⟩)))
      | va => exact .inl (.inl (.inr (.inl rfl)))
      | vb => exact .inl (.inl (.inr (.inr (.inl rfl))))
      | vc => exact .inl (.inl (.inr (.inr (.inr (.inl rfl)))))
      | xStar => exact .inl (.inl (.inr (.inr (.inr (.inr rfl)))))
      | vt1 t j => exact .inl (.inr ⟨t.1, t.2, j.1, j.2, rfl⟩)
      | vt2 t j => exact .inr ⟨t.1, t.2, j.1, j.2, rfl⟩
  · have hmemE (a b : Sec3Vert T.length S.length kp) :
        (sec3Code a, sec3Code b) ∈ (sec3BuildGraph I T S kp).edges ↔
          sec3DirAdj (fun t s ↦ I.adjBool T[t.1] S[s.1]) a b = true := by
      simp only [sec3BuildGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_zipIdx_iff_getElem?, Prod.exists]
      constructor
      · rintro ((((⟨t, ht, j, hj, h8⟩ | ⟨t, ht, h2⟩) | ⟨s, hs, h2⟩) | ⟨j, hj, heq⟩) |
          ⟨tv, ti, hti, sv, sj, hsj, hif⟩)
        · have hv1 : sec3Code (.vt1 ⟨t, ht⟩ ⟨j, hj⟩ : Sec3Vert T.length S.length kp) =
              9 + 11 * (t * (16 * kp) + j) := rfl
          have hv2 : sec3Code (.vt2 ⟨t, ht⟩ ⟨j, hj⟩ : Sec3Vert T.length S.length kp) =
              10 + 11 * (t * (16 * kp) + j) := rfl
          rcases h8 with h | h | h | h | h | h | h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t1 ⟨t, ht⟩)))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv1.symm); simp [sec3DirAdj]
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t2 ⟨t, ht⟩)))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv2.symm); simp [sec3DirAdj]
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .va))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv1.symm); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .vb))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv1.symm); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .vc))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv1.symm); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .va))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv2.symm); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .vb))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv2.symm); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .vc))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans hv2.symm); rfl
        · rcases h2 with h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .va))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
              sec3Code (.t0 ⟨t, ht⟩))); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .vb))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
              sec3Code (.t0 ⟨t, ht⟩))); rfl
        · rcases h2 with h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .va))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
              sec3Code (.s1 ⟨s, hs⟩))); rfl
          · obtain rfl := sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code .xStar))
            obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
              sec3Code (.s1 ⟨s, hs⟩))); rfl
        · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
          have ha' : a = .xStar :=
            sec3Code_injective _ _ _ (ha.symm.trans (rfl : _ = sec3Code .xStar))
          have hv0 : sec3Code (.vt1 ⟨0, hp⟩ ⟨j, Nat.lt_trans hj hqkp⟩ :
              Sec3Vert T.length S.length kp) = 9 + 11 * j := by simp [sec3Code]
          have hb' : b = .vt1 ⟨0, hp⟩ ⟨j, Nat.lt_trans hj hqkp⟩ :=
            sec3Code_injective _ _ _ (hb.symm.trans hv0.symm)
          rw [ha', hb']; simp [sec3DirAdj, hj]
        · obtain ⟨htiL, rfl⟩ := List.getElem?_eq_some_iff.mp hti
          obtain ⟨hsjL, rfl⟩ := List.getElem?_eq_some_iff.mp hsj
          split_ifs at hif with hadj
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
            rcases hif with h | h | h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
            · obtain rfl :=
              sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t0 ⟨ti, htiL⟩)))
              obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
                sec3Code (.s0 ⟨sj, hsjL⟩)))
              exact hadj
            · obtain rfl :=
              sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t0 ⟨ti, htiL⟩)))
              obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
                sec3Code (.s1 ⟨sj, hsjL⟩)))
              exact hadj
            · obtain rfl :=
              sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t1 ⟨ti, htiL⟩)))
              obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
                sec3Code (.s1 ⟨sj, hsjL⟩)))
              exact hadj
            · obtain rfl :=
              sec3Code_injective _ _ _ (ha.trans (rfl : _ = sec3Code (.t2 ⟨ti, htiL⟩)))
              obtain rfl := sec3Code_injective _ _ _ (hb.trans (rfl : _ =
                sec3Code (.s0 ⟨sj, hsjL⟩)))
              exact hadj
          · simp at hif
      · intro hd
        cases a <;> cases b <;> simp only [sec3DirAdj, decide_eq_true_eq, Bool.false_eq_true] at hd
        · rename_i t s; exact .inr ⟨T[t.1], t.1, List.getElem?_eq_getElem t.2,
            S[s.1], s.1, List.getElem?_eq_getElem s.2, by simp [hd, sec3Code]⟩
        · rename_i t s; exact .inr ⟨T[t.1], t.1, List.getElem?_eq_getElem t.2,
            S[s.1], s.1, List.getElem?_eq_getElem s.2, by simp [hd, sec3Code]⟩
        · rename_i t s; exact .inr ⟨T[t.1], t.1, List.getElem?_eq_getElem t.2,
            S[s.1], s.1, List.getElem?_eq_getElem s.2, by simp [hd, sec3Code]⟩
        · subst hd
          exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2, .inl rfl⟩)))
        · rename_i t s; exact .inr ⟨T[t.1], t.1, List.getElem?_eq_getElem t.2,
            S[s.1], s.1, List.getElem?_eq_getElem s.2, by simp [hd, sec3Code]⟩
        · subst hd
          exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inl rfl)⟩)))
        · exact .inl (.inl (.inl (.inr ⟨_, (‹Fin T.length›).2, .inl rfl⟩)))
        · exact .inl (.inl (.inr ⟨_, (‹Fin S.length›).2, .inl rfl⟩))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inl rfl))⟩)))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩)))
        · exact .inl (.inl (.inl (.inr ⟨_, (‹Fin T.length›).2, .inr rfl⟩)))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inr (.inl rfl)))⟩)))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inr (.inr (.inl rfl))))⟩)))
        · exact .inl (.inl (.inl (.inl ⟨_, (‹Fin T.length›).2, _, (‹Fin (16 * kp)›).2,
            .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩)))
        · exact .inl (.inl (.inr ⟨_, (‹Fin S.length›).2, .inr rfl⟩))
        · rename_i t j
          exact .inl (.inr ⟨j.1, hd.2, by simp [sec3Code, hd.1]⟩)
    rw [Graph.toSimpleGraph_adj, hmemE u v, hmemE v u]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hc ↦ ?_, h⟩⟩
    obtain rfl := sec3Code_injective _ _ _ hc
    rcases h with h | h <;> exact Bool.false_ne_true ((sec3DirAdj_irrefl _ u).symm.trans h)

/-- **Section 3 Polynomial Parameter Transformation** (`October2021DA.tex`, L877–894): transforms
any `RBDSInstance` `I = (T, S, E, k)` into an equivalent `DefensiveAllianceInstance` `(G', k')`
with `vertexCoverParam (G', k') ≤ 3 * I.terminalCard + 4`. -/
def rbdsToDefensiveAlliance (I : RBDSInstance) : DefensiveAllianceInstance :=
  let T := I.terminals.eraseDups
  let sAll := I.sources.eraseDups
  if !(T.all fun t ↦ !decide (t ∈ sAll)) then daNoInstance
  else
    let S := sAll.filter fun s ↦ T.any fun t ↦ I.adjBool t s
    if !(T.all fun t ↦ S.any fun s ↦ I.adjBool t s) then daNoInstance
    else if T.isEmpty then daYesInstance
    else if I.k == 0 then daNoInstance
    else if decide (S.length ≤ I.k) then daYesInstance
    else
      let kp := T.length + S.length + I.k + 1
      ⟨sec3BuildGraph I T S kp, kp⟩

/-- Exact parameter bound `vc(G') ≤ 3 |T| + 4` (`October2021DA.tex`, L891–892). -/
theorem rbdsToDefensiveAlliance_vertexCover_le (I : RBDSInstance) :
    vertexCoverParam (rbdsToDefensiveAlliance I) ≤ 3 * I.terminalCard + 4 := by
  unfold rbdsToDefensiveAlliance
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact daNoInstance_vertexCover_le.trans (by omega)
  · exact daNoInstance_vertexCover_le.trans (by omega)
  · exact daYesInstance_vertexCover_le.trans (by omega)
  · exact daNoInstance_vertexCover_le.trans (by omega)
  · exact daYesInstance_vertexCover_le.trans (by omega)
  · set T := I.terminals.eraseDups
    set sAll := I.sources.eraseDups
    set S := sAll.filter fun s ↦ T.any fun t ↦ I.adjBool t s
    set kp := T.length + S.length + I.k + 1
    have hp : 1 ≤ T.length :=
      List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h3))
    obtain ⟨C, hC, hCcard⟩ :=
      sec3SimpleGraph_vertexCover (p := T.length) (q := S.length) (kp := kp)
        (fun t s ↦ I.adjBool T[t.1] S[s.1])
    have hvc := graph_vertexCoverNum_le_of_iso
      (sec3BuildGraph_iso I T S hp (by dsimp [kp]; omega)) hC
    have hlenT : T.length = I.terminalCard := List.length_eraseDups I.terminals
    exact hvc.trans (hCcard.trans (by omega))

/-- Exact membership equivalence of the Section 3 PPT (`October2021DA.tex`, L893–1129):
`I ∈ RBDS ↔ rbdsToDefensiveAlliance I ∈ DefensiveAlliance`. -/
theorem rbdsToDefensiveAlliance_mem_iff (I : RBDSInstance) :
    I ∈ RBDS ↔ rbdsToDefensiveAlliance I ∈ DefensiveAlliance := by
  classical
  unfold rbdsToDefensiveAlliance
  set T := I.terminals.eraseDups
  set sAll := I.sources.eraseDups
  have hmemT (x : ℕ) : x ∈ T ↔ x ∈ I.terminals := List.mem_eraseDups
  have hmemSAll (x : ℕ) : x ∈ sAll ↔ x ∈ I.sources := List.mem_eraseDups
  have hndT : T.Nodup := List.nodup_eraseDups _
  have hndSAll : sAll.Nodup := List.nodup_eraseDups _
  dsimp only
  by_cases h1 : (!(T.all fun t ↦ !decide (t ∈ sAll))) = true
  · simp only [h1, ↓reduceIte]; refine ⟨fun hI ↦ ?_, fun h ↦ (daNoInstance_not_mem h).elim⟩
    exfalso; obtain ⟨hdisj, _⟩ := mem_rbds_iff.mp hI
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T, t ∈ sAll := by simpa using h1
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ((hmemT t).mp htT))
      (List.mem_toFinset.mpr ((hmemSAll t).mp htS))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hdisj : Disjoint I.terminals.toFinset I.sources.toFinset :=
      Finset.disjoint_left.mpr fun t ht hs ↦ by
        have hall : ∀ x ∈ T, x ∉ sAll := by simpa using h1
        exact hall t ((hmemT t).mpr (List.mem_toFinset.mp ht))
          ((hmemSAll t).mpr (List.mem_toFinset.mp hs))
    set S := sAll.filter fun s ↦ T.any fun t ↦ I.adjBool t s
    have hndS : S.Nodup := hndSAll.filter _
    have hmemS (s : ℕ) : s ∈ S ↔ s ∈ I.sources ∧ ∃ t ∈ T, I.adjBool t s = true := by
      simp [S, hmemSAll]
    by_cases h2 : (!(T.all fun t ↦ S.any fun s ↦ I.adjBool t s)) = true
    · simp only [h2, ↓reduceIte]; refine ⟨fun hI ↦ ?_, fun h ↦ (daNoInstance_not_mem h).elim⟩
      exfalso; obtain ⟨_, X, hXsrc, _, hXdom⟩ := mem_rbds_iff.mp hI
      obtain ⟨t, htT, hnone⟩ : ∃ t ∈ T, ∀ s ∈ S, ¬ I.adjBool t s = true := by simpa using h2
      obtain ⟨s, hsX, hadj⟩ := hXdom t ((hmemT t).mp htT)
      have hb : I.adjBool t s = true := (I.adjBool_eq_true_iff t s).mpr hadj
      exact hnone s ((hmemS s).mpr ⟨hXsrc s hsX, t, htT, hb⟩) hb
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hallDom : ∀ t ∈ T, ∃ s ∈ S, I.adjBool t s = true := by simpa using h2
      by_cases h3 : T.isEmpty = true
      · simp only [h3, ↓reduceIte]; refine ⟨fun _ ↦ daYesInstance_mem, fun _ ↦ mem_rbds_iff.mpr ?_⟩
        have hTnil : T = [] := List.isEmpty_iff.mp h3
        exact ⟨hdisj, ∅, by simp, Nat.zero_le _, fun t ht ↦ by
          have := (hmemT t).mpr ht; simp [hTnil] at this⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hTne : T ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h3)
        have hp : 1 ≤ T.length := List.length_pos_of_ne_nil hTne
        by_cases h4 : (I.k == 0) = true
        · have hk0 : I.k = 0 := beq_iff_eq.mp h4
          simp only [h4, ↓reduceIte]; refine ⟨fun hI ↦ ?_, fun h ↦ (daNoInstance_not_mem h).elim⟩
          exfalso; obtain ⟨_, X, _, hXc, hXdom⟩ := mem_rbds_iff.mp hI
          have hemp : X = ∅ := Finset.card_eq_zero.mp (by omega)
          obtain ⟨t, htT⟩ := List.exists_mem_of_ne_nil T hTne
          obtain ⟨_, hsX, _⟩ := hXdom t ((hmemT t).mp htT)
          simp [hemp] at hsX
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : decide (S.length ≤ I.k) = true
          · have hSle : S.length ≤ I.k := of_decide_eq_true h5
            simp only [h5, ↓reduceIte]
            refine ⟨fun _ ↦ daYesInstance_mem, fun _ ↦ mem_rbds_iff.mpr ?_⟩
            refine ⟨hdisj, S.toFinset, fun s hs ↦ ((hmemS s).mp (List.mem_toFinset.mp hs)).1,
              by rwa [List.toFinset_card_of_nodup hndS], fun t ht ↦ ?_⟩
            obtain ⟨s, hsS, hb⟩ := hallDom t ((hmemT t).mpr ht)
            exact ⟨s, List.mem_toFinset.mpr hsS, (I.adjBool_eq_true_iff t s).mp hb⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            have hSgt : I.k < S.length := by simpa using h5
            have hq : 1 ≤ S.length := by omega
            set kp := T.length + S.length + I.k + 1
            let iso := sec3BuildGraph_iso I T S (kp := kp) hp (by dsimp [kp]; omega)
            have hda := sec3SimpleGraph_da_iff (k := I.k) hp hq (fun t s ↦ I.adjBool T[t.1] S[s.1])
              (fun t ↦ by
                obtain ⟨s, hsS, hb⟩ := hallDom T[t.1] (List.getElem_mem t.2)
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsS
                exact ⟨⟨j, hj⟩, hb⟩)
              (fun s ↦ by
                obtain ⟨_, t, htT, hb⟩ := (hmemS S[s.1]).mp (List.getElem_mem s.2)
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htT
                exact ⟨⟨i, hi⟩, hb⟩)
            dsimp only at hda
            rw [mem_defensiveAlliance_iff_of_iso iso, hda, mem_rbds_iff]
            simp only [hdisj, true_and]
            constructor
            · rintro ⟨X, hXsrc, hXcard, hXdom⟩
              let Xf : Finset (Fin S.length) := Finset.univ.filter fun j ↦ S[j.1] ∈ X
              have hinj : Function.Injective (fun j : Fin S.length ↦ S[j.1]) :=
                fun a b h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hndS).mp h)
              have hcard : Xf.card ≤ I.k := by
                have hsub : Xf.image (fun j : Fin S.length ↦ S[j.1]) ⊆ X := by
                  intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
                  exact (Finset.mem_filter.mp hj).2
                rw [← Finset.card_image_of_injective Xf hinj]
                exact (Finset.card_le_card hsub).trans hXcard
              refine ⟨Xf, hcard, fun t ↦ ?_⟩
              obtain ⟨s, hsX, hadj⟩ := hXdom T[t.1] ((hmemT _).mp (List.getElem_mem t.2))
              have hb : I.adjBool T[t.1] s = true := (I.adjBool_eq_true_iff _ _).mpr hadj
              have hsS : s ∈ S := (hmemS s).mpr ⟨hXsrc s hsX, T[t.1], List.getElem_mem t.2, hb⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsS
              exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsX⟩, hb⟩
            · rintro ⟨Xf, hcard, hdom⟩
              refine ⟨Xf.image fun j : Fin S.length ↦ S[j.1],
                fun s hs ↦ by
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
                  exact ((hmemS _).mp (List.getElem_mem j.2)).1,
                Finset.card_image_le.trans hcard, fun t ht ↦ ?_⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmemT t).mpr ht)
              obtain ⟨j, hjX, hb⟩ := hdom ⟨i, hi⟩
              exact ⟨S[j.1], Finset.mem_image_of_mem _ hjX, (I.adjBool_eq_true_iff _ _).mp hb⟩

/-- `rbdsToDefensiveAlliance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rbdsToDefensiveAlliance :
    ComputableInPolyTime rbdsToDefensiveAlliance encRBDS encDefensiveAlliance := by
  have hbeqN : ComputableInPolyTime (fun p : (RBDSInstance × ℕ) × ℕ ↦ p.1.2 == p.2)
      (encPair (encPair encRBDS encNat) encNat) encBool := by
    have h := decide_eq' ((snd encRBDS encNat).comp' (fst _ encNat)) (snd _ encNat)
    simpa only [beq_eq_decide] using h
  have hT : ComputableInPolyTime (fun I : RBDSInstance ↦ I.terminals.eraseDups)
      encRBDS (encList encNat) := eraseDupsByWithInput (encRBDS_terminals_polyTime id') hbeqN
  have hsAll : ComputableInPolyTime (fun I : RBDSInstance ↦ I.sources.eraseDups)
      encRBDS (encList encNat) := eraseDupsByWithInput (encRBDS_sources_polyTime id') hbeqN
  have hdisj : ComputableInPolyTime
      (fun I : RBDSInstance ↦ !(I.terminals.eraseDups.all fun t ↦
        !decide (t ∈ I.sources.eraseDups))) encRBDS encBool :=
    bool_not.comp' <| allWithInput hT <| bool_not.comp' <|
      decide_mem (hsAll.comp' (fst encRBDS encNat)) (snd encRBDS encNat)
  have hadjP : ∀ {α : Type} {enc : α ↪ List Bool} {fI : α → RBDSInstance} {ft fs : α → ℕ},
      ComputableInPolyTime fI enc encRBDS →
      ComputableInPolyTime ft enc encNat →
      ComputableInPolyTime fs enc encNat →
      ComputableInPolyTime (fun a ↦ (fI a).adjBool (ft a) (fs a)) enc encBool := by
    intro α enc fI ft fs hI ht hs
    have htm := decide_mem (encRBDS_terminals_polyTime hI) ht
    have hsm := decide_mem (encRBDS_sources_polyTime hI) hs
    have he := encRBDS_edges_polyTime hI
    have he1 := decide_mem he (ht.prod hs)
    have he2 := decide_mem he (hs.prod ht)
    change ComputableInPolyTime (fun a ↦
      decide (ft a ∈ (fI a).terminals) && decide (fs a ∈ (fI a).sources) &&
        (decide ((ft a, fs a) ∈ (fI a).edges) || decide ((fs a, ft a) ∈ (fI a).edges)))
      enc encBool
    fun_prop
  have hS : ComputableInPolyTime
      (fun I : RBDSInstance ↦ I.sources.eraseDups.filter fun s ↦
        I.terminals.eraseDups.any fun t ↦ I.adjBool t s) encRBDS (encList encNat) :=
    filterWithInput hsAll <| anyWithInput (hT.comp' (fst encRBDS encNat)) <|
      hadjP (by fun_prop) (by fun_prop) (by fun_prop)
  have hdom : ComputableInPolyTime
      (fun I : RBDSInstance ↦ !(I.terminals.eraseDups.all fun t ↦
        (I.sources.eraseDups.filter fun s ↦
          I.terminals.eraseDups.any fun t' ↦ I.adjBool t' s).any fun s ↦ I.adjBool t s))
      encRBDS encBool :=
    bool_not.comp' <| allWithInput hT <| anyWithInput (hS.comp' (fst encRBDS encNat)) <|
      hadjP (by fun_prop) (by fun_prop) (by fun_prop)
  have hpU : ComputableInPolyTime (fun I : RBDSInstance ↦ I.terminals.eraseDups.length)
      encRBDS encUnary := (length_list encNat).comp' hT
  have hqU : ComputableInPolyTime
      (fun I : RBDSInstance ↦ (I.sources.eraseDups.filter fun s ↦
        I.terminals.eraseDups.any fun t ↦ I.adjBool t s).length)
      encRBDS encUnary := (length_list encNat).comp' hS
  let kpU (I : RBDSInstance) : ℕ :=
    let T := I.terminals.eraseDups
    let S := I.sources.eraseDups.filter fun s ↦ T.any fun t ↦ I.adjBool t s
    T.length + S.length + min S.length I.k + 1
  have hbndU : ComputableInPolyTime
      (fun I : RBDSInstance ↦
        min (I.sources.eraseDups.filter fun s ↦
          I.terminals.eraseDups.any fun t ↦ I.adjBool t s).length I.k)
      encRBDS encUnary :=
    binary_min_unary' hqU (encRBDS_k_polyTime id')
  have hkpU : ComputableInPolyTime kpU encRBDS encUnary :=
    unary_add' (unary_add' (unary_add' hpU hqU) hbndU) (const 1)
  have hu2bL : ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encNat) := by
    have h := mapWithInput (f := fun _ n ↦ n) (id' (encIn := encList encUnary))
      (unary_to_binary.comp' (snd (encList encUnary) encUnary))
    simpa only [List.map_id'] using h
  have hbuild : ∀ (fT fS : RBDSInstance → List ℕ) (fkp : RBDSInstance → ℕ),
      ComputableInPolyTime fT encRBDS (encList encNat) →
      ComputableInPolyTime fS encRBDS (encList encNat) →
      ComputableInPolyTime fkp encRBDS encUnary →
      ComputableInPolyTime (fun I ↦ sec3BuildGraph I (fT I) (fS I) (fkp I))
        encRBDS encGraph := by
    intro fT fS fkp hfT hfS hfkp
    let encE := encPair encNat encNat
    let encRN := encPair encRBDS encNat
    let encQ := encPair encRN encNat
    have hpU' := (length_list encNat).comp' hfT
    have hqU' := (length_list encNat).comp' hfS
    have hrP' : ComputableInPolyTime (fun I ↦ List.range (fT I).length)
        encRBDS (encList encNat) := hu2bL.comp' (range.comp' hpU')
    have hrQ' : ComputableInPolyTime (fun I ↦ List.range (fS I).length)
        encRBDS (encList encNat) := hu2bL.comp' (range.comp' hqU')
    have hbuildL : ∀ (fL : RBDSInstance → ℕ),
        ComputableInPolyTime fL encRBDS encUnary →
        ComputableInPolyTime (fun I ↦
          let p := (fT I).length; let q := (fS I).length; let L := fL I
          Graph.mk
            (((List.range p).map fun t ↦ 11 * t) ++ ((List.range p).map fun t ↦ 1 + 11 * t) ++
             ((List.range p).map fun t ↦ 2 + 11 * t) ++ ((List.range q).map fun s ↦ 3 + 11 * s) ++
             ((List.range q).map fun s ↦ 4 + 11 * s) ++ [5, 6, 7, 8] ++
             ((List.range p).flatMap fun t ↦ (List.range L).map fun j ↦ 9 + 11 * (t * L + j)) ++
             ((List.range p).flatMap fun t ↦ (List.range L).map fun j ↦ 10 + 11 * (t * L + j)))
            (((List.range p).flatMap fun t ↦ (List.range L).flatMap fun j ↦
                let z1 := 9 + 11 * (t * L + j); let z2 := 10 + 11 * (t * L + j)
                [(1 + 11 * t, z1), (2 + 11 * t, z2), (5, z1), (6, z1), (7, z1),
                 (5, z2), (6, z2), (7, z2)]) ++
             ((List.range p).flatMap fun t ↦ [(5, 11 * t), (6, 11 * t)]) ++
             ((List.range q).flatMap fun s ↦ [(5, 4 + 11 * s), (8, 4 + 11 * s)]) ++
             ((List.range q).map fun j ↦ (8, 9 + 11 * j)) ++
             ((fT I).zipIdx.flatMap fun ti ↦ (fS I).zipIdx.flatMap fun sj ↦
                if I.adjBool ti.1 sj.1 then
                  [(11 * ti.2, 3 + 11 * sj.2), (11 * ti.2, 4 + 11 * sj.2),
                   (1 + 11 * ti.2, 4 + 11 * sj.2), (2 + 11 * ti.2, 3 + 11 * sj.2)]
                else []))) encRBDS encGraph := by
      intro fL hfLU
      have hrL' : ComputableInPolyTime (fun I ↦ List.range (fL I)) encRBDS (encList encNat) :=
        hu2bL.comp' (range.comp' hfLU)
      have hLB' : ComputableInPolyTime fL encRBDS encNat := unary_to_binary.comp' hfLU
      have hidxQ : ComputableInPolyTime
          (fun q : (RBDSInstance × ℕ) × ℕ ↦ 11 * (q.1.2 * fL q.1.1 + q.2)) encQ encNat :=
        binary_mul' (const 11) (binary_add'
          (binary_mul' ((snd encRBDS encNat).comp' (fst encRN encNat))
            (hLB'.comp' ((fst encRBDS encNat).comp' (fst encRN encNat))))
          (snd encRN encNat))
      have hz1 := binary_add' (const 9) hidxQ
      have hz2 := binary_add' (const 10) hidxQ
      have hp11 := binary_mul' (const 11) (snd encRBDS encNat)
      have hm0 := mapWithInput (f := fun _ t ↦ 11 * t) hrP' hp11
      have hm1 := mapWithInput (f := fun _ t ↦ 1 + 11 * t) hrP' (binary_add' (const 1) hp11)
      have hm2 := mapWithInput (f := fun _ t ↦ 2 + 11 * t) hrP' (binary_add' (const 2) hp11)
      have hm3 := mapWithInput (f := fun _ s ↦ 3 + 11 * s) hrQ' (binary_add' (const 3) hp11)
      have hm4 := mapWithInput (f := fun _ s ↦ 4 + 11 * s) hrQ' (binary_add' (const 4) hp11)
      have hmvt1 := mapWithInput (f := fun (p : RBDSInstance × ℕ) j ↦ 9 + 11 * (p.2 * fL p.1 + j))
        (hrL'.comp' (fst encRBDS encNat)) hz1
      have hvt1 := flatMapWithInput
        (f := fun I t ↦ (List.range (fL I)).map fun j ↦ 9 + 11 * (t * fL I + j)) hrP' hmvt1
      have hmvt2 := mapWithInput (f := fun (p : RBDSInstance × ℕ) j ↦ 10 + 11 * (p.2 * fL p.1 + j))
        (hrL'.comp' (fst encRBDS encNat)) hz2
      have hvt2 := flatMapWithInput
        (f := fun I t ↦ (List.range (fL I)).map fun j ↦ 10 + 11 * (t * fL I + j)) hrP' hmvt2
      have hv := listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
        (listAppend' hm0 hm1) hm2) hm3) hm4) (const [5, 6, 7, 8])) hvt1) hvt2
      have ht11 := binary_mul' (const 11) ((snd encRBDS encNat).comp' (fst encRN encNat))
      have hmvtE := flatMapWithInput
        (f := fun (p : RBDSInstance × ℕ) j ↦
          let z1 := 9 + 11 * (p.2 * fL p.1 + j); let z2 := 10 + 11 * (p.2 * fL p.1 + j)
          [(1 + 11 * p.2, z1), (2 + 11 * p.2, z2), (5, z1), (6, z1), (7, z1),
           (5, z2), (6, z2), (7, z2)])
        (hrL'.comp' (fst encRBDS encNat))
        (cons' ((binary_add' (const 1) ht11).prod hz1) <|
         cons' ((binary_add' (const 2) ht11).prod hz2) <|
         cons' ((const 5).prod hz1) <| cons' ((const 6).prod hz1) <| cons' ((const 7).prod hz1) <|
         cons' ((const 5).prod hz2) <| cons' ((const 6).prod hz2) <|
         cons' ((const 7).prod hz2) (const []))
      have hvtE := flatMapWithInput
        (f := fun I t ↦ (List.range (fL I)).flatMap fun j ↦
          let z1 := 9 + 11 * (t * fL I + j); let z2 := 10 + 11 * (t * fL I + j)
          [(1 + 11 * t, z1), (2 + 11 * t, z2), (5, z1), (6, z1), (7, z1),
           (5, z2), (6, z2), (7, z2)]) hrP' hmvtE
      have c5 : ComputableInPolyTime (fun _ : RBDSInstance × ℕ ↦ 5) encRN encNat := const 5
      have c6 : ComputableInPolyTime (fun _ : RBDSInstance × ℕ ↦ 6) encRN encNat := const 6
      have c8 : ComputableInPolyTime (fun _ : RBDSInstance × ℕ ↦ 8) encRN encNat := const 8
      have habE := flatMapWithInput (f := fun _ t ↦ [(5, 11 * t), (6, 11 * t)]) hrP'
        (cons' (c5.prod hp11) (cons' (c6.prod hp11) (const [])))
      have hs4 := binary_add' (const 4) hp11
      have haxE := flatMapWithInput (f := fun _ s ↦ [(5, 4 + 11 * s), (8, 4 + 11 * s)]) hrQ'
        (cons' (c5.prod hs4) (cons' (c8.prod hs4) (const [])))
      have hxVtE := mapWithInput (f := fun _ j ↦ (8, 9 + 11 * j)) hrQ'
        (c8.prod (binary_add' (const 9) hp11))
      have hzT : ComputableInPolyTime (fun I ↦ (fT I).zipIdx) encRBDS (encList encE) := by
        have h := (ComputableInPolyTime.zip encNat encNat).comp' (hfT.prod hrP')
        convert h using 1; funext I; rw [List.zipIdx_eq_zip_range', List.range_eq_range']
      have hzS : ComputableInPolyTime (fun I ↦ (fS I).zipIdx) encRBDS (encList encE) := by
        have h := (ComputableInPolyTime.zip encNat encNat).comp' (hfS.prod hrQ')
        convert h using 1; funext I; rw [List.zipIdx_eq_zip_range', List.range_eq_range']
      let encRE := encPair encRBDS encE
      let encBip := encPair encRE encE
      have hti11 := binary_mul' (const 11)
        ((snd encNat encNat).comp' ((snd encRBDS encE).comp' (fst encRE encE)))
      have hsj11 := binary_mul' (const 11) ((snd encNat encNat).comp' (snd encRE encE))
      have hsj3 := binary_add' (const 3) hsj11
      have hsj4 := binary_add' (const 4) hsj11
      have hbipCond := hadjP ((fst encRBDS encE).comp' (fst encRE encE))
        ((fst encNat encNat).comp' ((snd encRBDS encE).comp' (fst encRE encE)))
        ((fst encNat encNat).comp' (snd encRE encE))
      have hbipInner := flatMapWithInput
        (f := fun (p : RBDSInstance × (ℕ × ℕ)) (sj : ℕ × ℕ) ↦ if p.1.adjBool p.2.1 sj.1 then
          [(11 * p.2.2, 3 + 11 * sj.2), (11 * p.2.2, 4 + 11 * sj.2),
           (1 + 11 * p.2.2, 4 + 11 * sj.2), (2 + 11 * p.2.2, 3 + 11 * sj.2)] else [])
        (hzS.comp' (fst encRBDS encE))
        (ite' hbipCond
          (cons' (hti11.prod hsj3) <| cons' (hti11.prod hsj4) <|
           cons' ((binary_add' (const 1) hti11).prod hsj4) <|
           cons' ((binary_add' (const 2) hti11).prod hsj3) (const []))
          (const []))
      have hbipE := flatMapWithInput
        (f := fun I (ti : ℕ × ℕ) ↦ (fS I).zipIdx.flatMap fun sj ↦ if I.adjBool ti.1 sj.1 then
          [(11 * ti.2, 3 + 11 * sj.2), (11 * ti.2, 4 + 11 * sj.2),
           (1 + 11 * ti.2, 4 + 11 * sj.2), (2 + 11 * ti.2, 3 + 11 * sj.2)] else []) hzT hbipInner
      exact encGraph_mk_polyTime hv
        (listAppend' (listAppend' (listAppend' (listAppend' hvtE habE) haxE) hxVtE) hbipE)
    exact hbuildL (fun I ↦ 16 * fkp I) (unary_mul' (const 16) hfkp)
  have hmain : ComputableInPolyTime (fun I : RBDSInstance ↦
      (⟨sec3BuildGraph I I.terminals.eraseDups
          (I.sources.eraseDups.filter fun s ↦ I.terminals.eraseDups.any fun t ↦ I.adjBool t s)
          (kpU I), kpU I⟩ : DefensiveAllianceInstance)) encRBDS encDefensiveAlliance :=
    encDefensiveAlliance_mk_polyTime (hbuild _ _ kpU hT hS hkpU) (unary_to_binary.comp' hkpU)
  have hSle : ComputableInPolyTime
      (fun I : RBDSInstance ↦ decide ((I.sources.eraseDups.filter fun s ↦
        I.terminals.eraseDups.any fun t ↦ I.adjBool t s).length ≤ I.k))
      encRBDS encBool :=
    binary_le' (unary_to_binary.comp' hqU) (encRBDS_k_polyTime id')
  have heq : rbdsToDefensiveAlliance = fun I : RBDSInstance ↦
      if !(I.terminals.eraseDups.all fun t ↦ !decide (t ∈ I.sources.eraseDups)) then daNoInstance
      else if !(I.terminals.eraseDups.all fun t ↦
          (I.sources.eraseDups.filter fun s ↦
            I.terminals.eraseDups.any fun t' ↦ I.adjBool t' s).any fun s ↦ I.adjBool t s) then
        daNoInstance
      else if I.terminals.eraseDups.isEmpty then daYesInstance
      else if I.k == 0 then daNoInstance
      else if decide ((I.sources.eraseDups.filter fun s ↦
          I.terminals.eraseDups.any fun t ↦ I.adjBool t s).length ≤ I.k) then daYesInstance
      else ⟨sec3BuildGraph I I.terminals.eraseDups
          (I.sources.eraseDups.filter fun s ↦ I.terminals.eraseDups.any fun t ↦ I.adjBool t s)
          (kpU I), kpU I⟩ := by
    funext I; unfold rbdsToDefensiveAlliance; dsimp only [kpU]
    split_ifs with h1 h2 h3 h4 h5
    all_goals try rfl
    have hgt : I.k < (I.sources.eraseDups.filter fun s ↦
        I.terminals.eraseDups.any fun t ↦ I.adjBool t s).length := by simpa using h5
    rw [Nat.min_eq_right hgt.le]
  rw [heq]
  exact ite' hdisj (const daNoInstance) <| ite' hdom (const daNoInstance) <|
    ite' ((listIsEmpty' encNat).comp' hT) (const daYesInstance) <|
    ite' (by have :=
      decide_eq' (encRBDS_k_polyTime id') (const 0); simpa [beq_eq_decide] using this)
      (const daNoInstance) <| ite' hSle (const daYesInstance) hmain

/-! ### 4. Theorem 3 (``, L858–861) and corollaries -/

/-- `(RBDS, |T|)` is polynomial-parameter transformable to `(DefensiveAlliance, vc)` with linear
parameter bound `g(t) = 3 t + 4` (`October2021DA.tex`, L877–894). -/
theorem polyParamTransformable_rbds_defensiveAlliance :
    PolyParamTransformable encRBDS encDefensiveAlliance
      RBDSInstance.terminalCard vertexCoverParam RBDS DefensiveAlliance :=
  IsPolyParamTransform.polyParamTransformable (f := rbdsToDefensiveAlliance) (g :=
    fun t ↦ 3 * t + 4)
    { polyTime := computableInPolyTime_rbdsToDefensiveAlliance
      mem_iff := fun I ↦ (rbdsToDefensiveAlliance_mem_iff I).symm
      param_le := rbdsToDefensiveAlliance_vertexCover_le }
    (by fun_prop)

/-- **Theorem 3** (`October2021DA.tex`, ``, L858–861): **`Defensive Alliance`
parameterized by the vertex cover number does not admit a polynomial compression** into any
classical language unless `coNP ⊆ NP/poly`. -/
theorem theorem3_no_poly_compression_vertexCover {δ : Type} {encC : δ ↪ List Bool}
    (hCollapse : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encDefensiveAlliance vertexCoverParam DefensiveAlliance :=
  polyParamTransformable_rbds_defensiveAlliance.not_hasPolyCompression
    (theorem4_rbds_no_poly_compression hCollapse)

/-- **Theorem 3 (Polynomial Kernel Corollary)**: `Defensive Alliance` parameterized by the vertex
cover number does not admit a polynomial kernel unless `coNP ⊆ NP/poly`. -/
theorem theorem3_no_poly_kernel_vertexCover {δ : Type} {encC : δ ↪ List Bool}
    (hCollapse : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyKernel encDefensiveAlliance vertexCoverParam DefensiveAlliance :=
  polyParamTransformable_rbds_defensiveAlliance.not_hasPolyKernel
    (theorem4_rbds_no_poly_compression hCollapse)

/-- **Theorem 3 (Positive Collapse Form)**: if `Defensive Alliance` parameterized by vertex cover
number admits a polynomial compression, then `coNP ⊆ NP/poly`. -/
theorem theorem3_coNP_subset_NPPoly_of_hasPolyCompression {δ : Type} (encC : δ ↪ List Bool)
    (hComp : HasPolyCompression encDefensiveAlliance vertexCoverParam DefensiveAlliance) :
    coNP encC ⊆ NPPoly encC :=
  PaperLib.Computability.coNP_subset_NPPoly_of_hasPolyCompression_rbds
    (polyParamTransformable_rbds_defensiveAlliance.hasPolyCompression hComp) encC

/-- **Theorem 3 (Polynomial Hierarchy Form)**: if the polynomial hierarchy does not collapse to its
third level (`PH ≠ Σ₃^p`), then `Defensive Alliance` parameterized by vertex cover number admits no
polynomial compression. -/
theorem theorem3_no_poly_compression_of_PH_ne_SigmaP_three {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyCompression encDefensiveAlliance vertexCoverParam DefensiveAlliance :=
  polyParamTransformable_rbds_defensiveAlliance.not_hasPolyCompression
    (PaperLib.Computability.not_hasPolyCompression_rbds_of_PH_ne_SigmaP_three hPH)

end Papers.arxiv_2111_05545
