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

public import Papers.arxiv_2112_01685.Density
public import Papers.arxiv_2112_01685.ExistenceBounds
public import Papers.arxiv_2112_01685.Trees
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gluing Lemma and the Infinite Ladder $P_2 \square P_\infty$ (Theorem 8)

Formalizes the matching-gluing repair of the cross-edge gluing remark (`paper.md:223`, with
counterexample `not_hasRedIC_joinTwoClaws`) and **Theorem 8** (`minRedIcDensity_infLadder`) from
Section 4.2 of Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special Classes
of Graphs* (`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `not_hasRedIC_joinTwoClaws`: counterexample to arbitrary-edge gluing (`paper.md:223`).
* `isRedIC_of_partition_cross_deg_le_one`: sharp matching-gluing repair.
* `minRedIcDensity_infLadder`: **Theorem 8**, $\mathrm{RED:IC\%}(P_2 \square P_\infty) = 2/3$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

variable {V W ι : Type*}

/-! ### 1. Gluing Counterexample (`paper.md:223`) and Matching-Gluing Master Lemma -/

/-- The complete join of two disjoint copies of the claw graph $K_{1,3}$, used as a counterexample
to the unconstrained cross-edge gluing remark in the proof of Theorem 9 (`paper.md:223`). -/
@[expose]
def joinTwoClaws : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => clawGraph.Adj a b
    | Sum.inr a, Sum.inr b => clawGraph.Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨fun
    | Sum.inl _, Sum.inl _, h => h.symm
    | Sum.inr _, Sum.inr _, h => h.symm
    | Sum.inl _, Sum.inr _, _ => trivial
    | Sum.inr _, Sum.inl _, _ => trivial⟩
  loopless := ⟨fun
    | Sum.inl _, h => clawGraph.loopless.irrefl _ h
    | Sum.inr _, h => clawGraph.loopless.irrefl _ h⟩

/-- **Formalization Note counterexample (`paper.md:223`)**: although `Set.univ` is a RED:IC on each
disjoint copy of $K_{1,3}$, adding all cross-edges between the two copies makes the two centers
`Sum.inl 0` and `Sum.inr 0` closed twins, so the join admits no RED:IC at all. -/
theorem not_hasRedIC_joinTwoClaws :
    IsRedundantIdentifyingCode clawGraph Set.univ ∧ ¬ HasRedundantIdentifyingCode joinTwoClaws := by
  refine ⟨isRedIC_clawGraph_univ, fun h ↦ ?_⟩
  have htf := (hasRedIC_imp_closedTwinFree_and_support_deg h).1
  refine htf (Sum.inl 0) (Sum.inr 0) ⟨by simp, Set.ext fun x ↦ ?_⟩
  cases x with
  | inl a =>
    by_cases ha : a = 0
    · subst ha; simp [mem_closedNeighborSet, joinTwoClaws]
    · simp [mem_closedNeighborSet, joinTwoClaws, ha, Ne.symm ha]
  | inr a =>
    by_cases ha : a = 0
    · subst ha; simp [mem_closedNeighborSet, joinTwoClaws]
    · simp [mem_closedNeighborSet, joinTwoClaws, ha, Ne.symm ha]

/-- **Repaired gluing master lemma**: if a vertex partition `part : V → ι` decomposes `G` into
parts whose induced subgraphs each admit `S ∩ part ⁻¹' {a}` as a RED:IC, and every vertex has at
most one neighbor in each other part, then `S` is a RED:IC of `G`. -/
theorem isRedIC_of_partition_cross_deg_le_one {G : SimpleGraph V} {part : V → ι} {S : Set V}
    (hpart : ∀ a : ι,
      IsRedundantIdentifyingCode (G.induce (part ⁻¹' {a}))
        {x : part ⁻¹' {a} | x.1 ∈ S})
    (hcross : ∀ u : V, ∀ b : ι, part u ≠ b →
      (G.neighborSet u ∩ part ⁻¹' {b}).Subsingleton) :
    IsRedundantIdentifyingCode G S := by
  rw [isRedundantIdentifyingCode_iff_exists_two]
  constructor
  · intro u
    let a := part u
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      isAtLeastKDominated_two_iff.mp ((hpart a).two_le_dom ⟨u, rfl⟩)
    refine ⟨x.1, ⟨?_, hx.2⟩, y.1, ⟨?_, hy.2⟩, fun h ↦ hxy (Subtype.ext h)⟩
    · rcases hx.1 with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr h2
    · rcases hy.1 with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr h2
  · intro u v huv
    by_cases hp : part u = part v
    · let a := part u
      have hv_mem : v ∈ part ⁻¹' {a} := hp.symm
      have hne : (⟨u, rfl⟩ : part ⁻¹' {a}) ≠ ⟨v, hv_mem⟩ := fun h ↦ huv (congrArg Subtype.val h)
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        isKDistinguished_two_iff.mp ((hpart a).two_distinguished hne)
      have hlift : ∀ z : part ⁻¹' {a},
          z ∈ identifyingSet (G.induce (part ⁻¹' {a})) {t | t.1 ∈ S} ⟨u, rfl⟩ ∆
              identifyingSet (G.induce (part ⁻¹' {a})) {t | t.1 ∈ S} ⟨v, hv_mem⟩ →
          z.1 ∈ identifyingSet G S u ∆ identifyingSet G S v := fun z hz ↦ by
        rcases hz with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
        · refine Or.inl ⟨⟨?_, h2⟩, fun ⟨hm1, hm2⟩ ↦ h3 ⟨?_, hm2⟩⟩
          · rcases h1 with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr hadj
          · rcases hm1 with hzeq | hadj
            · exact Or.inl (Subtype.ext hzeq)
            · exact Or.inr hadj
        · refine Or.inr ⟨⟨?_, h2⟩, fun ⟨hm1, hm2⟩ ↦ h3 ⟨?_, hm2⟩⟩
          · rcases h1 with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr hadj
          · rcases hm1 with hzeq | hadj
            · exact Or.inl (Subtype.ext hzeq)
            · exact Or.inr hadj
      exact ⟨x.1, hlift x hx, y.1, hlift y hy, fun h ↦ hxy (Subtype.ext h)⟩
    · -- Different parts a = part u ≠ part v = b: each side has ≥ 2 inside its own part, while
      -- the other vertex has ≤ 1 neighbor in that part!
      have hside : ∀ p q : V, part p ≠ part q →
          ∃ z ∈ identifyingSet G S p, z ∉ identifyingSet G S q ∧ part z = part p := by
        intro p q hpq
        obtain ⟨x, hx, y, hy, hxy⟩ :=
          isAtLeastKDominated_two_iff.mp ((hpart (part p)).two_le_dom ⟨p, rfl⟩)
        have hlift : ∀ z : part ⁻¹' {part p},
            z ∈ identifyingSet (G.induce (part ⁻¹' {part p})) {t | t.1 ∈ S} ⟨p, rfl⟩ →
            z.1 ∈ identifyingSet G S p := fun z hz ↦ by
          refine ⟨?_, hz.2⟩
          rcases hz.1 with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
        have hsub_q : ∀ z : part ⁻¹' {part p}, z.1 ∈ identifyingSet G S q →
            z.1 ∈ G.neighborSet q ∩ part ⁻¹' {part p} := fun z hz ↦ by
          refine ⟨?_, z.2⟩
          rcases hz.1 with hzq | hadj
          · exact absurd (hzq ▸ z.2) hpq.symm
          · exact hadj
        by_cases hxq : x.1 ∈ identifyingSet G S q
        · refine ⟨y.1, hlift y hy, fun hyq ↦ ?_, y.2⟩
          have heq := hcross q (part p) hpq.symm (hsub_q x hxq) (hsub_q y hyq)
          exact hxy (Subtype.ext heq)
        · exact ⟨x.1, hlift x hx, hxq, x.2⟩
      obtain ⟨x, hxu, hxnv, hxp⟩ := hside u v hp
      obtain ⟨y, hyv, hynu, hyp⟩ := hside v u (Ne.symm hp)
      exact ⟨x, Or.inl ⟨hxu, hxnv⟩, y, Or.inr ⟨hyv, hynu⟩, fun h ↦ hp (hxp.symm.trans (h ▸ hyp))⟩

/-! ### 2. Theorem 8: The Infinite Ladder $P_2 \square P_\infty$ -/

/-- The infinite ladder graph $P_2 \square P_\infty$ on `Fin 2 × ℤ`. -/
def infLadder : SimpleGraph (Fin 2 × ℤ) :=
  SimpleGraph.pathGraph 2 □ intPathGraph

/-- Explicit adjacency characterization in `infLadder`. -/
theorem infLadder_adj {u v : Fin 2 × ℤ} :
    infLadder.Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ |u.2 - v.2| = 1) := by
  simp only [infLadder, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, intPathGraph_adj]
  have hfin2 : ∀ a b : Fin 2, (a.val + 1 = b.val ∨ b.val + 1 = a.val) ↔ a ≠ b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  simp [hfin2, and_comm]

/-- Every vertex in `infLadder` has exactly `3` neighbors. -/
theorem infLadder_encard_neighborSet (u : Fin 2 × ℤ) :
    (infLadder.neighborSet u).encard = 3 := by
  let b' : Fin 2 := ⟨1 - u.1.val, by omega⟩
  have hb' : b' ≠ u.1 := by intro h; have := congrArg Fin.val h; simp [b'] at this; omega
  have hnb : infLadder.neighborSet u = {(b', u.2), (u.1, u.2 - 1), (u.1, u.2 + 1)} := by
    ext ⟨c, j⟩
    simp only [SimpleGraph.mem_neighborSet, infLadder_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨hcu, rfl⟩ | ⟨rfl, hdist⟩)
      · left; refine ⟨?_, rfl⟩
        apply Fin.ext; simp [b']; have := Fin.val_ne_of_ne hcu; omega
      · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdist
        right; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨hb'.symm, rfl⟩
      · exact Or.inr ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, by simp⟩
  rw [hnb, Set.encard_insert_of_notMem (by simp [hb']),
    Set.encard_pair (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega)]
  rfl

/-- Helper: horizontal walk of length `|i - j|` along a rail of `infLadder`. -/
private theorem infLadder_edist_rail (b : Fin 2) (i j : ℤ) :
    infLadder.edist (b, i) (b, j) ≤ (i - j).natAbs := by
  suffices h : ∀ n : ℕ, ∀ a : ℤ, infLadder.edist (b, a) (b, a + n) ≤ n by
    by_cases hle : j ≤ i
    · have heq : i = j + (i - j).natAbs := by omega
      rw [SimpleGraph.edist_comm]
      have h' := h (i - j).natAbs j
      rwa [← heq] at h'
    · have heq : j = i + (i - j).natAbs := by omega
      have h' := h (i - j).natAbs i
      rwa [← heq] at h'
  intro n
  induction n with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    have hadj : infLadder.Adj (b, a + k) (b, a + (k + 1 : ℕ)) :=
      infLadder_adj.mpr (Or.inr ⟨rfl, by push_cast; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩)
    calc infLadder.edist (b, a) (b, a + (k + 1 : ℕ))
        ≤ infLadder.edist (b, a) (b, a + k) +
            infLadder.edist (b, a + k) (b, a + (k + 1 : ℕ)) := infLadder.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := add_le_add (ih a) (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      _ = ((k + 1 : ℕ) : ℕ∞) := by simp

/-- Exact graph distance in `infLadder`: L1 distance `(b₁ ≠ b₂) + |i₁ - i₂|`. -/
theorem infLadder_edist (u v : Fin 2 × ℤ) :
    infLadder.edist u v = ((if u.1 = v.1 then 0 else 1) + (u.2 - v.2).natAbs : ℕ) := by
  rcases u with ⟨b₁, i₁⟩
  rcases v with ⟨b₂, i₂⟩
  refine le_antisymm ?_ ?_
  · by_cases hb : b₁ = b₂
    · subst hb; simpa using infLadder_edist_rail b₁ i₁ i₂
    · have hrung : infLadder.Adj (b₁, i₁) (b₂, i₁) := infLadder_adj.mpr (Or.inl ⟨hb, rfl⟩)
      have h1 := SimpleGraph.edist_eq_one_iff_adj.mpr hrung
      have h2 := infLadder_edist_rail b₂ i₁ i₂
      calc infLadder.edist (b₁, i₁) (b₂, i₂)
          ≤ infLadder.edist (b₁, i₁) (b₂, i₁) + infLadder.edist (b₂, i₁) (b₂, i₂) :=
            infLadder.edist_triangle
        _ ≤ 1 + ((i₁ - i₂).natAbs : ℕ∞) := add_le_add h1.le h2
        _ = (((if b₁ = b₂ then 0 else 1) + (i₁ - i₂).natAbs : ℕ) : ℕ∞) := by simp [hb]
  · -- Lower bound by induction on walk length
    suffices hwalk : ∀ {x y : Fin 2 × ℤ} (p : infLadder.Walk x y),
        (if x.1 = y.1 then 0 else 1) + (x.2 - y.2).natAbs ≤ p.length by
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨p, rfl⟩
      exact Nat.cast_le.mpr (hwalk p)
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      simp only [SimpleGraph.Walk.length_cons]
      rcases infLadder_adj.mp hab with ⟨hne, heq⟩ | ⟨heq, hdist⟩
      · have hstep : (if a.1 = c.1 then 0 else 1) ≤ (if b.1 = c.1 then 0 else 1) + 1 := by
          split_ifs <;> omega
        rw [heq]
        omega
      · rw [heq]
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdist
        have hstep : (a.2 - c.2).natAbs ≤ (b.2 - c.2).natAbs + 1 := by omega
        omega

/-- `infLadder` is connected and has exact distance `(b₁ ≠ b₂) + |i₁ - i₂|`. -/
theorem connected_infLadder : infLadder.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hne : infLadder.edist u v ≠ ⊤ := by rw [infLadder_edist]; exact ENat.natCast_ne_top _
  obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  exact ⟨p⟩

/-- Exact `dist` in `infLadder`. -/
theorem infLadder_dist (u v : Fin 2 × ℤ) :
    infLadder.dist u v = (if u.1 = v.1 then 0 else 1) + (u.2 - v.2).natAbs := by
  have h := (connected_infLadder u v).coe_dist_eq_edist
  rw [infLadder_edist] at h
  exact Nat.cast_injective h

/-- `infLadder` has slow growth (`|B_r[(0,0)]| = 4r` for `r ≥ 1`). -/
theorem hasSlowGrowth_infLadder : HasSlowGrowth infLadder := by
  refine ⟨connected_infLadder, (0, 0), ?_⟩
  have hcard : ∀ r : ℕ, 1 ≤ r →
      (closedBallSet infLadder (0, 0) r).ncard = 4 * r := fun r hr ↦ by
    let F0 : Finset (Fin 2 × ℤ) :=
      (Finset.Icc (-(r : ℤ)) (r : ℤ)).map ⟨fun j ↦ ((0 : Fin 2), j),
        fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let F1 : Finset (Fin 2 × ℤ) :=
      (Finset.Icc (-((r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ)).map ⟨fun j ↦ ((1 : Fin 2), j),
        fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hdisj : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h0
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h1
      have := (Prod.mk.inj hEq).1
      exact absurd this (by decide)
    have hset : closedBallSet infLadder (0, 0) r = ((F0 ∪ F1 : Finset _) : Set _) := by
      ext ⟨b, j⟩
      rw [mem_closedBallSet_iff_dist_le connected_infLadder, infLadder_dist]
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, F0, F1, Finset.mem_map,
        Finset.mem_Icc]
      fin_cases b
      · constructor
        · intro h; left; refine ⟨j, ⟨by omega, by omega⟩, rfl⟩
        · rintro (⟨_, ⟨h1, h2⟩, hEq⟩ | ⟨_, _, hEq⟩)
          · have hj := (Prod.mk.inj hEq).2; subst hj; simp; omega
          · exact absurd (Prod.mk.inj hEq).1 (by decide)
      · constructor
        · intro h; right; refine ⟨j, ⟨by simp at h; omega, by simp at h; omega⟩, rfl⟩
        · rintro (⟨_, _, hEq⟩ | ⟨_, ⟨h1, h2⟩, hEq⟩)
          · exact absurd (Prod.mk.inj hEq).1 (by decide)
          · have hj := (Prod.mk.inj hEq).2; subst hj; simp; omega
    rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, Int.card_Icc, Int.card_Icc]
    omega
  have htend : Tendsto (fun r : ℕ ↦ ((4 * (r + 1) : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) + 1 / (r : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨1, fun r hr ↦ ?_⟩
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hr0]
  refine htend.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨1, fun r hr ↦ ?_⟩
  rw [hcard r hr, hcard (r + 1) (by omega)]

/-- The period-$3$ RED:IC on `infLadder`: all vertices `(b, i)` with `i % 3 ≠ 2`. -/
def infLadderCode : Set (Fin 2 × ℤ) :=
  {v : Fin 2 × ℤ | v.2 % 3 ≠ 2}

/-- `infLadderCode` is a redundant identifying code on `infLadder`. -/
theorem isRedIC_infLadderCode : IsRedundantIdentifyingCode infLadder infLadderCode := by
  rw [isRedundantIdentifyingCode_iff_dom_dist]
  have hmem : ∀ (c p : Fin 2) (x y : ℤ),
      (p, y) ∈ identifyingSet infLadder infLadderCode (c, x) ↔
        ((p = c ∧ |y - x| ≤ 1 ∨ p ≠ c ∧ y = x) ∧ y % 3 ≠ 2) := fun c p x y ↦ by
    simp only [mem_identifyingSet, infLadder_adj, infLadderCode, Prod.mk.injEq, Set.mem_ofPred_eq,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1), abs_le]
    constructor
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨hnc, rfl⟩ | ⟨rfl, hd⟩), hm⟩
      · exact ⟨Or.inl ⟨rfl, by omega⟩, hm⟩
      · exact ⟨Or.inr ⟨hnc.symm, rfl⟩, hm⟩
      · exact ⟨Or.inl ⟨rfl, by omega⟩, hm⟩
    · rintro ⟨(⟨rfl, hd⟩ | ⟨hnc, rfl⟩), hm⟩
      · refine ⟨?_, hm⟩
        by_cases hyx : y = x
        · exact Or.inl ⟨rfl, hyx⟩
        · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
      · exact ⟨Or.inr (Or.inl ⟨hnc.symm, rfl⟩), hm⟩
  constructor
  · rintro ⟨b, i⟩
    rw [isAtLeastKDominated_two_iff]
    let b' : Fin 2 := ⟨1 - b.val, by omega⟩
    have hb' : b' ≠ b := by intro h; have := congrArg Fin.val h; simp [b'] at this; omega
    have hrung : infLadder.Adj (b, i) (b', i) := infLadder_adj.mpr (Or.inl ⟨hb'.symm, rfl⟩)
    have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · exact ⟨(b, i), ⟨Or.inl rfl, by simp [infLadderCode, h0]⟩,
        (b', i), ⟨Or.inr hrung, by simp [infLadderCode, h0]⟩, by simp [hb'.symm]⟩
    · exact ⟨(b, i), ⟨Or.inl rfl, by simp [infLadderCode, h1]⟩,
        (b', i), ⟨Or.inr hrung, by simp [infLadderCode, h1]⟩, by simp [hb'.symm]⟩
    · exact ⟨(b, i - 1), ⟨Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
          by simp [infLadderCode]; omega⟩,
        (b, i + 1), ⟨Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by simp⟩)),
          by simp [infLadderCode]; omega⟩, by simp only [ne_eq, Prod.mk.injEq, true_and]; omega⟩
  · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ hne
    rw [isKDistinguished_two_iff]
    by_cases hi : i₁ = i₂
    · subst hi
      have hb : b₁ ≠ b₂ := fun h ↦ hne (Prod.ext h rfl)
      have hm : i₁ % 3 = 0 ∨ i₁ % 3 = 1 ∨ i₁ % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · refine ⟨(b₁, i₁ + 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩,
          (b₂, i₁ + 1), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩, by simp [hb]⟩
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'
          · omega
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'.symm
          · omega
      · refine ⟨(b₁, i₁ - 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩,
          (b₂, i₁ - 1), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩, by simp [hb]⟩
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'
          · omega
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'.symm
          · omega
      · refine ⟨(b₁, i₁ - 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩,
          (b₁, i₁ + 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
            by omega⟩, fun h ↦ ?_⟩, by simp only [ne_eq, Prod.mk.injEq, true_and]; omega⟩
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'
          · omega
        · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hb h1'
          · omega
    · wlog hlt : i₁ < i₂ generalizing b₁ i₁ b₂ i₂
      · have hgt : i₂ < i₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
        obtain ⟨p, hp, q, hq, hpq⟩ := this b₂ i₂ b₁ i₁ hne.symm (Ne.symm hi) hgt
        rw [symmDiff_comm] at hp hq
        exact ⟨p, hp, q, hq, hpq⟩
      by_cases hfar : i₁ + 2 ≤ i₂
      · by_cases hm2 : i₁ % 3 = 2
        · have hnot1 : (b₁, i₁ - 1) ∉ identifyingSet infLadder infLadderCode (b₂, i₂) := fun h ↦ by
            rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
          have hmem1 : (b₁, i₁ - 1) ∈ identifyingSet infLadder infLadderCode (b₁, i₁) :=
            (hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩, by omega⟩
          by_cases hm2' : i₂ % 3 = 2
          · refine ⟨(b₁, i₁ - 1), Or.inl ⟨hmem1, hnot1⟩,
              (b₂, i₂ + 1), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
                by omega⟩, fun h ↦ ?_⟩, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
            rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
          · refine ⟨(b₁, i₁ - 1), Or.inl ⟨hmem1, hnot1⟩,
              (b₂, i₂), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
                hm2'⟩, fun h ↦ ?_⟩, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
            rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
        · let b₁' : Fin 2 := ⟨1 - b₁.val, by omega⟩
          have hb₁' : b₁' ≠ b₁ := by intro h; have := congrArg Fin.val h; simp [b₁'] at this; omega
          refine ⟨(b₁, i₁), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩, hm2⟩,
              fun h ↦ ?_⟩,
            (b₁', i₁), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inr ⟨hb₁', rfl⟩, hm2⟩, fun h ↦ ?_⟩,
            by simp [hb₁'.symm]⟩
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
      · have hi2 : i₂ = i₁ + 1 := by omega
        subst hi2
        have hm : i₁ % 3 = 0 ∨ i₁ % 3 = 1 ∨ i₁ % 3 = 2 := by omega
        rcases hm with h0 | h1 | h2
        · by_cases hbb : b₁ = b₂
          · subst hbb
            let b₁' : Fin 2 := ⟨1 - b₁.val, by omega⟩
            have hb₁' : b₁' ≠ b₁ := by
              intro h; have := congrArg Fin.val h; simp [b₁'] at this; omega
            refine ⟨(b₁', i₁), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inr ⟨hb₁', rfl⟩, by omega⟩,
                fun h ↦ ?_⟩,
              (b₁', i₁ + 1), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inr ⟨hb₁', rfl⟩, by omega⟩,
                fun h ↦ ?_⟩, by simp only [ne_eq, Prod.mk.injEq, true_and]; omega⟩
            · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hb₁' h1'
              · omega
            · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hb₁' h1'
              · omega
          · refine ⟨(b₁, i₁), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
                by omega⟩, fun h ↦ ?_⟩,
              (b₂, i₁ + 1), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
                by omega⟩, fun h ↦ ?_⟩, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
            · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hbb h1'
              · omega
            · rcases ((hmem _ _ _ _).mp h).1 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hbb h1'.symm
              · omega
        · refine ⟨(b₁, i₁ - 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
              by omega⟩, fun h ↦ ?_⟩,
            (b₂, i₁ + 2), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
              by omega⟩, fun h ↦ ?_⟩, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
        · refine ⟨(b₁, i₁ - 1), Or.inl ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
              by omega⟩, fun h ↦ ?_⟩,
            (b₂, i₁ + 2), Or.inr ⟨(hmem _ _ _ _).mpr ⟨Or.inl ⟨rfl, by rw [abs_le]; omega⟩,
              by omega⟩, fun h ↦ ?_⟩, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega
          · rcases ((hmem _ _ _ _).mp h).1 with ⟨_, hd⟩ | ⟨_, heq⟩
            · rw [abs_le] at hd; omega
            · omega

/-- The density of `infLadderCode` in `infLadder` is `2 / 3`. -/
theorem codeDensity_infLadderCode : codeDensity infLadder infLadderCode = 2 / 3 := by
  let T : ℤ → Set (Fin 2 × ℤ) := fun k ↦ {v : Fin 2 × ℤ | v.2 / 3 = k}
  have hdisj : Pairwise (Function.onFun Disjoint T) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun v h1 h2 ↦ hne (h1.symm.trans h2)
  have hcov : (⋃ k : ℤ, T k) = Set.univ := by
    ext v; simp [T]
  have hdiam : ∀ k : ℤ, ∀ u ∈ T k, ∀ v ∈ T k, infLadder.dist u v ≤ 3 := fun k u hu v hv ↦ by
    rw [infLadder_dist]
    have hu' : u.2 / 3 = k := hu
    have hv' : v.2 / 3 = k := hv
    have habs : (u.2 - v.2).natAbs ≤ 2 := by omega
    split_ifs <;> omega
  have hcard : ∀ k : ℤ, (T k).Finite ∧ (T k).ncard = 6 := fun k ↦ by
    let F : Finset (Fin 2 × ℤ) :=
      (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc (3 * k) (3 * k + 2))
    have hEq : T k = (F : Set (Fin 2 × ℤ)) := by
      ext ⟨b, j⟩
      simp only [T, F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc]
      omega
    rw [hEq]
    refine ⟨F.finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]
    dsimp only [F]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    omega
  have hinter : ∀ k : ℤ, (infLadderCode ∩ T k).ncard = 4 := fun k ↦ by
    let F : Finset (Fin 2 × ℤ) :=
      (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc (3 * k) (3 * k + 1))
    have hEq : infLadderCode ∩ T k = (F : Set (Fin 2 × ℤ)) := by
      ext ⟨b, j⟩
      simp only [Set.mem_inter_iff, infLadderCode, T, F, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
      omega
    rw [hEq, Set.ncard_coe_finset]
    dsimp only [F]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    omega
  have heq := hasSlowGrowth_infLadder.codeDensity_eq_of_tile_partition (Δ := 3)
    (fun v ↦ by rw [infLadder_encard_neighborSet]; rfl) hdisj hcov (d := 3) (m := 6) (a := 4)
    (by omega) hdiam hcard hinter
  rw [heq]
  norm_num

/-- The $6$-vertex box $R_6(u) = \{0, 1\} \times \{u_2 - 1, u_2, u_2 + 1\}$ in `infLadder`
(`paper.md:211`). -/
def ladderR6 (u : Fin 2 × ℤ) : Finset (Fin 2 × ℤ) :=
  (Finset.univ : Finset (Fin 2)).product (Finset.Icc (u.2 - 1) (u.2 + 1))

/-- Membership in `ladderR6 u`. -/
@[simp]
theorem mem_ladderR6 {u v : Fin 2 × ℤ} :
    v ∈ ladderR6 u ↔ u.2 - 1 ≤ v.2 ∧ v.2 ≤ u.2 + 1 := by
  simp [ladderR6]

/-- Symmetry of `ladderR6`: `v ∈ ladderR6 u ↔ u ∈ ladderR6 v`. -/
theorem mem_ladderR6_comm {u v : Fin 2 × ℤ} : v ∈ ladderR6 u ↔ u ∈ ladderR6 v := by
  simp only [mem_ladderR6]; omega

/-- Core discharging lemma for Theorem 8 (`paper.md:219–220`): under any RED:IC `S` on `infLadder`,
every non-detector `x ∉ S` receives total contribution at least `2` from `v ∈ ladderR6 x ∩ S`,
where each `v ∈ S` contributes `1 / |(ladderR6 v).filter (· ∉ S)|`. -/
theorem two_le_ladder_discharging_sum {S : Set (Fin 2 × ℤ)} [DecidablePred (· ∈ S)]
    (hS : IsRedundantIdentifyingCode infLadder S) {x : Fin 2 × ℤ} (hx : x ∉ S) :
    (2 : ℝ) ≤ ∑ v ∈ (ladderR6 x).filter (· ∈ S),
      (1 : ℝ) / (((ladderR6 v).filter (· ∉ S)).card : ℝ) := by
  classical
  -- Reduce to x = (0, 0) via an automorphism of infLadder!
  let flip : Fin 2 → Fin 2 := fun c ↦ if x.1 = 0 then c else ⟨1 - c.val, by omega⟩
  have hflip_inv : ∀ c : Fin 2, flip (flip c) = c := fun c ↦ by
    rcases x with ⟨xb, xi⟩
    fin_cases xb <;> fin_cases c <;> simp [flip]
  let φ : infLadder ≃g infLadder :=
    { toFun := fun ⟨c, j⟩ ↦ (flip c, j - x.2)
      invFun := fun ⟨c, j⟩ ↦ (flip c, j + x.2)
      left_inv := fun ⟨c, j⟩ ↦ by simp [hflip_inv]
      right_inv := fun ⟨c, j⟩ ↦ by simp [hflip_inv]
      map_rel_iff' := by
        intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩
        simp only [Equiv.coe_fn_mk, infLadder_adj]
        have hfl : flip c₁ ≠ flip c₂ ↔ c₁ ≠ c₂ := by
          constructor
          · intro h heq; exact h (congrArg flip heq)
          · intro h heq; exact h (by rw [← hflip_inv c₁, ← hflip_inv c₂, heq])
        have hfl_eq : flip c₁ = flip c₂ ↔ c₁ = c₂ := not_iff_not.mp hfl
        have hsub : (j₁ - x.2) - (j₂ - x.2) = j₁ - j₂ := by ring
        have heq_j : j₁ - x.2 = j₂ - x.2 ↔ j₁ = j₂ := by omega
        rw [hfl, hfl_eq, hsub, heq_j] }
  have hφ_x : φ x = (0, 0) := by
    apply Prod.ext
    · change flip x.1 = 0
      rcases x with ⟨b, i⟩
      fin_cases b <;> simp [flip]
    · simp [φ]
  let S' : Set (Fin 2 × ℤ) := φ '' S
  have hS' : IsRedundantIdentifyingCode infLadder S' :=
    (iso_isRedundantIdentifyingCode_iff φ S).mpr hS
  have h00 : ((0 : Fin 2), (0 : ℤ)) ∉ S' := by
    rintro ⟨y, hy, hyeq⟩
    have : y = x := φ.injective (hyeq.trans hφ_x.symm)
    exact hx (this ▸ hy)
  have hφ_R6 : ∀ u : Fin 2 × ℤ, (ladderR6 u).image φ = ladderR6 (φ u) := fun u ↦ by
    ext ⟨c, j⟩
    simp only [Finset.mem_image, mem_ladderR6]
    constructor
    · rintro ⟨⟨c', j'⟩, ⟨h1, h2⟩, hEq⟩
      have hj : j' - x.2 = j := (Prod.mk.inj hEq).2
      change u.2 - x.2 - 1 ≤ j ∧ j ≤ u.2 - x.2 + 1
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(flip c, j + x.2), ⟨?_, ?_⟩, ?_⟩
      · change u.2 - 1 ≤ j + x.2; change u.2 - x.2 - 1 ≤ j at h1; omega
      · change j + x.2 ≤ u.2 + 1; change j ≤ u.2 - x.2 + 1 at h2; omega
      · exact Prod.ext (hflip_inv c) (by change j + x.2 - x.2 = j; ring)
  -- Transfer sum from x to (0, 0) via φ
  have hsum_eq :
      ∑ v ∈ (ladderR6 x).filter (· ∈ S),
        (1 : ℝ) / (((ladderR6 v).filter (· ∉ S)).card : ℝ) =
      ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ S'),
        (1 : ℝ) / (((ladderR6 v).filter (· ∉ S')).card : ℝ) := by
    rw [← hφ_x, ← hφ_R6 x]
    have hfilt : ((ladderR6 x).image φ).filter (· ∈ S') =
        ((ladderR6 x).filter (· ∈ S)).image φ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, S']
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, ⟨u', hu', heq⟩⟩
        exact ⟨u, ⟨hu, (φ.injective heq) ▸ hu'⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huS⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, ⟨u, huS, rfl⟩⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ φ.injective h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 2
    rw [← hφ_R6 v]
    have hfilt_v : ((ladderR6 v).image φ).filter (· ∉ S') =
        ((ladderR6 v).filter (· ∉ S)).image φ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, S']
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu, fun huS ↦ hnot ⟨u, huS, rfl⟩⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hunot⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ hunot ((φ.injective heq) ▸ hu')⟩
    rw [hfilt_v, Finset.card_image_of_injective _ φ.injective]
  rw [hsum_eq]
  -- Now prove the bound at (0, 0) ∉ S' following the exact 3-case analysis of Theorem 8!
  -- Helper: reflection across column 0 preserves S' and R6((0,0))!
  have hcore : ∀ (A : Set (Fin 2 × ℤ)), IsRedundantIdentifyingCode infLadder A →
      ((0 : Fin 2), (0 : ℤ)) ∉ A →
      (2 : ℝ) ≤ ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ A),
        (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) := by
    intro A hA hA0
    -- Useful helper: bounding |(ladderR6 v).filter (· ∉ A)| ≤ k gives contribution ≥ 1 / k!
    have hcontrib_ge : ∀ v : Fin 2 × ℤ, v ∈ ladderR6 (0, 0) → v ∈ A →
        ∀ k : ℕ, 1 ≤ k → ((ladderR6 v).filter (· ∉ A)).card ≤ k →
        (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) := by
      intro v hvR hvA k hk hle
      have hpos : 0 < ((ladderR6 v).filter (· ∉ A)).card :=
        Finset.card_pos.mpr ⟨(0, 0), Finset.mem_filter.mpr ⟨mem_ladderR6_comm.mp hvR, hA0⟩⟩
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
    -- Helper: if 4 distinct elements of ladderR6 (c, i) are in A, then |(ladderR6 (c, i)).filter (·
    -- ∉ A)| ≤ 2!
    have hcard_R6 : ∀ u : Fin 2 × ℤ, (ladderR6 u).card = 6 := fun u ↦ by
      simp [ladderR6, Int.card_Icc]; omega
    have hle_two : ∀ (u : Fin 2 × ℤ) (a b c d : Fin 2 × ℤ),
        a ∈ ladderR6 u → b ∈ ladderR6 u → c ∈ ladderR6 u → d ∈ ladderR6 u →
        a ∈ A → b ∈ A → c ∈ A → d ∈ A →
        ({a, b, c, d} : Finset (Fin 2 × ℤ)).card = 4 →
        ((ladderR6 u).filter (· ∉ A)).card ≤ 2 := by
      intro u a b c d ha hb hc hd haA hbA hcA hdA h4
      have hsub : ({a, b, c, d} : Finset (Fin 2 × ℤ)) ⊆ (ladderR6 u).filter (· ∈ A) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have hge4 : 4 ≤ ((ladderR6 u).filter (· ∈ A)).card := h4 ▸ Finset.card_le_card hsub
      have hsum := Finset.card_filter_add_card_filter_not (s := ladderR6 u) (p := (· ∈ A))
      rw [hcard_R6 u] at hsum
      omega
    have hle_one : ∀ (u : Fin 2 × ℤ) (a b c d e : Fin 2 × ℤ),
        a ∈ ladderR6 u → b ∈ ladderR6 u → c ∈ ladderR6 u → d ∈ ladderR6 u → e ∈ ladderR6 u →
        a ∈ A → b ∈ A → c ∈ A → d ∈ A → e ∈ A →
        ({a, b, c, d, e} : Finset (Fin 2 × ℤ)).card = 5 →
        ((ladderR6 u).filter (· ∉ A)).card ≤ 1 := by
      intro u a b c d e ha hb hc hd he haA hbA hcA hdA heA h5
      have hsub : ({a, b, c, d, e} : Finset (Fin 2 × ℤ)) ⊆ (ladderR6 u).filter (· ∈ A) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have hge5 : 5 ≤ ((ladderR6 u).filter (· ∈ A)).card := h5 ▸ Finset.card_le_card hsub
      have hsum := Finset.card_filter_add_card_filter_not (s := ladderR6 u) (p := (· ∈ A))
      rw [hcard_R6 u] at hsum
      omega
    -- Helper: 2-domination on a vertex with 2 non-detector closed neighbors forces the other 2!
    have hforce_dom : ∀ (b : Fin 2) (i : ℤ) (p q r s : Fin 2 × ℤ),
        closedNeighborSet infLadder (b, i) = {p, q, r, s} → p ∉ A → q ∉ A →
        r ∈ A ∧ s ∈ A := by
      intro b i p q r s hcl hp hq
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isAtLeastKDominated_two_iff.mp (hA.two_le_dom (b, i))
      have h1 : w₁ = r ∨ w₁ = s := by
        have hm : w₁ ∈ ({p, q, r, s} : Set _) := hcl ▸ hw₁.1
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd hw₁.2 hp
        · exact absurd hw₁.2 hq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h2 : w₂ = r ∨ w₂ = s := by
        have hm : w₂ ∈ ({p, q, r, s} : Set _) := hcl ▸ hw₂.1
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd hw₂.2 hp
        · exact absurd hw₂.2 hq
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨hw₁.2, hw₂.2⟩
      · exact ⟨hw₂.2, hw₁.2⟩
      · exact absurd rfl hw12
    -- Helper: closed neighborhood of (b, i) in infLadder
    have hcl_0 : ∀ i : ℤ, closedNeighborSet infLadder (0, i) =
        {(0, i), (1, i), (0, i - 1), (0, i + 1)} := fun i ↦ by
      ext ⟨c, j⟩
      simp only [mem_closedNeighborSet, infLadder_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      fin_cases c <;> simp <;> omega
    have hcl_1 : ∀ i : ℤ, closedNeighborSet infLadder (1, i) =
        {(1, i), (0, i), (1, i - 1), (1, i + 1)} := fun i ↦ by
      ext ⟨c, j⟩
      simp only [mem_closedNeighborSet, infLadder_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      fin_cases c <;> simp <;> omega
    -- Helper: 2-distinguishing adjacent (u, v) whose symmDiff ∩ A is contained in {p, q} forces p,
    -- q ∈ A!
    have hforce_dist : ∀ (u v p q : Fin 2 × ℤ), u ≠ v →
        identifyingSet infLadder A u ∆ identifyingSet infLadder A v ⊆ {p, q} →
        p ∈ A ∧ q ∈ A := by
      intro u v p q huv hsub
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isKDistinguished_two_iff.mp (hA.two_distinguished huv)
      have hw1A : w₁ ∈ A := by
        rcases hw₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.2
      have hw2A : w₂ ∈ A := by
        rcases hw₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.2
      have h1 : w₁ = p ∨ w₁ = q := hsub hw₁
      have h2 : w₂ = p ∨ w₂ = q := hsub hw₂
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨hw1A, hw2A⟩
      · exact ⟨hw2A, hw1A⟩
      · exact absurd rfl hw12
    -- Helper: if 4 distinct detectors in ladderR6 (0, 0) each have ≤ 2 non-detectors in R6, sum ≥
    -- 2!
    have hfour_half : ∀ a b c d : Fin 2 × ℤ,
        a ∈ ladderR6 (0, 0) → b ∈ ladderR6 (0, 0) → c ∈ ladderR6 (0, 0) → d ∈ ladderR6 (0, 0) →
        a ∈ A → b ∈ A → c ∈ A → d ∈ A →
        ({a, b, c, d} : Finset (Fin 2 × ℤ)).card = 4 →
        ((ladderR6 a).filter (· ∉ A)).card ≤ 2 →
        ((ladderR6 b).filter (· ∉ A)).card ≤ 2 →
        ((ladderR6 c).filter (· ∉ A)).card ≤ 2 →
        ((ladderR6 d).filter (· ∉ A)).card ≤ 2 →
        (2 : ℝ) ≤ ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ A),
          (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) := by
      intro a b c d ha hb hc hd haA hbA hcA hdA h4 ha2 hb2 hc2 hd2
      have hsub : ({a, b, c, d} : Finset _) ⊆ (ladderR6 (0, 0)).filter (· ∈ A) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have hle_sum : ∑ v ∈ ({a, b, c, d} : Finset _),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) ≤
          ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ A),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
      have hge2 : (2 : ℝ) ≤ ∑ v ∈ ({a, b, c, d} : Finset _),
          (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) := by
        have h1 : (2 : ℝ) = ∑ _v ∈ ({a, b, c, d} : Finset _), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, h4]; norm_num
        rw [h1]
        refine Finset.sum_le_sum fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hza | hzb | hzc | hzd
        · rw [hza]; simpa using hcontrib_ge a ha haA 2 (by omega) ha2
        · rw [hzb]; simpa using hcontrib_ge b hb hbA 2 (by omega) hb2
        · rw [hzc]; simpa using hcontrib_ge c hc hcA 2 (by omega) hc2
        · rw [hzd]; simpa using hcontrib_ge d hd hdA 2 (by omega) hd2
      exact hge2.trans hle_sum
    -- Now the 3 cases from Theorem 8 (`paper.md:219–220`)!
    by_cases hy0 : ((1 : Fin 2), (0 : ℤ)) ∉ A
    · -- Case 1: y₀ ∉ A ⇒ x_{-1}, x₁, y_{-1}, y₁ ∈ A (2-dom) and x_{±2}, y_{±2} ∈ A (2-dist)
      obtain ⟨hx_m1, hx_1⟩ :=
        hforce_dom 0 0 (0, 0) (1, 0) (0, -1) (0, 1) (by simpa using hcl_0 0) hA0 hy0
      obtain ⟨hy_m1, hy_1⟩ :=
        hforce_dom 1 0 (1, 0) (0, 0) (1, -1) (1, 1) (by simpa using hcl_1 0) hy0 hA0
      have hdist_r : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
          ((0 : Fin 2), 2 * sgn) ∈ A ∧ ((1 : Fin 2), 2 * sgn) ∈ A := fun sgn hsgn ↦ by
        refine hforce_dist (0, sgn) (1, sgn) (0, 2 * sgn) (1, 2 * sgn) (by simp) fun z hz ↦ ?_
        rw [identifyingSet_symmDiff_eq] at hz
        rcases hz with ⟨h1 | h2, hzA⟩
        · have hm : z ∈ ({(0, sgn), (1, sgn), (0, sgn - 1), (0, sgn + 1)} : Set (Fin 2 × ℤ)) :=
            (hcl_0 sgn) ▸ h1.1
          rcases hm with rfl | rfl | rfl | rfl
          · exact False.elim (h1.2 (Or.inr (infLadder_adj.mpr (Or.inl ⟨by simp, rfl⟩))))
          · exact False.elim (h1.2 (Or.inl rfl))
          · rcases hsgn with rfl | rfl
            · exact absurd hzA (by simpa using hA0)
            · exact Or.inl rfl
          · rcases hsgn with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hzA (by simpa using hA0)
        · have hm : z ∈ ({(1, sgn), (0, sgn), (1, sgn - 1), (1, sgn + 1)} : Set (Fin 2 × ℤ)) :=
            (hcl_1 sgn) ▸ h2.1
          rcases hm with rfl | rfl | rfl | rfl
          · exact False.elim (h2.2 (Or.inr (infLadder_adj.mpr (Or.inl ⟨by simp, rfl⟩))))
          · exact False.elim (h2.2 (Or.inl rfl))
          · rcases hsgn with rfl | rfl
            · exact absurd hzA (by simpa using hy0)
            · exact Or.inr rfl
          · rcases hsgn with rfl | rfl
            · exact Or.inr rfl
            · exact absurd hzA (by simpa using hy0)
      obtain ⟨hx2, hy2⟩ := hdist_r 1 (Or.inl rfl)
      obtain ⟨hxm2, hym2⟩ := hdist_r (-1) (Or.inr rfl)
      exact hfour_half (0, -1) (1, -1) (0, 1) (1, 1)
        (by simp) (by simp) (by simp) (by simp) hx_m1 hy_m1 hx_1 hy_1 (by decide)
        (hle_two _ (0, -2) (1, -2) (0, -1) (1, -1) (by simp) (by simp) (by simp) (by simp)
          hxm2 hym2 hx_m1 hy_m1 (by decide))
        (hle_two _ (0, -2) (1, -2) (0, -1) (1, -1) (by simp) (by simp) (by simp) (by simp)
          hxm2 hym2 hx_m1 hy_m1 (by decide))
        (hle_two _ (0, 1) (1, 1) (0, 2) (1, 2) (by simp) (by simp) (by simp) (by simp)
          hx_1 hy_1 hx2 hy2 (by decide))
        (hle_two _ (0, 1) (1, 1) (0, 2) (1, 2) (by simp) (by simp) (by simp) (by simp)
          hx_1 hy_1 hx2 hy2 (by decide))
    · push Not at hy0
      -- Helper for Case 2 (applied directly if y₁ ∉ A, or after horizontal flip if y_{-1} ∉ A!)
      have hcase2 : ∀ (B : Set (Fin 2 × ℤ)), IsRedundantIdentifyingCode infLadder B →
          ((0 : Fin 2), (0 : ℤ)) ∉ B → ((1 : Fin 2), (0 : ℤ)) ∈ B → ((1 : Fin 2), (1 : ℤ)) ∉ B →
          (2 : ℝ) ≤ ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ B),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ) := by
        intro B hB hB0 hBy0 hBy1
        have hdom_B : ∀ (b : Fin 2) (i : ℤ) (p q r s : Fin 2 × ℤ),
            closedNeighborSet infLadder (b, i) = {p, q, r, s} → p ∉ B → q ∉ B →
            r ∈ B ∧ s ∈ B := by
          intro b i p q r s hcl hp hq
          obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isAtLeastKDominated_two_iff.mp (hB.two_le_dom (b, i))
          have h1 : w₁ = r ∨ w₁ = s := by
            rcases (hcl ▸ hw₁.1 : w₁ ∈ ({p, q, r, s} : Set _)) with rfl | rfl | rfl | rfl
            · exact absurd hw₁.2 hp
            · exact absurd hw₁.2 hq
            · exact Or.inl rfl
            · exact Or.inr rfl
          have h2 : w₂ = r ∨ w₂ = s := by
            rcases (hcl ▸ hw₂.1 : w₂ ∈ ({p, q, r, s} : Set _)) with rfl | rfl | rfl | rfl
            · exact absurd hw₂.2 hp
            · exact absurd hw₂.2 hq
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hw12
          · exact ⟨hw₁.2, hw₂.2⟩
          · exact ⟨hw₂.2, hw₁.2⟩
          · exact absurd rfl hw12
        have hdist_B : ∀ (u v p q : Fin 2 × ℤ), u ≠ v →
            identifyingSet infLadder B u ∆ identifyingSet infLadder B v ⊆ {p, q} →
            p ∈ B ∧ q ∈ B := by
          intro u v p q huv hsub
          obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isKDistinguished_two_iff.mp (hB.two_distinguished huv)
          have hw1B : w₁ ∈ B := by rcases hw₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.2
          have hw2B : w₂ ∈ B := by rcases hw₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.2
          rcases hsub hw₁ with rfl | rfl <;> rcases hsub hw₂ with rfl | rfl
          · exact absurd rfl hw12
          · exact ⟨hw1B, hw2B⟩
          · exact ⟨hw2B, hw1B⟩
          · exact absurd rfl hw12
        -- 2-dom of (0, 1) forces (0, 1) and (0, 2); 2-dom of (1, 0) forces (1, -1)
        obtain ⟨hx1, hx2⟩ := hdom_B 0 1 (0, 0) (1, 1) (0, 1) (0, 2) (by
          rw [hcl_0 1]; ext z; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto) hB0 hBy1
        obtain ⟨_, hym1⟩ := hdom_B 1 0 (0, 0) (1, 1) (1, 0) (1, -1) (by
          rw [hcl_1 0]; ext z; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto) hB0 hBy1
        -- 2-dist of (0, 1) and (0, 2) forces (1, 2) and (0, 3)
        obtain ⟨hy2, _⟩ := hdist_B (0, 1) (0, 2) (1, 2) (0, 3) (by decide) fun z hz ↦ by
          rw [identifyingSet_symmDiff_eq] at hz
          rcases hz with ⟨h1 | h2, hzB⟩
          · have hm : z ∈ ({(0, 1), (1, 1), (0, 0), (0, 2)} : Set (Fin 2 × ℤ)) :=
              (hcl_0 1) ▸ h1.1
            rcases hm with rfl | rfl | rfl | rfl
            · exact False.elim (h1.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
            · exact absurd hzB hBy1
            · exact absurd hzB hB0
            · exact False.elim (h1.2 (Or.inl rfl))
          · have hm : z ∈ ({(0, 2), (1, 2), (0, 1), (0, 3)} : Set (Fin 2 × ℤ)) :=
              (hcl_0 2) ▸ h2.1
            rcases hm with rfl | rfl | rfl | rfl
            · exact False.elim (h2.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
            · exact Or.inl rfl
            · exact False.elim (h2.2 (Or.inl rfl))
            · exact Or.inr rfl
        -- 2-dist of (1, 0) and (1, -1) forces (0, -1) and (1, -2)
        obtain ⟨hxm1, hym2⟩ := hdist_B (1, 0) (1, -1) (0, -1) (1, -2) (by decide) fun z hz ↦ by
          rw [identifyingSet_symmDiff_eq] at hz
          rcases hz with ⟨h1 | h2, hzB⟩
          · have hm : z ∈ ({(1, 0), (0, 0), (1, -1), (1, 1)} : Set (Fin 2 × ℤ)) :=
              (hcl_1 0) ▸ h1.1
            rcases hm with rfl | rfl | rfl | rfl
            · exact False.elim (h1.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
            · exact absurd hzB hB0
            · exact False.elim (h1.2 (Or.inl rfl))
            · exact absurd hzB hBy1
          · have hm : z ∈ ({(1, -1), (0, -1), (1, -2), (1, 0)} : Set (Fin 2 × ℤ)) :=
              (hcl_1 (-1)) ▸ h2.1
            rcases hm with rfl | rfl | rfl | rfl
            · exact False.elim (h2.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h2.2 (Or.inl rfl))
        -- Now {x₁, y₀, x_{-1}, y_{-1}} ⊆ R6(0,0) ∩ B each have ≥ 4 detectors in their R6!
        have hle2_B : ∀ (u a b c d : Fin 2 × ℤ),
            a ∈ ladderR6 u → b ∈ ladderR6 u → c ∈ ladderR6 u → d ∈ ladderR6 u →
            a ∈ B → b ∈ B → c ∈ B → d ∈ B →
            ({a, b, c, d} : Finset (Fin 2 × ℤ)).card = 4 →
            ((ladderR6 u).filter (· ∉ B)).card ≤ 2 := by
          intro u a b c d ha hb hc hd haB hbB hcB hdB h4
          have hsub : ({a, b, c, d} : Finset _) ⊆ (ladderR6 u).filter (· ∈ B) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          have hge4 : 4 ≤ ((ladderR6 u).filter (· ∈ B)).card := h4 ▸ Finset.card_le_card hsub
          have hsum := Finset.card_filter_add_card_filter_not (s := ladderR6 u) (p :=
            (· ∈ B))
          rw [hcard_R6 u] at hsum
          omega
        have hsub4 : ({(0, 1), (1, 0), (0, -1), (1, -1)} : Finset (Fin 2 × ℤ)) ⊆
            (ladderR6 (0, 0)).filter (· ∈ B) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
        have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub4
          (f := fun v ↦ (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ))
          fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
        have hge2 : (2 : ℝ) ≤ ∑ v ∈ ({(0, 1), (1, 0), (0, -1), (1, -1)} : Finset (Fin 2 × ℤ)),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ) := by
          have h1 : (2 : ℝ) = ∑ _v ∈ ({(0, 1), (1, 0), (0, -1), (1, -1)} : Finset (Fin 2 × ℤ)),
              (1 / 2 : ℝ) := by
            rw [Finset.sum_const, show ({(0, 1), (1, 0), (0, -1), (1, -1)} :
              Finset (Fin 2 × ℤ)).card = 4 by decide]; norm_num
          rw [h1]
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hpos : ∀ v ∈ ladderR6 (0, 0), 0 < ((ladderR6 v).filter (· ∉ B)).card := fun v hv ↦
            Finset.card_pos.mpr ⟨(0, 0), Finset.mem_filter.mpr ⟨mem_ladderR6_comm.mp hv, hB0⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · have h2 := hle2_B (0, 1) (1, 0) (0, 1) (0, 2) (1, 2)
              (by simp) (by simp) (by simp) (by simp) hBy0 hx1 hx2 hy2 (by decide)
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos _ (by simp)))
              (by exact_mod_cast h2)
          · have h2 := hle2_B (1, 0) (0, 1) (1, 0) (0, -1) (1, -1)
              (by simp) (by simp) (by simp) (by simp) hx1 hBy0 hxm1 hym1 (by decide)
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos _ (by simp)))
              (by exact_mod_cast h2)
          · have h2 := hle2_B (0, -1) (1, -2) (0, -1) (1, -1) (1, 0)
              (by simp) (by simp) (by simp) (by simp) hym2 hxm1 hym1 hBy0 (by decide)
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos _ (by simp)))
              (by exact_mod_cast h2)
          · have h2 := hle2_B (1, -1) (1, -2) (0, -1) (1, -1) (1, 0)
              (by simp) (by simp) (by simp) (by simp) hym2 hxm1 hym1 hBy0 (by decide)
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos _ (by simp)))
              (by exact_mod_cast h2)
        exact hge2.trans hle_sum
      -- Horizontal reflection automorphism `(b, j) ↦ (b, -j)` for symmetry
      let refl : infLadder ≃g infLadder :=
        { toFun := fun ⟨c, j⟩ ↦ (c, -j)
          invFun := fun ⟨c, j⟩ ↦ (c, -j)
          left_inv := fun ⟨c, j⟩ ↦ by simp
          right_inv := fun ⟨c, j⟩ ↦ by simp
          map_rel_iff' := by
            intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩
            simp only [Equiv.coe_fn_mk, infLadder_adj]
            have h1 : -j₁ = -j₂ ↔ j₁ = j₂ := by omega
            have h2 : |-j₁ - -j₂| = |j₁ - j₂| := by
              rw [show -j₁ - -j₂ = -(j₁ - j₂) by ring, abs_neg]
            rw [h1, h2] }
      have hrefl_sum :
          ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ A),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ A)).card : ℝ) =
          ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ refl '' A),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ refl '' A)).card : ℝ) := by
        have hR6_img : ∀ u : Fin 2 × ℤ, (ladderR6 u).image refl = ladderR6 (refl u) := fun u ↦ by
          ext ⟨c, j⟩
          simp only [Finset.mem_image, mem_ladderR6]
          constructor
          · rintro ⟨⟨c', j'⟩, ⟨h1, h2⟩, hEq⟩
            have hj : -j' = j := (Prod.mk.inj hEq).2
            change -u.2 - 1 ≤ j ∧ j ≤ -u.2 + 1
            omega
          · rintro ⟨h1, h2⟩
            change -u.2 - 1 ≤ j at h1
            change j ≤ -u.2 + 1 at h2
            exact ⟨(c, -j), ⟨by omega, by omega⟩, Prod.ext rfl (by change -(-j) = j; ring)⟩
        have h0_eq : refl (0, 0) = (0, 0) := by simp [refl]
        have hfilt : (ladderR6 (0, 0)).filter (· ∈ refl '' A) =
            ((ladderR6 (0, 0)).filter (· ∈ A)).image refl := by
          conv_lhs => rw [← h0_eq, ← hR6_img (0, 0)]
          ext w
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, ⟨u', hu', heq⟩⟩
            exact ⟨u, ⟨hu, (refl.injective heq) ▸ hu'⟩, rfl⟩
          · rintro ⟨u, ⟨hu, huA⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, ⟨u, huA, rfl⟩⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ refl.injective h)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 2
        rw [← hR6_img v]
        have hfilt_v : ((ladderR6 v).image refl).filter (· ∉ refl '' A) =
            ((ladderR6 v).filter (· ∉ A)).image refl := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
            exact ⟨u, ⟨hu, fun huA ↦ hnot ⟨u, huA, rfl⟩⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hunot⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ hunot ((refl.injective heq) ▸ hu')⟩
        rw [hfilt_v, Finset.card_image_of_injective _ refl.injective]
      by_cases hy1 : ((1 : Fin 2), (1 : ℤ)) ∉ A
      · exact hcase2 A hA hA0 hy0 hy1
      · push Not at hy1
        by_cases hym1 : ((1 : Fin 2), (-1 : ℤ)) ∉ A
        · rw [hrefl_sum]
          refine hcase2 (refl '' A) ((iso_isRedundantIdentifyingCode_iff refl A).mpr hA)
            (by rintro ⟨u, hu, heq⟩; have : u = (0, 0) := refl.injective (by simpa [refl] using heq)
                exact hA0 (this ▸ hu))
            ⟨(1, 0), hy0, by simp [refl]⟩
            (by rintro ⟨u, hu, heq⟩
                have : u = (1, -1) := refl.injective (by simpa [refl] using heq)
                exact hym1 (this ▸ hu))
        · push Not at hym1
          -- Case 3: y_{-1}, y₀, y₁ ∈ A! By 2-dom of (0,0), x₁ ∈ A or x_{-1} ∈ A; WLOG x₁ ∈ A!
          have hcase3 : ∀ (B : Set (Fin 2 × ℤ)), IsRedundantIdentifyingCode infLadder B →
              ((0 : Fin 2), (0 : ℤ)) ∉ B → ((1 : Fin 2), (-1 : ℤ)) ∈ B →
              ((1 : Fin 2), (0 : ℤ)) ∈ B → ((1 : Fin 2), (1 : ℤ)) ∈ B →
              ((0 : Fin 2), (1 : ℤ)) ∈ B →
              (2 : ℝ) ≤ ∑ v ∈ (ladderR6 (0, 0)).filter (· ∈ B),
                (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ) := by
            intro B hB hB0 hBym1 hBy0 hBy1 hBx1
            -- Step 3.1: At least one of (0, 2), (1, 2) is in B (else (0, 1) and (1, 1) only differ
            -- by (1, 0)!)
            have hcol2 : ((0 : Fin 2), (2 : ℤ)) ∈ B ∨ ((1 : Fin 2), (2 : ℤ)) ∈ B := by
              by_contra hboth
              push Not at hboth
              obtain ⟨hx2_not, hy2_not⟩ := hboth
              obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
                isKDistinguished_two_iff.mp (hB.two_distinguished (by decide : ((0 : Fin 2),
                  (1 : ℤ)) ≠ (1, 1)))
              have honly : ∀ z : Fin 2 × ℤ,
                  z ∈ identifyingSet infLadder B (0, 1) ∆ identifyingSet infLadder B (1, 1) →
                  z = (1, 0) := by
                intro z hz
                rw [identifyingSet_symmDiff_eq] at hz
                rcases hz with ⟨h1 | h2, hzB⟩
                · have hm : z ∈ ({(0, 1), (1, 1), (0, 0), (0, 2)} : Set (Fin 2 × ℤ)) :=
                    (hcl_0 1) ▸ h1.1
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact False.elim (h1.2 (Or.inr (infLadder_adj.mpr (Or.inl ⟨by simp, rfl⟩))))
                  · exact False.elim (h1.2 (Or.inl rfl))
                  · exact absurd hzB hB0
                  · exact absurd hzB hx2_not
                · have hm : z ∈ ({(1, 1), (0, 1), (1, 0), (1, 2)} : Set (Fin 2 × ℤ)) :=
                    (hcl_1 1) ▸ h2.1
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact False.elim (h2.2 (Or.inr (infLadder_adj.mpr (Or.inl ⟨by simp, rfl⟩))))
                  · exact False.elim (h2.2 (Or.inl rfl))
                  · rfl
                  · exact absurd hzB hy2_not
              exact hw12 ((honly w₁ hw₁).trans (honly w₂ hw₂).symm)
            have hle2_B : ∀ (u a b c d : Fin 2 × ℤ),
                a ∈ ladderR6 u → b ∈ ladderR6 u → c ∈ ladderR6 u → d ∈ ladderR6 u →
                a ∈ B → b ∈ B → c ∈ B → d ∈ B →
                ({a, b, c, d} : Finset (Fin 2 × ℤ)).card = 4 →
                ((ladderR6 u).filter (· ∉ B)).card ≤ 2 := by
              intro u a b c d ha hb hc hd haB hbB hcB hdB h4
              have hsub : ({a, b, c, d} : Finset _) ⊆ (ladderR6 u).filter (· ∈ B) := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;>
                  exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
              have hge4 : 4 ≤ ((ladderR6 u).filter (· ∈ B)).card := h4 ▸ Finset.card_le_card hsub
              have hsum := Finset.card_filter_add_card_filter_not (s := ladderR6 u) (p :=
                (· ∈ B))
              rw [hcard_R6 u] at hsum
              omega
            have hR6_x1 : ((ladderR6 (0, 1)).filter (· ∉ B)).card ≤ 2 := by
              rcases hcol2 with h | h
              · exact hle2_B (0, 1) (1, 0) (0, 1) (1, 1) (0, 2)
                  (by simp) (by simp) (by simp) (by simp) hBy0 hBx1 hBy1 h (by decide)
              · exact hle2_B (0, 1) (1, 0) (0, 1) (1, 1) (1, 2)
                  (by simp) (by simp) (by simp) (by simp) hBy0 hBx1 hBy1 h (by decide)
            have hR6_y1 : ((ladderR6 (1, 1)).filter (· ∉ B)).card ≤ 2 := by
              rcases hcol2 with h | h
              · exact hle2_B (1, 1) (1, 0) (0, 1) (1, 1) (0, 2)
                  (by simp) (by simp) (by simp) (by simp) hBy0 hBx1 hBy1 h (by decide)
              · exact hle2_B (1, 1) (1, 0) (0, 1) (1, 1) (1, 2)
                  (by simp) (by simp) (by simp) (by simp) hBy0 hBx1 hBy1 h (by decide)
            have hpos_B : ∀ v ∈ ladderR6 (0, 0), 0 < ((ladderR6 v).filter (· ∉ B)).card :=
              fun v hv ↦ Finset.card_pos.mpr ⟨(0, 0), Finset.mem_filter.mpr
                ⟨mem_ladderR6_comm.mp hv, hB0⟩⟩
            by_cases hxm1 : ((0 : Fin 2), (-1 : ℤ)) ∈ B
            · -- Subcase 3a: x_{-1} ∈ B ⇒ y₀ has only (0,0) outside B in R6(y₀), contributing 1.
              have hR6_y0 : ((ladderR6 (1, 0)).filter (· ∉ B)).card ≤ 1 := by
                have hsub : ({(0, -1), (1, -1), (1, 0), (0, 1), (1, 1)} : Finset (Fin 2 × ℤ)) ⊆
                    (ladderR6 (1, 0)).filter (· ∈ B) := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
                    exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
                have hge5 : 5 ≤ ((ladderR6 (1, 0)).filter (· ∈ B)).card :=
                  (by decide : ({(0, -1), (1, -1), (1, 0), (0, 1), (1, 1)} :
                    Finset (Fin 2 × ℤ)).card = 5) ▸ Finset.card_le_card hsub
                have hsum := Finset.card_filter_add_card_filter_not (s := ladderR6 (1, 0))
                  (p := (· ∈ B))
                rw [hcard_R6 (1, 0)] at hsum
                omega
              have hsub3 : ({(0, 1), (1, 1), (1, 0)} : Finset (Fin 2 × ℤ)) ⊆
                  (ladderR6 (0, 0)).filter (· ∈ B) := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;>
                  exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
              have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub3
                (f := fun v ↦ (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ))
                fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
              have hc1 : (1 / 2 : ℝ) ≤ (1 : ℝ) / (((ladderR6 (0, 1)).filter (· ∉ B)).card : ℝ) :=
                one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                  (by exact_mod_cast hR6_x1)
              have hc2 : (1 / 2 : ℝ) ≤ (1 : ℝ) / (((ladderR6 (1, 1)).filter (· ∉ B)).card : ℝ) :=
                one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                  (by exact_mod_cast hR6_y1)
              have hc3 : (1 : ℝ) ≤ (1 : ℝ) / (((ladderR6 (1, 0)).filter (· ∉ B)).card : ℝ) := by
                have h := one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B (1, 0) (by simp)))
                  (by exact_mod_cast hR6_y0 : (((ladderR6 (1, 0)).filter (· ∉ B)).card : ℝ) ≤ 1)
                simpa using h
              have hsum3 : ∑ v ∈ ({(0, 1), (1, 1), (1, 0)} : Finset (Fin 2 × ℤ)),
                  (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ) =
                  (1 : ℝ) / (((ladderR6 (0, 1)).filter (· ∉ B)).card : ℝ) +
                  (1 : ℝ) / (((ladderR6 (1, 1)).filter (· ∉ B)).card : ℝ) +
                  (1 : ℝ) / (((ladderR6 (1, 0)).filter (· ∉ B)).card : ℝ) := by
                rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                  Finset.sum_singleton, add_assoc]
              linarith
            · -- Subcase 3b: x_{-1} ∉ B forces x_{-2} ∈ B (2-dom) and y_{-2} ∈ B (2-dist).
              have hxm2 : ((0 : Fin 2), (-2 : ℤ)) ∈ B := by
                obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
                  isAtLeastKDominated_two_iff.mp (hB.two_le_dom (0, -1))
                have hopt : ∀ w ∈ identifyingSet infLadder B (0, -1),
                    w = (1, -1) ∨ w = (0, -2) := fun w hw ↦ by
                  have hm : w ∈ ({(0, -1), (1, -1), (0, -2), (0, 0)} : Set (Fin 2 × ℤ)) :=
                    (hcl_0 (-1)) ▸ hw.1
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact absurd hw.2 hxm1
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd hw.2 hB0
                rcases hopt w₁ hw₁ with rfl | rfl <;> rcases hopt w₂ hw₂ with rfl | rfl
                · exact absurd rfl hw12
                · exact hw₂.2
                · exact hw₁.2
                · exact absurd rfl hw12
              have hym2 : ((1 : Fin 2), (-2 : ℤ)) ∈ B := by
                obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
                  isKDistinguished_two_iff.mp (hB.two_distinguished
                    (by decide : ((1 : Fin 2), (-1 : ℤ)) ≠ (1, 0)))
                have hopt : ∀ w ∈ identifyingSet infLadder B (1, -1) ∆
                    identifyingSet infLadder B (1, 0), w = (1, -2) ∨ w = (1, 1) := fun w hw ↦ by
                  rw [identifyingSet_symmDiff_eq] at hw
                  rcases hw with ⟨h1 | h2, hwB⟩
                  · have hm : w ∈ ({(1, -1), (0, -1), (1, -2), (1, 0)} : Set (Fin 2 × ℤ)) :=
                      (hcl_1 (-1)) ▸ h1.1
                    rcases hm with rfl | rfl | rfl | rfl
                    · exact False.elim
                        (h1.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
                    · exact absurd hwB hxm1
                    · exact Or.inl rfl
                    · exact False.elim (h1.2 (Or.inl rfl))
                  · have hm : w ∈ ({(1, 0), (0, 0), (1, -1), (1, 1)} : Set (Fin 2 × ℤ)) :=
                      (hcl_1 0) ▸ h2.1
                    rcases hm with rfl | rfl | rfl | rfl
                    · exact False.elim
                        (h2.2 (Or.inr (infLadder_adj.mpr (Or.inr ⟨rfl, by norm_num⟩))))
                    · exact absurd hwB hB0
                    · exact False.elim (h2.2 (Or.inl rfl))
                    · exact Or.inr rfl
                rcases hopt w₁ hw₁ with rfl | rfl <;> rcases hopt w₂ hw₂ with rfl | rfl
                · exact absurd rfl hw12
                · rcases hw₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
                · rcases hw₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
                · exact absurd rfl hw12
              have hR6_y0 : ((ladderR6 (1, 0)).filter (· ∉ B)).card ≤ 2 :=
                hle2_B (1, 0) (1, -1) (1, 0) (0, 1) (1, 1)
                  (by simp) (by simp) (by simp) (by simp) hBym1 hBy0 hBx1 hBy1 (by decide)
              have hR6_ym1 : ((ladderR6 (1, -1)).filter (· ∉ B)).card ≤ 2 :=
                hle2_B (1, -1) (0, -2) (1, -2) (1, -1) (1, 0)
                  (by simp) (by simp) (by simp) (by simp) hxm2 hym2 hBym1 hBy0 (by decide)
              have hsub4 : ({(0, 1), (1, 1), (1, 0), (1, -1)} : Finset (Fin 2 × ℤ)) ⊆
                  (ladderR6 (0, 0)).filter (· ∈ B) := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;>
                  exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
              have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub4
                (f := fun v ↦ (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ))
                fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
              have hge2 : (2 : ℝ) ≤ ∑ v ∈ ({(0, 1), (1, 1), (1, 0), (1, -1)} : Finset (Fin 2 × ℤ)),
                  (1 : ℝ) / (((ladderR6 v).filter (· ∉ B)).card : ℝ) := by
                have h1 : (2 : ℝ) = ∑ _v ∈ ({(0, 1), (1, 1), (1, 0), (1, -1)} : Finset (Fin 2 × ℤ)),
                    (1 / 2 : ℝ) := by
                  rw [Finset.sum_const, show ({(0, 1), (1, 1), (1, 0), (1, -1)} :
                    Finset (Fin 2 × ℤ)).card = 4 by decide]; norm_num
                rw [h1]
                refine Finset.sum_le_sum fun z hz ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                    (by exact_mod_cast hR6_x1)
                · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                    (by exact_mod_cast hR6_y1)
                · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                    (by exact_mod_cast hR6_y0)
                · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos_B _ (by simp)))
                    (by exact_mod_cast hR6_ym1)
              exact hge2.trans hle_sum
          by_cases hx1 : ((0 : Fin 2), (1 : ℤ)) ∈ A
          · exact hcase3 A hA hA0 hym1 hy0 hy1 hx1
          · -- 2-dom of (0,0) with (0,0) ∉ A and (0,1) ∉ A forces (0,-1) ∈ A!
            obtain ⟨_, hxm1⟩ := hforce_dom 0 0 (0, 0) (0, 1) (1, 0) (0, -1) (by
              rw [hcl_0 0]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
              hA0 hx1
            rw [hrefl_sum]
            exact hcase3 (refl '' A) ((iso_isRedundantIdentifyingCode_iff refl A).mpr hA)
              (by rintro ⟨u, hu, heq⟩
                  have : u = (0, 0) := refl.injective (by simpa [refl] using heq)
                  exact hA0 (this ▸ hu))
              ⟨(1, 1), hy1, by simp [refl]⟩
              ⟨(1, 0), hy0, by simp [refl]⟩
              ⟨(1, -1), hym1, by simp [refl]⟩
              ⟨(0, -1), hxm1, by simp [refl]⟩
  exact hcore S' hS' h00

/-- Every RED:IC `S` on `infLadder` has `codeDensity infLadder S ≥ 2 / 3`. -/
theorem two_thirds_le_codeDensity_infLadder {S : Set (Fin 2 × ℤ)}
    (hS : IsRedundantIdentifyingCode infLadder S) : (2 : ℝ) / 3 ≤ codeDensity infLadder S := by
  classical
  let f : (Fin 2 × ℤ) → (Fin 2 × ℤ) → ℝ := fun u v ↦
    if u ∈ S ∧ v ∉ S ∧ v ∈ ladderR6 u then
      (1 : ℝ) / (((ladderR6 u).filter (· ∉ S)).card : ℝ)
    else 0
  have hf_dist : ∀ u v : Fin 2 × ℤ, 2 < infLadder.dist u v → f u v = 0 := fun u v huv ↦ by
    simp only [f]
    split_ifs with h
    · exfalso
      have hle : infLadder.dist u v ≤ 2 := by
        rw [infLadder_dist]
        have hm := mem_ladderR6.mp h.2.2
        split_ifs <;> omega
      omega
    · rfl
  have hf_bdd : ∀ u v : Fin 2 × ℤ, |f u v| ≤ 1 := fun u v ↦ by
    simp only [f]
    split_ifs with h
    · have hpos : 1 ≤ ((ladderR6 u).filter (· ∉ S)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨h.2.2, h.2.1⟩⟩
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast hpos) (by positivity)
    · norm_num
  refine hasSlowGrowth_infLadder.div_le_codeDensity_of_scaled_discharging (Δ := 3)
    (fun v ↦ by rw [infLadder_encard_neighborSet]; rfl) (c₀ := 3) (by norm_num) hf_dist
    zero_le_one hf_bdd fun v ↦ ?_
  let Bv := (hasSlowGrowth_infLadder.finite_closedBallSet v 2).toFinset
  have hR6_sub : ladderR6 v ⊆ Bv := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset, mem_closedBallSet_iff_dist_le connected_infLadder, infLadder_dist]
    have hm := mem_ladderR6.mp hu
    split_ifs <;> omega
  rw [Finset.sum_sub_distrib]
  by_cases hv : v ∈ S
  · -- Detector v ∈ S: incoming = 0, outgoing ≤ 1, initial = 3 ⇒ final ≥ 2!
    have hin : ∑ u ∈ Bv, f u v = 0 := Finset.sum_eq_zero fun u _ ↦ by simp [f, hv]
    have hout : ∑ u ∈ Bv, f v u ≤ 1 := by
      have hfilt : ∑ u ∈ Bv, f v u =
          ∑ u ∈ (ladderR6 v).filter (· ∉ S),
            (1 : ℝ) / (((ladderR6 v).filter (· ∉ S)).card : ℝ) := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _ |>.trans hR6_sub) fun u _ hunot ↦ by
          simp only [f]
          split_ifs with h
          · exact absurd (Finset.mem_filter.mpr ⟨h.2.2, h.2.1⟩) hunot
          · rfl]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨huR, hunot⟩
        simp only [f, hv, hunot, huR, and_true, not_false_eq_true, ↓reduceIte]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : ((ladderR6 v).filter (· ∉ S)).card = 0
      · simp [h0]
      · have hne : (((ladderR6 v).filter (· ∉ S)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        rw [mul_one_div_cancel hne]
    rw [Set.indicator_of_mem hv, hin]
    linarith
  · -- Non-detector v ∉ S: outgoing = 0, incoming ≥ 2 (by two_le_ladder_discharging_sum)!
    have hout : ∑ u ∈ Bv, f v u = 0 := Finset.sum_eq_zero fun u _ ↦ by simp [f, hv]
    have hin : ∑ u ∈ Bv, f u v =
        ∑ u ∈ (ladderR6 v).filter (· ∈ S),
          (1 : ℝ) / (((ladderR6 u).filter (· ∉ S)).card : ℝ) := by
      rw [← Finset.sum_subset (Finset.filter_subset _ _ |>.trans hR6_sub) fun u _ hunot ↦ by
        simp only [f]
        split_ifs with h
        · exact absurd (Finset.mem_filter.mpr ⟨mem_ladderR6_comm.mp h.2.2, h.1⟩) hunot
        · rfl]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases Finset.mem_filter.mp hu with ⟨huR, huS⟩
      simp only [f, huS, hv, mem_ladderR6_comm.mp huR, and_true, not_false_eq_true, ↓reduceIte]
    rw [Set.indicator_of_notMem hv, hout, hin, zero_add, sub_zero]
    exact two_le_ladder_discharging_sum hS hv

/-- **Theorem 8** (`paper.md:209`): The infinite ladder graph $P_2 \square P_\infty$ has minimum
redundant identifying-code density $\mathrm{RED:IC\%}(P_2 \square P_\infty) = \frac{2}{3}$. -/
theorem minRedIcDensity_infLadder : minRedIcDensity infLadder = 2 / 3 := by
  refine le_antisymm ?_ ?_
  · exact (minRedIcDensity_le_of_isRedIC isRedIC_infLadderCode).trans_eq codeDensity_infLadderCode
  · exact le_minRedIcDensity_of_forall ⟨infLadderCode, isRedIC_infLadderCode⟩
      fun _ hS ↦ two_thirds_le_codeDensity_infLadder hS


end Papers.arxiv_2112_01685
