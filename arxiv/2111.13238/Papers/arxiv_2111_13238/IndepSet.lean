module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2111_13238.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quasi-Isometries via Maximal Independent Sets

This module formalizes Section 3 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`).

## Main definitions

- `misDerivedGraph`: the MIS-derived graph on a maximal independent set `S` where distinct
  vertices `x, y ∈ S` are adjacent when `G.dist x y ≤ 3` (Definition 3.1).
- `IsMISMapping`: a mapping `f : V → S` fixing `S` and sending `v ∉ S` to an adjacent vertex in
  `S` (Definition 3.3).

## Main results

- `connected_misDerivedGraph`: the MIS-derived graph of a connected graph is connected
  (Lemma 3.2).
- `exists_isMISMapping`: every maximal independent set admits an MIS mapping.
- `misDerivedGraph_dist_bounds`: sharp distance inequality
  `G.dist x y / 3 ≤ d_S(f x, f y) ≤ G.dist x y` (sharpened Theorem 3.4), paired with the
  counterexample `counterexample_thm_ind_set_ineq`
  to the literal `+ 1` lower bound and the tightness witness `tight_misDerivedGraph_dist_lower`.
- `isGraphQuasiIsometry_misMapping`: every MIS mapping is a `(3, 1, 0)`-quasi-isometry
  (Corollary 3.5).
- `misDerivedGraph_starGraph_leaves_eq_top`: on a star graph, the non-center leaves form an MIS
  of size `n - 1` whose MIS-derived graph is complete (Section 3, line 397).
-/

public section

namespace Papers.arxiv_2111_13238

section MISDerivedGraph

variable {V : Type*}

/-- Every vertex outside a maximal independent set `S` has a neighbor in `S`. -/
theorem exists_adj_mem_of_maximal_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : Maximal G.IsIndepSet S) {v : V} (hv : v ∉ S) :
    ∃ w ∈ S, G.Adj w v := by
  by_contra hno
  push Not at hno
  have hind : G.IsIndepSet (insert v S) := by
    intro a ha b hb hab
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    · exact absurd rfl hab
    · exact fun hadj ↦ hno b hbS hadj.symm
    · exact hno a haS
    · exact hS.prop haS hbS hab
  have hsub : insert v S ⊆ S := hS.le_of_ge hind (Set.subset_insert v S)
  exact hv (hsub (Set.mem_insert v S))

/-- Every maximal independent set in a nonempty graph is nonempty. -/
theorem nonempty_of_maximal_isIndepSet [Nonempty V] {G : SimpleGraph V} {S : Set V}
    (hS : Maximal G.IsIndepSet S) :
    S.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_cases hv : v ∈ S
  · exact ⟨v, hv⟩
  · obtain ⟨w, hwS, -⟩ := exists_adj_mem_of_maximal_isIndepSet hS hv
    exact ⟨w, hwS⟩

/-- **Definition 3.1** (MIS-derived graph): given a simple graph `G` and a subset `S ⊆ V`, the
MIS-derived graph on `S` joins distinct `x, y : S` when `G.dist x y ≤ 3`. -/
def misDerivedGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph S where
  Adj x y := x ≠ y ∧ G.dist x.1 y.1 ≤ 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `misDerivedGraph G S`. -/
theorem misDerivedGraph_adj_iff (G : SimpleGraph V) (S : Set V) {x y : S} :
    (misDerivedGraph G S).Adj x y ↔ x ≠ y ∧ G.dist x.1 y.1 ≤ 3 :=
  Iff.rfl

/-- **Definition 3.3**: a mapping `f : V → S` fixes every `v ∈ S` and
maps every `v ∉ S` to a `G`-neighbor in `S`. -/
def IsMISMapping (G : SimpleGraph V) (S : Set V) (f : V → S) : Prop :=
  (∀ v : V, v ∈ S → (f v : V) = v) ∧ ∀ v : V, v ∉ S → G.Adj (f v : V) v

/-- Every maximal independent set `S` admits an MIS mapping `f : V → S`. -/
theorem exists_isMISMapping {G : SimpleGraph V} {S : Set V} (hS : Maximal G.IsIndepSet S) :
    ∃ f : V → S, IsMISMapping G S f := by
  classical
  refine ⟨fun v ↦ if hv : v ∈ S then ⟨v, hv⟩ else
      ⟨(exists_adj_mem_of_maximal_isIndepSet hS hv).choose,
        (exists_adj_mem_of_maximal_isIndepSet hS hv).choose_spec.1⟩, ?_, ?_⟩
  · intro v hv
    simp [hv]
  · intro v hv
    simp only [hv, ↓reduceDIte]
    exact (exists_adj_mem_of_maximal_isIndepSet hS hv).choose_spec.2

/-- An MIS mapping fixes every element of `S` as a subtype value. -/
theorem IsMISMapping.apply_coe {G : SimpleGraph V} {S : Set V} {f : V → S}
    (hf : IsMISMapping G S f) (x : S) :
    f x.1 = x :=
  Subtype.ext (hf.1 x.1 x.2)

/-- Every MIS mapping `f : V → S` is surjective. -/
theorem IsMISMapping.surjective {G : SimpleGraph V} {S : Set V} {f : V → S}
    (hf : IsMISMapping G S f) :
    Function.Surjective f :=
  fun x ↦ ⟨x.1, hf.apply_coe x⟩

/-- Every vertex `v` lies at `G`-distance at most `1` from `f v`. -/
theorem IsMISMapping.dist_le_one {G : SimpleGraph V} {S : Set V} {f : V → S}
    (hf : IsMISMapping G S f) (v : V) :
    G.dist v (f v : V) ≤ 1 := by
  by_cases hv : v ∈ S
  · rw [hf.1 v hv, SimpleGraph.dist_self]
    exact Nat.zero_le 1
  · have hadj : G.Adj v (f v : V) := (hf.2 v hv).symm
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

/-- Every `G`-walk `p : G.Walk u v` projects to a walk in `misDerivedGraph G S` between `f u` and
`f v` of length at most `p.length`. -/
private theorem exists_misWalk_length_le {G : SimpleGraph V} {S : Set V}
    {f : V → S} (hG : G.Connected) (hf : IsMISMapping G S f) :
    ∀ {u v : V} (p : G.Walk u v),
      ∃ w : (misDerivedGraph G S).Walk (f u) (f v), w.length ≤ p.length
  | _, _, .nil => ⟨.nil, le_rfl⟩
  | a, c, .cons (v := b) hadj q => by
    obtain ⟨w, hw⟩ := exists_misWalk_length_le hG hf q
    have hd_ab : G.dist (f a : V) (f b : V) ≤ 3 := by
      have h1 : G.dist (f a : V) a ≤ 1 := by
        rw [SimpleGraph.dist_comm]
        exact hf.dist_le_one a
      have h2 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h3 : G.dist b (f b : V) ≤ 1 := hf.dist_le_one b
      have ht1 : G.dist (f a : V) b ≤ G.dist (f a : V) a + G.dist a b := hG.dist_triangle
      have ht2 : G.dist (f a : V) (f b : V) ≤ G.dist (f a : V) b + G.dist b (f b : V) :=
        hG.dist_triangle
      omega
    by_cases heq : f a = f b
    · refine ⟨w.copy heq.symm rfl, ?_⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · have hadjS : (misDerivedGraph G S).Adj (f a) (f b) := ⟨heq, hd_ab⟩
      refine ⟨SimpleGraph.Walk.cons hadjS w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- **Lemma 3.2**: for a connected graph `G` and maximal independent set `S`, the MIS-derived
graph `misDerivedGraph G S` is connected. -/
theorem connected_misDerivedGraph {G : SimpleGraph V} {S : Set V}
    (hG : G.Connected) (hS : Maximal G.IsIndepSet S) :
    (misDerivedGraph G S).Connected := by
  have : Nonempty V := hG.nonempty
  obtain ⟨f, hf⟩ := exists_isMISMapping hS
  obtain ⟨s₀, hs₀⟩ := nonempty_of_maximal_isIndepSet hS
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨p⟩ := hG x.1 y.1
  obtain ⟨w, -⟩ := exists_misWalk_length_le hG hf p
  rw [hf.apply_coe x, hf.apply_coe y] at w
  exact ⟨w⟩

/-- Along any walk in `misDerivedGraph G S`, the original `G`-distance between its endpoints is
at most `3` times the walk length. -/
private theorem dist_le_three_mul_misWalk_length {G : SimpleGraph V} {S : Set V}
    (hG : G.Connected) :
    ∀ {a c : S} (q : (misDerivedGraph G S).Walk a c), G.dist a.1 c.1 ≤ 3 * q.length
  | _, _, .nil => by simp
  | a, c, .cons (v := b) hadj q => by
    have ih := dist_le_three_mul_misWalk_length hG q
    have htri : G.dist a.1 c.1 ≤ G.dist a.1 b.1 + G.dist b.1 c.1 := hG.dist_triangle
    have hstep : G.dist a.1 b.1 ≤ 3 := hadj.2
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Sharp `G`-distance upper bound in terms of `misDerivedGraph G S`:
`G.dist x y ≤ 3 * (misDerivedGraph G S).dist (f x) (f y) + 2`. -/
theorem dist_le_three_mul_misDerivedGraph_dist_add_two {G : SimpleGraph V} {S : Set V}
    {f : V → S} (hG : G.Connected) (hS : Maximal G.IsIndepSet S) (hf : IsMISMapping G S f)
    (x y : V) :
    G.dist x y ≤ 3 * (misDerivedGraph G S).dist (f x) (f y) + 2 := by
  have hconnS := connected_misDerivedGraph hG hS
  obtain ⟨q, hq⟩ := hconnS.exists_walk_length_eq_dist (f x) (f y)
  have hmid : G.dist (f x : V) (f y : V) ≤ 3 * (misDerivedGraph G S).dist (f x) (f y) := by
    rw [← hq]
    exact dist_le_three_mul_misWalk_length hG q
  have hx : G.dist x (f x : V) ≤ 1 := hf.dist_le_one x
  have hy : G.dist (f y : V) y ≤ 1 := by
    rw [SimpleGraph.dist_comm]
    exact hf.dist_le_one y
  have ht1 : G.dist x (f y : V) ≤ G.dist x (f x : V) + G.dist (f x : V) (f y : V) :=
    hG.dist_triangle
  have ht2 : G.dist x y ≤ G.dist x (f y : V) + G.dist (f y : V) y := hG.dist_triangle
  omega

/-- **Theorem 3.4** (`\label{thm:ind-set-ineq}`, sharpened): for every `x, y ∈ V`,
`⌊d_G(x, y) / 3⌋ ≤ d_S(f(x), f(y)) ≤ d_G(x, y)`.
(The source preprint states `⌊d_G(x, y) / 3⌋ + 1` on the left, which fails even for distinct
vertices in `S` with `f(x) ≠ f(y)`; see `counterexample_thm_ind_set_ineq`.) -/
theorem misDerivedGraph_dist_bounds {G : SimpleGraph V} {S : Set V}
    {f : V → S} (hG : G.Connected) (hS : Maximal G.IsIndepSet S) (hf : IsMISMapping G S f)
    (x y : V) :
    G.dist x y / 3 ≤ (misDerivedGraph G S).dist (f x) (f y) ∧
    (misDerivedGraph G S).dist (f x) (f y) ≤ G.dist x y := by
  constructor
  · have h := dist_le_three_mul_misDerivedGraph_dist_add_two hG hS hf x y
    omega
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    obtain ⟨w, hw⟩ := exists_misWalk_length_le hG hf p
    exact (SimpleGraph.dist_le w).trans (hw.trans hp.le)

/-- **Corollary 3.5**: every MIS mapping `f : V → S` is a
`(3, 1, 0)`-quasi-isometry from `G` to `misDerivedGraph G S`. -/
theorem isGraphQuasiIsometry_misMapping {G : SimpleGraph V} {S : Set V}
    {f : V → S} (hG : G.Connected) (hS : Maximal G.IsIndepSet S) (hf : IsMISMapping G S f) :
    IsGraphQuasiIsometry G (misDerivedGraph G S) 3 1 0 f := by
  rw [isGraphQuasiIsometry_iff]
  refine ⟨⟨by omega, fun x y ↦ ?_⟩, fun s ↦ ⟨s.1, by simp [hf.apply_coe s]⟩⟩
  have hlo_nat := dist_le_three_mul_misDerivedGraph_dist_add_two hG hS hf x y
  have hhi_nat := (misDerivedGraph_dist_bounds hG hS hf x y).2
  have hlo_real : (G.dist x y : ℝ) ≤ 3 * ((misDerivedGraph G S).dist (f x) (f y) : ℝ) + 2 := by
    exact_mod_cast hlo_nat
  have hhi_real : ((misDerivedGraph G S).dist (f x) (f y) : ℝ) ≤ (G.dist x y : ℝ) := by
    exact_mod_cast hhi_nat
  have hnn : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
  constructor <;> push_cast <;> linarith

/-- Exact distance in `pathGraph n` between `i, j : Fin n` is `|i - j|`. -/
theorem dist_pathGraph_eq {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have hle : ∀ (a b : Fin n), a.val ≤ b.val →
      (SimpleGraph.pathGraph n).dist a b = b.val - a.val := by
    intro a b hab
    apply le_antisymm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      induction k generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this
        simp
      | succ k ih =>
        let b' : Fin n := ⟨a.val + k, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj b' b := by
          rw [SimpleGraph.pathGraph_adj]
          left
          dsimp only [b']
          omega
        have htri := (SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)).dist_triangle
          (u := a) (v := b') (w := b)
        have h1 : (SimpleGraph.pathGraph n).dist b' b = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have hih : (SimpleGraph.pathGraph n).dist a b' ≤ b'.val - a.val :=
          ih b' (by dsimp only [b']; omega) rfl
        have hb' : b'.val = a.val + k := rfl
        omega
    · have hwalk : ∀ {x y : Fin n} (p : (SimpleGraph.pathGraph n).Walk x y),
          Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ p.length := by
        intro x y p
        induction p with
        | nil => simp
        | cons hadj q ih =>
          rw [SimpleGraph.pathGraph_adj] at hadj
          simp only [SimpleGraph.Walk.length_cons]
          omega
      obtain ⟨p, hp⟩ :=
        (SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)).exists_walk_length_eq_dist a b
      have h := hwalk p
      rw [hp] at h
      omega
  rcases le_total i.val j.val with hij | hji
  · rw [hle i j hij]
    omega
  · rw [SimpleGraph.dist_comm, hle j i hji]
    omega

/-- Counterexample showing that the literal `+ 1` lower bound in Theorem 3.4 fails even for
distinct vertices `x, y ∈ S` with `f(x) ≠ f(y)`:
in `pathGraph 4` with maximal independent set `S = {0, 3}`, `d_G(0, 3) = 3` and
`d_S(f(0), f(3)) = 1 < ⌊3 / 3⌋ + 1 = 2`. -/
theorem counterexample_thm_ind_set_ineq :
    ∃ (G : SimpleGraph (Fin 4)) (S : Set (Fin 4)) (f : Fin 4 → S),
      G.Connected ∧ Maximal G.IsIndepSet S ∧ IsMISMapping G S f ∧
      ∃ x y : Fin 4, x ∈ S ∧ y ∈ S ∧ f x ≠ f y ∧
        ¬ (G.dist x y / 3 + 1 ≤ (misDerivedGraph G S).dist (f x) (f y)) := by
  let G := SimpleGraph.pathGraph 4
  let S : Set (Fin 4) := {0, 3}
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hS : Maximal G.IsIndepSet S := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    · intro T hT hST v hvT
      fin_cases v
      · exact Set.mem_insert 0 {3}
      · exfalso
        have h0 : (0 : Fin 4) ∈ T := hST (Set.mem_insert 0 {3})
        have hadj : G.Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; left; decide
        exact hT h0 hvT (by decide) hadj
      · exfalso
        have h3 : (3 : Fin 4) ∈ T := hST (Set.mem_insert_of_mem 0 rfl)
        have hadj : G.Adj 2 3 := by rw [SimpleGraph.pathGraph_adj]; left; decide
        exact hT hvT h3 (by decide) hadj
      · exact Set.mem_insert_of_mem 0 rfl
  obtain ⟨f, hf⟩ := exists_isMISMapping hS
  refine ⟨G, S, f, hG, hS, hf, 0, 3, Set.mem_insert 0 {3}, Set.mem_insert_of_mem 0 rfl, ?_, ?_⟩
  · intro heq
    have h0 := hf.1 0 (Set.mem_insert 0 {3})
    have h3 := hf.1 3 (Set.mem_insert_of_mem 0 rfl)
    have hval : (0 : Fin 4) = 3 := by rw [← h0, heq, h3]
    exact absurd hval (by decide)
  · have hdG : G.dist 0 3 = 3 := by
      rw [dist_pathGraph_eq]
      decide
    have h0 : (f 0 : Fin 4) = 0 := hf.1 0 (Set.mem_insert 0 {3})
    have h3 : (f 3 : Fin 4) = 3 := hf.1 3 (Set.mem_insert_of_mem 0 rfl)
    have hadjS : (misDerivedGraph G S).Adj (f 0) (f 3) := by
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have : (0 : Fin 4) = 3 := by rw [← h0, heq, h3]
        exact absurd this (by decide)
      · rw [h0, h3, hdG]
    have hdS : (misDerivedGraph G S).dist (f 0) (f 3) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadjS
    omega

/-- Tightness witness for the sharpened lower bound `⌊d_G(x, y) / 3⌋ ≤ d_S(f(x), f(y))`:
in `pathGraph 6` with maximal independent set `S = {1, 4}`, `d_G(0, 5) = 5` and
`d_S(f(0), f(5)) = 1 = 5 / 3`. -/
theorem tight_misDerivedGraph_dist_lower :
    ∃ (G : SimpleGraph (Fin 6)) (S : Set (Fin 6)) (f : Fin 6 → S),
      G.Connected ∧ Maximal G.IsIndepSet S ∧ IsMISMapping G S f ∧
      ∃ x y : Fin 6, G.dist x y = 5 ∧ (misDerivedGraph G S).dist (f x) (f y) = 1 := by
  let G := SimpleGraph.pathGraph 6
  let S : Set (Fin 6) := {1, 4}
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hS : Maximal G.IsIndepSet S := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    · intro T hT hST v hvT
      have h1 : (1 : Fin 6) ∈ T := hST (Set.mem_insert 1 {4})
      have h4 : (4 : Fin 6) ∈ T := hST (Set.mem_insert_of_mem 1 rfl)
      fin_cases v
      · exact False.elim (hT hvT h1 (by decide) (by rw [SimpleGraph.pathGraph_adj]; left; decide))
      · exact Set.mem_insert 1 {4}
      · exact False.elim (hT h1 hvT (by decide) (by rw [SimpleGraph.pathGraph_adj]; left; decide))
      · exact False.elim (hT hvT h4 (by decide) (by rw [SimpleGraph.pathGraph_adj]; left; decide))
      · exact Set.mem_insert_of_mem 1 rfl
      · exact False.elim (hT h4 hvT (by decide) (by rw [SimpleGraph.pathGraph_adj]; left; decide))
  obtain ⟨f, hf⟩ := exists_isMISMapping hS
  refine ⟨G, S, f, hG, hS, hf, 0, 5, ?_, ?_⟩
  · rw [dist_pathGraph_eq]
    decide
  · have hf0 : (f 0 : Fin 6) = 1 := by
      have hadj : G.Adj (f 0 : Fin 6) 0 := hf.2 0 (by simp [S])
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases (f 0).2 with h | h
      · exact h
      · exfalso; rw [h] at hadj; omega
    have hf5 : (f 5 : Fin 6) = 4 := by
      have hadj : G.Adj (f 5 : Fin 6) 5 := hf.2 5 (by simp [S])
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases (f 5).2 with h | h
      · exfalso; rw [h] at hadj; omega
      · exact h
    have hd14 : G.dist 1 4 = 3 := by
      rw [dist_pathGraph_eq]
      decide
    have hadjS : (misDerivedGraph G S).Adj (f 0) (f 5) := by
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have : (1 : Fin 6) = 4 := by rw [← hf0, heq, hf5]
        exact absurd this (by decide)
      · rw [hf0, hf5, hd14]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadjS

/-- Star-graph observation (Section 3, line 397): in `starGraph r` on `Fin n` with `n ≥ 2`, the
non-center vertices `{v | v ≠ r}` form a maximal independent set of size `n - 1` whose
MIS-derived graph is the complete graph `⊤` (showing MIS-derived graphs fail both compression and
tree retention). -/
theorem misDerivedGraph_starGraph_leaves_eq_top {n : ℕ} (hn : 2 ≤ n) :
    let r : Fin n := ⟨0, by omega⟩
    let G := SimpleGraph.starGraph r
    let S : Set (Fin n) := {v | v ≠ r}
    Maximal G.IsIndepSet S ∧ misDerivedGraph G S = ⊤ := by
  intro r G S
  have : Nonempty (Fin n) := ⟨r⟩
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hr : ∀ z : Fin n, G.Reachable r z := fun z ↦ by
      by_cases hz : z = r
      · rw [hz]
      · exact (SimpleGraph.starGraph_center_adj (Ne.symm hz)).reachable
    exact (hr x).symm.trans (hr y)
  constructor
  · refine ⟨?_, ?_⟩
    · intro a ha b hb _ hadj
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl
      · exact ha rfl
      · exact hb rfl
    · intro T hT hST v hvT
      change v ≠ r
      intro hvr
      subst hvr
      let u : Fin n := ⟨1, by omega⟩
      have huS : u ∈ S := by
        change u ≠ r
        intro h
        have : (1 : ℕ) = 0 := congrArg Fin.val h
        omega
      have huT : u ∈ T := hST huS
      have hadj : G.Adj r u := SimpleGraph.starGraph_center_adj (Ne.symm huS)
      exact hT hvT huT (Ne.symm huS) hadj
  · ext x y
    simp only [misDerivedGraph_adj_iff, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro _
    have hx : G.dist x.1 r = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_center_adj (Ne.symm x.2)).symm
    have hy : G.dist r y.1 = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_center_adj (Ne.symm y.2))
    have htri : G.dist x.1 y.1 ≤ G.dist x.1 r + G.dist r y.1 := hG.dist_triangle
    omega

end MISDerivedGraph

end Papers.arxiv_2111_13238
