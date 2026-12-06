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
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Tori, the Infinite Square Grid, and Hypercubes (Theorem 10 & Section 4.3)

Formalizes **Theorem 10** (`paper.md:231`) and Section 4.3 (`paper.md:234–242`) of Devin C. Jean
and Suk J. Seo, *Fault-tolerant Identifying Codes in Special Classes of Graphs*
(`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `hasRedIC_torus`, `redIcNum_torus_ge`: **Theorem 10**, $\mathrm{RED:IC}(C_i \square C_j) \ge
  \lceil 2ij/5 \rceil$ for all $i, j \ge 3$.
* `two_fifths_le_minRedIcDensity_squareGrid`: $\mathrm{RED:IC\%}(\mathrm{SQ}) \ge 2/5$.
* `minRedIcDensity_hypercube_succ_le`, `redIcNum_and_density_hypercubeGraph_five`,
  `minRedIcDensity_hypercube_le_three_eighths`: hypercube monotonicity, $\mathrm{RED:IC}(Q_5) = 12$,
  and $\mathrm{RED:IC\%}(Q_n) \le 3/8$ for all $n \ge 5$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

variable {V : Type*}

/-! ### 4. Theorem 10: Finite Tori $C_i \square C_j$ and the Infinite Square Grid $\mathrm{SQ}$ -/

/-- Double-counting lower bound for any finite graph of maximum degree `≤ 4`:
every RED:IC `S` satisfies `2 * |V| ≤ 5 * |S|`. -/
theorem two_mul_card_le_five_mul_card_of_maxDeg_le_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 4)
    {S : Finset V} (hS : IsRedundantIdentifyingCode G (S : Set V)) :
    2 * Fintype.card V ≤ 5 * S.card := by
  classical
  calc 2 * Fintype.card V
      = ∑ _v : V, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, (S.filter fun x ↦ x = v ∨ G.Adj v x).card := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom v)
        have hsub : ({a, b} : Finset V) ⊆ S.filter fun x ↦ x = v ∨ G.Adj v x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha.2, ha.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hb.2, hb.1⟩
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
    _ = ∑ v : V, ∑ x ∈ S, if x = v ∨ G.Adj v x then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by simp
    _ = ∑ x ∈ S, ∑ v : V, if x = v ∨ G.Adj v x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, (insert x (G.neighborFinset x)).card := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [eq_comm, SimpleGraph.adj_comm]
    _ ≤ ∑ _x ∈ S, 5 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
          G.card_neighborFinset_eq_degree]
        have := hdeg x; omega
    _ = 5 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every finite torus $C_i \square C_j$ with $i, j \ge 3$ admits a RED:IC (`Set.univ`). -/
theorem hasRedIC_torus {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :
    HasRedundantIdentifyingCode (SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j) := by
  classical
  rw [hasRedundantIdentifyingCode_iff_univ, isRedundantIdentifyingCode_iff_exists_two]
  have hcyc_deg : ∀ {k : ℕ} (hk : 3 ≤ k) (v : Fin k),
      ∃ a b : Fin k, a ≠ b ∧ (SimpleGraph.cycleGraph k).Adj v a ∧
        (SimpleGraph.cycleGraph k).Adj v b := by
    intro k hk v
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hcard : ((SimpleGraph.cycleGraph (m + 3)).neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
    exact ⟨a, b, hab, (SimpleGraph.mem_neighborFinset _ _ _).mp (by simp [hpair]),
      (SimpleGraph.mem_neighborFinset _ _ _).mp (by simp [hpair])⟩
  constructor
  · intro ⟨u, v⟩
    obtain ⟨a, _, _, hua, _⟩ := hcyc_deg hi u
    exact ⟨(u, v), by simp, (a, v), ⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hua, rfl⟩)),
      trivial⟩, by simp [hua.ne]⟩
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne
    by_cases hadj : (SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j).Adj (u₁, v₁) (u₂, v₂)
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · -- Adjacent along first factor: pick 2 neighbors b₁, b₂ of v₁ in C_j!
        -- Then (u₁, b₁), (u₁, b₂) ∈ N[(u₁, v₁)] \ N[(u₂, v₁)]!
        obtain ⟨b₁, b₂, hb12, hvb1, hvb2⟩ := hcyc_deg hj v₁
        have hnot2 : ∀ b : Fin j, (SimpleGraph.cycleGraph j).Adj v₁ b →
            (u₁, b) ∉ identifyingSet (SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j)
              Set.univ (u₂, v₁) := fun b hvb ⟨hm, _⟩ ↦ by
          rcases hm with hEq | hadj'
          · exact hu.ne (Prod.mk.inj hEq).1
          · rcases SimpleGraph.boxProd_adj.mp hadj' with ⟨_, hbv⟩ | ⟨_, hu12⟩
            · exact hvb.ne hbv
            · exact hu.ne hu12.symm
        exact ⟨(u₁, b₁), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hvb1, rfl⟩)),
            trivial⟩, hnot2 b₁ hvb1⟩,
          (u₁, b₂), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hvb2, rfl⟩)),
            trivial⟩, hnot2 b₂ hvb2⟩, by simp [hb12]⟩
      · -- Adjacent along second factor: symmetric!
        obtain ⟨a₁, a₂, ha12, hua1, hua2⟩ := hcyc_deg hi u₁
        have hnot2 : ∀ a : Fin i, (SimpleGraph.cycleGraph i).Adj u₁ a →
            (a, v₁) ∉ identifyingSet (SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j)
              Set.univ (u₁, v₂) := fun a hua ⟨hm, _⟩ ↦ by
          rcases hm with hEq | hadj'
          · exact hv.ne (Prod.mk.inj hEq).2
          · rcases SimpleGraph.boxProd_adj.mp hadj' with ⟨_, hv12⟩ | ⟨_, hau⟩
            · exact hv.ne hv12.symm
            · exact hua.ne hau
        exact ⟨(a₁, v₁), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hua1, rfl⟩)),
            trivial⟩, hnot2 a₁ hua1⟩,
          (a₂, v₁), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hua2, rfl⟩)),
            trivial⟩, hnot2 a₂ hua2⟩, by simp [ha12]⟩
    · -- Non-adjacent: (u₁, v₁) and (u₂, v₂) distinguish themselves!
      refine ⟨(u₁, v₁), Or.inl ⟨by simp, fun ⟨hm, _⟩ ↦ ?_⟩,
        (u₂, v₂), Or.inr ⟨by simp, fun ⟨hm, _⟩ ↦ ?_⟩, hne⟩
      · exact hm.elim hne fun h ↦ hadj h.symm
      · exact hm.elim hne.symm hadj

private theorem two_mul_card_le_five_mul_card_of_ncard_le_four [Fintype V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 4)
    {S : Finset V} (hS : IsRedundantIdentifyingCode G (S : Set V)) :
    2 * Fintype.card V ≤ 5 * S.card := by
  classical
  calc 2 * Fintype.card V
      = ∑ _v : V, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, (S.filter fun x ↦ x = v ∨ G.Adj v x).card := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom v)
        have hsub : ({a, b} : Finset V) ⊆ S.filter fun x ↦ x = v ∨ G.Adj v x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha.2, ha.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hb.2, hb.1⟩
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
    _ = ∑ v : V, ∑ x ∈ S, if x = v ∨ G.Adj v x then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by simp
    _ = ∑ x ∈ S, ∑ v : V, if x = v ∨ G.Adj v x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, ((closedNeighborSet G x).ncard) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        congr 1
        ext v
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_closedNeighborSet, eq_comm, SimpleGraph.adj_comm]
    _ ≤ ∑ _x ∈ S, 5 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hcl : closedNeighborSet G x = insert x (G.neighborSet x) := rfl
        rw [hcl]
        have hle := Set.ncard_insert_le x (G.neighborSet x)
        have hx := hdeg x
        omega
    _ = 5 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 10** (`paper.md:231`): For every finite torus $C_i \square C_j$ ($i, j \ge 3$),
$\mathrm{RED:IC}(C_i \square C_j) \ge \lceil \frac{2}{5} (ij) \rceil$. -/
theorem redIcNum_torus_ge {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :
    ⌈(2 : ℝ) / 5 * ((i * j : ℕ) : ℝ)⌉₊ ≤
      redIcNum (SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j) := by
  refine le_redIcNum_of_forall (hasRedIC_torus hi hj) fun S hS ↦ ?_
  have hdeg4 : ∀ v : Fin i × Fin j,
      ((SimpleGraph.cycleGraph i □ SimpleGraph.cycleGraph j).neighborSet v).ncard ≤ 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    intro ⟨u, v⟩
    let T : Finset (Fin (m + 2) × Fin (n + 2)) :=
      {(u - 1, v), (u + 1, v), (u, v - 1), (u, v + 1)}
    have hsub : (SimpleGraph.cycleGraph (m + 2) □ SimpleGraph.cycleGraph (n + 2)).neighborSet
        (u, v) ⊆ (T : Set (Fin (m + 2) × Fin (n + 2))) := by
      intro ⟨a, b⟩ hab
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.boxProd_adj] at hab
      simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · rcases SimpleGraph.cycleGraph_adj.mp ha with h1 | h1
        · left; exact ⟨(sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp h1)).symm, rfl⟩
        · right; left; exact ⟨eq_add_of_sub_eq' h1, rfl⟩
      · rcases SimpleGraph.cycleGraph_adj.mp hb with h1 | h1
        · right; right; left; exact ⟨rfl, (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp h1)).symm⟩
        · right; right; right; exact ⟨rfl, eq_add_of_sub_eq' h1⟩
    calc ((SimpleGraph.cycleGraph (m + 2) □ SimpleGraph.cycleGraph (n + 2)).neighborSet
            (u, v)).ncard
        ≤ (T : Set (Fin (m + 2) × Fin (n + 2))).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          simp
  have h5 := two_mul_card_le_five_mul_card_of_ncard_le_four hdeg4 hS
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h5
  refine Nat.ceil_le.mpr ?_
  have h5r : (2 : ℝ) * ((i * j : ℕ) : ℝ) ≤ 5 * (S.card : ℝ) := by exact_mod_cast h5
  linarith

/-- The infinite square grid $\mathrm{SQ} = P_\infty \square P_\infty$ on `ℤ × ℤ`. -/
def squareGrid : SimpleGraph (ℤ × ℤ) :=
  intPathGraph □ intPathGraph

/-- Every vertex of `squareGrid` has degree `4`. -/
theorem squareGrid_encard_neighborSet (u : ℤ × ℤ) :
    (squareGrid.neighborSet u).encard = 4 := by
  have hnb : squareGrid.neighborSet u =
      {(u.1 - 1, u.2), (u.1 + 1, u.2), (u.1, u.2 - 1), (u.1, u.2 + 1)} := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_neighborSet, squareGrid, SimpleGraph.boxProd_adj, intPathGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    omega
  rw [hnb, Set.encard_insert_of_notMem (by simp; omega),
    Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp; omega)]
  rfl

/-- Exact L1 distance in `squareGrid`. -/
theorem squareGrid_edist (u v : ℤ × ℤ) :
    squareGrid.edist u v = ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs : ℕ) := by
  refine le_antisymm ?_ ?_
  · suffices h1 : ∀ n : ℕ, ∀ a b : ℤ, squareGrid.edist (a, b) (a + n, b) ≤ n by
      suffices h2 : ∀ n : ℕ, ∀ a b : ℤ, squareGrid.edist (a, b) (a, b + n) ≤ n by
        have hx : squareGrid.edist (u.1, u.2) (v.1, u.2) ≤ (u.1 - v.1).natAbs := by
          by_cases hle : v.1 ≤ u.1
          · rw [SimpleGraph.edist_comm]
            have h := h1 (u.1 - v.1).natAbs v.1 u.2
            rwa [show v.1 + ((u.1 - v.1).natAbs : ℤ) = u.1 by omega] at h
          · have h := h1 (u.1 - v.1).natAbs u.1 u.2
            rwa [show u.1 + ((u.1 - v.1).natAbs : ℤ) = v.1 by omega] at h
        have hy : squareGrid.edist (v.1, u.2) (v.1, v.2) ≤ (u.2 - v.2).natAbs := by
          by_cases hle : v.2 ≤ u.2
          · rw [SimpleGraph.edist_comm]
            have h := h2 (u.2 - v.2).natAbs v.1 v.2
            rwa [show v.2 + ((u.2 - v.2).natAbs : ℤ) = u.2 by omega] at h
          · have h := h2 (u.2 - v.2).natAbs v.1 u.2
            rwa [show u.2 + ((u.2 - v.2).natAbs : ℤ) = v.2 by omega] at h
        calc squareGrid.edist u v
            ≤ squareGrid.edist (u.1, u.2) (v.1, u.2) + squareGrid.edist (v.1, u.2) (v.1, v.2) :=
              squareGrid.edist_triangle
          _ ≤ ((u.1 - v.1).natAbs : ℕ∞) + ((u.2 - v.2).natAbs : ℕ∞) := add_le_add hx hy
          _ = (((u.1 - v.1).natAbs + (u.2 - v.2).natAbs : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      intro n
      induction n with
      | zero => intro a b; simp
      | succ k ih =>
        intro a b
        have hadj : squareGrid.Adj (a, b + k) (a, b + (k + 1 : ℕ)) :=
          SimpleGraph.boxProd_adj.mpr (Or.inr ⟨by
            simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega, rfl⟩)
        calc squareGrid.edist (a, b) (a, b + (k + 1 : ℕ))
            ≤ squareGrid.edist (a, b) (a, b + k) +
                squareGrid.edist (a, b + k) (a, b + (k + 1 : ℕ)) := squareGrid.edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add (ih a b) (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
          _ = ((k + 1 : ℕ) : ℕ∞) := by simp
    intro n
    induction n with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      have hadj : squareGrid.Adj (a + k, b) (a + (k + 1 : ℕ), b) :=
        SimpleGraph.boxProd_adj.mpr (Or.inl ⟨by
          simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega, rfl⟩)
      calc squareGrid.edist (a, b) (a + (k + 1 : ℕ), b)
          ≤ squareGrid.edist (a, b) (a + k, b) +
              squareGrid.edist (a + k, b) (a + (k + 1 : ℕ), b) := squareGrid.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add (ih a b) (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
        _ = ((k + 1 : ℕ) : ℕ∞) := by simp
  · suffices hwalk : ∀ {x y : ℤ × ℤ} (p : squareGrid.Walk x y),
        (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ p.length by
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      exact_mod_cast hwalk p
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      simp only [SimpleGraph.Walk.length_cons]
      rcases SimpleGraph.boxProd_adj.mp hab with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h1; omega
      · simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h2; omega

/-- `squareGrid` has slow growth (`|B_r[(0,0)]| = 2r^2 + 2r + 1`). -/
theorem hasSlowGrowth_squareGrid : HasSlowGrowth squareGrid := by
  have hconn : squareGrid.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have hne : squareGrid.edist u v ≠ ⊤ := by rw [squareGrid_edist]; exact ENat.natCast_ne_top _
    obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    exact ⟨p⟩
  refine ⟨hconn, (0, 0), ?_⟩
  have hcard : ∀ r : ℕ, (closedBallSet squareGrid (0, 0) r).ncard = 2 * r * r + 2 * r + 1 := by
    intro r
    let F : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(r : ℤ)) (r : ℤ)).sigma fun x ↦
        Finset.Icc (-(r : ℤ) + (x.natAbs : ℤ)) ((r : ℤ) - (x.natAbs : ℤ))).map
        ⟨fun p ↦ (p.1, p.2), fun a b h ↦ by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (by simpa [h.1] using h.2)⟩
    have hEq : closedBallSet squareGrid (0, 0) r = (F : Set (ℤ × ℤ)) := by
      ext ⟨x, y⟩
      rw [mem_closedBallSet, squareGrid_edist, Nat.cast_le]
      simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨⟨x, y⟩, ?_, rfl⟩
        dsimp only
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        omega
    rw [hEq, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
    have hsum_val : ∑ x ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (Finset.Icc (-(r : ℤ) + (x.natAbs : ℤ)) ((r : ℤ) - (x.natAbs : ℤ))).card =
          2 * r * r + 2 * r + 1 := by
      have hterm : ∀ x ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          (Finset.Icc (-(r : ℤ) + (x.natAbs : ℤ)) ((r : ℤ) - (x.natAbs : ℤ))).card =
            2 * (r - x.natAbs) + 1 := by
        intro x hx
        rw [Finset.mem_Icc] at hx
        rw [Int.card_Icc]; omega
      rw [Finset.sum_congr rfl hterm]
      clear hEq F hterm
      induction r with
      | zero => decide
      | succ n ih =>
        have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ)
              (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        have hinner : ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (2 * (n + 1 - x.natAbs) + 1) =
            (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (2 * (n - x.natAbs) + 1)) +
              2 * (2 * n + 1) := by
          have hstep : ∀ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              2 * (n + 1 - x.natAbs) + 1 = (2 * (n - x.natAbs) + 1) + 2 := fun x hx ↦ by
            rw [Finset.mem_Icc] at hx; omega
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Int.card_Icc]
          omega
        rw [hinner, ih]
        simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_self]
        ring
    exact hsum_val
  have htend : Tendsto (fun r : ℕ ↦
      ((2 * (r + 1) * (r + 1) + 2 * (r + 1) + 1 : ℕ) : ℝ) /
        ((2 * r * r + 2 * r + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hnum : Tendsto (fun r : ℕ ↦
        (2 : ℝ) + (2 : ℝ) * (1 / ((r : ℝ) + 1)) + (1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2)
        atTop (𝓝 2) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul (hinv.pow 2))
      simpa using this
    have hden : Tendsto (fun r : ℕ ↦
        (2 : ℝ) - (2 : ℝ) * (1 / ((r : ℝ) + 1)) + (1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2)
        atTop (𝓝 2) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul (hinv.pow 2))
      simpa using this
    have hq := hnum.div hden (by norm_num)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hq
    refine hq.congr fun r ↦ ?_
    dsimp only [Pi.div_apply]
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (2 : ℝ) + 2 * (1 / ((r : ℝ) + 1)) + 1 * (1 / ((r : ℝ) + 1)) ^ 2 =
        ((2 * (r + 1) * (r + 1) + 2 * (r + 1) + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) ^ 2 := by
      push_cast; field_simp [hr1]
    have h2 : (2 : ℝ) - 2 * (1 / ((r : ℝ) + 1)) + 1 * (1 / ((r : ℝ) + 1)) ^ 2 =
        ((2 * r * r + 2 * r + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) ^ 2 := by
      push_cast; field_simp [hr1]; ring
    rw [h1, h2, div_div_div_cancel_right₀ (by positivity : ((r : ℝ) + 1) ^ 2 ≠ 0)]
  exact htend.congr fun r ↦ by rw [hcard r, hcard (r + 1)]

/-- **Infinite square grid lower bound** (`paper.md:232`):
$\mathrm{RED:IC\%}(\mathrm{SQ}) \ge \frac{2}{5}$. -/
theorem two_fifths_le_minRedIcDensity_squareGrid :
    (2 : ℝ) / 5 ≤ minRedIcDensity squareGrid := by
  classical
  have huniv : IsRedundantIdentifyingCode squareGrid Set.univ := by
    rw [isRedundantIdentifyingCode_iff_exists_two]
    constructor
    · intro ⟨x, y⟩
      exact ⟨(x, y), by simp, (x + 1, y),
        ⟨Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨by simp [intPathGraph_adj], rfl⟩)), trivial⟩,
        by simp⟩
    · intro u v huv
      by_cases hadj : squareGrid.Adj u v
      · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · -- Adjacent horizontally: (u.1, u.2 + 1) and (u.1, u.2 - 1) are in N[u] \ N[v]!
          have hnot : ∀ d : ℤ, d = 1 ∨ d = -1 →
              (u.1, u.2 + d) ∉ identifyingSet squareGrid Set.univ v := fun d hd ⟨hm, _⟩ ↦ by
            simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hx
            rcases hm with hEq | h2
            · have := (Prod.mk.inj hEq).1; omega
            · rcases SimpleGraph.boxProd_adj.mp h2 with ⟨_, h2y⟩ | ⟨_, h2x⟩
              · omega
              · omega
          refine ⟨(u.1, u.2 + 1), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr
              (Or.inr ⟨by simp [intPathGraph_adj], rfl⟩)), trivial⟩, hnot 1 (Or.inl rfl)⟩,
            (u.1, u.2 - 1), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr
              (Or.inr ⟨by simp [intPathGraph_adj], rfl⟩)), trivial⟩, hnot (-1) (Or.inr rfl)⟩,
            fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
        · -- Adjacent vertically: (u.1 + 1, u.2) and (u.1 - 1, u.2) are in N[u] \ N[v]!
          have hnot : ∀ d : ℤ, d = 1 ∨ d = -1 →
              (u.1 + d, u.2) ∉ identifyingSet squareGrid Set.univ v := fun d hd ⟨hm, _⟩ ↦ by
            simp only [intPathGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hy
            rcases hm with hEq | h2
            · have := (Prod.mk.inj hEq).2; omega
            · rcases SimpleGraph.boxProd_adj.mp h2 with ⟨_, h2y⟩ | ⟨_, h2x⟩
              · omega
              · omega
          refine ⟨(u.1 + 1, u.2), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr
              (Or.inl ⟨by simp [intPathGraph_adj], rfl⟩)), trivial⟩, hnot 1 (Or.inl rfl)⟩,
            (u.1 - 1, u.2), Or.inl ⟨⟨Or.inr (SimpleGraph.boxProd_adj.mpr
              (Or.inl ⟨by simp [intPathGraph_adj], rfl⟩)), trivial⟩, hnot (-1) (Or.inr rfl)⟩,
            fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
      · refine ⟨u, Or.inl ⟨by simp, fun ⟨hm, _⟩ ↦ hm.elim huv fun h ↦ hadj h.symm⟩,
          v, Or.inr ⟨by simp, fun ⟨hm, _⟩ ↦ hm.elim huv.symm hadj⟩, huv⟩
  refine le_minRedIcDensity_of_forall ⟨Set.univ, huniv⟩ fun S hS ↦ ?_
  let f : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun u v ↦
    if u ∈ S ∧ v ∈ closedNeighborSet squareGrid u then (1 : ℝ) else 0
  have hf_dist : ∀ u v : ℤ × ℤ, 1 < squareGrid.dist u v → f u v = 0 := fun u v huv ↦ by
    simp only [f]
    split_ifs with h
    · exfalso
      have h1 : squareGrid.dist u v ≤ 1 := by
        have hed : squareGrid.edist u v ≤ 1 := by
          have hmem : v ∈ closedBallSet squareGrid u 1 := by rw [closedBallSet_one]; exact h.2
          exact mem_closedBallSet.mp hmem
        have := (hasSlowGrowth_squareGrid.connected u v).coe_dist_eq_edist
        rw [← this] at hed; exact Nat.cast_le.mp hed
      omega
    · rfl
  have hf_bdd : ∀ u v : ℤ × ℤ, |f u v| ≤ 1 := fun u v ↦ by
    simp only [f]; split_ifs <;> norm_num
  refine hasSlowGrowth_squareGrid.div_le_codeDensity_of_scaled_discharging (Δ := 4)
    (fun v ↦ by rw [squareGrid_encard_neighborSet]; rfl) (c₀ := 5) (by norm_num) hf_dist
    zero_le_one hf_bdd fun v ↦ ?_
  let Bv := (hasSlowGrowth_squareGrid.finite_closedBallSet v 1).toFinset
  have hmem_Bv : ∀ u : ℤ × ℤ, u ∈ Bv ↔ u ∈ closedNeighborSet squareGrid v := fun u ↦ by
    rw [Set.Finite.mem_toFinset, closedBallSet_one]
  rw [Finset.sum_sub_distrib]
  have hin : (2 : ℝ) ≤ ∑ u ∈ Bv, f u v := by
    obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom v)
    have haB : a ∈ Bv := (hmem_Bv a).mpr ha.1
    have hbB : b ∈ Bv := (hmem_Bv b).mpr hb.1
    have hfa : f a v = 1 := by
      simp only [f, ha.2, mem_closedNeighborSet_comm.mp ha.1, and_self, ↓reduceIte]
    have hfb : f b v = 1 := by
      simp only [f, hb.2, mem_closedNeighborSet_comm.mp hb.1, and_self, ↓reduceIte]
    have hsub : ({a, b} : Finset (ℤ × ℤ)) ⊆ Bv := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ f u v) hsub fun x _ _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num
    rw [Finset.sum_pair hab, hfa, hfb] at hle
    linarith
  have hout : ∑ u ∈ Bv, f v u = Set.indicator S (fun _ ↦ (5 : ℝ)) v := by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      have hcard5 : Bv.card = 5 := by
        have hfin := hasSlowGrowth_squareGrid.finite_closedBallSet v 1
        rw [← Set.ncard_eq_toFinset_card _ hfin, closedBallSet_one]
        have henc := encard_closedNeighborSet squareGrid v
        rw [squareGrid_encard_neighborSet] at henc
        have hfin' : (closedNeighborSet squareGrid v).Finite := by
          rw [← closedBallSet_one]; exact hfin
        rw [← hfin'.cast_ncard_eq] at henc
        exact Nat.cast_injective henc
      calc ∑ u ∈ Bv, f v u
          = ∑ _u ∈ Bv, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ by
              simp only [f, hv, (hmem_Bv u).mp hu, and_self, ↓reduceIte]
        _ = 5 := by rw [Finset.sum_const, hcard5]; norm_num
    · rw [Set.indicator_of_notMem hv]
      exact Finset.sum_eq_zero fun u _ ↦ by simp [f, hv]
  linarith

/-! ### 5. Section 4.3: Hypercubes $Q_n$ (`paper.md:234–242`) -/

/-- The $n$-dimensional hypercube graph $Q_n$ on `Fin n → Bool` (adjacent iff Hamming distance
equals `1`). -/
@[expose]
def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j
  symm := ⟨fun _ _ ↦ by rintro ⟨i, hi, hj⟩; exact ⟨i, hi.symm, fun j hji ↦ (hj j hji).symm⟩⟩
  loopless := ⟨fun _ ↦ by rintro ⟨i, hi, _⟩; exact hi rfl⟩

/-- `hypercubeGraph (n + 1)` is isomorphic to `hypercubeGraph n □ pathGraph 2`. -/
def hypercubeSuccIsoBoxProd (n : ℕ) :
    hypercubeGraph (n + 1) ≃g hypercubeGraph n □ SimpleGraph.pathGraph 2 where
  toFun x := (fun i ↦ x i.castSucc, if x (Fin.last n) then 1 else 0)
  invFun p := Fin.snoc p.1 (p.2 == 1)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; cases x (Fin.last n) <;> rfl
    · simp only [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨v, b⟩
    apply Prod.ext
    · ext i; simp
    · fin_cases b <;> simp [Fin.snoc_last]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    have hfin2 : ∀ a b : Bool,
        (((if a then (1 : Fin 2) else 0).val + 1 = (if b then (1 : Fin 2) else 0).val) ∨
         ((if b then (1 : Fin 2) else 0).val + 1 = (if a then (1 : Fin 2) else 0).val)) ↔
           a ≠ b := by
      intro a b; cases a <;> cases b <;> decide
    have hfin2_eq : ∀ a b : Bool,
        ((if a then (1 : Fin 2) else 0) = (if b then (1 : Fin 2) else 0)) ↔ a = b := by
      intro a b; cases a <;> cases b <;> decide
    rw [hfin2, hfin2_eq]
    constructor
    · rintro (⟨⟨i, hi, hj⟩, hlast⟩ | ⟨hlast, hinit⟩)
      · refine ⟨i.castSucc, hi, fun j hji ↦ ?_⟩
        exact Fin.lastCases (fun _ ↦ hlast)
          (fun k hk ↦ hj k fun hki ↦ hk (congrArg Fin.castSucc hki)) j hji
      · refine ⟨Fin.last n, hlast, fun j hj ↦ ?_⟩
        exact Fin.lastCases (fun h ↦ absurd rfl h) (fun k _ ↦ congrFun hinit k) j hj
    · rintro ⟨i, hi, hj⟩
      refine Fin.lastCases (fun h1 h2 ↦ Or.inr
        ⟨h1, funext fun k ↦ h2 k.castSucc (Fin.castSucc_ne_last k)⟩)
        (fun k h1 h2 ↦ Or.inl ⟨⟨k, h1, fun j hjk ↦ h2 j.castSucc
          (fun h ↦ hjk (Fin.castSucc_injective n h))⟩,
          h2 (Fin.last n) (Fin.castSucc_ne_last k).symm⟩) i hi hj

/-- `hypercubeGraph n` is connected for all `n`. -/
theorem connected_hypercubeGraph : ∀ n : ℕ, (hypercubeGraph n).Connected
  | 0 => SimpleGraph.Connected.mk fun x y ↦ by
      have : x = y := funext fun i ↦ Fin.elim0 i
      subst this; exact ⟨SimpleGraph.Walk.nil⟩
  | n + 1 => by
      have hp2 : (SimpleGraph.pathGraph 2).Connected := SimpleGraph.Connected.mk fun a b ↦ by
        fin_cases a <;> fin_cases b
        · exact ⟨SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons (by simp [SimpleGraph.pathGraph_adj]) SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons (by simp [SimpleGraph.pathGraph_adj]) SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.nil⟩
      have hprod : (hypercubeGraph n □ SimpleGraph.pathGraph 2).Connected :=
        SimpleGraph.connected_boxProd.mpr ⟨connected_hypercubeGraph n, hp2⟩
      exact (hypercubeSuccIsoBoxProd n).symm.connected_iff.mp hprod

private def cycleFourIsoHypercubeTwo : SimpleGraph.cycleGraph 4 ≃g hypercubeGraph 2 where
  toFun i := match i with
    | ⟨0, _⟩ => ![false, false]
    | ⟨1, _⟩ => ![true, false]
    | ⟨2, _⟩ => ![true, true]
    | ⟨3, _⟩ => ![false, true]
  invFun x := match x 0, x 1 with
    | false, false => 0
    | true, false => 1
    | true, true => 2
    | false, true => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    ext i; fin_cases i
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
  map_rel_iff' := by
    intro a b
    dsimp only [Equiv.coe_fn_mk, hypercubeGraph]
    fin_cases a <;> fin_cases b <;> decide

/-- `hypercubeGraph 2` is isomorphic to `cycleGraph 4`, hence has `RED:IC(Q_2) = 4`. -/
theorem redIcNum_hypercubeGraph_two : redIcNum (hypercubeGraph 2) = 4 := by
  rw [← iso_redIcNum_eq cycleFourIsoHypercubeTwo, redIcNum_cycleGraph_four]

/-- Duplicating a RED:IC of `Q_n` across `Q_{n+1} ≃g Q_n □ P_2` yields a RED:IC of twice the
size (`paper.md:236`). -/
theorem hasRedIC_and_redIcNum_hypercube_succ {n : ℕ}
    (h : HasRedundantIdentifyingCode (hypercubeGraph n)) :
    HasRedundantIdentifyingCode (hypercubeGraph (n + 1)) ∧
      redIcNum (hypercubeGraph (n + 1)) ≤ 2 * redIcNum (hypercubeGraph n) := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isRedIC_card_eq_redIcNum h
  -- Define S₂ = S ×ˢ Finset.univ on hypercubeGraph n □ pathGraph 2!
  let S₂ : Finset ((Fin n → Bool) × Fin 2) := S ×ˢ Finset.univ
  have hS₂_red : IsRedundantIdentifyingCode (hypercubeGraph n □ SimpleGraph.pathGraph 2)
      (S₂ : Set _) := by
    refine isRedIC_of_partition_cross_deg_le_one (part := Prod.snd) (fun b ↦ ?_) (fun u b' hub ↦ ?_)
    · let emb : (Fin n → Bool) ≃ Prod.snd ⁻¹' {b} :=
        { toFun := fun v ↦ ⟨(v, b), rfl⟩
          invFun := fun v ↦ v.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨v, b'⟩, hb'⟩ ↦ by cases hb'; rfl }
      let hiso : hypercubeGraph n ≃g (hypercubeGraph n □ SimpleGraph.pathGraph 2).induce
          (Prod.snd ⁻¹' {b}) :=
        { toEquiv := emb
          map_rel_iff' := by intro x y; simp [emb, SimpleGraph.boxProd_adj] }
      have himg : hiso '' (S : Set (Fin n → Bool)) =
          {x : Prod.snd ⁻¹' {b} | x.1 ∈ (S₂ : Set _)} := by
        ext ⟨⟨v, b'⟩, hb'⟩
        change b' = b at hb'
        subst hb'
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, S₂, Finset.mem_product,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨x, hx, hEq⟩
          have : x = v := by
            have := congrArg (fun t : Prod.snd ⁻¹' {b'} ↦ t.1.1) hEq
            simpa [hiso, emb] using this
          exact this ▸ hx
        · intro hv; exact ⟨v, hv, rfl⟩
      rw [← himg]
      exact (iso_isRedundantIdentifyingCode_iff hiso _).mpr hS
    · intro w₁ hw₁ w₂ hw₂
      have h1 := SimpleGraph.boxProd_adj.mp hw₁.1
      have h2 := SimpleGraph.boxProd_adj.mp hw₂.1
      have hb1 : w₁.2 = b' := hw₁.2
      have hb2 : w₂.2 = b' := hw₂.2
      have hfst1 : u.1 = w₁.1 := by
        rcases h1 with ⟨_, heq⟩ | ⟨_, hfst⟩
        · exact absurd (heq.trans hb1) hub
        · exact hfst
      have hfst2 : u.1 = w₂.1 := by
        rcases h2 with ⟨_, heq⟩ | ⟨_, hfst⟩
        · exact absurd (heq.trans hb2) hub
        · exact hfst
      exact Prod.ext (hfst1.symm.trans hfst2) (hb1.trans hb2.symm)
  have hprod_has : HasRedundantIdentifyingCode (hypercubeGraph n □ SimpleGraph.pathGraph 2) :=
    ⟨(S₂ : Set _), hS₂_red⟩
  refine ⟨(iso_hasRedundantIdentifyingCode_iff (hypercubeSuccIsoBoxProd n)).mpr hprod_has, ?_⟩
  rw [iso_redIcNum_eq (hypercubeSuccIsoBoxProd n), ← hcard]
  have hle := redIcNum_le_of_isRedIC hS₂_red
  simpa [S₂, Finset.card_product, mul_comm] using hle

/-- Every hypercube $Q_n$ with $n \ge 2$ admits a RED:IC (`paper.md:236`). -/
theorem hasRedIC_hypercubeGraph {n : ℕ} (hn : 2 ≤ n) :
    HasRedundantIdentifyingCode (hypercubeGraph n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact (iso_hasRedundantIdentifyingCode_iff cycleFourIsoHypercubeTwo).mp
      ⟨Set.univ, isRedIC_cycleGraph_four_univ⟩
  | succ k hk ih =>
    exact (hasRedIC_and_redIcNum_hypercube_succ ih).1

/-- **Monotonicity of hypercube RED:IC density** (`paper.md:236`): $\mathrm{RED:IC\%}(Q_n)$ is a
non-increasing sequence for $n \ge 2$. -/
theorem minRedIcDensity_hypercube_succ_le {n : ℕ} (hn : 2 ≤ n) :
    minRedIcDensity (hypercubeGraph (n + 1)) ≤ minRedIcDensity (hypercubeGraph n) := by
  have h_has := hasRedIC_hypercubeGraph hn
  have ⟨h_succ_has, h_le⟩ := hasRedIC_and_redIcNum_hypercube_succ h_has
  rw [minRedIcDensity_of_finite (connected_hypercubeGraph (n + 1)) h_succ_has,
    minRedIcDensity_of_finite (connected_hypercubeGraph n) h_has]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle_r : (redIcNum (hypercubeGraph (n + 1)) : ℝ) ≤ 2 * (redIcNum (hypercubeGraph n) : ℝ) := by
    exact_mod_cast h_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [pow_succ']
  push_cast
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- Optimal $12$-vertex RED:IC on $Q_5$: all vectors of Hamming weight `≤ 1` or `≥ 4`
(`paper.md:236`, Figure 10). -/
def hypercubeFiveCode : Finset (Fin 5 → Bool) :=
  Finset.univ.filter fun x ↦
    let wt := (Finset.univ.filter fun i : Fin 5 ↦ x i = true).card
    wt ≤ 1 ∨ 4 ≤ wt

private def q5Flip (x : Fin 5 → Bool) (i : Fin 5) : Fin 5 → Bool :=
  Function.update x i (!x i)

private def q5Wt (x : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 ↦ x i = true).card

private theorem q5_adj_iff_flip (x y : Fin 5 → Bool) :
    (hypercubeGraph 5).Adj x y ↔ ∃ i : Fin 5, y = q5Flip x i := by
  constructor
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [q5Flip, Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp only [q5Flip, Function.update_of_ne hji]; exact (hj j hji).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hji ↦ by simp [q5Flip, hji]⟩
    simp only [q5Flip, Function.update_self]; cases x i <;> decide

private theorem q5Wt_flip_of_false {x : Fin 5 → Bool} {i : Fin 5} (h : x i = false) :
    q5Wt (q5Flip x i) = q5Wt x + 1 := by
  have heq : Finset.univ.filter (fun j : Fin 5 ↦ q5Flip x i j = true) =
      insert i (Finset.univ.filter (fun j : Fin 5 ↦ x j = true)) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [q5Flip, h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hji, false_or]
      simp only [q5Flip, Function.update_of_ne hji]
  have hni : i ∉ Finset.univ.filter (fun j : Fin 5 ↦ x j = true) := by simp [h]
  simp only [q5Wt, heq, Finset.card_insert_of_notMem hni]

private theorem q5Wt_flip_of_true {x : Fin 5 → Bool} {i : Fin 5} (h : x i = true) :
    q5Wt (q5Flip x i) + 1 = q5Wt x := by
  have heq : Finset.univ.filter (fun j : Fin 5 ↦ x j = true) =
      insert i (Finset.univ.filter (fun j : Fin 5 ↦ q5Flip x i j = true)) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [q5Flip, h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hji, false_or]
      simp only [q5Flip, Function.update_of_ne hji]
  have hni : i ∉ Finset.univ.filter (fun j : Fin 5 ↦ q5Flip x i j = true) := by
    simp [q5Flip, h]
  simp only [q5Wt, heq, Finset.card_insert_of_notMem hni]

private theorem q5Wt_le_five (x : Fin 5 → Bool) : q5Wt x ≤ 5 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)

private theorem q5Wt_compl (x : Fin 5 → Bool) : q5Wt (fun i ↦ !x i) + q5Wt x = 5 := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
    (p := fun i ↦ x i = true)
  have hfilt : (Finset.univ.filter fun i : Fin 5 ↦ (!x i) = true) =
      Finset.univ.filter (fun i : Fin 5 ↦ ¬x i = true) := by
    ext i; cases x i <;> simp
  simp only [q5Wt, hfilt]
  rw [add_comm, hsum, Finset.card_univ, Fintype.card_fin]

private theorem q5_hcl6 (v : Fin 5 → Bool)
    [DecidablePred (fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w)] :
    (Finset.univ.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w).card = 6 := by
  have heq : (Finset.univ.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w) =
      insert v (Finset.univ.image (q5Flip v)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, q5_adj_iff_flip, eq_comm (a := w)]
  have hnv : v ∉ Finset.univ.image (q5Flip v) := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have := congrFun hi i; simp only [q5Flip, Function.update_self] at this
    cases v i <;> simp at this
  have hinj : Function.Injective (q5Flip v) := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp only [q5Flip, Function.update_self, Function.update_of_ne hne] at this
    cases v i <;> simp at this
  rw [heq, Finset.card_insert_of_notMem hnv, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

private theorem q5_code_card_and_red :
    hypercubeFiveCode.card = 12 ∧
      IsRedundantIdentifyingCode (hypercubeGraph 5) (hypercubeFiveCode : Set _) := by
  classical
  let allF : Fin 5 → Bool := fun _ ↦ false
  let allT : Fin 5 → Bool := fun _ ↦ true
  let e1 : Fin 5 → (Fin 5 → Bool) := q5Flip allF
  let e4 : Fin 5 → (Fin 5 → Bool) := q5Flip allT
  have he1_wt : ∀ i : Fin 5, q5Wt (e1 i) = 1 := fun i ↦ by
    have h0 : q5Wt allF = 0 := by simp [q5Wt, allF]
    simpa [e1, h0] using q5Wt_flip_of_false (x := allF) (i := i) rfl
  have he4_wt : ∀ i : Fin 5, q5Wt (e4 i) = 4 := fun i ↦ by
    have h5 : q5Wt allT = 5 := by simp [q5Wt, allT]
    have := q5Wt_flip_of_true (x := allT) (i := i) rfl
    dsimp only [e4]; omega
  have hallF_wt : q5Wt allF = 0 := by simp [q5Wt, allF]
  have hallT_wt : q5Wt allT = 5 := by simp [q5Wt, allT]
  have hwt0 : ∀ x, q5Wt x = 0 ↔ x = allF := fun x ↦ by
    constructor
    · intro h; ext i
      have hni : i ∉ Finset.univ.filter (fun j : Fin 5 ↦ x j = true) := by
        rw [Finset.card_eq_zero.mp h]; simp
      cases hx : x i <;> simp_all [allF]
    · rintro rfl; exact hallF_wt
  have hwt1 : ∀ x, q5Wt x = 1 ↔ ∃ i : Fin 5, x = e1 i := fun x ↦ by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      refine ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        have hmem : j ∈ Finset.univ.filter (fun k : Fin 5 ↦ x k = true) := by rw [hi]; simp
        simpa [e1, q5Flip, allF] using (Finset.mem_filter.mp hmem).2
      · have hnm : j ∉ Finset.univ.filter (fun k : Fin 5 ↦ x k = true) := by rw [hi]; simp [hji]
        have hxf : x j = false := by
          cases hx : x j with
          | false => rfl
          | true => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩) hnm
        simp [e1, q5Flip, allF, Function.update_of_ne hji, hxf]
    · rintro ⟨i, rfl⟩; exact he1_wt i
  have hwt5 : ∀ x, q5Wt x = 5 ↔ x = allT := fun x ↦ by
    have hc := q5Wt_compl x
    constructor
    · intro h
      have h0 : (fun i ↦ !x i) = allF := (hwt0 _).mp (by omega)
      ext i; have := congrFun h0 i; cases hx : x i <;> simp_all [allF, allT]
    · rintro rfl; exact hallT_wt
  have hwt4 : ∀ x, q5Wt x = 4 ↔ ∃ i : Fin 5, x = e4 i := fun x ↦ by
    have hc := q5Wt_compl x
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (hwt1 (fun j ↦ !x j)).mp (by omega)
      refine ⟨i, funext fun j ↦ ?_⟩
      have := congrFun hi j
      by_cases hji : j = i
      · subst hji; simp only [e1, e4, q5Flip, allF, allT, Function.update_self] at this ⊢
        cases hx : x j <;> simp_all
      · simp only [e1, e4, q5Flip, allF, allT, Function.update_of_ne hji] at this ⊢
        cases hx : x j <;> simp_all
    · rintro ⟨i, rfl⟩; exact he4_wt i
  have hmem_code : ∀ x, x ∈ hypercubeFiveCode ↔ q5Wt x ≤ 1 ∨ 4 ≤ q5Wt x := fun x ↦ by
    simp [hypercubeFiveCode, q5Wt]
  have hcard12 : hypercubeFiveCode.card = 12 := by
    let S0 : Finset (Fin 5 → Bool) := {allF}
    let S1 : Finset (Fin 5 → Bool) := Finset.univ.image e1
    let S4 : Finset (Fin 5 → Bool) := Finset.univ.image e4
    let S5 : Finset (Fin 5 → Bool) := {allT}
    have hsplit : hypercubeFiveCode = (S0 ∪ S1) ∪ (S4 ∪ S5) := by
      ext x
      rw [hmem_code]
      have h5 := q5Wt_le_five x
      simp only [S0, S1, S4, S5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      have h1' : (∃ a : Fin 5, e1 a = x) ↔ q5Wt x = 1 := by
        rw [hwt1]; constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩
      have h4' : (∃ a : Fin 5, e4 a = x) ↔ q5Wt x = 4 := by
        rw [hwt4]; constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩
      rw [← hwt0, ← hwt5, h1', h4']
      omega
    have he1_inj : Function.Injective e1 := fun i j hij ↦ by
      by_contra hne; have := congrFun hij i; simp [e1, q5Flip, allF, hne] at this
    have he4_inj : Function.Injective e4 := fun i j hij ↦ by
      by_contra hne; have := congrFun hij i; simp [e4, q5Flip, allT, hne] at this
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
      rw [Finset.mem_singleton] at h0; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have := he1_wt i; rw [h0, hallF_wt] at this; omega
    have hd45 : Disjoint S4 S5 := Finset.disjoint_left.mpr fun x h4 h5 ↦ by
      rw [Finset.mem_singleton] at h5; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h4
      have := he4_wt i; rw [h5, hallT_wt] at this; omega
    have hdlo : Disjoint (S0 ∪ S1) (S4 ∪ S5) := Finset.disjoint_left.mpr fun x hlo hhi ↦ by
      have hwlo : q5Wt x ≤ 1 := by
        rcases Finset.mem_union.mp hlo with h0 | h1
        · rw [Finset.mem_singleton.mp h0, hallF_wt]; omega
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; rw [he1_wt i]
      have hwhi : 4 ≤ q5Wt x := by
        rcases Finset.mem_union.mp hhi with h4 | h5
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h4; rw [he4_wt i]
        · rw [Finset.mem_singleton.mp h5, hallT_wt]; omega
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdlo, Finset.card_union_of_disjoint hd01,
      Finset.card_union_of_disjoint hd45, Finset.card_singleton, Finset.card_singleton,
      Finset.card_image_of_injective _ he1_inj, Finset.card_image_of_injective _ he4_inj,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard12, ?_⟩
  let L : (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun v ↦
    hypercubeFiveCode.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w
  have hmem_L : ∀ v w, w ∈ L v ↔
      w ∈ identifyingSet (hypercubeGraph 5) (hypercubeFiveCode : Set _) v :=
    fun v w ↦ by simp [L, mem_identifyingSet, and_comm]
  have hL_low_card : ∀ v, q5Wt v ≤ 2 →
      (q5Wt v = 0 → (L v).card = 6) ∧
      (q5Wt v = 1 → L v = {allF, v} ∧ (L v).card = 2) ∧
      (q5Wt v = 2 → (∀ i : Fin 5, e1 i ∈ L v ↔ v i = true) ∧ allF ∉ L v ∧ (L v).card = 2) := by
    intro v hv2
    have hlow_wt : ∀ w ∈ L v, q5Wt w ≤ 1 := fun w hw ↦ by
      have hwC := (hmem_code w).mp (Finset.mem_filter.mp hw).1
      rcases (Finset.mem_filter.mp hw).2 with rfl | hadj
      · omega
      · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip v w).mp hadj
        cases hvi : v i
        · have := q5Wt_flip_of_false hvi; omega
        · have := q5Wt_flip_of_true hvi; omega
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hvF : v = allF := (hwt0 v).mp h0
      subst hvF
      have heq : L allF = Finset.univ.filter fun w ↦ w = allF ∨ (hypercubeGraph 5).Adj allF w := by
        ext w; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro (rfl | hadj)
        · exact (hmem_code _).mpr (Or.inl (by rw [hallF_wt]; omega))
        · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip allF w).mp hadj
          exact (hmem_code _).mpr (Or.inl (by rw [he1_wt i]))
      rw [heq, q5_hcl6 allF]
    · have hLv : L v = {allF, v} := by
        ext w; constructor
        · intro hw
          have hw1 := hlow_wt w hw
          have hcl := (Finset.mem_filter.mp hw).2
          by_cases hw0 : q5Wt w = 0
          · simp [(hwt0 w).mp hw0]
          · rcases hcl with rfl | hadj
            · simp
            · exfalso; obtain ⟨i, rfl⟩ := (q5_adj_iff_flip v w).mp hadj
              cases hvi : v i
              · have := q5Wt_flip_of_false hvi; omega
              · have := q5Wt_flip_of_true hvi; omega
        · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · obtain ⟨i, rfl⟩ := (hwt1 v).mp h1
            refine Finset.mem_filter.mpr ⟨(hmem_code _).mpr (Or.inl (by rw [hallF_wt]; omega)),
              Or.inr ((q5_adj_iff_flip (e1 i) allF).mpr ⟨i, funext fun j ↦ ?_⟩)⟩
            by_cases hji : j = i <;> simp [e1, q5Flip, allF, hji]
          · exact Finset.mem_filter.mpr ⟨(hmem_code _).mpr (Or.inl (by omega)), Or.inl rfl⟩
      have hne : allF ≠ v := fun h ↦ by rw [← h, hallF_wt] at h1; omega
      exact ⟨hLv, by rw [hLv, Finset.card_pair hne]⟩
    · have hT2 : (Finset.univ.filter fun i : Fin 5 ↦ v i = true).card = 2 := h2
      obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hT2
      have hvi : v i = true :=
        (Finset.mem_filter.mp (by rw [hpair]; simp :
          i ∈ Finset.univ.filter fun k : Fin 5 ↦ v k = true)).2
      have hvj : v j = true :=
        (Finset.mem_filter.mp (by rw [hpair]; simp :
          j ∈ Finset.univ.filter fun k : Fin 5 ↦ v k = true)).2
      have hv_iff : ∀ k : Fin 5, v k = true ↔ k = i ∨ k = j := fun k ↦ by
        have := Finset.ext_iff.mp hpair k; simpa using this
      have hflip_i : q5Flip v i = e1 j := by
        ext k; by_cases hki : k = i
        · subst hki; simp [q5Flip, e1, allF, hvi, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [q5Flip, e1, allF, hki, hvj]
          · have hvk : v k = false := by
              cases h : v k with
              | false => rfl
              | true => exfalso; exact ((hv_iff k).mp h).elim hki hkj
            simp [q5Flip, e1, allF, hki, hkj, hvk]
      have hflip_j : q5Flip v j = e1 i := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [q5Flip, e1, allF, hvj, hij.symm]
        · by_cases hki : k = i
          · subst hki; simp [q5Flip, e1, allF, hkj, hvi]
          · have hvk : v k = false := by
              cases h : v k with
              | false => rfl
              | true => exfalso; exact ((hv_iff k).mp h).elim hki hkj
            simp [q5Flip, e1, allF, hki, hkj, hvk]
      have hLv : L v = {e1 i, e1 j} := by
        ext w; constructor
        · intro hw
          have hw1 := hlow_wt w hw
          rcases (Finset.mem_filter.mp hw).2 with rfl | hadj
          · omega
          · obtain ⟨k, rfl⟩ := (q5_adj_iff_flip v w).mp hadj
            cases hvk : v k
            · have := q5Wt_flip_of_false hvk; omega
            · rcases (hv_iff k).mp hvk with rfl | rfl
              · rw [hflip_i]; simp
              · rw [hflip_j]; simp
        · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(hmem_code _).mpr (Or.inl (by rw [he1_wt i])),
              Or.inr ((q5_adj_iff_flip v (e1 i)).mpr ⟨j, hflip_j.symm⟩)⟩
          · exact Finset.mem_filter.mpr ⟨(hmem_code _).mpr (Or.inl (by rw [he1_wt j])),
              Or.inr ((q5_adj_iff_flip v (e1 j)).mpr ⟨i, hflip_i.symm⟩)⟩
      have heij : e1 i ≠ e1 j := fun h ↦ by
        have := congrFun h i; simp [e1, q5Flip, allF, hij] at this
      have hnF : allF ∉ L v := by
        rw [hLv]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := he1_wt i; rw [← h, hallF_wt] at this; omega,
          fun h ↦ by have := he1_wt j; rw [← h, hallF_wt] at this; omega⟩
      refine ⟨fun k ↦ ?_, hnF, by rw [hLv, Finset.card_pair heij]⟩
      rw [hLv, Finset.mem_insert, Finset.mem_singleton, hv_iff k]
      have hinj : ∀ a b, e1 a = e1 b ↔ a = b := fun a b ↦
        ⟨fun h ↦ by by_contra hne; have := congrFun h a; simp [e1, q5Flip, allF, hne] at this,
          fun h ↦ h ▸ rfl⟩
      rw [hinj, hinj]
  -- Bit-complement automorphism preserves hypercubeFiveCode and maps wt v ↦ 5 - wt v.
  let comp : (Fin 5 → Bool) → (Fin 5 → Bool) := fun x i ↦ !x i
  have hcomp_inv : ∀ x, comp (comp x) = x := fun x ↦ funext fun i ↦ Bool.not_not (x i)
  have hcomp_adj : ∀ x y,
      (hypercubeGraph 5).Adj (comp x) (comp y) ↔ (hypercubeGraph 5).Adj x y := by
    intro x y
    constructor <;> rintro ⟨i, hi, hj⟩ <;> refine ⟨i, ?_, fun j hji ↦ ?_⟩
    · intro h; exact hi (by simp [comp, h])
    · have := hj j hji; simp only [comp] at this; exact Bool.not_inj this
    · intro h; exact hi (Bool.not_inj (by simpa [comp] using h))
    · simp [comp, hj j hji]
  have hcomp_wt : ∀ x, q5Wt (comp x) + q5Wt x = 5 := q5Wt_compl
  have hcomp_code : ∀ x, comp x ∈ hypercubeFiveCode ↔ x ∈ hypercubeFiveCode := fun x ↦ by
    rw [hmem_code, hmem_code]; have := hcomp_wt x; omega
  have hcomp_L : ∀ v, L (comp v) = (L v).image comp := by
    intro v; ext w
    simp only [L, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro ⟨hwC, hwcl⟩
      refine ⟨comp w, ⟨(hcomp_code w).mpr hwC, ?_⟩, hcomp_inv w⟩
      rcases hwcl with rfl | hadj
      · exact Or.inl (hcomp_inv v)
      · exact Or.inr ((hcomp_adj v (comp w)).mp (by rwa [hcomp_inv]))
    · rintro ⟨u, ⟨huC, hucl⟩, rfl⟩
      refine ⟨(hcomp_code u).mpr huC, ?_⟩
      rcases hucl with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr ((hcomp_adj v u).mpr hadj)
  have hL_ge2 : ∀ v, 2 ≤ (L v).card := fun v ↦ by
    by_cases hv2 : q5Wt v ≤ 2
    · obtain ⟨h0, h1, h2⟩ := hL_low_card v hv2
      have : q5Wt v = 0 ∨ q5Wt v = 1 ∨ q5Wt v = 2 := by omega
      rcases this with h | h | h
      · rw [h0 h]; omega
      · rw [(h1 h).2]
      · rw [(h2 h).2.2]
    · have hc2 : q5Wt (comp v) ≤ 2 := by have := hcomp_wt v; omega
      have hcard_eq : (L (comp v)).card = (L v).card := by
        rw [hcomp_L, Finset.card_image_of_injective _ (Function.LeftInverse.injective hcomp_inv)]
      rw [← hcard_eq]
      obtain ⟨h0, h1, h2⟩ := hL_low_card (comp v) hc2
      have : q5Wt (comp v) = 0 ∨ q5Wt (comp v) = 1 ∨ q5Wt (comp v) = 2 := by omega
      rcases this with h | h | h
      · rw [h0 h]; omega
      · rw [(h1 h).2]
      · rw [(h2 h).2.2]
  have hL_low_dist : ∀ u v, q5Wt u ≤ 2 → q5Wt v ≤ 2 → u ≠ v →
      2 ≤ ((L u \ L v) ∪ (L v \ L u)).card := by
    intro u v hu2 hv2 huv
    have hdisj : Disjoint (L u \ L v) (L v \ L u) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [Finset.card_union_of_disjoint hdisj]
    have hcard_sdiff_ge : ∀ A B : Finset (Fin 5 → Bool),
        A.card - B.card ≤ (A \ B).card := fun A B ↦ by
      have := Finset.card_sdiff_add_card_inter A B
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
      omega
    obtain ⟨hu0, hu1, hu2'⟩ := hL_low_card u hu2
    obtain ⟨hv0, hv1, hv2'⟩ := hL_low_card v hv2
    have hcases : (q5Wt u = 0 ∨ q5Wt u = 1 ∨ q5Wt u = 2) ∧
        (q5Wt v = 0 ∨ q5Wt v = 1 ∨ q5Wt v = 2) := by omega
    have h22 : (L u).card = 2 → (L v).card = 2 → L u ≠ L v →
        2 ≤ (L u \ L v).card + (L v \ L u).card := fun hcu hcv hne ↦ by
      have h1 : 1 ≤ (L u \ L v).card := Finset.card_pos.mpr (by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hne (Finset.eq_of_subset_of_card_le h (by omega)))
      have h2 : 1 ≤ (L v \ L u).card := Finset.card_pos.mpr (by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hne.symm (Finset.eq_of_subset_of_card_le h (by omega)))
      omega
    rcases hcases with ⟨h | h | h, h' | h' | h'⟩
    · exact absurd (((hwt0 u).mp h).trans ((hwt0 v).mp h').symm) huv
    · have := hcard_sdiff_ge (L u) (L v); rw [hu0 h, (hv1 h').2] at this; omega
    · have := hcard_sdiff_ge (L u) (L v); rw [hu0 h, (hv2' h').2.2] at this; omega
    · have := hcard_sdiff_ge (L v) (L u); rw [hv0 h', (hu1 h).2] at this; omega
    · refine h22 (hu1 h).2 (hv1 h').2 fun heq ↦ huv ?_
      have hu_in : u ∈ L v := heq ▸ (by rw [(hu1 h).1]; simp)
      rw [(hv1 h').1, Finset.mem_insert, Finset.mem_singleton] at hu_in
      exact hu_in.elim (fun hF ↦ absurd ((hwt0 u).mpr hF) (by omega)) id
    · refine h22 (hu1 h).2 (hv2' h').2.2 fun heq ↦ (hv2' h').2.1 ?_
      rw [← heq, (hu1 h).1]; simp
    · have := hcard_sdiff_ge (L v) (L u); rw [hv0 h', (hu2' h).2.2] at this; omega
    · refine h22 (hu2' h).2.2 (hv1 h').2 fun heq ↦ (hu2' h).2.1 ?_
      rw [heq, (hv1 h').1]; simp
    · refine h22 (hu2' h).2.2 (hv2' h').2.2 fun heq ↦ huv (funext fun k ↦ ?_)
      have hiff : u k = true ↔ v k = true := by
        rw [← (hu2' h).1 k, heq, (hv2' h').1 k]
      cases huk : u k <;> cases hvk : v k <;> simp_all
  rw [isRedundantIdentifyingCode_iff_exists_two]
  constructor
  · intro v
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by have := hL_ge2 v; omega : 1 < (L v).card)
    exact ⟨a, (hmem_L v a).mp ha, b, (hmem_L v b).mp hb, hab⟩
  · intro u v huv
    have hcard_sd : 2 ≤ ((L u \ L v) ∪ (L v \ L u)).card := by
      by_cases hu2 : q5Wt u ≤ 2
      · by_cases hv2 : q5Wt v ≤ 2
        · exact hL_low_dist u v hu2 hv2 huv
        · have hdisj : Disjoint (L u) (L v) := Finset.disjoint_left.mpr fun w hwu hwv ↦ by
            have h1 : q5Wt w ≤ 1 := by
              have hwC := (hmem_code w).mp (Finset.mem_filter.mp hwu).1
              rcases (Finset.mem_filter.mp hwu).2 with rfl | hadj
              · omega
              · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip u w).mp hadj
                cases hui : u i
                · have := q5Wt_flip_of_false hui; omega
                · have := q5Wt_flip_of_true hui; omega
            have h4 : 4 ≤ q5Wt w := by
              have hwC := (hmem_code w).mp (Finset.mem_filter.mp hwv).1
              rcases (Finset.mem_filter.mp hwv).2 with rfl | hadj
              · omega
              · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip v w).mp hadj
                cases hvi : v i
                · have := q5Wt_flip_of_false hvi; omega
                · have := q5Wt_flip_of_true hvi; omega
            omega
          have hsub : L u ⊆ (L u \ L v) ∪ (L v \ L u) := by
            rw [Finset.sdiff_eq_self_of_disjoint hdisj]; exact Finset.subset_union_left
          exact (hL_ge2 u).trans (Finset.card_le_card hsub)
      · by_cases hv2 : q5Wt v ≤ 2
        · have hdisj : Disjoint (L v) (L u) := Finset.disjoint_left.mpr fun w hwv hwu ↦ by
            have h1 : q5Wt w ≤ 1 := by
              have hwC := (hmem_code w).mp (Finset.mem_filter.mp hwv).1
              rcases (Finset.mem_filter.mp hwv).2 with rfl | hadj
              · omega
              · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip v w).mp hadj
                cases hvi : v i
                · have := q5Wt_flip_of_false hvi; omega
                · have := q5Wt_flip_of_true hvi; omega
            have h4 : 4 ≤ q5Wt w := by
              have hwC := (hmem_code w).mp (Finset.mem_filter.mp hwu).1
              rcases (Finset.mem_filter.mp hwu).2 with rfl | hadj
              · omega
              · obtain ⟨i, rfl⟩ := (q5_adj_iff_flip u w).mp hadj
                cases hui : u i
                · have := q5Wt_flip_of_false hui; omega
                · have := q5Wt_flip_of_true hui; omega
            omega
          have hsub : L v ⊆ (L u \ L v) ∪ (L v \ L u) := by
            rw [Finset.sdiff_eq_self_of_disjoint hdisj]; exact Finset.subset_union_right
          exact (hL_ge2 v).trans (Finset.card_le_card hsub)
        · have hcu : q5Wt (comp u) ≤ 2 := by have := hcomp_wt u; omega
          have hcv : q5Wt (comp v) ≤ 2 := by have := hcomp_wt v; omega
          have hcuv : comp u ≠ comp v := fun h ↦ huv (by simpa [hcomp_inv] using congrArg comp h)
          have hcomp_sd : (L (comp u) \ L (comp v)) ∪ (L (comp v) \ L (comp u)) =
              ((L u \ L v) ∪ (L v \ L u)).image comp := by
            have hinj := Function.LeftInverse.injective hcomp_inv
            ext w
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, hcomp_L]
            constructor
            · rintro (⟨⟨x, hxu, rfl⟩, hnv⟩ | ⟨⟨x, hxv, rfl⟩, hnu⟩)
              · exact ⟨x, Or.inl ⟨hxu, fun hxv ↦ hnv ⟨x, hxv, rfl⟩⟩, rfl⟩
              · exact ⟨x, Or.inr ⟨hxv, fun hxu ↦ hnu ⟨x, hxu, rfl⟩⟩, rfl⟩
            · rintro ⟨x, (⟨hxu, hnv⟩ | ⟨hxv, hnu⟩), rfl⟩
              · exact Or.inl ⟨⟨x, hxu, rfl⟩, fun ⟨y, hyv, hyx⟩ ↦ hnv (hinj hyx ▸ hyv)⟩
              · exact Or.inr ⟨⟨x, hxv, rfl⟩, fun ⟨y, hyu, hyx⟩ ↦ hnu (hinj hyx ▸ hyu)⟩
          have hge := hL_low_dist (comp u) (comp v) hcu hcv hcuv
          rwa [hcomp_sd, Finset.card_image_of_injective _
            (Function.LeftInverse.injective hcomp_inv)] at hge
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((L u \ L v) ∪ (L v \ L u)).card)
    have hconv : ∀ w ∈ (L u \ L v) ∪ (L v \ L u),
        w ∈ identifyingSet (hypercubeGraph 5) (hypercubeFiveCode : Set _) u ∆
            identifyingSet (hypercubeGraph 5) (hypercubeFiveCode : Set _) v := fun w hw ↦ by
      rw [Set.mem_symmDiff]
      rcases Finset.mem_union.mp hw with h | h
      · exact Or.inl ⟨(hmem_L u w).mp (Finset.mem_sdiff.mp h).1,
          fun hv' ↦ (Finset.mem_sdiff.mp h).2 ((hmem_L v w).mpr hv')⟩
      · exact Or.inr ⟨(hmem_L v w).mp (Finset.mem_sdiff.mp h).1,
          fun hu' ↦ (Finset.mem_sdiff.mp h).2 ((hmem_L u w).mpr hu')⟩
    exact ⟨a, hconv a ha, b, hconv b hb, hab⟩

/-- **Exact value for $Q_5$** (`paper.md:236`): $\mathrm{RED:IC}(Q_5) = 12$ and
$\mathrm{RED:IC\%}(Q_5) = \frac{3}{8}$. -/
theorem redIcNum_and_density_hypercubeGraph_five :
    redIcNum (hypercubeGraph 5) = 12 ∧ minRedIcDensity (hypercubeGraph 5) = 3 / 8 := by
  classical
  obtain ⟨hcode_card, hcode_red⟩ := q5_code_card_and_red
  have hnum : redIcNum (hypercubeGraph 5) = 12 := by
    refine le_antisymm (hcode_card ▸ redIcNum_le_of_isRedIC hcode_red) ?_
    refine le_redIcNum_of_forall ⟨(hypercubeFiveCode : Set _), hcode_red⟩ fun S hS ↦ ?_
    -- Lower bound 12 ≤ S.card via total domination excess ∑_v (dom(v) - 2) = 6*|S| - 64!
    by_contra hlt
    push Not at hlt
    have hcl6 : ∀ v : Fin 5 → Bool,
        (Finset.univ.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w).card = 6 :=
      fun v ↦ q5_hcl6 v
    let dom : (Fin 5 → Bool) → ℕ := fun v ↦
      (S.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w).card
    have hdom_ge2 : ∀ v, 2 ≤ dom v := fun v ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom v)
      have hsub : ({a, b} : Finset _) ⊆ S.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha.2, ha.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hb.2, hb.1⟩
      exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
    have hsum_dom : ∑ v : Fin 5 → Bool, dom v = 6 * S.card := by
      calc ∑ v : Fin 5 → Bool, dom v
          = ∑ v : Fin 5 → Bool, ∑ w ∈ S, if w = v ∨ (hypercubeGraph 5).Adj v w then 1 else 0 :=
              Finset.sum_congr rfl fun v _ ↦ by simp [dom]
        _ = ∑ w ∈ S, ∑ v : Fin 5 → Bool, if w = v ∨ (hypercubeGraph 5).Adj v w then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ w ∈ S, (Finset.univ.filter fun v ↦ v = w ∨ (hypercubeGraph 5).Adj w v).card := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              have : (w = v ∨ (hypercubeGraph 5).Adj v w) ↔
                (v = w ∨ (hypercubeGraph 5).Adj w v) := by
                rw [eq_comm, SimpleGraph.adj_comm]
              simp [this]
        _ = ∑ _w ∈ S, 6 := Finset.sum_congr rfl fun w _ ↦ hcl6 w
        _ = 6 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_exc : ∑ v : Fin 5 → Bool, (dom v - 2) + 64 = 6 * S.card := by
      have h1 : ∑ v : Fin 5 → Bool, (dom v - 2) + ∑ _v : Fin 5 → Bool, 2 =
          ∑ v : Fin 5 → Bool, dom v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdom_ge2 v)
      have h2 : ∑ _v : Fin 5 → Bool, 2 = 64 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        rfl
      omega
    -- Hence S.card = 11 and ∑_v (dom v - 2) = 2!
    have hS11 : S.card = 11 := by omega
    have hexc2 : ∑ v : Fin 5 → Bool, (dom v - 2) = 2 := by omega
    -- Every edge u ~ v inside S satisfies (dom u - 2) + (dom v - 2) ≥ 2!
    have hedge_exc : ∀ u ∈ S, ∀ v ∈ S, (hypercubeGraph 5).Adj u v →
        2 ≤ (dom u - 2) + (dom v - 2) := fun u hu v hv huv ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished huv.ne)
      let Au := S.filter fun w ↦ w = u ∨ (hypercubeGraph 5).Adj u w
      let Av := S.filter fun w ↦ w = v ∨ (hypercubeGraph 5).Adj v w
      have h2int : 2 ≤ (Au ∩ Av).card := by
        have hsub : ({u, v} : Finset _) ⊆ Au ∩ Av := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩,
              Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩,
              Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩⟩
        exact (Finset.card_pair huv.ne).symm.trans_le (Finset.card_le_card hsub)
      have h2sd : 2 ≤ (Au \ Av).card + (Av \ Au).card := by
        have hdisj : Disjoint (Au \ Av) (Av \ Au) := Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        rw [← Finset.card_union_of_disjoint hdisj]
        have hsub : ({a, b} : Finset _) ⊆ (Au \ Av) ∪ (Av \ Au) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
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
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      have hu_eq : (Au \ Av).card + (Au ∩ Av).card = Au.card := Finset.card_sdiff_add_card_inter _ _
      have hv_eq : (Av \ Au).card + (Au ∩ Av).card = Av.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
      have hdu := hdom_ge2 u; have hdv := hdom_ge2 v
      change 2 ≤ (Au.card - 2) + (Av.card - 2)
      omega
    -- Let E = {v ∈ S | dom v ≥ 3}: every vertex u ∈ S has a neighbor v ∈ S, so either u ∈ E or v ∈
    -- E!
    -- Moreover, if E = {c} (singleton), then every u ∈ S \ {c} is adjacent to c ⇒ |S| ≤ 1 + 5 = 6!
    -- If E = {c₁, c₂} (2 vertices), then dom c₁ = dom c₂ = 3, so every edge in S MUST connect c₁
    -- and c₂
    -- (since any edge u ~ c₁ with u ∉ E has (dom u - 2) + (dom c₁ - 2) = 0 + 1 = 1 < 2!), so no
    -- other
    -- vertex of S can have a neighbor in S! Contradicts |S| = 11 > 2!
    let E : Finset (Fin 5 → Bool) := S.filter fun v ↦ 3 ≤ dom v
    have hE_le2 : E.card ≤ 2 := by
      calc E.card = ∑ _v ∈ E, 1 := by simp
        _ ≤ ∑ v ∈ E, (dom v - 2) := Finset.sum_le_sum fun v hv ↦ by
            have := (Finset.mem_filter.mp hv).2; omega
        _ ≤ ∑ v : Fin 5 → Bool, (dom v - 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 := hexc2
    -- Every u ∈ S has at least one neighbor v ∈ S!
    have hnb_S : ∀ u ∈ S, ∃ v ∈ S, (hypercubeGraph 5).Adj u v := fun u _ ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom u)
      by_cases hau : a = u
      · exact ⟨b, Finset.mem_coe.mp hb.2, hb.1.resolve_left fun h ↦ hab (hau.trans h.symm)⟩
      · exact ⟨a, Finset.mem_coe.mp ha.2, ha.1.resolve_left hau⟩
    -- Notice: if E.card ≤ 1, pick any u ∈ S \ E (exists since S.card = 11 > 1); its neighbor v ∈ S
    -- must satisfy dom v ≥ 4, so v ∈ E and S ⊆ N[v] (size 6 < 11)!
    -- If E.card = 2, every v ∈ E has dom v = 3 (since ∑_{v ∈ E} (dom v - 2) ≤ 2 and each term ≥ 1),
    -- so any u ∈ S \ E has dom u = 2, and its neighbor v ∈ S has dom v ≤ 3 ⇒ (dom u - 2) + (dom v -
    -- 2) ≤ 1 < 2!
    have hS_not_sub : ∃ u ∈ S, u ∉ E := by
      have hlt' : E.card < S.card := by omega
      exact Finset.exists_mem_notMem_of_card_lt_card hlt'
    obtain ⟨u₀, hu₀S, hu₀nE⟩ := hS_not_sub
    have hdu0 : dom u₀ = 2 := by
      have hge := hdom_ge2 u₀
      have hnot : ¬ 3 ≤ dom u₀ := fun h ↦ hu₀nE (Finset.mem_filter.mpr ⟨hu₀S, h⟩)
      omega
    obtain ⟨v₀, hv₀S, huv₀⟩ := hnb_S u₀ hu₀S
    have hdv0 : 4 ≤ dom v₀ := by
      have := hedge_exc u₀ hu₀S v₀ hv₀S huv₀; omega
    -- Since dom v₀ - 2 ≥ 2 and ∑_v (dom v - 2) = 2, EVERY OTHER vertex w ≠ v₀ has dom w = 2!
    have hall_other : ∀ w : Fin 5 → Bool, w ≠ v₀ → dom w = 2 := fun w hw ↦ by
      have hpair : (dom v₀ - 2) + (dom w - 2) ≤ 2 := by
        have hsub : ({v₀, w} : Finset (Fin 5 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hle : ∑ x ∈ ({v₀, w} : Finset (Fin 5 → Bool)), (dom x - 2) ≤
            ∑ x : Fin 5 → Bool, (dom x - 2) := Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_pair hw.symm, hexc2] at hle
        exact hle
      have hge := hdom_ge2 w
      omega
    -- Therefore EVERY vertex u ∈ S \ {v₀} must be adjacent to v₀ (otherwise its neighbor w ∈ S has
    -- dom w = 2, violating hedge_exc u w)! Hence S ⊆ N[v₀], so S.card ≤ 6, contradicting S.card =
    -- 11!
    have hS_sub_Nv0 : S ⊆ Finset.univ.filter fun w ↦ w = v₀ ∨ (hypercubeGraph 5).Adj v₀ w := by
      intro u huS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      by_cases huv : u = v₀
      · exact Or.inl huv
      · right
        obtain ⟨w, hwS, huw⟩ := hnb_S u huS
        by_cases hwv : w = v₀
        · exact hwv ▸ huw.symm
        · exfalso
          have h1 := hall_other u huv
          have h2 := hall_other w hwv
          have h3 := hedge_exc u huS w hwS huw
          omega
    have hle6 : S.card ≤ 6 := (Finset.card_le_card hS_sub_Nv0).trans_eq (hcl6 v₀)
    omega
  refine ⟨hnum, ?_⟩
  rw [minRedIcDensity_of_finite (connected_hypercubeGraph 5) ⟨(hypercubeFiveCode : Set _),
    hcode_red⟩,
    hnum]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- **Upper bound for large hypercubes** (`paper.md:236`): for every $n \ge 5$,
$\mathrm{RED:IC\%}(Q_n) \le \frac{3}{8}$. -/
theorem minRedIcDensity_hypercube_le_three_eighths {n : ℕ} (hn : 5 ≤ n) :
    minRedIcDensity (hypercubeGraph n) ≤ 3 / 8 := by
  induction n, hn using Nat.le_induction with
  | base => exact redIcNum_and_density_hypercubeGraph_five.2.le
  | succ k hk ih =>
    exact (minRedIcDensity_hypercube_succ_le (by omega)).trans ih

end Papers.arxiv_2112_01685
