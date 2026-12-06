module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.1–3.2 & 3.3.2: Sparse Dominating Sets, PCE, Degree Bound, and ILP

Formalizes the structural results of Section 3 (`main.tex:380-510`, `569-596`) of *Minimizing
Congestion for Balanced Dominators* (`arXiv:2112.10973`):

- Lemma `lem:prop-avgcong` (`main.tex:404-407`): `avgRCongestion_eq_sum_closedBall`.
- Power equivalence (`main.tex:427-429`) and perfect code characterization (`main.tex:447-448`).
- Theorem `thm:prop-pce` (`main.tex:465-478`): Perfect Code Editing bounds
  `PCE(G) ≤ (mac(G) - 1) * n ≤ 2 * PCE(G)`.
- Theorem `thm:prop-cong-bound` (`main.tex:488-502`): counterexample
  `mac_le_avgDegree_counterexample` on `K₂ ⊔ K₁` (isolated vertices violate the literal claim) and
  the sharp repaired theorem `mac_le_avgDegree_add_one_div_two` under `∀ v, 0 < G.degree v`.
- ILP formulations (`main.tex:576-595`): feasibility and objective correspondence for `MDS` and
  `MCDS`.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

section AverageCongestionProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Double-counting identity for total `r`-congestion** (`lem:prop-avgcong`, `main.tex:404-407`):
`∑_{v ∈ V} |N^r[v] ∩ S| = ∑_{u ∈ S} |N^r[u]|`. -/
theorem totalRCongestion_eq_sum_closedBall (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    totalRCongestion G r S = ∑ u ∈ S, (closedBall G r u).card := by
  classical
  rw [totalRCongestion_eq_sum]
  calc ∑ v : V, rCongestion G r S v
      = ∑ v : V, (closedBall G r v ∩ S).card :=
        Finset.sum_congr rfl fun v _ ↦ rCongestion_eq_card_inter G r S v
    _ = ∑ v : V, ∑ u ∈ S, if u ∈ closedBall G r v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    _ = ∑ u ∈ S, ∑ v : V, if u ∈ closedBall G r v then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ S, (closedBall G r u).card := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hEq : (∑ v : V, if u ∈ closedBall G r v then 1 else 0) =
            ∑ v : V, if v ∈ closedBall G r u then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by simp only [mem_closedBall_comm]
        rw [hEq, ← Finset.card_filter]
        congr 1
        ext v
        simp

/-- **Lemma `lem:prop-avgcong`** (`main.tex:404-407`):
average `r`-congestion can be computed as `(1 / |V|) * ∑_{u ∈ S} |N^r[u]|`. -/
theorem avgRCongestion_eq_sum_closedBall (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    avgRCongestion G r S =
      (∑ u ∈ S, ((closedBall G r u).card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgRCongestion_eq_div, totalRCongestion_eq_sum_closedBall, Nat.cast_sum]

/-- On a `d`-regular graph, the total `1`-congestion of `S` equals `(d + 1) * |S|`
(`main.tex:440-442`). -/
theorem totalRCongestion_one_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    totalRCongestion G 1 S = (d + 1) * S.card := by
  rw [totalRCongestion_eq_sum_closedBall]
  calc ∑ u ∈ S, (closedBall G 1 u).card
      = ∑ u ∈ S, (d + 1) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [card_closedBall_one, hreg u]
    _ = (d + 1) * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- On a `d`-regular graph, `avgRCongestion G 1 S = (d + 1) * |S| / |V|` (`main.tex:440-442`). -/
theorem avgRCongestion_one_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    avgRCongestion G 1 S = ((d + 1 : ℕ) * (S.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgRCongestion_eq_div, totalRCongestion_one_of_isRegularOfDegree hreg S, Nat.cast_mul]

/-- Total `1`-congestion in `G^r` equals total `r`-congestion in `G` (`main.tex:427-429`). -/
theorem totalRCongestion_graphPower (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    totalRCongestion (graphPower G r) 1 S = totalRCongestion G r S := by
  simp only [totalRCongestion_eq_sum_closedBall, closedBall_one_graphPower]

/-- Average `1`-congestion in `G^r` equals average `r`-congestion in `G` (`main.tex:427-429`). -/
theorem avgRCongestion_graphPower (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    avgRCongestion (graphPower G r) 1 S = avgRCongestion G r S := by
  simp only [avgRCongestion_eq_div, totalRCongestion_graphPower]

/-- `MCDS(G, r)` and `MCDS(G^r, 1)` have identical minimum average congestion (`main.tex:427-429`).
-/
theorem mac_graphPower (G : SimpleGraph V) (r : ℕ) :
    mac (graphPower G r) 1 = mac G r := by
  have hmin : minTotalRCongestion (graphPower G r) 1 = minTotalRCongestion G r := by
    rw [minTotalRCongestion_eq_sInf, minTotalRCongestion_eq_sInf]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, ← isRDominatingSet_iff_graphPower, totalRCongestion_graphPower]
  rw [mac_eq_div, mac_eq_div, hmin]

/-- Every `r`-dominating set has total `r`-congestion at least `|V|`. -/
theorem card_le_totalRCongestion_of_isRDominatingSet {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    (hD : IsRDominatingSet G r D) : Fintype.card V ≤ totalRCongestion G r D := by
  have h1 := isRDominatingSet_iff_forall_one_le_rCongestion.mp hD
  rw [totalRCongestion_eq_sum]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, rCongestion G r D v := Finset.sum_le_sum fun v _ ↦ h1 v

/-- `|V| ≤ minTotalRCongestion G r`. -/
theorem card_le_minTotalRCongestion (G : SimpleGraph V) (r : ℕ) :
    Fintype.card V ≤ minTotalRCongestion G r := by
  obtain ⟨D, hD, hEq⟩ := exists_isRDominatingSet_totalRCongestion_eq G r
  rw [← hEq]
  exact card_le_totalRCongestion_of_isRDominatingSet hD

/-- For any nonempty graph, `1 ≤ mac G r` (`main.tex:485`). -/
theorem one_le_mac [Nonempty V] (G : SimpleGraph V) (r : ℕ) : 1 ≤ mac G r := by
  rw [mac_eq_div]
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [one_le_div hpos]
  exact Nat.cast_le.mpr (card_le_minTotalRCongestion G r)

/-- A nonempty graph `G` admits an `r`-perfect code iff `mac^r(G) = 1` (`main.tex:447-448`). -/
theorem exists_isRPerfectCode_iff_mac_eq_one [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    (∃ D : Finset V, IsRPerfectCode G r D) ↔ mac G r = 1 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨D, hD⟩
    apply le_antisymm _ (one_le_mac G r)
    refine (mac_le_avgRCongestion hD.isRDominatingSet).trans_eq ?_
    rw [avgRCongestion_eq_div, totalRCongestion_eq_sum]
    have hD' := isRPerfectCode_iff.mp hD
    have hsum : ∑ v : V, rCongestion G r D v = Fintype.card V := by
      simp [hD']
    rw [hsum, div_self hpos.ne']
  · intro hmac
    obtain ⟨D, hD, hEq⟩ := exists_isRDominatingSet_totalRCongestion_eq G r
    have hcard : totalRCongestion G r D = Fintype.card V := by
      rw [mac_eq_div] at hmac
      have h1 : (minTotalRCongestion G r : ℝ) = Fintype.card V :=
        (div_eq_one_iff_eq hpos.ne').mp hmac
      rw [hEq]
      exact Nat.cast_injective h1
    refine ⟨D, isRPerfectCode_iff.mpr fun v ↦ ?_⟩
    have hge := isRDominatingSet_iff_forall_one_le_rCongestion.mp hD
    have hsum : ∑ w : V, (rCongestion G r D w - 1) = 0 := by
      have hsplit : ∑ w : V, (rCongestion G r D w - 1) + ∑ _w : V, 1 =
          ∑ w : V, rCongestion G r D w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hge w)
      have hsum1 : ∑ _w : V, (1 : ℕ) = Fintype.card V := by simp
      rw [totalRCongestion_eq_sum] at hcard
      omega
    have hv0 : rCongestion G r D v - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
    have hgv := hge v
    omega

end AverageCongestionProperties

section PerfectCodeEditing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(G, k)` is a yes-instance of Perfect Code Editing (`PCE`, `main.tex:459-463`):
there is a set `S` of at most `k` edges of `G` whose deletion produces a graph admitting a
`1`-perfect code. -/
def CanEditToPerfectCode (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), S.card ≤ k ∧ (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∃ D : Finset V, IsRPerfectCode (G.deleteEdges (S : Set (Sym2 V))) 1 D

/-- `PCE(G)`: minimum number of edge deletions needed so that `G` admits a `1`-perfect code
(`main.tex:467`). -/
noncomputable def pce (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | CanEditToPerfectCode G k }

/-- Deleting all edges of `G` yields the edgeless graph, where `Finset.univ` is a `1`-perfect code,
so `{k | CanEditToPerfectCode G k}` is always nonempty. -/
theorem canEditToPerfectCode_nonempty (G : SimpleGraph V) :
    { k : ℕ | CanEditToPerfectCode G k }.Nonempty := by
  classical
  refine ⟨G.edgeFinset.card, G.edgeFinset, le_rfl, fun e he ↦ G.mem_edgeFinset.mp he,
    Finset.univ, isRPerfectCode_iff.mpr fun v ↦ ?_⟩
  have hball : closedBall (G.deleteEdges (G.edgeFinset : Set (Sym2 V))) 1 v = {v} := by
    ext u
    rw [mem_closedBall_one_iff, Finset.mem_singleton]
    simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, G.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, or_iff_left_iff_imp]
    rintro ⟨h1, h2⟩
    exact absurd h1 h2
  rw [rCongestion_eq_card_inter, hball]
  simp

/-- Excess total congestion `totalRCongestion G 1 D - |V|` equals `∑ v, (rCongestion G 1 D v - 1)`
for any `1`-dominating set `D`. -/
private theorem totalRCongestion_sub_card_eq_sum {G : SimpleGraph V} {D : Finset V}
    (hD : IsRDominatingSet G 1 D) :
    totalRCongestion G 1 D - Fintype.card V = ∑ v : V, (rCongestion G 1 D v - 1) := by
  have hge := isRDominatingSet_iff_forall_one_le_rCongestion.mp hD
  have hsplit : ∑ v : V, (rCongestion G 1 D v - 1) + Fintype.card V =
      totalRCongestion G 1 D := by
    rw [totalRCongestion_eq_sum]
    have h1 : Fintype.card V = ∑ _v : V, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hge v)
  omega

/-- Deleting a single edge `s(u, v)` from `G` strictly decreases `totalRCongestion G 1 D` by at
least `1` while keeping `D` dominating whenever `u ∈ D` and `rCongestion G 1 D v ≥ 2`. -/
private theorem delete_one_edge_pce_step {G : SimpleGraph V} {D : Finset V}
    (hD : IsRDominatingSet G 1 D) {u v : V} (hadj : G.Adj u v) (huD : u ∈ D)
    (hv2 : 2 ≤ rCongestion G 1 D v) :
    let G' := G.deleteEdges ({s(u, v)} : Set (Sym2 V))
    IsRDominatingSet G' 1 D ∧ totalRCongestion G' 1 D + 1 ≤ totalRCongestion G 1 D := by
  classical
  intro G'
  have hne : u ≠ v := hadj.ne
  have hball_eq (x : V) (hx : x ≠ u ∧ x ≠ v) : closedBall G' 1 x = closedBall G 1 x := by
    ext w
    simp only [mem_closedBall_one_iff, G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h1, -⟩)
      · exact Or.inl rfl
      · exact Or.inr h1
    · rintro (rfl | h1)
      · exact Or.inl rfl
      · refine Or.inr ⟨h1, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hxu, -⟩ | ⟨hxv, -⟩
        · exact hx.1 hxu
        · exact hx.2 hxv
  have hball_v : closedBall G' 1 v = (closedBall G 1 v).erase u := by
    ext w
    simp only [mem_closedBall_one_iff, Finset.mem_erase, G', SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hne.symm, Or.inl rfl⟩
      · refine ⟨fun hwu ↦ h2 (by subst hwu; exact Sym2.eq_swap), Or.inr h1⟩
    · rintro ⟨hwu, rfl | h1⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨h1, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvu, -⟩ | ⟨-, hwu'⟩
        · exact hne hvu.symm
        · exact hwu hwu'
  have hu_mem_v : u ∈ closedBall G 1 v ∩ D :=
    Finset.mem_inter.mpr ⟨mem_closedBall_one_iff.mpr (Or.inr hadj.symm), huD⟩
  have hcong_v : rCongestion G' 1 D v + 1 = rCongestion G 1 D v := by
    rw [rCongestion_eq_card_inter, rCongestion_eq_card_inter, hball_v]
    have hEq : (closedBall G 1 v).erase u ∩ D = (closedBall G 1 v ∩ D).erase u := by
      ext w
      simp
    rw [hEq, Finset.card_erase_of_mem hu_mem_v]
    have hpos : 1 ≤ (closedBall G 1 v ∩ D).card := Finset.card_pos.mpr ⟨u, hu_mem_v⟩
    omega
  have hcong_le (x : V) : rCongestion G' 1 D x ≤ rCongestion G 1 D x := by
    rw [rCongestion_eq_card_inter, rCongestion_eq_card_inter]
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_inter, mem_closedBall_one_iff] at hw ⊢
    rcases hw.1 with rfl | h1
    · exact ⟨Or.inl rfl, hw.2⟩
    · exact ⟨Or.inr h1.1, hw.2⟩
  refine ⟨?_, ?_⟩
  · rw [isRDominatingSet_iff_forall_one_le_rCongestion]
    intro x
    by_cases hxu : x = u
    · subst hxu
      exact rCongestion_pos_iff.mpr ⟨x, huD, self_mem_closedBall G' 1 x⟩
    · by_cases hxv : x = v
      · subst hxv
        omega
      · rw [rCongestion_eq_card_inter, hball_eq x ⟨hxu, hxv⟩, ← rCongestion_eq_card_inter]
        exact isRDominatingSet_iff_forall_one_le_rCongestion.mp hD x
  · rw [totalRCongestion_eq_sum, totalRCongestion_eq_sum]
    have hsum_le : ∑ x ∈ Finset.univ.erase v, rCongestion G' 1 D x ≤
        ∑ x ∈ Finset.univ.erase v, rCongestion G 1 D x :=
      Finset.sum_le_sum fun x _ ↦ hcong_le x
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ rCongestion G' 1 D x) (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ (fun x ↦ rCongestion G 1 D x) (Finset.mem_univ v)
    omega

/-- Natural-number form of **Theorem `thm:prop-pce`** (`main.tex:465-478`):
`PCE(G) ≤ minTotalRCongestion G 1 - |V| ≤ 2 * PCE(G)`. -/
theorem pce_nat_bounds (G : SimpleGraph V) :
    pce G ≤ minTotalRCongestion G 1 - Fintype.card V ∧
      minTotalRCongestion G 1 - Fintype.card V ≤ 2 * pce G := by
  classical
  constructor
  · suffices haux : ∀ m : ℕ, ∀ (H : SimpleGraph V) (D : Finset V),
        IsRDominatingSet H 1 D → totalRCongestion H 1 D - Fintype.card V ≤ m →
        CanEditToPerfectCode H m by
      obtain ⟨D, hD, hEq⟩ := exists_isRDominatingSet_totalRCongestion_eq G 1
      exact Nat.sInf_le (haux (minTotalRCongestion G 1 - Fintype.card V) G D hD (by rw [hEq]))
    intro m
    induction m with
    | zero =>
      intro H D hD hm
      refine ⟨∅, by simp, by simp, D, isRPerfectCode_iff.mpr fun v ↦ ?_⟩
      have hge := isRDominatingSet_iff_forall_one_le_rCongestion.mp hD
      have hsum : ∑ w : V, (rCongestion H 1 D w - 1) = 0 := by
        rw [← totalRCongestion_sub_card_eq_sum hD]
        omega
      have hv0 := (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
      have hgv := hge v
      have hdel : H.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = H := by simp
      rw [hdel]
      omega
    | succ m ih =>
      intro H D hD hm
      by_cases hall : ∀ v : V, rCongestion H 1 D v = 1
      · refine ⟨∅, by simp, by simp, D, isRPerfectCode_iff.mpr fun v ↦ ?_⟩
        simpa using hall v
      · push Not at hall
        obtain ⟨v, hvne⟩ := hall
        have hv1 := isRDominatingSet_iff_forall_one_le_rCongestion.mp hD v
        have hv2 : 2 ≤ rCongestion H 1 D v := by omega
        have hgt : 1 < (closedBall H 1 v ∩ D).card := by
          rw [← rCongestion_eq_card_inter]
          exact hv2
        obtain ⟨u, hu_mem, huv⟩ : ∃ u ∈ closedBall H 1 v ∩ D, u ≠ v := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
          by_cases hav : a = v
          · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
          · exact ⟨a, ha, hav⟩
        rw [Finset.mem_inter, mem_closedBall_one_iff] at hu_mem
        have hadj : H.Adj u v := (hu_mem.1.resolve_left huv).symm
        have hstep := delete_one_edge_pce_step hD hadj hu_mem.2 hv2
        have hm' : totalRCongestion (H.deleteEdges ({s(u, v)} : Set (Sym2 V))) 1 D -
            Fintype.card V ≤ m := by
          have hcard := card_le_totalRCongestion_of_isRDominatingSet hstep.1
          omega
        obtain ⟨S', hS'card, hS'edges, D', hD'⟩ := ih _ D hstep.1 hm'
        refine ⟨insert s(u, v) S', (Finset.card_insert_le _ _).trans (by omega), fun e he ↦ ?_,
          D', ?_⟩
        · rcases Finset.mem_insert.mp he with rfl | heS'
          · exact hadj
          · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) (hS'edges e heS')
        · have hdel : H.deleteEdges ((insert s(u, v) S' : Finset (Sym2 V)) : Set (Sym2 V)) =
              (H.deleteEdges ({s(u, v)} : Set (Sym2 V))).deleteEdges (S' : Set (Sym2 V)) := by
            ext a b
            simp [SimpleGraph.deleteEdges_adj, and_comm, and_left_comm]
          rw [hdel]
          exact hD'
  · have hpce : CanEditToPerfectCode G (pce G) := Nat.sInf_mem (canEditToPerfectCode_nonempty G)
    obtain ⟨S, hScard, -, D', hD'⟩ := hpce
    set G' := G.deleteEdges (S : Set (Sym2 V))
    have hD'_dom : IsRDominatingSet G 1 D' := by
      rw [isRDominatingSet_one_iff_isDominatingSet, SimpleGraph.isDominatingSet_iff]
      intro v
      have h1 := SimpleGraph.isDominatingSet_iff.mp
        (isRDominatingSet_one_iff_isDominatingSet.mp hD'.isRDominatingSet)
      rcases h1 v with hv | ⟨u, hu, hadj⟩
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, (SimpleGraph.deleteEdges_adj.mp hadj).1⟩
    have hpoint : ∀ v : V, rCongestion G 1 D' v ≤
        1 + (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card := by
      intro v
      have hsub : closedBall G 1 v ∩ D' ⊆
          (closedBall G' 1 v ∩ D') ∪ (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S) := by
        intro u hu
        rw [Finset.mem_inter, mem_closedBall_one_iff] at hu
        rw [Finset.mem_union, Finset.mem_inter, mem_closedBall_one_iff, Finset.mem_filter]
        rcases hu.1 with rfl | hadj
        · exact Or.inl ⟨Or.inl rfl, hu.2⟩
        · by_cases hs : s(v, u) ∈ S
          · exact Or.inr ⟨Finset.mem_univ u, hadj.ne, hs⟩
          · exact Or.inl ⟨Or.inr (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hs⟩), hu.2⟩
      calc rCongestion G 1 D' v = (closedBall G 1 v ∩ D').card :=
            rCongestion_eq_card_inter G 1 D' v
        _ ≤ ((closedBall G' 1 v ∩ D') ∪
              (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S)).card :=
            Finset.card_le_card hsub
        _ ≤ (closedBall G' 1 v ∩ D').card +
              (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card :=
            Finset.card_union_le _ _
        _ = 1 + (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card := by
            rw [← rCongestion_eq_card_inter, isRPerfectCode_iff.mp hD' v]
    have hdouble : ∑ v : V, (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card ≤
        2 * S.card := by
      have hprod : ∑ v : V, (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card =
          (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_filter]
      rw [hprod]
      have hbi : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S) ⊆
          S.biUnion fun e ↦ Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = e := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_biUnion.mpr ⟨s(p.1, p.2), hp.2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
      calc (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S).card
          ≤ (S.biUnion fun e ↦ Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = e).card :=
            Finset.card_le_card hbi
        _ ≤ ∑ e ∈ S, (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = e).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S, 2 := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            induction e using Sym2.ind with
            | _ a b =>
              have hsub : (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = s(a, b)) ⊆
                  {(a, b), (b, a)} := by
                intro p hp
                rw [Finset.mem_filter] at hp
                rw [Sym2.eq_iff] at hp
                rw [Finset.mem_insert, Finset.mem_singleton]
                rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (Prod.ext h1 h2)
                · exact Or.inr (Prod.ext h1 h2)
              exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have htot : totalRCongestion G 1 D' ≤ Fintype.card V + 2 * S.card := by
      rw [totalRCongestion_eq_sum]
      calc ∑ v : V, rCongestion G 1 D' v
          ≤ ∑ v : V, (1 + (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card) :=
            Finset.sum_le_sum fun v _ ↦ hpoint v
        _ = Fintype.card V +
              ∑ v : V, (Finset.univ.filter fun u : V ↦ v ≠ u ∧ s(v, u) ∈ S).card := by
            rw [Finset.sum_add_distrib]
            simp
        _ ≤ Fintype.card V + 2 * S.card := Nat.add_le_add_left hdouble _
    have hmin := minTotalRCongestion_le hD'_dom
    omega

/-- **Theorem `thm:prop-pce`** (`main.tex:465-478`):
for any nonempty finite graph `G`, `PCE(G) ≤ (mac(G) - 1) * n ≤ 2 * PCE(G)`. -/
theorem pce_le_and_le_two_mul_pce [Nonempty V] (G : SimpleGraph V) :
    (pce G : ℝ) ≤ (mac G 1 - 1) * (Fintype.card V : ℝ) ∧
      (mac G 1 - 1) * (Fintype.card V : ℝ) ≤ 2 * (pce G : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard := card_le_minTotalRCongestion G 1
  have hmul : (mac G 1 - 1) * (Fintype.card V : ℝ) =
      ((minTotalRCongestion G 1 - Fintype.card V : ℕ) : ℝ) := by
    rw [mac_eq_div, Nat.cast_sub hcard]
    field_simp [hpos.ne']
  rw [hmul]
  obtain ⟨h1, h2⟩ := pce_nat_bounds G
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end PerfectCodeEditing

section AverageDegreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Counterexample to the literal statement of Theorem `thm:prop-cong-bound`**
(`main.tex:488-502`): on `G = K₂ ⊔ K₁` over `Fin 3`, vertex `2` is isolated, the average degree is
`2 / 3`, and `(avgDegree G + 1) / 2 = 5 / 6 < 1 = mac G 1`. -/
theorem mac_le_avgDegree_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      (avgDegree G + 1) / 2 < mac G 1 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))
  refine ⟨G, instDec, ?_⟩
  have hmac : 1 ≤ mac G 1 := one_le_mac G 1
  have hdeg : avgDegree G = 2 / 3 := by
    rw [avgDegree_eq_div]
    have hsum : (∑ v : Fin 3, (G.degree v : ℝ)) = 2 := by
      have hd0 : G.degree 0 = 1 := by decide
      have hd1 : G.degree 1 = 1 := by decide
      have hd2 : G.degree 2 = 0 := by decide
      rw [Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num
    rw [hsum]
    norm_num
  linarith

/-- **Ore's theorem (1962)** for minimal dominating sets (`main.tex:495-497`, under the required
no-isolated-vertex hypothesis `∀ v, 0 < G.degree v`): the complement of a minimal `1`-dominating
set is also a `1`-dominating set. -/
theorem isDominatingSet_compl_of_minimal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) {D : Finset V} (hD : IsRDominatingSet G 1 D)
    (hmin : ∀ D' : Finset V, D' ⊂ D → ¬ IsRDominatingSet G 1 D') :
    IsRDominatingSet G 1 (Finset.univ \ D) := by
  rw [isRDominatingSet_one_iff_isDominatingSet, SimpleGraph.isDominatingSet_iff]
  intro v
  by_cases hvD : v ∈ D
  · right
    by_contra hno
    push Not at hno
    have hsub : D.erase v ⊂ D := Finset.erase_ssubset hvD
    apply hmin (D.erase v) hsub
    rw [isRDominatingSet_one_iff_isDominatingSet, SimpleGraph.isDominatingSet_iff]
    intro w
    by_cases hwv : w = v
    · subst hwv
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hnoiso w)
      have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
      have huD : u ∈ D := by
        by_contra huNotD
        exact hno u (by simp [huNotD]) hadj
      exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hadj.ne.symm, huD⟩), hadj⟩
    · have hwDom := (SimpleGraph.isDominatingSet_iff.mp
        (isRDominatingSet_one_iff_isDominatingSet.mp hD)) w
      rcases hwDom with hwD | ⟨u, huD, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwv, hwD⟩))
      · by_cases huv : u = v
        · subst huv
          have hwD : w ∈ D := by
            by_contra hwNotD
            exact hno w (by simp [hwNotD]) hadj.symm
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwv, hwD⟩))
        · exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, huD⟩), hadj⟩
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvD⟩))

/-- Every finite graph admits a minimal `1`-dominating set. -/
private theorem exists_minimal_dominatingSet {W : Type*} [Finite W] (G : SimpleGraph W) :
    ∃ D : Finset W, IsRDominatingSet G 1 D ∧
      ∀ D' : Finset W, D' ⊂ D → ¬ IsRDominatingSet G 1 D' := by
  classical
  have := Fintype.ofFinite W
  let S : Set ℕ := { k : ℕ | ∃ D : Finset W, IsRDominatingSet G 1 D ∧ D.card = k }
  have hne : S.Nonempty := ⟨(Finset.univ : Finset W).card, Finset.univ,
    isRDominatingSet_univ G 1, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.sInf_mem hne
  refine ⟨D, hD, fun D' hsub hD' ↦ ?_⟩
  have hle : sInf S ≤ D'.card := Nat.sInf_le ⟨D', hD', rfl⟩
  have hlt : D'.card < D.card := Finset.card_lt_card hsub
  omega

/-- **Theorem `thm:prop-cong-bound` (sharply repaired)** (`main.tex:488-502`):
for every nonempty finite graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`),
`mac(G) ≤ (avgDegree G + 1) / 2`. -/
theorem mac_le_avgDegree_add_one_div_two [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    mac G 1 ≤ (avgDegree G + 1) / 2 := by
  obtain ⟨D, hD, hmin⟩ := exists_minimal_dominatingSet G
  have hDc : IsRDominatingSet G 1 (Finset.univ \ D) :=
    isDominatingSet_compl_of_minimal hnoiso hD hmin
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : avgRCongestion G 1 D + avgRCongestion G 1 (Finset.univ \ D) = avgDegree G + 1 := by
    rw [avgRCongestion_eq_sum_closedBall, avgRCongestion_eq_sum_closedBall, ← add_div]
    have hdisj : Disjoint D (Finset.univ \ D) := Finset.disjoint_sdiff
    have hunion : D ∪ (Finset.univ \ D) = Finset.univ :=
      Finset.union_sdiff_of_subset (subset_univ D)
    rw [← Finset.sum_union hdisj, hunion]
    have hball : ∑ u : V, ((closedBall G 1 u).card : ℝ) =
        (∑ u : V, (G.degree u : ℝ)) + (Fintype.card V : ℝ) := by
      calc ∑ u : V, ((closedBall G 1 u).card : ℝ)
          = ∑ u : V, ((G.degree u : ℝ) + 1) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [card_closedBall_one, Nat.cast_add, Nat.cast_one]
        _ = (∑ u : V, (G.degree u : ℝ)) + (Fintype.card V : ℝ) := by
            rw [Finset.sum_add_distrib]
            simp
    rw [hball, add_div, div_self hpos.ne', avgDegree_eq_div]
  have h1 := mac_le_avgRCongestion hD
  have h2 := mac_le_avgRCongestion hDc
  linarith

end AverageDegreeBound

section IntegerProgramming

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for the `0`-`1` ILP formulations `\AlgMDS` and `\AlgMAC`
(`main.tex:576-595`): `x_v ∈ {0, 1}` and `∑_{w ∈ N^r[v]} x_w ≥ 1` for all `v ∈ V`. -/
def IsDomILPFeasible (G : SimpleGraph V) (r : ℕ) (x : V → ℕ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ ∑ w ∈ closedBall G r v, x w

/-- The vertex set `{v ∈ V | x v = 1}` extracted from a `0`-`1` ILP vector (`main.tex:595`). -/
def ilpSupport (x : V → ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ x v = 1

/-- The `0`-`1` indicator vector of a vertex set `D`. -/
def indicatorVec [DecidableEq V] (D : Finset V) (v : V) : ℕ :=
  if v ∈ D then 1 else 0

omit [Fintype V] in
/-- Every entry of `indicatorVec D` is `0` or `1`. -/
theorem indicatorVec_zero_or_one [DecidableEq V] (D : Finset V) (v : V) :
    indicatorVec D v = 0 ∨ indicatorVec D v = 1 := by
  unfold indicatorVec; split_ifs <;> simp

/-- The support of `indicatorVec D` recovers `D`. -/
@[simp]
theorem ilpSupport_indicatorVec [DecidableEq V] (D : Finset V) :
    ilpSupport (indicatorVec D) = D := by
  ext v; simp [ilpSupport, indicatorVec]

/-- A `0`-`1` vector is ILP-feasible iff its support is an `r`-dominating set (`main.tex:576-595`).
-/
theorem isDomILPFeasible_iff (G : SimpleGraph V) (r : ℕ) {x : V → ℕ}
    (h01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    IsDomILPFeasible G r x ↔ IsRDominatingSet G r (ilpSupport x) := by
  rw [IsDomILPFeasible, isRDominatingSet_iff]
  refine ⟨fun ⟨_, hcov⟩ v ↦ ?_, fun hdom ↦ ⟨h01, fun v ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hzero : ∑ w ∈ closedBall G r v, x w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rcases h01 w with h0 | h1
      · exact h0
      · exfalso
        exact hno w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩) hw
    have := hcov v
    omega
  · obtain ⟨u, huS, huv⟩ := hdom v
    have hu1 : x u = 1 := (Finset.mem_filter.mp huS).2
    calc 1 = x u := hu1.symm
      _ ≤ ∑ w ∈ closedBall G r v, x w :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) huv

/-- The `\AlgMAC` ILP objective `∑_{v ∈ V} |N^r[v]| * x_v` equals `totalRCongestion` of its
support (`main.tex:589`, `594-595`). -/
theorem ilpMAC_objective_eq_totalRCongestion [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    {x : V → ℕ} (h01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    ∑ v : V, (closedBall G r v).card * x v = totalRCongestion G r (ilpSupport x) := by
  rw [totalRCongestion_eq_sum_closedBall]
  calc ∑ v : V, (closedBall G r v).card * x v
      = ∑ v : V, if x v = 1 then (closedBall G r v).card else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases h01 v with hv | hv <;> simp [hv]
    _ = ∑ v ∈ ilpSupport x, (closedBall G r v).card := by
        rw [ilpSupport, Finset.sum_filter]

end IntegerProgramming

end Papers.arxiv_2112_10973
