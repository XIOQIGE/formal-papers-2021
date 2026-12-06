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

public import Papers.arxiv_2112_01685.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Log

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence Criteria and General Cardinality Bounds for RED:IC

Formalizes Section 3 of Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special
Classes of Graphs* (`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `hasRedIC_imp_closedTwinFree_and_support_deg` (**Observation 1**, `paper.md:101`): any graph
  admitting a RED:IC is closed-twin-free and has every support vertex of degree at least `3`.
* `four_le_card_of_isRedIC`, `four_le_redIcNum` (**Observation 2**, `paper.md:102`): no nonempty
  graph has `RED:IC(G) ≤ 3`.
* `redIcNum_clawGraph`, `redIcNum_cycleGraph_four`, `exists_iso_claw_or_cycleFour_of_card_four`
  (**Observation 3**, `paper.md:103`): `K_{1,3}` and `C_4` are the unique smallest graphs with a
  RED:IC, both satisfying `RED:IC(G) = 4`.
* `hasRedIC_iff_of_connected` (**Theorem 4**, `paper.md:104`): characterization of connected graphs
  of order `n ≥ 4` admitting a RED:IC.
* `card_le_two_pow_sub_one_of_isIC` (**Observation 4**, `paper.md:113`):
  `IC(G) ≤ k → |V| ≤ 2^k - 1`.
* `card_le_two_pow_sub_one_of_isRedIC` (**Theorem 5**, `paper.md:114`):
  `RED:IC(G) ≤ k → |V| ≤ 2^(k - 1) - 1`.
* `ceil_log2_add_one_le_redIcNum_le_card` (**Corollary 1**, `paper.md:145`):
  `⌈log₂(n + 1)⌉ + 1 ≤ RED:IC(G) ≤ n`.
* Extremal families (`paper.md:123–141`): `extremalEvenGraph` attaining `|V| = 2^(k-1) - 1` for
  even `k ≥ 4`, `extremalOddStarGraph` attaining `|V| = 2^(k-1) - k` for odd `k ≥ 5`,
  `not_hasRedIC_completeGraph`, and `redIcNum_cocktailParty`.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

variable {V : Type*}

/-! ### 1. Observation 1: Closed Twins and Support Vertices -/

/-- Any graph admitting a redundant identifying code is closed-twin-free. -/
theorem IsRedundantIdentifyingCode.isClosedTwinFree {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) : IsClosedTwinFree G := by
  intro u v ⟨hne, htwin⟩
  have hdist := h.two_distinguished hne
  rw [isKDistinguished_iff_le_encard, identifyingSet_symmDiff_eq, htwin, symmDiff_self,
    Set.bot_eq_empty, Set.empty_inter, Set.encard_empty] at hdist
  exact absurd hdist (by decide)

/-- Every leaf vertex and its unique neighbor (support vertex) must belong to every RED:IC. -/
theorem IsRedundantIdentifyingCode.leaf_and_support_mem {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) {u v : V} (hleaf : G.neighborSet u = {v}) :
    u ∈ S ∧ v ∈ S := by
  obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (h.two_le_dom u)
  have hcl : closedNeighborSet G u = {u, v} := by
    rw [closedNeighborSet_eq_insert_neighborSet, hleaf]
  have ha' : a = u ∨ a = v := by simpa [hcl] using ha.1
  have hb' : b = u ∨ b = v := by simpa [hcl] using hb.1
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨ha.2, hb.2⟩
  · exact ⟨hb.2, ha.2⟩
  · exact absurd rfl hab

/-- Under a RED:IC, every support vertex has degree at least `3` (in `ℕ∞`). -/
theorem IsRedundantIdentifyingCode.three_le_encard_neighborSet_of_support {G : SimpleGraph V}
    {S : Set V} (h : IsRedundantIdentifyingCode G S) {v : V} (hsup : IsSupportVertex G v) :
    (3 : ℕ∞) ≤ (G.neighborSet v).encard := by
  obtain ⟨u, hvu, w, huw⟩ := hsup
  have hu_mem : u ∈ G.neighborSet v := hvu
  have hw_eq : w = v := by
    have : v ∈ G.neighborSet u := hvu.symm
    rw [huw, Set.mem_singleton_iff] at this
    exact this.symm
  subst w
  have hdist := h.two_distinguished hvu.ne
  have hsub : identifyingSet G S v ∆ identifyingSet G S u ⊆ G.neighborSet v \ {u} := by
    intro x hx
    rw [identifyingSet_symmDiff_eq] at hx
    rcases hx.1 with ⟨hxv, hxu⟩ | ⟨hxu, hxv⟩
    · rcases hxv with rfl | hvx
      · exfalso; exact hxu (Or.inr hvu.symm)
      · exact ⟨hvx, fun hxueq ↦ hxu (Or.inl hxueq)⟩
    · exfalso
      rcases hxu with rfl | hux
      · exact hxv (Or.inr hvu)
      · have : x = v := by simpa [huw] using hux
        exact hxv (Or.inl this)
  have h2 : (2 : ℕ∞) ≤ (G.neighborSet v \ {u}).encard :=
    hdist.trans (Set.encard_le_encard hsub)
  have hins : insert u (G.neighborSet v \ {u}) = G.neighborSet v :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hu_mem)
  rw [← hins, Set.encard_insert_of_notMem (by simp)]
  exact add_le_add h2 (le_refl (1 : ℕ∞))

/-- **Observation 1** (`paper.md:101`): A redundant identifying code exists only if `G` has no
closed twins and every support vertex has degree at least `3`. -/
theorem hasRedIC_imp_closedTwinFree_and_support_deg {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) :
    IsClosedTwinFree G ∧ ∀ v : V, IsSupportVertex G v → (3 : ℕ∞) ≤ (G.neighborSet v).encard := by
  obtain ⟨S, hS⟩ := h
  exact ⟨hS.isClosedTwinFree, fun _ hv ↦ hS.three_le_encard_neighborSet_of_support hv⟩

/-- Locally finite specialization of Observation 1: every support vertex has `G.degree v ≥ 3`. -/
theorem IsRedundantIdentifyingCode.three_le_degree_of_support {G : SimpleGraph V} [G.LocallyFinite]
    {S : Set V} (h : IsRedundantIdentifyingCode G S) {v : V} (hsup : IsSupportVertex G v) :
    3 ≤ G.degree v := by
  have h3 := h.three_le_encard_neighborSet_of_support hsup
  rw [← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
    G.card_neighborFinset_eq_degree] at h3
  exact Nat.cast_le.mp h3

/-! ### 2. Observation 4, Theorem 5, Observation 2, and Corollary 1 -/

/-- **Observation 4** (`paper.md:113`): If `S` is an identifying code of a finite graph `G`, then
$|V(G)| \le 2^{|S|} - 1$. -/
theorem card_le_two_pow_sub_one_of_isIC [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsIdentifyingCode G (S : Set V)) : Fintype.card V ≤ 2 ^ S.card - 1 := by
  classical
  let f : V → Finset V := fun v ↦ S.filter (· ∈ closedNeighborSet G v)
  have hf_inj : Function.Injective f := by
    intro u v heq
    apply hS.2
    ext w
    have hw := Finset.ext_iff.mp heq w
    simp only [f, Finset.mem_filter, Finset.mem_coe, mem_identifyingSet,
      mem_closedNeighborSet] at hw ⊢
    tauto
  have hf_mem : ∀ v : V, f v ∈ S.powerset.erase ∅ := fun v ↦ by
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨?_, Finset.filter_subset _ _⟩
    obtain ⟨w, hw⟩ := hS.1 v
    exact Finset.Nonempty.ne_empty ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw.2, hw.1⟩⟩
  have hcard : Fintype.card V ≤ (S.powerset.erase ∅).card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (S.powerset.erase ∅).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
          exact hf_mem v
  have herase : (S.powerset.erase ∅).card = 2 ^ S.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
  exact herase ▸ hcard

/-- **Observation 4** (`paper.md:113`, parameter form): if `G` admits an identifying code with
`icNum G ≤ k`, then $|V(G)| \le 2^k - 1$. -/
theorem card_le_two_pow_sub_one_of_icNum_le [Fintype V] {G : SimpleGraph V}
    (h : HasIdentifyingCode G) {k : ℕ} (hk : icNum G ≤ k) : Fintype.card V ≤ 2 ^ k - 1 := by
  obtain ⟨S, hS, hcard⟩ := exists_isIC_card_eq_icNum h
  have h1 := card_le_two_pow_sub_one_of_isIC hS
  rw [hcard] at h1
  have hpow : 2 ^ icNum G ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- **Theorem 5** (`paper.md:114`): If `S` is a redundant identifying code of a nonempty finite
graph `G`, then $|V(G)| \le 2^{|S| - 1} - 1$. -/
theorem card_le_two_pow_sub_one_of_isRedIC [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsRedundantIdentifyingCode G (S : Set V)) :
    Fintype.card V ≤ 2 ^ (S.card - 1) - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨x, hx⟩ := hS.isIdentifyingCode.1 v₀
  have hxS : x ∈ S := Finset.mem_coe.mp hx.2
  have hrem : IsIdentifyingCode G ((S.erase x : Finset V) : Set V) := by
    simpa [Finset.coe_erase] using hS.diff_singleton x
  have hcard_erase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
  simpa [hcard_erase] using card_le_two_pow_sub_one_of_isIC hrem

/-- **Theorem 5** (`paper.md:114`, parameter form): if a nonempty finite graph `G` admits a
RED:IC with `redIcNum G ≤ k`, then $|V(G)| \le 2^{k - 1} - 1$. -/
theorem card_le_two_pow_sub_one_of_redIcNum_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) {k : ℕ} (hk : redIcNum G ≤ k) :
    Fintype.card V ≤ 2 ^ (k - 1) - 1 := by
  obtain ⟨S, hS, hcard⟩ := exists_isRedIC_card_eq_redIcNum h
  have h1 := card_le_two_pow_sub_one_of_isRedIC hS
  rw [hcard] at h1
  have hpow : 2 ^ (redIcNum G - 1) ≤ 2 ^ (k - 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hk 1)
  omega

/-- Every nonempty finite graph admitting a RED:IC has at least `4` vertices. -/
theorem four_le_card_of_hasRedIC [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨S, hS⟩ := h
  by_contra hlt
  push Not at hlt
  by_cases hdeg0 : ∃ v : V, G.degree v = 0
  · obtain ⟨v, hv⟩ := hdeg0
    have hdom := hS.two_le_dom v
    have hcl : (closedNeighborSet G v).encard = 1 := by
      rw [encard_closedNeighborSet, ← G.coe_neighborFinset v,
        Set.encard_coe_eq_coe_finsetCard, G.card_neighborFinset_eq_degree, hv]
      simp
    have hle : (identifyingSet G S v).encard ≤ 1 :=
      (Set.encard_le_encard Set.inter_subset_left).trans_eq hcl
    have : (2 : ℕ∞) ≤ 1 := hdom.trans hle
    exact absurd this (by decide)
  · push Not at hdeg0
    by_cases hdeg1 : ∃ u : V, G.degree u = 1
    · obtain ⟨u, hu⟩ := hdeg1
      have hleaf : IsLeafVertex G u := isLeafVertex_iff_degree_eq_one.mpr hu
      obtain ⟨v, hv⟩ := hleaf
      have huv : G.Adj v u := by
        have : v ∈ G.neighborSet u := by simp [hv]
        exact this.symm
      have hsup : IsSupportVertex G v := ⟨u, huv, ⟨v, hv⟩⟩
      have h3 : 3 ≤ G.degree v := hS.three_le_degree_of_support hsup
      have hlt_card : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      omega
    · push Not at hdeg1
      have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
        have h0 := hdeg0 v; have h1 := hdeg1 v; omega
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hcard3 : Fintype.card V = 3 := by
        have := G.degree_lt_card_verts v₀
        have := hdeg2 v₀
        omega
      have hall : ∀ v : V, closedNeighborSet G v = Set.univ := fun v ↦ by
        have hltv := G.degree_lt_card_verts v
        have h2v := hdeg2 v
        have hdeg_eq : G.degree v = 2 := by omega
        have hfin : (insert v (G.neighborFinset v)).card = Fintype.card V := by
          rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
            G.card_neighborFinset_eq_degree, hdeg_eq, hcard3]
        have htop : insert v (G.neighborFinset v) = Finset.univ :=
          Finset.eq_univ_of_card _ hfin
        ext w
        have hw : w ∈ insert v (G.neighborFinset v) := htop.symm ▸ Finset.mem_univ w
        simpa [closedNeighborSet_eq_insert_neighborSet] using hw
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      exact hS.isClosedTwinFree u v ⟨huv, (hall u).trans (hall v).symm⟩

/-- **Observation 2** (`paper.md:102`): Every redundant identifying code on a nonempty finite graph
has cardinality at least `4` (there is no graph with `RED:IC(G) ≤ 3`). -/
theorem four_le_card_of_isRedIC [Finite V] [Nonempty V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsRedundantIdentifyingCode G (S : Set V)) : 4 ≤ S.card := by
  let _ : Fintype V := Fintype.ofFinite V
  have h4 := four_le_card_of_hasRedIC ⟨(S : Set V), hS⟩
  have h5 := card_le_two_pow_sub_one_of_isRedIC hS
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (S.card - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Observation 2** (`paper.md:102`, parameter form): if a nonempty finite graph admits a RED:IC,
then `4 ≤ redIcNum G`. -/
theorem four_le_redIcNum [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) : 4 ≤ redIcNum G :=
  le_redIcNum_of_forall h fun _ hS ↦ four_le_card_of_isRedIC hS

/-- **Corollary 1** (`paper.md:145`, `Nat.clog` form): if a nonempty finite graph `G` has a RED:IC,
then `⌈log₂(|V| + 1)⌉ + 1 ≤ RED:IC(G) ≤ |V|`. -/
theorem clog_add_one_le_redIcNum_le_card [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) :
    Nat.clog 2 (Fintype.card V + 1) + 1 ≤ redIcNum G ∧ redIcNum G ≤ Fintype.card V := by
  refine ⟨?_, redIcNum_le_card h⟩
  have h4 := four_le_redIcNum h
  have h5 := card_le_two_pow_sub_one_of_redIcNum_le h le_rfl
  have hpow : Fintype.card V + 1 ≤ 2 ^ (redIcNum G - 1) := by
    have hpos : 1 ≤ 2 ^ (redIcNum G - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hclog : Nat.clog 2 (Fintype.card V + 1) ≤ redIcNum G - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr hpow
  omega

/-- **Corollary 1** (`paper.md:145`, real `logb 2` ceiling form): if a nonempty finite graph `G`
has a RED:IC, then `⌈log₂(|V| + 1)⌉₊ + 1 ≤ RED:IC(G) ≤ |V|`. -/
theorem ceil_log2_add_one_le_redIcNum_le_card [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) :
    ⌈Real.logb 2 ((Fintype.card V : ℝ) + 1)⌉₊ + 1 ≤ redIcNum G ∧
      redIcNum G ≤ Fintype.card V := by
  refine ⟨?_, redIcNum_le_card h⟩
  have h4 := four_le_redIcNum h
  have h5 := card_le_two_pow_sub_one_of_redIcNum_le h le_rfl
  have hpow_nat : Fintype.card V + 1 ≤ 2 ^ (redIcNum G - 1) := by
    have hpos : 1 ≤ 2 ^ (redIcNum G - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow_r : ((Fintype.card V : ℝ) + 1) ≤ (2 : ℝ) ^ (redIcNum G - 1) := by
    exact_mod_cast hpow_nat
  have hlog : Real.logb 2 ((Fintype.card V : ℝ) + 1) ≤ ((redIcNum G - 1 : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact hpow_r
  have hceil : ⌈Real.logb 2 ((Fintype.card V : ℝ) + 1)⌉₊ ≤ redIcNum G - 1 :=
    Nat.ceil_le.mpr hlog
  omega

/-! ### 3. Observation 3: Smallest Graphs with RED:IC ($K_{1,3}$ and $C_4$) -/

/-- The claw graph $K_{1,3}$ on `Fin 4` (center `0`, leaves `1, 2, 3`). -/
abbrev clawGraph : SimpleGraph (Fin 4) := SimpleGraph.starGraph (0 : Fin 4)

/-- Adjacency characterization for `clawGraph`. -/
theorem clawGraph_adj {u v : Fin 4} : clawGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) :=
  SimpleGraph.starGraph_adj

/-- The full vertex set is a RED:IC on the claw graph $K_{1,3}$. -/
theorem isRedIC_clawGraph_univ : IsRedundantIdentifyingCode clawGraph Set.univ := by
  rw [isRedundantIdentifyingCode_iff_exists_two]
  constructor
  · have h : ∀ v : Fin 4, ∃ a : Fin 4, ∃ b : Fin 4,
        (a = v ∨ clawGraph.Adj v a) ∧ (b = v ∨ clawGraph.Adj v b) ∧ a ≠ b := by decide
    intro v
    obtain ⟨a, b, ha, hb, hab⟩ := h v
    exact ⟨a, ⟨ha, trivial⟩, b, ⟨hb, trivial⟩, hab⟩
  · have h : ∀ u v : Fin 4, u ≠ v → ∃ a : Fin 4, ∃ b : Fin 4,
        (((a = u ∨ clawGraph.Adj u a) ∧ ¬(a = v ∨ clawGraph.Adj v a)) ∨
          ((a = v ∨ clawGraph.Adj v a) ∧ ¬(a = u ∨ clawGraph.Adj u a))) ∧
        (((b = u ∨ clawGraph.Adj u b) ∧ ¬(b = v ∨ clawGraph.Adj v b)) ∨
          ((b = v ∨ clawGraph.Adj v b) ∧ ¬(b = u ∨ clawGraph.Adj u b))) ∧ a ≠ b := by decide
    intro u v huv
    obtain ⟨a, b, ha, hb, hab⟩ := h u v huv
    refine ⟨a, ?_, b, ?_, hab⟩
    · simpa [Set.mem_symmDiff] using ha
    · simpa [Set.mem_symmDiff] using hb

/-- **Observation 3** (`paper.md:103`, claw): $\mathrm{RED:IC}(K_{1,3}) = 4$. -/
theorem redIcNum_clawGraph : redIcNum clawGraph = 4 := by
  refine le_antisymm ?_ (four_le_redIcNum ⟨Set.univ, isRedIC_clawGraph_univ⟩)
  simpa using redIcNum_le_card ⟨Set.univ, isRedIC_clawGraph_univ⟩

/-- The full vertex set is a RED:IC on the $4$-cycle $C_4$. -/
theorem isRedIC_cycleGraph_four_univ :
    IsRedundantIdentifyingCode (SimpleGraph.cycleGraph 4) Set.univ := by
  rw [isRedundantIdentifyingCode_iff_exists_two]
  constructor
  · have h : ∀ v : Fin 4, ∃ a : Fin 4, ∃ b : Fin 4,
        (a = v ∨ (SimpleGraph.cycleGraph 4).Adj v a) ∧
        (b = v ∨ (SimpleGraph.cycleGraph 4).Adj v b) ∧ a ≠ b := by decide
    intro v
    obtain ⟨a, b, ha, hb, hab⟩ := h v
    exact ⟨a, ⟨ha, trivial⟩, b, ⟨hb, trivial⟩, hab⟩
  · have h : ∀ u v : Fin 4, u ≠ v → ∃ a : Fin 4, ∃ b : Fin 4,
        (((a = u ∨ (SimpleGraph.cycleGraph 4).Adj u a) ∧
          ¬(a = v ∨ (SimpleGraph.cycleGraph 4).Adj v a)) ∨
          ((a = v ∨ (SimpleGraph.cycleGraph 4).Adj v a) ∧
          ¬(a = u ∨ (SimpleGraph.cycleGraph 4).Adj u a))) ∧
        (((b = u ∨ (SimpleGraph.cycleGraph 4).Adj u b) ∧
          ¬(b = v ∨ (SimpleGraph.cycleGraph 4).Adj v b)) ∨
          ((b = v ∨ (SimpleGraph.cycleGraph 4).Adj v b) ∧
          ¬(b = u ∨ (SimpleGraph.cycleGraph 4).Adj u b))) ∧ a ≠ b := by decide
    intro u v huv
    obtain ⟨a, b, ha, hb, hab⟩ := h u v huv
    refine ⟨a, ?_, b, ?_, hab⟩
    · simpa [Set.mem_symmDiff] using ha
    · simpa [Set.mem_symmDiff] using hb

/-- **Observation 3** (`paper.md:103`, $4$-cycle): $\mathrm{RED:IC}(C_4) = 4$. -/
theorem redIcNum_cycleGraph_four : redIcNum (SimpleGraph.cycleGraph 4) = 4 := by
  refine le_antisymm ?_ (four_le_redIcNum ⟨Set.univ, isRedIC_cycleGraph_four_univ⟩)
  simpa using redIcNum_le_card ⟨Set.univ, isRedIC_cycleGraph_four_univ⟩

/-- **Observation 3** (`paper.md:103`, classification): every $4$-vertex graph admitting a RED:IC
is isomorphic to either the claw graph $K_{1,3}$ or the $4$-cycle $C_4$. -/
theorem exists_iso_claw_or_cycleFour_of_card_four [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 4) (h : HasRedundantIdentifyingCode G) :
    Nonempty (G ≃g clawGraph) ∨ Nonempty (G ≃g SimpleGraph.cycleGraph 4) := by
  classical
  -- Transport G to Fin 4 and classify by maximum degree
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  let H : SimpleGraph (Fin 4) := G.map e.toEmbedding
  have he : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          exact (e.injective ha) ▸ (e.injective hb) ▸ hab
        · intro huv
          exact ⟨e.injective.ne huv.ne, u, v, huv, rfl, rfl⟩ }
  suffices hH : Nonempty (H ≃g clawGraph) ∨ Nonempty (H ≃g SimpleGraph.cycleGraph 4) by
    rcases hH with h1 | h2
    · obtain ⟨f⟩ := h1; exact Or.inl ⟨he.trans f⟩
    · obtain ⟨f⟩ := h2; exact Or.inr ⟨he.trans f⟩
  have hH_red : HasRedundantIdentifyingCode H := (iso_hasRedundantIdentifyingCode_iff he).mp h
  obtain ⟨S, hS⟩ := hH_red
  have htf := hS.isClosedTwinFree
  -- First, check that no vertex has degree 0, and if any vertex has degree 3, H ≃g clawGraph
  have hdeg_pos : ∀ v : Fin 4, 1 ≤ H.degree v := fun v ↦ by
    by_contra h0
    have hd0 : H.degree v = 0 := by omega
    have hdom := hS.two_le_dom v
    have hcl : (closedNeighborSet H v).encard = 1 := by
      rw [encard_closedNeighborSet, ← H.coe_neighborFinset v,
        Set.encard_coe_eq_coe_finsetCard, H.card_neighborFinset_eq_degree, hd0]
      simp
    exact absurd (hdom.trans ((Set.encard_le_encard Set.inter_subset_left).trans_eq hcl))
      (by decide)
  by_cases hdeg3 : ∃ c : Fin 4, H.degree c = 3
  · obtain ⟨c, hc⟩ := hdeg3
    have hc_adj : ∀ x : Fin 4, x ≠ c → H.Adj c x := fun x hx ↦ by
      have huniv : insert c (H.neighborFinset c) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self c),
            H.card_neighborFinset_eq_degree, hc]; decide)
      have hx' : x ∈ insert c (H.neighborFinset c) := huniv.symm ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hx' with rfl | hadj
      · exact absurd rfl hx
      · exact (H.mem_neighborFinset c x).mp hadj
    -- Any edge between two neighbors a, b of c makes either a, b closed twins or one closed twin
    -- with c!
    have hno_edge : ∀ a b : Fin 4, a ≠ c → b ≠ c → ¬ H.Adj a b := fun a b hac hbc hab ↦ by
      -- Pick the 4th vertex d ∉ {c, a, b}
      have hex_d : ∃ d : Fin 4, d ≠ c ∧ d ≠ a ∧ d ≠ b := by
        have hlt : ({c, a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          have hle : ({c, a, b} : Finset (Fin 4)).card ≤ 3 := by
            calc ({c, a, b} : Finset (Fin 4)).card
                ≤ ({a, b} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({b} : Finset (Fin 4)).card + 1 + 1 := by
                  gcongr; exact Finset.card_insert_le _ _
              _ = 3 := by simp
          have hu : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
          omega
        obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
      obtain ⟨d, hdc, hda, hdb⟩ := hex_d
      by_cases had : H.Adj a d
      · -- Then a is adjacent to c, b, d, so N[a] = univ = N[c] (closed twins!)
        refine htf a c ⟨hac, Set.ext fun x ↦ ?_⟩
        have hxc : x ∈ closedNeighborSet H c := by
          by_cases h : x = c
          · exact Or.inl h
          · exact Or.inr (hc_adj x h)
        have hxa : x ∈ closedNeighborSet H a := by
          have hx_cases : x = c ∨ x = a ∨ x = b ∨ x = d := by
            have h4 : ({c, a, b, d} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hdb.symm]
              · simp [hab.ne, hda.symm]
              · simp [hac.symm, hbc.symm, hdc.symm]
            have hu : ({c, a, b, d} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ h4
            have hx_in : x ∈ ({c, a, b, d} : Finset (Fin 4)) := hu.symm ▸ Finset.mem_univ x
            simpa using hx_in
          rcases hx_cases with rfl | rfl | rfl | rfl
          · exact Or.inr (hc_adj a hac).symm
          · exact Or.inl rfl
          · exact Or.inr hab
          · exact Or.inr had
        exact ⟨fun _ ↦ hxc, fun _ ↦ hxa⟩
      · by_cases hbd : H.Adj b d
        · refine htf b c ⟨hbc, Set.ext fun x ↦ ?_⟩
          have hxc : x ∈ closedNeighborSet H c := by
            by_cases h : x = c
            · exact Or.inl h
            · exact Or.inr (hc_adj x h)
          have hxb : x ∈ closedNeighborSet H b := by
            have hx_cases : x = c ∨ x = a ∨ x = b ∨ x = d := by
              have h4 : ({c, a, b, d} : Finset (Fin 4)).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hdb.symm]
                · simp [hab.ne, hda.symm]
                · simp [hac.symm, hbc.symm, hdc.symm]
              have hu : ({c, a, b, d} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ h4
              have hx_in : x ∈ ({c, a, b, d} : Finset (Fin 4)) := hu.symm ▸ Finset.mem_univ x
              simpa using hx_in
            rcases hx_cases with rfl | rfl | rfl | rfl
            · exact Or.inr (hc_adj b hbc).symm
            · exact Or.inr hab.symm
            · exact Or.inl rfl
            · exact Or.inr hbd
          exact ⟨fun _ ↦ hxc, fun _ ↦ hxb⟩
        · -- Neither a nor b is adjacent to d, so N[a] = {c, a, b} = N[b] (closed twins!)
          refine htf a b ⟨hab.ne, Set.ext fun x ↦ ?_⟩
          have hx_cases : x = c ∨ x = a ∨ x = b ∨ x = d := by
            have h4 : ({c, a, b, d} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hdb.symm]
              · simp [hab.ne, hda.symm]
              · simp [hac.symm, hbc.symm, hdc.symm]
            have hu : ({c, a, b, d} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ h4
            have hx_in : x ∈ ({c, a, b, d} : Finset (Fin 4)) := hu.symm ▸ Finset.mem_univ x
            simpa using hx_in
          rcases hx_cases with rfl | rfl | rfl | rfl
          · simp [hc_adj a hac |>.symm, hc_adj b hbc |>.symm]
          · simp [hab.symm]
          · simp [hab]
          · simp [hda, hdb, had, hbd]
    -- Therefore H = starGraph c ≃g starGraph 0 = clawGraph!
    left
    let σ := Equiv.swap c (0 : Fin 4)
    refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
    intro x y
    simp only [clawGraph, SimpleGraph.starGraph_adj, σ]
    constructor
    · rintro ⟨hne, hx0 | hy0⟩
      · have hx : x = c := by simpa using congrArg (Equiv.swap c (0 : Fin 4)) hx0
        have hy : y ≠ c := fun h ↦ hne (by simp [hx, h])
        exact hx ▸ hc_adj y hy
      · have hy : y = c := by simpa using congrArg (Equiv.swap c (0 : Fin 4)) hy0
        have hx : x ≠ c := fun h ↦ hne (by simp [hy, h])
        exact hy ▸ (hc_adj x hx).symm
    · intro hxy
      refine ⟨fun heq ↦ hxy.ne ((Equiv.swap c (0 : Fin 4)).injective heq), ?_⟩
      by_cases hxc : x = c
      · exact Or.inl (by simp [hxc])
      · by_cases hyc : y = c
        · exact Or.inr (by simp [hyc])
        · exact absurd hxy (hno_edge x y hxc hyc)
  · -- No vertex has degree 3, so every vertex has degree 2 (no leaf can have a support of deg < 3)
    push Not at hdeg3
    have hdeg2 : ∀ v : Fin 4, H.degree v = 2 := fun v ↦ by
      have h1 := hdeg_pos v
      have hlt : H.degree v < 4 := by simpa using H.degree_lt_card_verts v
      have h3 := hdeg3 v
      have hne1 : H.degree v ≠ 1 := fun hd1 ↦ by
        have hleaf : IsLeafVertex H v := isLeafVertex_iff_degree_eq_one.mpr hd1
        obtain ⟨u, hu⟩ := hleaf
        have huv : H.Adj u v := (by simp [hu] : u ∈ H.neighborSet v).symm
        have h3u := hS.three_le_degree_of_support ⟨v, huv, ⟨u, hu⟩⟩
        have hltu : H.degree u < 4 := by simpa using H.degree_lt_card_verts u
        exact hdeg3 u (by omega)
      omega
    -- Every vertex has a unique non-neighbor besides itself; pick a = 0, its 2 neighbors b, d,
    -- and its unique non-neighbor c: then 0 - b - c - d - 0 is C_4!
    right
    have hcard0 : (H.neighborFinset 0).card = 2 := by
      rw [H.card_neighborFinset_eq_degree, hdeg2 0]
    obtain ⟨b, d, hbd, hnb0⟩ := Finset.card_eq_two.mp hcard0
    have h0b : H.Adj 0 b := (H.mem_neighborFinset 0 b).mp (by simp [hnb0])
    have h0d : H.Adj 0 d := (H.mem_neighborFinset 0 d).mp (by simp [hnb0])
    have hex_c : ∃ c : Fin 4, c ≠ 0 ∧ c ≠ b ∧ c ≠ d := by
      have hlt : ({(0 : Fin 4), b, d} : Finset (Fin 4)).card <
          (Finset.univ : Finset (Fin 4)).card := by
        have hle : ({(0 : Fin 4), b, d} : Finset (Fin 4)).card ≤ 3 := by
          calc ({(0 : Fin 4), b, d} : Finset (Fin 4)).card
              ≤ ({b, d} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({d} : Finset (Fin 4)).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hu : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        omega
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact ⟨c, hc.1, hc.2.1, hc.2.2⟩
    obtain ⟨c, hc0, hcb, hcd⟩ := hex_c
    have hnot0c : ¬ H.Adj 0 c := fun h ↦ by
      have : c ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 c).mpr h
      rw [hnb0] at this; simp [hcb, hcd] at this
    -- Since deg(c) = 2 and c ≁ 0 and c ≁ c, c must be adjacent to BOTH b and d!
    have hnb_c_sub : H.neighborFinset c ⊆ {b, d} := fun x hx ↦ by
      have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp hx
      have hx_all : x = 0 ∨ x = b ∨ x = d ∨ x = c := by
        have h4 : ({(0 : Fin 4), b, d, c} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hcd.symm]
          · simp [hbd, hcb.symm]
          · simp [h0b.ne, h0d.ne, hc0.symm]
        have hu : ({(0 : Fin 4), b, d, c} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ h4
        have hx_in : x ∈ ({(0 : Fin 4), b, d, c} : Finset (Fin 4)) := hu.symm ▸ Finset.mem_univ x
        simpa using hx_in
      rcases hx_all with rfl | rfl | rfl | hxc
      · exact absurd hcx.symm hnot0c
      · simp
      · simp
      · exact absurd (hxc ▸ hcx) (H.loopless.irrefl c)
    have hnb_c_eq : H.neighborFinset c = {b, d} :=
      Finset.eq_of_subset_of_card_le hnb_c_sub (by
        rw [H.card_neighborFinset_eq_degree, hdeg2 c, Finset.card_pair hbd])
    have hcb_adj : H.Adj c b := (H.mem_neighborFinset c b).mp (by simp [hnb_c_eq])
    have hcd_adj : H.Adj c d := (H.mem_neighborFinset c d).mp (by simp [hnb_c_eq])
    -- Since deg(b) = 2 and b ~ 0, b ~ c, b ≁ d!
    have hnot_bd : ¬ H.Adj b d := fun hbd_adj ↦ by
      have h3 : ({0, c, d} : Finset (Fin 4)) ⊆ H.neighborFinset b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h0 | hc' | hd'
        · rw [h0]; exact (H.mem_neighborFinset b 0).mpr h0b.symm
        · rw [hc']; exact (H.mem_neighborFinset b c).mpr hcb_adj.symm
        · rw [hd']; exact (H.mem_neighborFinset b d).mpr hbd_adj
      have hcard3 : 3 ≤ (H.neighborFinset b).card := by
        calc 3 = ({(0 : Fin 4), c, d} : Finset (Fin 4)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hcd]
              · simp [hc0.symm, h0d.ne]
          _ ≤ (H.neighborFinset b).card := Finset.card_le_card h3
      rw [H.card_neighborFinset_eq_degree, hdeg2 b] at hcard3
      omega
    -- Construct the explicit isomorphism cycleGraph 4 ≃g H: 0 ↦ 0, 1 ↦ b, 2 ↦ c, 3 ↦ d!
    let f : Fin 4 → Fin 4 := fun i ↦ match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
    have hf_inj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp [f, h0b.ne, h0b.ne.symm, hc0, hc0.symm, h0d.ne, h0d.ne.symm,
          hcb, hcb.symm, hbd, hbd.symm, hcd, hcd.symm] at hxy ⊢
    let eqv : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, rfl⟩)
    have hnotc0 : ¬ H.Adj c 0 := fun h ↦ hnot0c h.symm
    have hnotdb : ¬ H.Adj d b := fun h ↦ hnot_bd h.symm
    have hiso : SimpleGraph.cycleGraph 4 ≃g H :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro x y
          fin_cases x <;> fin_cases y <;>
            simp only [eqv, f, Equiv.ofBijective_apply, SimpleGraph.cycleGraph_adj,
              SimpleGraph.irrefl, h0b, h0b.symm, h0d, h0d.symm,
              hcb_adj, hcb_adj.symm, hcd_adj, hcd_adj.symm, hnot0c, hnotc0, hnot_bd, hnotdb,
              true_iff, false_iff] <;>
            decide }
    exact ⟨hiso.symm⟩

/-! ### 4. Theorem 4: Existence Criterion for Connected Graphs -/

/-- **Theorem 4** (`paper.md:104`): Let `G` be a connected graph with at least `4` vertices
(in fact `2 ≤ ENat.card V` suffices). Then `G` admits a redundant identifying code if and only if
there are no closed twins, every support vertex has degree at least `3`, and every triangle
`a b c` satisfies $|N[a] \triangle N[b]| \ge 2$. -/
theorem hasRedIC_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : (4 : ℕ∞) ≤ ENat.card V) :
    HasRedundantIdentifyingCode G ↔
      IsClosedTwinFree G ∧
        (∀ v : V, IsSupportVertex G v → (3 : ℕ∞) ≤ (G.neighborSet v).encard) ∧
        (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
          (2 : ℕ∞) ≤ (closedNeighborSet G a ∆ closedNeighborSet G b).encard) := by
  constructor
  · intro h
    obtain ⟨htf, hsup⟩ := hasRedIC_imp_closedTwinFree_and_support_deg h
    refine ⟨htf, hsup, fun a b _ hab _ _ ↦ ?_⟩
    obtain ⟨S, hS⟩ := h
    have h2 := hS.two_distinguished hab.ne
    rw [isKDistinguished_iff_le_encard, identifyingSet_symmDiff_eq] at h2
    exact h2.trans (Set.encard_le_encard Set.inter_subset_left)
  · rintro ⟨htf, hsup, htri⟩
    rw [hasRedundantIdentifyingCode_iff_univ, isRedundantIdentifyingCode_iff_dom_dist]
    have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hle : ENat.card V ≤ 1 := by
        rw [ENat.card_le_one_iff_subsingleton]; exact hsub
      exact absurd (hcard.trans hle) (by decide)
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · -- 2-domination: connected + nontrivial ⇒ deg(v) ≥ 1 ⇒ |N[v]| ≥ 2
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨p⟩ := hconn v w
      have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hvw.symm
      have hadj : G.Adj v p.snd := SimpleGraph.Walk.adj_snd hp_ne
      rw [isAtLeastKDominated_two_iff]
      exact ⟨v, by simp, p.snd, ⟨Or.inr hadj, trivial⟩, hadj.ne⟩
    · -- 2-distinguishing u ≠ v under S = univ
      rw [isKDistinguished_iff_le_encard, identifyingSet_univ, identifyingSet_univ]
      by_cases hadj : G.Adj u v
      · -- u and v are adjacent; not closed twins ⇒ WLOG ∃ w₁ ∈ N[u] \ N[v]
        have hne_nb : closedNeighborSet G u ≠ closedNeighborSet G v := fun heq ↦
          htf u v ⟨huv, heq⟩
        have hsymm_case : ∀ x y : V, G.Adj x y →
            (∃ w₁, w₁ ∈ closedNeighborSet G x ∧ w₁ ∉ closedNeighborSet G y) →
            (2 : ℕ∞) ≤ (closedNeighborSet G x ∆ closedNeighborSet G y).encard := by
          intro x y hxy ⟨w₁, hw₁x, hw₁y⟩
          by_cases hyleaf : IsLeafVertex G y
          · -- y is a leaf, so x is a support vertex ⇒ deg(x) ≥ 3
            have hxsup : IsSupportVertex G x := ⟨y, hxy, hyleaf⟩
            have h3 := hsup x hxsup
            have hny : G.neighborSet y = {x} := by
              obtain ⟨z, hz⟩ := hyleaf
              have hxz : x = z := by
                have : x ∈ G.neighborSet y := hxy.symm
                rw [hz, Set.mem_singleton_iff] at this; exact this
              exact hxz ▸ hz
            have hsub : G.neighborSet x \ {y} ⊆
                closedNeighborSet G x ∆ closedNeighborSet G y := by
              intro z ⟨hzx, hzy⟩
              refine Or.inl ⟨Or.inr hzx, fun hmem ↦ ?_⟩
              rcases hmem with rfl | hyz
              · exact hzy rfl
              · have : z = x := by simpa [hny] using hyz
                exact hzx.ne this.symm
            have h2 : (2 : ℕ∞) ≤ (G.neighborSet x \ {y}).encard := by
              have hins : insert y (G.neighborSet x \ {y}) = G.neighborSet x :=
                Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hxy)
              rw [← hins, Set.encard_insert_of_notMem (by simp)] at h3
              exact ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤) |>.mp h3
            exact h2.trans (Set.encard_le_encard hsub)
          · -- y is not a leaf, so y has a neighbor w₂ ≠ x
            have hex_w2 : ∃ w₂ : V, G.Adj y w₂ ∧ w₂ ≠ x := by
              by_contra hall
              push Not at hall
              refine hyleaf ⟨x, Set.ext fun z ↦ ?_⟩
              exact ⟨fun hz ↦ hall z hz, fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hxy.symm⟩
            obtain ⟨w₂, hyw₂, hw₂x⟩ := hex_w2
            by_cases hxw₂ : G.Adj x w₂
            · exact htri x y w₂ hxy hyw₂ hxw₂
            · have hw₂_not_x : w₂ ∉ closedNeighborSet G x := by
                rintro (rfl | h)
                · exact hw₂x rfl
                · exact hxw₂ h
              have hw₁_ne_w₂ : w₁ ≠ w₂ := fun heq ↦ hw₁y (heq ▸ Or.inr hyw₂)
              have hkd : IsKDistinguished G Set.univ 2 x y := by
                rw [isKDistinguished_two_iff, identifyingSet_univ, identifyingSet_univ]
                exact ⟨w₁, Or.inl ⟨hw₁x, hw₁y⟩, w₂, Or.inr ⟨Or.inr hyw₂, hw₂_not_x⟩, hw₁_ne_w₂⟩
              simpa [isKDistinguished_iff_le_encard, identifyingSet_univ] using hkd
        have hdiff_ne : (closedNeighborSet G u \ closedNeighborSet G v).Nonempty ∨
            (closedNeighborSet G v \ closedNeighborSet G u).Nonempty := by
          by_contra hboth
          push Not at hboth
          apply hne_nb
          exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp hboth.1)
            (Set.sdiff_eq_empty.mp hboth.2)
        rcases hdiff_ne with ⟨w₁, hw₁u, hw₁v⟩ | ⟨w₁, hw₁v, hw₁u⟩
        · exact hsymm_case u v hadj ⟨w₁, hw₁u, hw₁v⟩
        · rw [symmDiff_comm]
          exact hsymm_case v u hadj.symm ⟨w₁, hw₁v, hw₁u⟩
      · -- u and v are not adjacent: u ∈ N[u] \ N[v] and v ∈ N[v] \ N[u]
        have hkd : IsKDistinguished G Set.univ 2 u v := by
          rw [isKDistinguished_two_iff, identifyingSet_univ, identifyingSet_univ]
          refine ⟨u, Or.inl ⟨Or.inl rfl, ?_⟩, v, Or.inr ⟨Or.inl rfl, ?_⟩, huv⟩
          · rintro (rfl | h)
            · exact huv rfl
            · exact hadj h.symm
          · rintro (rfl | h)
            · exact huv rfl
            · exact hadj h
        simpa [isKDistinguished_iff_le_encard, identifyingSet_univ] using hkd

/-! ### 5. Extremal Families for Theorem 5, Complete Graphs, and Cocktail Party Graphs -/

/-- The vertex type of the even-$k$ extremal family achieving $|V| = 2^{k-1} - 1$ for
$\mathrm{RED:IC}(G) = k = 2j \ge 4$ (`paper.md:123`): all nonempty even-sized subsets of `Fin k`. -/
abbrev EvenNonemptySubset (k : ℕ) : Type :=
  {A : Finset (Fin k) // Even A.card ∧ A.Nonempty}

/-- Helper: the detector vertex inside `EvenNonemptySubset (2 * j)` representing detector `i`.
Detector `0` corresponds to `Finset.univ`, and detector `i ≠ 0` corresponds to `{0, i}`. -/
@[expose]
def evenDetectorVertex (j : ℕ) (hj : 2 ≤ j) (i : Fin (2 * j)) : EvenNonemptySubset (2 * j) :=
  if h0 : i = ⟨0, by omega⟩ then
    ⟨Finset.univ, by simp [Finset.card_univ], ⟨⟨0, by omega⟩, Finset.mem_univ _⟩⟩
  else
    ⟨{⟨0, by omega⟩, i},
      by
        rw [Finset.card_pair (Ne.symm h0)]
        exact ⟨1, rfl⟩,
      ⟨i, by simp⟩⟩

/-- The detector vertex embedding `Fin (2 * j) → EvenNonemptySubset (2 * j)` is injective. -/
theorem evenDetectorVertex_injective (j : ℕ) (hj : 2 ≤ j) :
    Function.Injective (evenDetectorVertex j hj) := by
  intro a b hab
  have hval : (evenDetectorVertex j hj a).1 = (evenDetectorVertex j hj b).1 :=
    congrArg Subtype.val hab
  unfold evenDetectorVertex at hval
  by_cases ha : a = ⟨0, by omega⟩ <;> by_cases hb : b = ⟨0, by omega⟩
  · exact ha.trans hb.symm
  · simp only [ha, hb, ↓reduceDIte] at hval
    have hcard := congrArg Finset.card hval
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm hb)] at hcard
    omega
  · simp only [ha, hb, ↓reduceDIte] at hval
    have hcard := congrArg Finset.card hval
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm ha)] at hcard
    omega
  · simp only [ha, hb, ↓reduceDIte] at hval
    have ha_mem : a ∈ ({⟨0, by omega⟩, b} : Finset (Fin (2 * j))) := hval ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    exact ha_mem.resolve_left ha

/-- The extremal graph of order $2^{2j-1} - 1$ with $\mathrm{RED:IC}(G) = 2j$ (`paper.md:123`).
Detector vertices form a star $K_{1, 2j-1}$ centered at `0`, and each non-detector vertex `A`
is adjacent to the detector vertices indexed by `i ∈ A`. -/
@[expose]
def extremalEvenGraph (j : ℕ) (hj : 2 ≤ j) : SimpleGraph (EvenNonemptySubset (2 * j)) where
  Adj u v :=
    (∃ i : Fin (2 * j), u = evenDetectorVertex j hj i ∧ i ∈ v.1 ∧ u ≠ v) ∨
    (∃ i : Fin (2 * j), v = evenDetectorVertex j hj i ∧ i ∈ u.1 ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨i, rfl, hi, hne⟩ | ⟨i, rfl, hi, hne⟩
    · exact Or.inr ⟨i, rfl, hi, hne.symm⟩
    · exact Or.inl ⟨i, rfl, hi, hne.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, _, hne⟩ | ⟨_, _, _, hne⟩ <;> exact hne rfl⟩

/-- Cardinality of `EvenNonemptySubset (2 * j)` is $2^{2j - 1} - 1$ (Equation 1, `paper.md:132`). -/
theorem card_evenNonemptySubset (j : ℕ) (hj : 1 ≤ j) :
    Fintype.card (EvenNonemptySubset (2 * j)) = 2 ^ (2 * j - 1) - 1 := by
  classical
  -- Bijection between even subsets of Fin (2j) and all subsets of Fin (2j - 1) via parity bit 0
  let evens := (Finset.univ : Finset (Finset (Fin (2 * j)))).filter fun A ↦ Even A.card
  have hbij : evens.card = 2 ^ (2 * j - 1) := by
    let p0 : Fin (2 * j) := ⟨0, by omega⟩
    let rest := (Finset.univ : Finset (Fin (2 * j))).erase p0
    have hrest_card : rest.card = 2 * j - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin]
    let g : Finset (Fin (2 * j)) → Finset (Fin (2 * j)) := fun B ↦
      if Even B.card then B else insert p0 B
    have hg_bij : Set.BijOn g (rest.powerset : Set (Finset (Fin (2 * j)))) (evens : Set _) := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ heq ↦ ?_, fun A hA ↦ ?_⟩
      · have hp0 : p0 ∉ B := fun h ↦
          (Finset.notMem_erase p0 Finset.univ) (Finset.mem_powerset.mp hB h)
        simp only [Finset.mem_coe, evens, Finset.mem_filter, Finset.mem_univ, true_and, g]
        split_ifs with he
        · exact he
        · rw [Finset.card_insert_of_notMem hp0]
          exact Nat.even_add_one.mpr he
      · have hp1 : p0 ∉ B₁ := fun h ↦
          (Finset.notMem_erase p0 Finset.univ) (Finset.mem_powerset.mp hB₁ h)
        have hp2 : p0 ∉ B₂ := fun h ↦
          (Finset.notMem_erase p0 Finset.univ) (Finset.mem_powerset.mp hB₂ h)
        have herase : ∀ B : Finset (Fin (2 * j)), p0 ∉ B → (g B).erase p0 = B := fun B hB ↦ by
          simp only [g]
          split_ifs
          · exact Finset.erase_eq_of_notMem hB
          · exact Finset.erase_insert hB
        rw [← herase B₁ hp1, ← herase B₂ hp2, heq]
      · simp only [Finset.mem_coe, evens, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        refine ⟨A.erase p0, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
          (Finset.erase_subset_erase p0 (Finset.subset_univ A))), ?_⟩
        by_cases hp : p0 ∈ A
        · have hodd : ¬ Even (A.erase p0).card := by
            have h1 : (A.erase p0).card + 1 = A.card := Finset.card_erase_add_one hp
            rw [← h1, Nat.even_add_one] at hA
            exact hA
          simp only [g, hodd, ↓reduceIte, Finset.insert_erase hp]
        · simp only [g, Finset.erase_eq_of_notMem hp, hA, ↓reduceIte]
    rw [← hrest_card, ← Finset.card_powerset]
    exact (Finset.card_bij (fun B _ ↦ g B) (fun B hB ↦ hg_bij.mapsTo hB)
      (fun B₁ hB₁ B₂ hB₂ h ↦ hg_bij.injOn hB₁ hB₂ h)
      (fun A hA ↦ by
        obtain ⟨B, hB, rfl⟩ := hg_bij.surjOn hA
        exact ⟨B, Finset.mem_coe.mp hB, rfl⟩)).symm
  have hsub : Fintype.card (EvenNonemptySubset (2 * j)) = (evens.erase ∅).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext A
    simp [evens, Finset.nonempty_iff_ne_empty, and_comm]
  rw [hsub, Finset.card_erase_of_mem (by simp [evens]), hbij]

/-- **Sharpness of Theorem 5 for even $k = 2j \ge 4$** (`paper.md:123`): `extremalEvenGraph j hj`
has order $2^{2j-1} - 1$ and $\mathrm{RED:IC}(G) = 2j$. -/
theorem redIcNum_extremalEvenGraph (j : ℕ) (hj : 2 ≤ j) :
    Fintype.card (EvenNonemptySubset (2 * j)) = 2 ^ (2 * j - 1) - 1 ∧
      redIcNum (extremalEvenGraph j hj) = 2 * j := by
  classical
  have hcard := card_evenNonemptySubset j (by omega)
  refine ⟨hcard, ?_⟩
  let S : Finset (EvenNonemptySubset (2 * j)) := Finset.univ.image (evenDetectorVertex j hj)
  have hScard : S.card = 2 * j := by
    rw [Finset.card_image_of_injective _ (evenDetectorVertex_injective j hj),
      Finset.card_univ, Fintype.card_fin]
  -- Key characterization: detector `evenDetectorVertex i` is in `identifyingSet G S v` iff `i ∈
  -- v.1`
  have hdet_mem : ∀ (v : EvenNonemptySubset (2 * j)) (i : Fin (2 * j)),
      evenDetectorVertex j hj i ∈ identifyingSet (extremalEvenGraph j hj) (S : Set _) v ↔
        i ∈ v.1 := by
    intro v i
    have hiS : evenDetectorVertex j hj i ∈ (S : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [mem_identifyingSet, hiS, and_true]
    constructor
    · rintro (heq | hadj)
      · rw [← heq]
        unfold evenDetectorVertex
        split_ifs <;> simp
      · rcases hadj with ⟨i', hv, hi', _⟩ | ⟨i', hi_eq, hi_v, _⟩
        · -- v = evenDetectorVertex i', and i' ∈ (evenDetectorVertex i).1
          rw [hv]
          unfold evenDetectorVertex at hi' ⊢
          split_ifs at hi' ⊢ with h1 h2 h2
          · exact Finset.mem_univ i
          · exact Finset.mem_univ i
          · simp [h2]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
            rcases hi' with h0 | rfl
            · exact absurd h0 h1
            · simp
        · exact (evenDetectorVertex_injective j hj hi_eq) ▸ hi_v
    · intro hiv
      by_cases heq : evenDetectorVertex j hj i = v
      · exact Or.inl heq
      · exact Or.inr (Or.inr ⟨i, rfl, hiv, Ne.symm heq⟩)
  -- Therefore `S` is a RED:IC because all `v.1` are distinct nonempty even subsets of `Fin (2j)`!
  have hS_red : IsRedundantIdentifyingCode (extremalEvenGraph j hj) (S : Set _) := by
    rw [isRedundantIdentifyingCode_iff_exists_two]
    constructor
    · intro v
      have h2 : 2 ≤ v.1.card := by
        obtain ⟨m, hm⟩ := v.2.1
        have hpos : 0 < v.1.card := v.2.2.card_pos
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < v.1.card)
      exact ⟨evenDetectorVertex j hj a, (hdet_mem v a).mpr ha,
        evenDetectorVertex j hj b, (hdet_mem v b).mpr hb,
        fun h ↦ hab (evenDetectorVertex_injective j hj h)⟩
    · intro u v huv
      have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      have heven_sd : Even (u.1 ∆ v.1).card := by
        have h1 : (u.1 ∆ v.1).card + 2 * (u.1 ∩ v.1).card = u.1.card + v.1.card := by
          have hs : (u.1 ∆ v.1).card = (u.1 \ v.1).card + (v.1 \ u.1).card := by
            rw [symmDiff_def, Finset.card_union_of_disjoint
              (Finset.disjoint_left.mpr fun x hx hy ↦
                (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1)]
          have hu : (u.1 \ v.1).card + (u.1 ∩ v.1).card = u.1.card :=
            Finset.card_sdiff_add_card_inter u.1 v.1
          have hv : (v.1 \ u.1).card + (u.1 ∩ v.1).card = v.1.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter v.1 u.1
          omega
        obtain ⟨mu, hmu⟩ := u.2.1
        obtain ⟨mv, hmv⟩ := v.2.1
        refine ⟨mu + mv - (u.1 ∩ v.1).card, ?_⟩
        omega
      have hpos_sd : 0 < (u.1 ∆ v.1).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by
          intro hemp
          exact hne (symmDiff_eq_bot.mp hemp)))
      have h2_sd : 1 < (u.1 ∆ v.1).card := by
        obtain ⟨m, hm⟩ := heven_sd; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2_sd
      have hmap : ∀ i ∈ u.1 ∆ v.1, evenDetectorVertex j hj i ∈
          identifyingSet (extremalEvenGraph j hj) (S : Set _) u ∆
            identifyingSet (extremalEvenGraph j hj) (S : Set _) v := fun i hi ↦ by
        simp only [Finset.mem_symmDiff] at hi
        rw [Set.mem_symmDiff, hdet_mem u i, hdet_mem v i]
        exact hi
      exact ⟨evenDetectorVertex j hj a, hmap a ha,
        evenDetectorVertex j hj b, hmap b hb,
        fun h ↦ hab (evenDetectorVertex_injective j hj h)⟩
  refine le_antisymm ?_ ?_
  · exact (redIcNum_le_of_isRedIC hS_red).trans_eq hScard
  · by_contra hlt
    push Not at hlt
    have : Nonempty (EvenNonemptySubset (2 * j)) := ⟨evenDetectorVertex j hj ⟨0, by omega⟩⟩
    have h5 := card_le_two_pow_sub_one_of_redIcNum_le ⟨(S : Set _),
      hS_red⟩ (Nat.le_sub_one_of_lt hlt)
    rw [hcard] at h5
    have hpow : 2 ^ (2 * j - 1 - 1) < 2 ^ (2 * j - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * j - 1 - 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- No complete graph $K_n$ with $n \ge 2$ admits a redundant identifying code (`paper.md:141`). -/
theorem not_hasRedIC_completeGraph [Nontrivial V] :
    ¬ HasRedundantIdentifyingCode (⊤ : SimpleGraph V) := by
  intro h
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine (hasRedIC_imp_closedTwinFree_and_support_deg h).1 u v ⟨huv, Set.ext fun w ↦ ?_⟩
  simp only [mem_closedNeighborSet, SimpleGraph.top_adj]
  tauto

/-- The cocktail party graph $K_{2,2,\dots,2}$ on `Fin p × Fin 2` (`paper.md:141`):
two vertices are adjacent iff they lie in different parts. -/
@[expose]
def cocktailPartyGraph (p : ℕ) : SimpleGraph (Fin p × Fin 2) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ Ne.symm h⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- **Cocktail party graph** (`paper.md:141`): for $p \ge 2$, the complete multipartite graph
$K_{2,\dots,2}$ on $n = 2p$ vertices has $\mathrm{RED:IC}(K_{2,\dots,2}) = 2p$. -/
theorem redIcNum_cocktailPartyGraph {p : ℕ} (hp : 2 ≤ p) :
    redIcNum (cocktailPartyGraph p) = 2 * p := by
  have huniv : IsRedundantIdentifyingCode (cocktailPartyGraph p) Set.univ := by
    rw [isRedundantIdentifyingCode_iff_exists_two]
    constructor
    · intro ⟨i, b⟩
      obtain ⟨j, hij⟩ : ∃ j : Fin p, j ≠ i :=
        if h0 : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by intro h; subst h0; simp at h⟩
        else ⟨⟨0, by omega⟩, Ne.symm h0⟩
      exact ⟨(i, b), by simp, (j, b), ⟨Or.inr (Ne.symm hij), trivial⟩,
        fun h ↦ hij (Prod.mk.inj h).1.symm⟩
    · intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hne
      by_cases hi : i₁ = i₂
      · subst hi
        refine ⟨(i₁, b₁), Or.inl ⟨by simp, ?_⟩, (i₁, b₂), Or.inr ⟨by simp, ?_⟩, hne⟩
        · rintro ⟨heq | h, _⟩
          · exact hne heq
          · exact h rfl
        · rintro ⟨heq | h, _⟩
          · exact hne heq.symm
          · exact h rfl
      · -- Adjacent: (i₁, 1 - b₁) ∈ N[(i₂, b₂)] \ N[(i₁, b₁)], and symmetrically for (i₂, 1 - b₂).
        let b₁' : Fin 2 := ⟨1 - b₁.val, by omega⟩
        let b₂' : Fin 2 := ⟨1 - b₂.val, by omega⟩
        have hb₁ : b₁' ≠ b₁ := by intro h; have := congrArg Fin.val h; simp [b₁'] at this; omega
        have hb₂ : b₂' ≠ b₂ := by intro h; have := congrArg Fin.val h; simp [b₂'] at this; omega
        refine ⟨(i₂, b₂'), Or.inl ⟨⟨Or.inr hi, trivial⟩, ?_⟩,
          (i₁, b₁'), Or.inr ⟨⟨Or.inr (Ne.symm hi), trivial⟩, ?_⟩,
          fun h ↦ hi (Prod.mk.inj h).1.symm⟩
        · rintro ⟨heq | h, _⟩
          · exact hb₂ (Prod.mk.inj heq).2
          · exact h rfl
        · rintro ⟨heq | h, _⟩
          · exact hb₁ (Prod.mk.inj heq).2
          · exact h rfl
  refine le_antisymm ?_ ?_
  · have hle := redIcNum_le_card ⟨Set.univ, huniv⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
    exact hle
  · refine le_redIcNum_of_forall ⟨Set.univ, huniv⟩ fun S hS ↦ ?_
    -- Every vertex (i, b) is an open twin with (i, 1 - b), so both must be in S!
    have hall : ∀ v : Fin p × Fin 2, v ∈ S := fun ⟨i, b⟩ ↦ by
      let b' : Fin 2 := ⟨1 - b.val, by omega⟩
      have hb : b' ≠ b := by intro h; have := congrArg Fin.val h; simp [b'] at this; omega
      have hne : (i, b) ≠ (i, b') := by intro h; exact hb (Prod.mk.inj h).2.symm
      obtain ⟨x, hx, y, hy, hxy⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished hne)
      have hsd : ∀ z : Fin p × Fin 2,
          z ∈ identifyingSet (cocktailPartyGraph p) (S : Set _) (i, b) ∆
              identifyingSet (cocktailPartyGraph p) (S : Set _) (i, b') →
          (z = (i, b) ∨ z = (i, b')) ∧ z ∈ S := by
        intro z hz
        rw [identifyingSet_symmDiff_eq] at hz
        refine ⟨?_, Finset.mem_coe.mp hz.2⟩
        rcases hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases h1 with rfl | hadj
          · exact Or.inl rfl
          · exfalso; exact h2 (Or.inr hadj)
        · rcases h1 with rfl | hadj
          · exact Or.inr rfl
          · exfalso; exact h2 (Or.inr hadj)
      obtain ⟨hx1, hx2⟩ := hsd x hx
      obtain ⟨hy1, hy2⟩ := hsd y hy
      rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact absurd rfl hxy
      · exact hx2
      · exact hy2
      · exact absurd rfl hxy
    have htop : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [htop, Fintype.card_prod, Fintype.card_fin, mul_comm]

end Papers.arxiv_2112_01685
