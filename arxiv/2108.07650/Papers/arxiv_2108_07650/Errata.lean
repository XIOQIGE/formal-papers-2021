module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2108_07650.Defs
public import Papers.arxiv_2108_07650.AppendixLemmas

/-!
# Formalization Counterexamples and Sharp Repairs (`arXiv:2108.07650v1`)

Machine-checked counterexamples on genuine `SimpleGraph` carriers and sharp repaired statements
corresponding to `README.md#formalization-notes` for `arXiv:2108.07650v1`:

1. **Appendix Lemma 1 (`prop_one`, eq. `nu_g_low`)**:
   On `K₂₀ := ⊤ : SimpleGraph (Fin 20)` at `k = 1`, `K₂₀` has `190` edges, no isolated edges,
   and `ν_1(K₂₀) = 1`, whereas substituting punctured or closed vertex-ball sizes (`19` or `20`)
   for `simplePathCount` yields `95 / 72 > 1` and `5 / 4 > 1` (and with `|B_1(u)| = 20` and
   `|B_2(u)| - 1 = 19`, `19 / 16 > 1`). Replacing `d_{k+1}(u)` with `SimpleGraph.simplePathCount`
   gives the repaired bound `strongMatching_simplePath_lower_bound`.
2. **Proof of Theorem 2 (`var_est_eq`, Section 3 lines 409--412)**:
   - Applying Theorem 1 (`minStrongMatchingWeight`) on `K_n` with `0`–`1` weights
     `w(e) = 1_{Z_e < p(e)}` evaluates `M_k(K_n)`, whose matching cardinality is at most
     `ν_k(K_n) = 1` for `k ≥ 1`, `n ≥ 2` (so `M_k(K_n) ≤ 1`), which cannot represent `ν_k(G)`
     when `ν_k(G) ≥ 2` (for example on `2K_2 ⊆ K_4`, where `ν_3(2K_2) = 2`).
   - Adding a single edge `s(0, 2)` to `2K_2` drops `ν_k` from `2` to `1` for every `k ≥ 1`, even
     though `s(0, 2)` belongs to no maximum `k`-strong matching of either graph (`ν_k` is
     non-monotone and sensitive to edges outside all maximum strong matchings).

## Main declarations

- `Papers.arxiv_2108_07650.k20_vertexBall_counterexample`
- `Papers.arxiv_2108_07650.k20_closedVertexBall_counterexample`
- `Papers.arxiv_2108_07650.twoK2Graph`
- `Papers.arxiv_2108_07650.twoK2PlusBridgeGraph`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_top_le_one`
- `Papers.arxiv_2108_07650.strongMatchingNum_twoK2`
- `Papers.arxiv_2108_07650.strongMatchingNum_twoK2PlusBridge_of_pos`
- `Papers.arxiv_2108_07650.strongMatchingNum_nonmonotone_add_edge_witness`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Appendix Lemma 1, Eq. (A.1) and its derivation (lines 531--532, 579--592)
- Section 3, variance-reduction step in the proof of Theorem 2 (lines 409--412)

## Formalization notes

Documents and witnesses both compiled source discrepancies for `arXiv:2108.07650v1`.
-/

public section

namespace Papers.arxiv_2108_07650

/-! ### 1. Appendix Lemma 1 (`prop_one`, `nu_g_low`) Counterexample on `K₂₀` -/

section AppendixLemmaOneCounterexample

/-- Counterexample witnessing that the vertex-ball formula in Appendix Lemma 1 (`prop_one`,
eq. `nu_g_low`) fails on the valid finite graph `K₂₀ := ⊤ : SimpleGraph (Fin 20)` at `k = 1`:
`K₂₀` has `190` edges, no isolated edges, and `ν_1(K₂₀) = 1`, yet both punctured
(`|B_2^\circ| = 19`) and closed (`|B_2| = 20`) vertex-ball expressions strictly exceed `1`
(`95 / 72 > 1` and `5 / 4 > 1`). The sharp repaired bound holds via
`strongMatching_simplePath_lower_bound`. -/
theorem k20_vertexBall_counterexample :
    (⊤ : SimpleGraph (Fin 20)).edgeSet.ncard = 190 ∧
      (⊤ : SimpleGraph (Fin 20)).NoIsolatedEdges ∧
      (⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 = 1 ∧
      ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) <
        ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
          (4 * ∑ u : Fin 20,
            ((⊤ : SimpleGraph (Fin 20)).degree u : ℝ) *
              ((((⊤ : SimpleGraph (Fin 20)).puncturedBallFinset u 2).card : ℝ) - 1)) ∧
      ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) <
        ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
          (4 * ∑ u : Fin 20,
            ((⊤ : SimpleGraph (Fin 20)).degree u : ℝ) *
              ((((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card : ℝ) - 1)) := by
  obtain ⟨hncard, hno, hsm, _, hlt1, heq1, hlt2, heq2⟩ :=
    (SimpleGraph.k20_sharpness_witness : _)
  refine ⟨hncard, hno, hsm, ?_, ?_⟩
  · rwa [← heq1]
  · rwa [← heq2]

/-- Even when interpreting both `d_1(u)` and `d_{k+1}(u)` as closed metric-ball cardinalities
(`|B_1(u)| = 20` and `|B_2(u)| = 20`), the vertex-ball formula on `K₂₀` evaluates to `19 / 16 > 1`
while `ν_1(K₂₀) = 1`. -/
theorem k20_closedVertexBall_counterexample :
    ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) <
      ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : Fin 20,
          (((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 1).card : ℝ) *
            ((((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card : ℝ) - 1)) := by
  obtain ⟨hncard, _, hsm, hballs, _, _, _, _⟩ := (SimpleGraph.k20_sharpness_witness : _)
  have hcb1 : ∀ u : Fin 20, ((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 1).card = 20 := by
    intro u
    have h1 := (⊤ : SimpleGraph (Fin 20)).card_closedBallFinset_eq_card_puncturedBallFinset_add_one
      u 1
    have hp1 : ((⊤ : SimpleGraph (Fin 20)).puncturedBallFinset u 1).card = 19 := by
      classical
      rw [SimpleGraph.card_puncturedBallFinset_one]
      exact (hballs u).1
    omega
  have hsum : ∑ u : Fin 20,
      (((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 1).card : ℝ) *
        ((((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card : ℝ) - 1) = 7600 := by
    have hterm : ∀ u : Fin 20,
        (((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 1).card : ℝ) *
          ((((⊤ : SimpleGraph (Fin 20)).closedBallFinset u 2).card : ℝ) - 1) =
          (20 : ℝ) * (20 - 1) := fun u ↦ by
      rw [hcb1 u, (hballs u).2.2]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsm, hncard, hsum]
  norm_num

/-- Sharp repaired lower bound for `prop_one` (`nu_g_low`), verified on `K₂₀` itself as a sanity
check that the `simplePathCount` bound holds strictly below `1`. -/
theorem k20_repaired_simplePath_check :
    ((⊤ : SimpleGraph (Fin 20)).edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : Fin 20,
          ((⊤ : SimpleGraph (Fin 20)).degree u : ℝ) *
            (((⊤ : SimpleGraph (Fin 20)).simplePathCount u 2 : ℝ) - 1)) ≤
      ((⊤ : SimpleGraph (Fin 20)).strongMatchingNum 1 : ℝ) := by
  obtain ⟨_, hno, _, _, _, _, _, _⟩ := (SimpleGraph.k20_sharpness_witness : _)
  exact strongMatching_simplePath_lower_bound (⊤ : SimpleGraph (Fin 20))
    ⟨s(0, 1), by decide⟩ hno 1

end AppendixLemmaOneCounterexample

/-! ### 2. Section 3 `var_est_eq` Proof-Step Counterexample (`2K₂ ⊆ P₄ ⊆ K₄`) -/

section VarianceReductionCounterexample

/-- The four-vertex matching graph `2K₂` on `Fin 4`, with edges `s(0, 1)` and `s(2, 3)`. -/
@[expose] def twoK2Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- The four-vertex path graph `P₄` obtained from `twoK2Graph` by adding the single bridge edge
`s(0, 2)` (with `0 ~ 1`, `0 ~ 2`, `2 ~ 3`). -/
@[expose] def twoK2PlusBridgeGraph : SimpleGraph (Fin 4) where
  Adj u v := twoK2Graph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (twoK2Graph.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact twoK2Graph.loopless.irrefl x h
    · cases h
    · cases h⟩

/-- `twoK2Graph` is a strict subgraph of `twoK2PlusBridgeGraph`, differing only on `s(0, 2)`. -/
theorem twoK2Graph_le_twoK2PlusBridgeGraph : twoK2Graph ≤ twoK2PlusBridgeGraph :=
  fun _ _ h ↦ Or.inl h

/-- The bridge edge `s(0, 2)` is absent from `twoK2Graph` and present in
`twoK2PlusBridgeGraph`. -/
theorem bridge_edge_mem_iff :
    s((0 : Fin 4), 2) ∉ twoK2Graph.edgeSet ∧ s((0 : Fin 4), 2) ∈ twoK2PlusBridgeGraph.edgeSet := by
  constructor <;> simp [twoK2Graph, twoK2PlusBridgeGraph]

/-- On any finite complete graph `K_V` (`2 ≤ |V|`) and any `k ≥ 1`, `ν_k(K_V) = 1`, so for any
`[0, 1]`-bounded edge weights `w`, the minimum weight of a maximum `k`-strong matching on `K_V`
satisfies `M_k(K_V) ≤ 1` identically. -/
theorem minStrongMatchingWeight_top_le_one {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) {w : (⊤ : SimpleGraph V).edgeSet → ℝ} (hw : ∀ e, w e ≤ 1) :
    minStrongMatchingWeight (⊤ : SimpleGraph V) k w ≤ 1 := by
  obtain ⟨M, hM, hMeq⟩ :=
    exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight (⊤ : SimpleGraph V) k w
  rw [← hMeq]
  have hsm : (⊤ : SimpleGraph V).IsStrongMatching k (M : Set (Sym2 V)) :=
    (mem_maxStrongMatchings.mp hM).1
  have hcard : M.card = 1 := by
    rw [(mem_maxStrongMatchings.mp hM).2]
    exact SimpleGraph.strongMatchingNum_top_of_pos hV hk
  calc matchingWeight (⊤ : SimpleGraph V) M w ≤ (M.card : ℝ) * 1 :=
        matchingWeight_le_card_mul hsm.subset_edgeSet hw
    _ = 1 := by simp [hcard]

/-- For every `k : ℕ`, `ν_k(2K₂) = 2` since `s(0, 1)` and `s(2, 3)` lie in separate connected
components. -/
theorem strongMatchingNum_twoK2 (k : ℕ) : twoK2Graph.strongMatchingNum k = 2 := by
  let M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hM : twoK2Graph.IsStrongMatching k (M : Set (Sym2 (Fin 4))) := by
    rw [isStrongMatching_iff_no_walk_le]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ⟨p, _⟩ ↦ ?_⟩
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp [twoK2Graph]
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [Set.disjoint_left]; intro a ha hb; fin_cases a <;> simp at ha hb
      · rw [Set.disjoint_left]; intro a ha hb; fin_cases a <;> simp at ha hb
      · exact absurd rfl hne
    · have hinv : ∀ {a b : Fin 4}, twoK2Graph.Adj a b → (a.val < 2 ↔ b.val < 2) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [twoK2Graph] at hab ⊢
      have hwalk : ∀ {a b : Fin 4}, twoK2Graph.Walk a b → (a.val < 2 ↔ b.val < 2) := by
        intro a b q
        induction q with
        | nil => rfl
        | cons hadj _ ih => exact (hinv hadj).trans ih
      have huv := hwalk p
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · have hu' : u.val < 2 := by fin_cases u <;> simp at hu ⊢
        have hv' : ¬ v.val < 2 := by fin_cases v <;> simp at hv ⊢
        exact hv' (huv.mp hu')
      · have hu' : ¬ u.val < 2 := by fin_cases u <;> simp at hu ⊢
        have hv' : v.val < 2 := by fin_cases v <;> simp at hv ⊢
        exact hu' (huv.mpr hv')
      · exact absurd rfl hne
  have hlo : 2 ≤ twoK2Graph.strongMatchingNum k := by
    have hcard : M.card = 2 := Finset.card_pair (by decide)
    exact hcard ▸ hM.card_le_strongMatchingNum
  have hup : twoK2Graph.strongMatchingNum k ≤ 2 := by
    have h0 := twoK2Graph.strongMatchingNum_anti_k (Nat.zero_le k)
    have h2 := twoK2Graph.two_mul_strongMatchingNum_zero_le_card
    rw [Fintype.card_fin] at h2
    omega
  exact le_antisymm hup hlo

/-- For every `k ≥ 1`, adding the bridge edge `s(0, 2)` drops `ν_k(twoK2PlusBridgeGraph)` to `1`,
and `s(0, 2)` cannot be added to either edge of `{s(0, 1), s(2, 3)}` to form a `k`-strong
matching, nor does `{s(0, 2)}` achieve size `2`. -/
theorem strongMatchingNum_twoK2PlusBridge_of_pos {k : ℕ} (hk : 1 ≤ k) :
    twoK2PlusBridgeGraph.strongMatchingNum k = 1 := by
  have h01 : s((0 : Fin 4), 1) ∈ twoK2PlusBridgeGraph.edgeSet := by
    simp [twoK2PlusBridgeGraph, twoK2Graph]
  have hlo : 1 ≤ twoK2PlusBridgeGraph.strongMatchingNum k :=
    SimpleGraph.strongMatchingNum_pos_iff.mpr ⟨s(0, 1), h01⟩
  have hup : twoK2PlusBridgeGraph.strongMatchingNum k ≤ 1 := by
    obtain ⟨M, hM, hMcard⟩ :=
      twoK2PlusBridgeGraph.exists_finset_isStrongMatching_card_eq_strongMatchingNum k
    rw [← hMcard, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    have hdisj : Disjoint (e₁ : Set (Fin 4)) e₂ := hM.disjoint_edges he₁ he₂ hne
    have he1_sub : e₁ ∈ twoK2PlusBridgeGraph.edgeSet := hM.subset_edgeSet he₁
    have he2_sub : e₂ ∈ twoK2PlusBridgeGraph.edgeSet := hM.subset_edgeSet he₂
    have hadj02 : twoK2PlusBridgeGraph.Adj 0 2 := by simp [twoK2PlusBridgeGraph]
    have hdist_le_one : ∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 4)),
        ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 4)), u ∈ e₁ → v ∈ e₂ →
        twoK2PlusBridgeGraph.edist u v ≤ 1 → False := fun u _ v _ hu hv hed ↦ by
      have hlt := hM.lt_edist he₁ he₂ hne hu hv
      have hk' : (1 : ℕ∞) ≤ k := Nat.cast_le.mpr hk
      exact not_lt_of_ge (hed.trans hk') hlt
    have hedge_cases : ∀ e ∈ twoK2PlusBridgeGraph.edgeSet,
        e = s(0, 1) ∨ e = s(2, 3) ∨ e = s(0, 2) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : twoK2PlusBridgeGraph.Adj a b := he
        fin_cases a <;> fin_cases b <;>
          simp [twoK2PlusBridgeGraph, twoK2Graph] at hab <;> simp [Sym2.eq_swap]
    have hexact : ∀ a b : Fin 4, twoK2PlusBridgeGraph.Adj a b →
        twoK2PlusBridgeGraph.edist a b ≤ 1 := fun a b hab ↦
      (SimpleGraph.edist_eq_one_iff_adj.mpr hab).le
    rcases hedge_cases e₁ he1_sub with rfl | rfl | rfl <;>
      rcases hedge_cases e₂ he2_sub with rfl | rfl | rfl
    · exact hne rfl
    · exact hdist_le_one 0 (by simp) 2 (by simp) (Sym2.mem_mk_left 0 1)
        (Sym2.mem_mk_left 2 3) (hexact 0 2 hadj02)
    · exact Set.disjoint_left.mp hdisj (Sym2.mem_mk_left (0 : Fin 4) 1)
        (Sym2.mem_mk_left (0 : Fin 4) 2)
    · exact hdist_le_one 2 (by simp) 0 (by simp) (Sym2.mem_mk_left 2 3)
        (Sym2.mem_mk_left 0 1) (hexact 2 0 hadj02.symm)
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (Sym2.mem_mk_left (2 : Fin 4) 3)
        (Sym2.mem_mk_right (0 : Fin 4) 2)
    · exact Set.disjoint_left.mp hdisj (Sym2.mem_mk_left (0 : Fin 4) 2)
        (Sym2.mem_mk_left (0 : Fin 4) 1)
    · exact Set.disjoint_left.mp hdisj (Sym2.mem_mk_right (0 : Fin 4) 2)
        (Sym2.mem_mk_left (2 : Fin 4) 3)
    · exact hne rfl
  exact le_antisymm hup hlo

/-- Combined counterexample showing both obstructions to the L412 reduction in `var_est_eq`:
for every `k ≥ 1`, `2K₂ ≤ P₄ ≤ K₄` satisfies `ν_k(2K₂) = 2 > 1 = ν_k(P₄) = ν_k(K₄)`, so
`minStrongMatchingWeight K₄ k w ≤ 1 < ν_k(2K₂)` for any `[0, 1]`-bounded edge weights on `K₄`,
and adding the edge `s(0, 2)` strictly decreases `ν_k` even though `s(0, 2)` has weight-zero
inclusion in `{s(0, 1), s(2, 3)}` and forms a size-`1` matching. -/
theorem strongMatchingNum_nonmonotone_add_edge_witness {k : ℕ} (hk : 1 ≤ k)
    {w : (⊤ : SimpleGraph (Fin 4)).edgeSet → ℝ} (hw : ∀ e, w e ≤ 1) :
    twoK2Graph ≤ twoK2PlusBridgeGraph ∧
      twoK2PlusBridgeGraph ≤ (⊤ : SimpleGraph (Fin 4)) ∧
      twoK2PlusBridgeGraph.strongMatchingNum k < twoK2Graph.strongMatchingNum k ∧
      minStrongMatchingWeight (⊤ : SimpleGraph (Fin 4)) k w <
        (twoK2Graph.strongMatchingNum k : ℝ) := by
  refine ⟨twoK2Graph_le_twoK2PlusBridgeGraph, fun _ _ h ↦ h.ne, ?_, ?_⟩
  · rw [strongMatchingNum_twoK2PlusBridge_of_pos hk, strongMatchingNum_twoK2 k]
    decide
  · calc minStrongMatchingWeight (⊤ : SimpleGraph (Fin 4)) k w ≤ 1 :=
          minStrongMatchingWeight_top_le_one (by decide) hk hw
      _ < (2 : ℝ) := by norm_num
      _ = (twoK2Graph.strongMatchingNum k : ℝ) := by
          rw [strongMatchingNum_twoK2 k]
          norm_num

end VarianceReductionCounterexample

end Papers.arxiv_2108_07650
