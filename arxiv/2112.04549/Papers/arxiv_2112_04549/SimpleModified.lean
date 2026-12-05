module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Defs
public import Papers.arxiv_2112_04549.RandomRegular
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_04549.DispensableSeq
import Papers.arxiv_2112_04549.SimplicitySwitching
import Papers.arxiv_2112_04549.TwoRegular

/-!
# Section 4.1: `SIMPLE-MODIFIED` and Lemma 7

Formalizes Algorithm 2 (`SIMPLE-MODIFIED`) and the complete Case-1 analysis of Lemma 7
(`\label{lem:variant}`, `main.tex:710-743`) of Mathieu and Zhou (`arXiv:2112.04549`):

* Soundness upon termination (`simpleModifiedIter_eval_of_card_eq`): whenever `|\hat E| = Δ n / 2`,
  `\hat E = E`.
* Public counterexample/disproof of the unconditional expectation claim in `\label{lem:variant}`:
  for every `Δ ≥ 3` and `s ≥ 1` (explicitly at `n = 2 Δ (s + 1)` via `twinCycleConnectedRegular`,
  and asymptotically for all sufficiently large `n` with `Even (Δ * n)` at `s = ⌊(log₂ n)^2⌋` via
  `spliceTwinChainConnectedRegular`), there exists a connected `Δ`-regular simple graph with
  `s + 1` vertex-disjoint false-twin pairs (`K_{Δ,Δ} - e` gadgets), so every sample misses at
  least one pair, `singleIterSuccessProb G* s = 0`, and `simpleModifiedExpectedIters = ⊤`.
* Sharp repairs of `\label{lem:variant}`: for `Δ = 2` (`simpleModified_twoRegular_expected_iters`),
  unconditional expected iterations are `1 + o(1)`; for all `Δ ≥ 2`
  (`simpleModified_highProb_expected_iters`), on a high-probability graph event of probability
  `1 - o(1)`, every graph has expected iterations `1 + o(1)`.

## Main definitions

* `simpleModifiedIter`, `singleIterSuccessProb`, `simpleModifiedExpectedItersForGraph`,
  `simpleModifiedExpectedIters`: Algorithm 2 (`SIMPLE-MODIFIED`) and exact geometric expected
  iteration count in `ℝ≥0∞`.
* `IsFalseTwin`, `twinCycleConnectedRegular`, `spliceTwinChainConnectedRegular`,
  `GoodSimpleModifiedGraph`: false-twin gadgets and high-probability termination event.

## Main results

* `simpleModifiedIter_eval_of_card_eq`: soundness upon termination.
* `twinCycleConnectedRegular_nonterminating`, `simpleModified_unconditional_expected_iters_eq_top`,
  `simpleModified_unconditional_expected_iters_paper_eq_top`: counterexample / disproof of
  unconditional `1 + o(1)` expected iterations for `Δ ≥ 3`.
* `simpleModified_twoRegular_expected_iters`, `simpleModified_highProb_expected_iters`:
  sharp repairs for `Δ = 2` and on a `1 - o(1)` graph event for all `Δ ≥ 2`.
-/

public section

open Finset Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2112_04549

section UniformAux

private theorem sum_uniform_toReal (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal = 1 := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem expect_prod_uniform' {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → ℝ) :
    ∑ p : α × β,
      (Cslib.Probability.PMF.uniformOfFintype (α × β) p).toReal * f p.1 p.2 =
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal *
      ∑ b : β, (Cslib.Probability.PMF.uniformOfFintype β b).toReal * f a b := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_prod, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv_rev,
    ← Finset.mul_sum, Fintype.sum_prod_type]
  ring

end UniformAux

/-! ### Algorithm 2 (`SIMPLE-MODIFIED`) and `\label{lem:variant}` -/

section SimpleModifiedDefs

/-- One iteration of Algorithm 2 (`SIMPLE-MODIFIED`): queries `(S i, v)`
for all `i : Fin s` and `v : Fin n` (`n * s` distance queries) and returns the candidate set
`\hat E`. -/
def simpleModifiedIter (n s : ℕ) (S : Fin s → Fin n) :
    Cslib.FreeM (DistanceQuery (Fin n)) (Finset (Sym2 (Fin n))) := do
  let d ← Cslib.FreeM.tabulate s fun i ↦
    Cslib.FreeM.tabulate n fun v ↦ DistanceQuery.ask (S i) v
  return pairsToSym2Finset (candidatePairList n s d)

theorem simpleModifiedIter_eval_eq {n s : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (S : Fin s → Fin n) :
    (simpleModifiedIter n s S).eval (DistanceQuery.oracleOf G) = candidateEdges G S := by
  simp only [simpleModifiedIter, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_tabulate,
    DistanceQuery.eval_ask, DistanceQuery.oracleOf_dist, Cslib.FreeM.eval_pure]
  exact pairsToSym2Finset_candidatePairList_eq hconn S

/-- **Soundness of `SIMPLE-MODIFIED` upon termination (`\label{lem:variant}`, `main.tex:738-739`)**:
whenever a single iteration terminates (`|\hat E| = Δ n / 2`), its output equals
`G.graph.edgeFinset`. -/
theorem simpleModifiedIter_eval_of_card_eq {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n)
    (hcard : ((simpleModifiedIter n s S).eval (DistanceQuery.oracleOf G.graph)).card =
      Δ * n / 2) :
    (simpleModifiedIter n s S).eval (DistanceQuery.oracleOf G.graph) = G.graph.edgeFinset := by
  rw [simpleModifiedIter_eval_eq G.connected S] at hcard ⊢
  exact (candidateEdges_eq_edgeFinset_iff_card_eq G S).mpr hcard

/-- Single-iteration termination probability `p_G = P_S[|\hat E(G, S)| = Δ n / 2]` of
`SIMPLE-MODIFIED` on a fixed graph `G : ConnectedRegularGraph n Δ`. -/
noncomputable def singleIterSuccessProb {n Δ : ℕ} [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (s : ℕ) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin n)).toOuterMeasure
    {S | (candidateEdges G.graph S).card = Δ * n / 2}).toReal

theorem singleIterSuccessProb_nonneg {n Δ : ℕ} [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (s : ℕ) : 0 ≤ singleIterSuccessProb G s :=
  ENNReal.toReal_nonneg

theorem singleIterSuccessProb_le_one {n Δ : ℕ} [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (s : ℕ) : singleIterSuccessProb G s ≤ 1 := by
  classical
  unfold singleIterSuccessProb
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- Exact expected number of repeat-loop iterations of `SIMPLE-MODIFIED` on a fixed graph `G`
(geometric distribution with success probability `p_G = singleIterSuccessProb G s`, in `ℝ≥0∞`):
`E[T_G] = ∑_{k=0}^∞ (1 - p_G)^k`. Equals `⊤` whenever `p_G = 0`. -/
noncomputable def simpleModifiedExpectedItersForGraph {n Δ : ℕ} [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (s : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (ENNReal.ofReal (1 - singleIterSuccessProb G s)) ^ k

theorem simpleModifiedExpectedItersForGraph_eq_inv {n Δ : ℕ} [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (s : ℕ) :
    simpleModifiedExpectedItersForGraph G s = (ENNReal.ofReal (singleIterSuccessProb G s))⁻¹ := by
  unfold simpleModifiedExpectedItersForGraph
  rw [ENNReal.tsum_geometric]
  congr 1
  have h0 : 0 ≤ singleIterSuccessProb G s := singleIterSuccessProb_nonneg G s
  have h1 : singleIterSuccessProb G s ≤ 1 := singleIterSuccessProb_le_one G s
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - singleIterSuccessProb G s)]
  congr 1
  ring

/-- Unconditional expected number of repeat-loop iterations of `SIMPLE-MODIFIED` over a uniformly
random `G : ConnectedRegularGraph n Δ`, in `ℝ≥0∞`. -/
noncomputable def simpleModifiedExpectedIters (n Δ s : ℕ)
    [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)] : ℝ≥0∞ :=
  ∑ G : ConnectedRegularGraph n Δ,
    Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G *
      simpleModifiedExpectedItersForGraph G s

end SimpleModifiedDefs

/-! ### Counterexample / Disproof for the Unconditional Expectation in `\label{lem:variant}` -/

section FalseTwinCounterexample

/-- Distinct non-adjacent vertices `a, b` with identical neighborhoods (*false twins*). -/
def IsFalseTwin {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ ∀ z : V, G.Adj z a ↔ G.Adj z b

/-- Swapping a pair of false twins is a graph automorphism. -/
private def falseTwinSwapIso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (ht : IsFalseTwin G a b) : G ≃g G where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y
    rcases ht with ⟨hab, hna, hnbr⟩
    have hsym : ∀ z, G.Adj a z ↔ G.Adj b z := fun z ↦ by
      rw [G.adj_comm a z, G.adj_comm b z]; exact hnbr z
    by_cases hxa : x = a
    · rw [hxa]
      by_cases hyb : y = b
      · rw [hyb]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨fun h ↦ absurd h.symm hna, fun h ↦ absurd h hna⟩
      · by_cases hya : y = a
        · rw [hya]; simp [Equiv.swap_apply_left]
        · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact (hsym y).symm
    · by_cases hxb : x = b
      · rw [hxb]
        by_cases hya : y = a
        · rw [hya]
          simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact ⟨fun h ↦ absurd h hna, fun h ↦ absurd h.symm hna⟩
        · by_cases hyb : y = b
          · rw [hyb]; simp [Equiv.swap_apply_right]
          · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact hsym y
      · simp only [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases hya : y = a
        · rw [hya]; simp only [Equiv.swap_apply_left]; exact (hnbr x).symm
        · by_cases hyb : y = b
          · rw [hyb]; simp only [Equiv.swap_apply_right]; exact hnbr x
          · simp only [Equiv.swap_apply_of_ne_of_ne hya hyb]

/-- No vertex outside `{a, b}` can distinguish a pair of false twins `{a, b}` (in fact
`δ(u, a) = δ(u, b)` for every `u ∉ {a, b}`). -/
theorem not_distinguishes_of_isFalseTwin {V : Type*} {G : SimpleGraph V} {a b u : V}
    (ht : IsFalseTwin G a b) (hua : u ≠ a) (hub : u ≠ b) :
    ¬ Distinguishes G u a b := by
  classical
  let iso := falseTwinSwapIso ht
  have heq : G.edist u b = G.edist u a := by
    have h := iso.edist_eq u a
    have hu : iso u = u := Equiv.swap_apply_of_ne_of_ne hua hub
    have ha : iso a = b := Equiv.swap_apply_left a b
    rwa [hu, ha] at h
  rw [distinguishes_iff, heq]
  rintro (h | h) <;> exact not_lt_of_ge le_self_add h

/-- If a connected `Δ`-regular graph `G` contains `s + 1` pairwise vertex-disjoint false-twin
pairs, then for *every* sample `S : Fin s → Fin n`, `|\hat E(G, S)| > Δ n / 2` and hence
`singleIterSuccessProb G s = 0`. -/
theorem card_candidateEdges_gt_of_falseTwinPairs {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    (f : Fin (s + 1) → Fin n × Fin n)
    (htwin : ∀ k : Fin (s + 1), IsFalseTwin G.graph (f k).1 (f k).2)
    (hdisj : ∀ k₁ k₂ : Fin (s + 1), k₁ ≠ k₂ →
      (f k₁).1 ≠ (f k₂).1 ∧ (f k₁).1 ≠ (f k₂).2 ∧
      (f k₁).2 ≠ (f k₂).1 ∧ (f k₁).2 ≠ (f k₂).2)
    (S : Fin s → Fin n) :
    Δ * n / 2 < (candidateEdges G.graph S).card := by
  classical
  let hit : Finset (Fin (s + 1)) :=
    Finset.univ.filter fun k ↦ ∃ i : Fin s, S i = (f k).1 ∨ S i = (f k).2
  have hhit_le : hit.card ≤ s := by
    let g : {k : Fin (s + 1) // k ∈ hit} → Fin s := fun k ↦ (Finset.mem_filter.mp k.2).2.choose
    have hginj : Function.Injective g := by
      rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hEq
      apply Subtype.ext
      by_contra hne
      have h1 := (Finset.mem_filter.mp hk₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hk₂).2.choose_spec
      change S (g ⟨k₁, hk₁⟩) = (f k₁).1 ∨ S (g ⟨k₁, hk₁⟩) = (f k₁).2 at h1
      change S (g ⟨k₂, hk₂⟩) = (f k₂).1 ∨ S (g ⟨k₂, hk₂⟩) = (f k₂).2 at h2
      rw [hEq] at h1
      have hd := hdisj k₁ k₂ hne
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hd.1 (h1.symm.trans h2)
      · exact hd.2.1 (h1.symm.trans h2)
      · exact hd.2.2.1 (h1.symm.trans h2)
      · exact hd.2.2.2 (h1.symm.trans h2)
    calc hit.card = Fintype.card {k : Fin (s + 1) // k ∈ hit} := (Fintype.card_coe hit).symm
      _ ≤ Fintype.card (Fin s) := Fintype.card_le_of_injective g hginj
      _ = s := Fintype.card_fin s
  have hcompl_pos : 0 < hitᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcompl_pos
  have hmiss : ∀ i : Fin s, S i ≠ (f k₀).1 ∧ S i ≠ (f k₀).2 := by
    intro i
    have hnot : ¬ (∃ j : Fin s, S j = (f k₀).1 ∨ S j = (f k₀).2) := by
      simpa [hit] using hk₀
    push Not at hnot
    exact hnot i
  have hmem : s((f k₀).1, (f k₀).2) ∈ candidateEdges G.graph S := by
    rw [mem_candidateEdges_mk]
    refine ⟨(htwin k₀).1, fun i ↦ ?_⟩
    exact not_distinguishes_of_isFalseTwin (htwin k₀) (hmiss i).1 (hmiss i).2
  have hnot_edge : s((f k₀).1, (f k₀).2) ∉ G.graph.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (htwin k₀).2.1
  have hssub : G.graph.edgeFinset ⊂ candidateEdges G.graph S :=
    Finset.ssubset_iff_of_subset (edgeFinset_subset_candidateEdges G.graph S) |>.mpr
      ⟨s((f k₀).1, (f k₀).2), hmem, hnot_edge⟩
  rw [← G.card_edgeFinset]
  exact Finset.card_lt_card hssub

/-- If even a single graph `G : ConnectedRegularGraph n Δ` has `singleIterSuccessProb G s = 0`,
then the unconditional expected iteration count `simpleModifiedExpectedIters n Δ s` equals `⊤`. -/
private theorem simpleModifiedExpectedIters_eq_top_of_prob_zero {n Δ s : ℕ}
    [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)]
    (G : ConnectedRegularGraph n Δ) (hp0 : singleIterSuccessProb G s = 0) :
    simpleModifiedExpectedIters n Δ s = ⊤ := by
  have htop : simpleModifiedExpectedItersForGraph G s = ⊤ := by
    rw [simpleModifiedExpectedItersForGraph_eq_inv, hp0, ENNReal.ofReal_zero, ENNReal.inv_zero]
  have hpos : Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G ≠ 0 := by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [eq_top_iff, simpleModifiedExpectedIters]
  calc ⊤ = Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G *
        simpleModifiedExpectedItersForGraph G s := by rw [htop, ENNReal.mul_top hpos]
    _ ≤ ∑ G' : ConnectedRegularGraph n Δ,
          Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G' *
            simpleModifiedExpectedItersForGraph G' s :=
        Finset.single_le_sum
          (f := fun G' : ConnectedRegularGraph n Δ ↦
            Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G' *
              simpleModifiedExpectedItersForGraph G' s)
          (fun _ _ ↦ zero_le) (Finset.mem_univ G)

/-- Cyclic chain of `M ≥ 2` copies of `K_{Δ, Δ} - e` (`Δ ≥ 3`): a connected `Δ`-regular simple
graph on `Fin M × Bool × Fin Δ` with `M` pairwise disjoint false-twin pairs. -/
private def twinCycleGraph (M Δ : ℕ) [NeZero M] : SimpleGraph (Fin M × Bool × Fin Δ) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ ¬ (u.2.2.1 = 0 ∧ v.2.2.1 = 0)) ∨
    (u.2.1 = true ∧ v.2.1 = false ∧ u.2.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.1 = u.1 + 1) ∨
    (u.2.1 = false ∧ v.2.1 = true ∧ u.2.2.1 = 0 ∧ v.2.2.1 = 0 ∧ u.1 = v.1 + 1)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1.symm, h2.symm, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h4, h3, h5⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h4, h3, h5⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact h2 rfl
    · rw [h1] at h2; exact Bool.noConfusion h2
    · rw [h1] at h2; exact Bool.noConfusion h2⟩

private theorem twinCycleGraph_connected {M Δ : ℕ} [NeZero M] (hM : 2 ≤ M) (hΔ : 3 ≤ Δ) :
    (twinCycleGraph M Δ).Connected := by
  let z0 : Fin Δ := ⟨0, by omega⟩
  let z1 : Fin Δ := ⟨1, by omega⟩
  have hreach_copy : ∀ (r : Fin M) (u : Bool × Fin Δ),
      (twinCycleGraph M Δ).Reachable (r, false, z0) (r, u) := by
    intro r ⟨b, i⟩
    have hf0_t1 : (twinCycleGraph M Δ).Adj (r, false, z0) (r, true, z1) :=
      Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨_, h⟩ ↦ by simp [z1] at h⟩
    have ht1_f1 : (twinCycleGraph M Δ).Adj (r, true, z1) (r, false, z1) :=
      Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
    cases b with
    | false =>
      have ht1_fi : (twinCycleGraph M Δ).Adj (r, true, z1) (r, false, i) :=
        Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
      exact hf0_t1.reachable.trans ht1_fi.reachable
    | true =>
      have hf1_ti : (twinCycleGraph M Δ).Adj (r, false, z1) (r, true, i) :=
        Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
      exact hf0_t1.reachable.trans (ht1_f1.reachable.trans hf1_ti.reachable)
  have hstep_copy : ∀ r : Fin M,
      (twinCycleGraph M Δ).Reachable (r, false, z0) (r + 1, false, z0) := by
    intro r
    have h1 := hreach_copy r (true, z0)
    have h2 : (twinCycleGraph M Δ).Adj (r, true, z0) (r + 1, false, z0) :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    exact h1.trans h2.reachable
  have hreach0 : ∀ k : ℕ,
      (twinCycleGraph M Δ).Reachable (0, false, z0) (Fin.ofNat M k, false, z0) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have h1v : (1 : Fin M).1 = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have heq : Fin.ofNat M k + (1 : Fin M) = Fin.ofNat M (k + 1) := by
        apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, h1v]; rw [Nat.mod_add_mod]
      exact ih.trans (heq ▸ hstep_copy (Fin.ofNat M k))
  have : Nonempty (Fin M × Bool × Fin Δ) := ⟨(0, false, z0)⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto0 : ∀ x : Fin M × Bool × Fin Δ,
      (twinCycleGraph M Δ).Reachable (0, false, z0) x := by
    rintro ⟨r, b, i⟩
    have hr : Fin.ofNat M r.1 = r := by
      apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt r.2]
    exact (hr ▸ hreach0 r.1).trans (hreach_copy r (b, i))
  exact (hto0 u).symm.trans (hto0 v)

private theorem twinCycleGraph_regular {M Δ : ℕ} [NeZero M] (hM : 2 ≤ M) (hΔ : 3 ≤ Δ)
    (u : Fin M × Bool × Fin Δ) :
    ((twinCycleGraph M Δ).neighborSet u).ncard = Δ := by
  have h1v : (1 : Fin M).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadd_ne : ∀ r : Fin M, r + 1 ≠ r := by
    intro r h
    have h10 : (1 : Fin M) = 0 := by
      have := congrArg (· - r) h; simpa using this
    have hv := congrArg Fin.val h10
    rw [h1v] at hv; simp at hv
  have hsub_ne : ∀ r : Fin M, r - 1 ≠ r := by
    intro r h
    have h1 : r - 1 + 1 = r + 1 := congrArg (· + 1) h
    rw [sub_add_cancel] at h1
    exact hadd_ne r h1.symm
  rcases u with ⟨r, b, i⟩
  cases b with
  | false =>
    by_cases hi : i.1 = 0
    · let f : Fin Δ → Fin M × Bool × Fin Δ := fun j ↦
        if j.1 = 0 then (r - 1, true, ⟨0, by omega⟩) else (r, true, j)
      have hfinj : Function.Injective f := by
        intro j₁ j₂ hEq
        dsimp only [f] at hEq
        split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (h1.trans h2.symm)
        · exact absurd (congrArg Prod.fst hEq) (hsub_ne r)
        · exact absurd (congrArg Prod.fst hEq).symm (hsub_ne r)
        · exact congrArg (fun x ↦ x.2.2) hEq
      have hset : (twinCycleGraph M Δ).neighborSet (r, false, i) = Set.range f := by
        ext ⟨r', b', j'⟩
        simp only [SimpleGraph.mem_neighborSet, twinCycleGraph, Set.mem_range, f]
        constructor
        · rintro (⟨hr, hb, h0⟩ | ⟨hb, _⟩ | ⟨_, hb, _, hj0, hrr⟩)
          · have hb' : b' = true := by cases b' <;> simp_all
            have hj0' : j'.1 ≠ 0 := fun h ↦ h0 ⟨hi, h⟩
            refine ⟨j', ?_⟩; simp [hj0', hr, hb']
          · exact Bool.noConfusion hb
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have hr' : r - 1 = r' := by
              have := congrArg (· - 1) hrr; simpa using this
            have hj' : (⟨0, by omega⟩ : Fin Δ) = j' := Fin.ext hj0.symm
            simp [hr', hb, hj']
        · rintro ⟨j, hj⟩
          split_ifs at hj with hj0
          · cases hj
            exact Or.inr (Or.inr (by simp [hi]))
          · cases hj
            exact Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨_, h⟩ ↦ hj0 h⟩
      rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    · let f : Fin Δ → Fin M × Bool × Fin Δ := fun j ↦ (r, true, j)
      have hfinj : Function.Injective f := fun j₁ j₂ h ↦ congrArg (fun x ↦ x.2.2) h
      have hset : (twinCycleGraph M Δ).neighborSet (r, false, i) = Set.range f := by
        ext ⟨r', b', j'⟩
        simp only [SimpleGraph.mem_neighborSet, twinCycleGraph, Set.mem_range, f]
        constructor
        · rintro (⟨hr, hb, _⟩ | ⟨hb, _⟩ | ⟨_, _, hi0, _⟩)
          · have hb' : b' = true := by cases b' <;> simp_all
            exact ⟨j', by simp [hr, hb']⟩
          · exact Bool.noConfusion hb
          · exact absurd hi0 hi
        · rintro ⟨j, hj⟩
          cases hj
          exact Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨h, _⟩ ↦ hi h⟩
      rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
  | true =>
    by_cases hi : i.1 = 0
    · let f : Fin Δ → Fin M × Bool × Fin Δ := fun j ↦
        if j.1 = 0 then (r + 1, false, ⟨0, by omega⟩) else (r, false, j)
      have hfinj : Function.Injective f := by
        intro j₁ j₂ hEq
        dsimp only [f] at hEq
        split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (h1.trans h2.symm)
        · exact absurd (congrArg Prod.fst hEq) (hadd_ne r)
        · exact absurd (congrArg Prod.fst hEq).symm (hadd_ne r)
        · exact congrArg (fun x ↦ x.2.2) hEq
      have hset : (twinCycleGraph M Δ).neighborSet (r, true, i) = Set.range f := by
        ext ⟨r', b', j'⟩
        simp only [SimpleGraph.mem_neighborSet, twinCycleGraph, Set.mem_range, f]
        constructor
        · rintro (⟨hr, hb, h0⟩ | ⟨_, hb, _, hj0, hrr⟩ | ⟨hb, _⟩)
          · have hb' : b' = false := by cases b' <;> simp_all
            have hj0' : j'.1 ≠ 0 := fun h ↦ h0 ⟨hi, h⟩
            refine ⟨j', ?_⟩; simp [hj0', hr, hb']
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have hj' : (⟨0, by omega⟩ : Fin Δ) = j' := Fin.ext hj0.symm
            simp [hrr, hb, hj']
          · exact Bool.noConfusion hb
        · rintro ⟨j, hj⟩
          split_ifs at hj with hj0
          · cases hj
            exact Or.inr (Or.inl (by simp [hi]))
          · cases hj
            exact Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨_, h⟩ ↦ hj0 h⟩
      rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    · let f : Fin Δ → Fin M × Bool × Fin Δ := fun j ↦ (r, false, j)
      have hfinj : Function.Injective f := fun j₁ j₂ h ↦ congrArg (fun x ↦ x.2.2) h
      have hset : (twinCycleGraph M Δ).neighborSet (r, true, i) = Set.range f := by
        ext ⟨r', b', j'⟩
        simp only [SimpleGraph.mem_neighborSet, twinCycleGraph, Set.mem_range, f]
        constructor
        · rintro (⟨hr, hb, _⟩ | ⟨_, _, hi0, _⟩ | ⟨hb, _⟩)
          · have hb' : b' = false := by cases b' <;> simp_all
            exact ⟨j', by simp [hr, hb']⟩
          · exact absurd hi0 hi
          · exact Bool.noConfusion hb
        · rintro ⟨j, hj⟩
          cases hj
          exact Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ hi h⟩
      rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]

/-- Explicit connected `Δ`-regular graph on `n = 2 * Δ * (s + 1)` vertices (`Δ ≥ 3`, `s ≥ 1`)
on which `SIMPLE-MODIFIED` never terminates. -/
noncomputable def twinCycleConnectedRegular {Δ s : ℕ} (hΔ : 3 ≤ Δ) (hs : 1 ≤ s) :
    ConnectedRegularGraph (2 * Δ * (s + 1)) Δ :=
  let e : (Fin (s + 1) × Bool × Fin Δ) ≃ Fin (2 * Δ * (s + 1)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
  let G : SimpleGraph (Fin (2 * Δ * (s + 1))) := (twinCycleGraph (s + 1) Δ).map e.toEmbedding
  let iso : twinCycleGraph (s + 1) Δ ≃g G := SimpleGraph.Iso.map e (twinCycleGraph (s + 1) Δ)
  { graph := G
    connected := iso.connected_iff.mp (twinCycleGraph_connected (by omega) hΔ)
    regular := fun v ↦ by
      have hset : G.neighborSet v = iso '' (twinCycleGraph (s + 1) Δ).neighborSet (iso.symm v) := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        constructor
        · intro hadj
          refine ⟨iso.symm u, ?_, iso.apply_symm_apply u⟩
          exact iso.map_rel_iff.mp (by simpa using hadj)
        · rintro ⟨w, hw, rfl⟩
          have h := iso.map_rel_iff.mpr hw
          simpa using h
      rw [hset, Set.ncard_image_of_injective _ iso.injective]
      exact twinCycleGraph_regular (by omega) hΔ (iso.symm v) }

/-- **Explicit Case-1 counterexample (`n = 2 * Δ * (s + 1)`) for `\label{lem:variant}`**:
for every `Δ ≥ 3` and `s ≥ 1`, `twinCycleConnectedRegular hΔ hs` fails the termination test
`|\hat E| = Δ n / 2` for *every* sample `S : Fin s → Fin n`, so `singleIterSuccessProb = 0` and
the unconditional expected number of iterations of `SIMPLE-MODIFIED` equals `⊤`. -/
theorem twinCycleConnectedRegular_nonterminating {Δ s : ℕ} (hΔ : 3 ≤ Δ) (hs : 1 ≤ s) :
    (∀ S : Fin s → Fin (2 * Δ * (s + 1)),
      Δ * (2 * Δ * (s + 1)) / 2 <
        (candidateEdges (twinCycleConnectedRegular hΔ hs).graph S).card) ∧
    (∀ [Nonempty (Fin (2 * Δ * (s + 1)))],
      singleIterSuccessProb (twinCycleConnectedRegular hΔ hs) s = 0) := by
  let e : (Fin (s + 1) × Bool × Fin Δ) ≃ Fin (2 * Δ * (s + 1)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
  let G := twinCycleConnectedRegular hΔ hs
  let iso : twinCycleGraph (s + 1) Δ ≃g G.graph :=
    SimpleGraph.Iso.map e (twinCycleGraph (s + 1) Δ)
  let z1 : Fin Δ := ⟨1, by omega⟩
  let z2 : Fin Δ := ⟨2, by omega⟩
  let f : Fin (s + 1) → Fin (2 * Δ * (s + 1)) × Fin (2 * Δ * (s + 1)) :=
    fun r ↦ (iso (r, false, z1), iso (r, false, z2))
  have htwin : ∀ r : Fin (s + 1), IsFalseTwin G.graph (f r).1 (f r).2 := by
    intro r
    refine ⟨fun h ↦ by
      have h' := iso.injective h
      have hv := congrArg (fun x : Fin (s + 1) × Bool × Fin Δ ↦ x.2.2.1) h'
      simp [z1, z2] at hv, ?_, ?_⟩
    · intro hadj
      have h' := iso.map_rel_iff.mp hadj
      rcases h' with ⟨_, hne, _⟩ | ⟨hb, _⟩ | ⟨_, hb, _⟩
      · exact hne rfl
      · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
    · intro z
      have hz : z = iso (iso.symm z) := (iso.apply_symm_apply z).symm
      rw [hz, iso.map_rel_iff, iso.map_rel_iff]
      rcases iso.symm z with ⟨r', b', j'⟩
      constructor <;> rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩)
      · exact Or.inl ⟨h1, h2, fun ⟨_, h⟩ ↦ by simp [z2] at h⟩
      · simp [z1] at h4
      · exact Bool.noConfusion h2
      · exact Or.inl ⟨h1, h2, fun ⟨_, h⟩ ↦ by simp [z1] at h⟩
      · simp [z2] at h4
      · exact Bool.noConfusion h2
  have hdisj : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ →
      (f r₁).1 ≠ (f r₂).1 ∧ (f r₁).1 ≠ (f r₂).2 ∧
      (f r₁).2 ≠ (f r₂).1 ∧ (f r₁).2 ≠ (f r₂).2 := by
    intro r₁ r₂ hne
    refine ⟨fun h ↦ hne (congrArg Prod.fst (iso.injective h)),
      fun h ↦ hne (congrArg Prod.fst (iso.injective h)),
      fun h ↦ hne (congrArg Prod.fst (iso.injective h)),
      fun h ↦ hne (congrArg Prod.fst (iso.injective h))⟩
  have hgt : ∀ S : Fin s → Fin (2 * Δ * (s + 1)),
      Δ * (2 * Δ * (s + 1)) / 2 < (candidateEdges G.graph S).card :=
    fun S ↦ card_candidateEdges_gt_of_falseTwinPairs G f htwin hdisj S
  refine ⟨hgt, ?_⟩
  intro _
  classical
  unfold singleIterSuccessProb
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hemp : (Finset.univ.filter fun S : Fin s → Fin (2 * Δ * (s + 1)) ↦
      S ∈ {S | (candidateEdges G.graph S).card = Δ * (2 * Δ * (s + 1)) / 2}) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S _ hEq
    exact (hgt S).ne' hEq
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Public disproof of the unconditional expected-iterations claim in `\label{lem:variant}`**
at `n = 2 * Δ * (s + 1)` for every `Δ ≥ 3`, `s ≥ 1`. -/
theorem simpleModified_unconditional_expected_iters_eq_top {Δ s : ℕ} (hΔ : 3 ≤ Δ) (hs : 1 ≤ s)
    [Nonempty (ConnectedRegularGraph (2 * Δ * (s + 1)) Δ)]
    [Nonempty (Fin (2 * Δ * (s + 1)))] :
    simpleModifiedExpectedIters (2 * Δ * (s + 1)) Δ s = ⊤ :=
  simpleModifiedExpectedIters_eq_top_of_prob_zero (twinCycleConnectedRegular hΔ hs)
    (twinCycleConnectedRegular_nonterminating hΔ hs).2

/-- Splice an open chain of `s + 1` copies of `K_{Δ, Δ} - e` into a single edge `(x₀, y₀)` of a
connected `Δ`-regular graph `H` on `Fin m` (`Δ ≥ 3`). -/
private def spliceTwinChainGraph {m : ℕ} (Δ : ℕ) (H : SimpleGraph (Fin m)) (x₀ y₀ : Fin m)
    (s : ℕ) : SimpleGraph (Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => H.Adj x y ∧ ¬ ((x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀))
    | .inr a, .inr b =>
      (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ ¬ (a.2.2.1 = 0 ∧ b.2.2.1 = 0)) ∨
      (a.2.1 = true ∧ b.2.1 = false ∧ a.2.2.1 = 0 ∧ b.2.2.1 = 0 ∧ b.1.1 = a.1.1 + 1) ∨
      (a.2.1 = false ∧ b.2.1 = true ∧ a.2.2.1 = 0 ∧ b.2.2.1 = 0 ∧ a.1.1 = b.1.1 + 1)
    | .inl x, .inr a =>
      (x = x₀ ∧ a.1.1 = 0 ∧ a.2.1 = false ∧ a.2.2.1 = 0) ∨
      (x = y₀ ∧ a.1.1 = s ∧ a.2.1 = true ∧ a.2.2.1 = 0)
    | .inr a, .inl x =>
      (x = x₀ ∧ a.1.1 = 0 ∧ a.2.1 = false ∧ a.2.2.1 = 0) ∨
      (x = y₀ ∧ a.1.1 = s ∧ a.2.1 = true ∧ a.2.2.1 = 0)
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact ⟨h.1.symm, fun hxy ↦ h.2 (hxy.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩
    · exact h
    · exact h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1.symm, h2.symm, fun ⟨p, q⟩ ↦ h3 ⟨q, p⟩⟩
      · exact Or.inr (Or.inr ⟨h2, h1, h4, h3, h5⟩)
      · exact Or.inr (Or.inl ⟨h2, h1, h4, h3, h5⟩)⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact H.loopless.irrefl x h.1
    · rcases h with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact h2 rfl
      · rw [h1] at h2; exact Bool.noConfusion h2
      · rw [h1] at h2; exact Bool.noConfusion h2⟩

private theorem spliceTwinChainGraph_connected {m Δ : ℕ} (hΔ : 3 ≤ Δ)
    (H : ConnectedRegularGraph m Δ) {x₀ y₀ : Fin m} (hxy : H.graph.Adj x₀ y₀) (s : ℕ) :
    (spliceTwinChainGraph Δ H.graph x₀ y₀ s).Connected := by
  let G := spliceTwinChainGraph Δ H.graph x₀ y₀ s
  let z0 : Fin Δ := ⟨0, by omega⟩
  let z1 : Fin Δ := ⟨1, by omega⟩
  have hcopy : ∀ (r : Fin (s + 1)) (u : Bool × Fin Δ),
      G.Reachable (.inr (r, false, z0)) (.inr (r, u)) := by
    intro r ⟨b, i⟩
    have hf0_t1 : G.Adj (.inr (r, false, z0)) (.inr (r, true, z1)) :=
      Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨_, h⟩ ↦ by simp [z1] at h⟩
    have ht1_f1 : G.Adj (.inr (r, true, z1)) (.inr (r, false, z1)) :=
      Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
    cases b with
    | false =>
      have ht1_fi : G.Adj (.inr (r, true, z1)) (.inr (r, false, i)) :=
        Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
      exact hf0_t1.reachable.trans ht1_fi.reachable
    | true =>
      have hf1_ti : G.Adj (.inr (r, false, z1)) (.inr (r, true, i)) :=
        Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨h, _⟩ ↦ by simp [z1] at h⟩
      exact hf0_t1.reachable.trans (ht1_f1.reachable.trans hf1_ti.reachable)
  have hchain : ∀ k : ℕ, (hk : k < s + 1) →
      G.Reachable (.inl x₀) (.inr (⟨k, hk⟩, false, z0)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hadj : G.Adj (.inl x₀) (.inr (⟨0, hk⟩, false, z0)) := Or.inl ⟨rfl, rfl, rfl, rfl⟩
      exact hadj.reachable
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hcopy ⟨k, by omega⟩ (true, z0)
      have h3 : G.Adj (.inr (⟨k, by omega⟩, true, z0)) (.inr (⟨k + 1, hk⟩, false, z0)) :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      exact h1.trans (h2.trans h3.reachable)
  have hx₀_y₀ : G.Reachable (.inl x₀) (.inl y₀) := by
    have h1 := hchain s (Nat.lt_succ_self s)
    have h2 := hcopy ⟨s, Nat.lt_succ_self s⟩ (true, z0)
    have h3 : G.Adj (.inr (⟨s, Nat.lt_succ_self s⟩, true, z0)) (.inl y₀) :=
      Or.inr ⟨rfl, rfl, rfl, rfl⟩
    exact h1.trans (h2.trans h3.reachable)
  have hinl : ∀ x y : Fin m, G.Reachable (.inl x) (.inl y) := by
    intro x y
    obtain ⟨w⟩ := H.connected x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v z huv _ ih =>
      have hstep : G.Reachable (.inl u) (.inl v) := by
        by_cases hdel : (u = x₀ ∧ v = y₀) ∨ (u = y₀ ∧ v = x₀)
        · rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx₀_y₀
          · exact hx₀_y₀.symm
        · exact (show G.Adj (.inl u) (.inl v) from ⟨huv, hdel⟩).reachable
      exact hstep.trans ih
  have hto_x0 : ∀ w : Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ), G.Reachable (.inl x₀) w := by
    rintro (x | ⟨r, b, i⟩)
    · exact hinl x₀ x
    · exact (hchain r.1 r.2).trans (hcopy r (b, i))
  have : Nonempty (Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) := ⟨.inl x₀⟩
  exact ⟨fun u v ↦ (hto_x0 u).symm.trans (hto_x0 v)⟩

private theorem spliceTwinChainGraph_regular {m Δ : ℕ} (hΔ : 3 ≤ Δ)
    (H : ConnectedRegularGraph m Δ) {x₀ y₀ : Fin m} (hxy : H.graph.Adj x₀ y₀) (s : ℕ)
    (u : Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) :
    ((spliceTwinChainGraph Δ H.graph x₀ y₀ s).neighborSet u).ncard = Δ := by
  let G := spliceTwinChainGraph Δ H.graph x₀ y₀ s
  let z0 : Fin Δ := ⟨0, by omega⟩
  cases u with
  | inl x =>
    rcases eq_or_ne x₀ x with rfl | hx0
    · have hset : G.neighborSet (.inl x₀) =
          insert (.inr (⟨0, Nat.succ_pos s⟩, false, z0))
            (Sum.inl '' (H.graph.neighborSet x₀ \ {y₀})) := by
        ext (y | ⟨r, b, i⟩)
        · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_insert_iff,
            Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, reduceCtorEq, false_or,
            Sum.inl.injEq, exists_eq_right]
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, fun hy ↦ hnot (Or.inl ⟨trivial, hy⟩)⟩
          · rintro ⟨hadj, hne⟩
            refine ⟨hadj, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hne h2) (fun ⟨h1, _⟩ ↦ hxy.ne h1)⟩
        · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_insert_iff,
            Set.mem_image, reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq,
            Prod.mk.injEq]
          constructor
          · rintro (⟨_, hr0, hb, hi0⟩ | ⟨hxy', _⟩)
            · exact ⟨Fin.ext hr0, hb, Fin.ext hi0⟩
            · exact absurd hxy' hxy.ne
          · rintro ⟨rfl, rfl, rfl⟩
            exact Or.inl (by simp [z0])
      have hnot_mem : (Sum.inr (⟨0, Nat.succ_pos s⟩, false, z0) :
          Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) ∉
          Sum.inl '' (H.graph.neighborSet x₀ \ {y₀}) := by
        rintro ⟨_, _, h⟩; exact nomatch h
      rw [hset, Set.ncard_insert_of_notMem hnot_mem,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_sdiff_singleton_of_mem (show y₀ ∈ H.graph.neighborSet x₀ from hxy), H.regular x₀]
      omega
    · rcases eq_or_ne y₀ x with rfl | hy0
      · have hset : G.neighborSet (.inl y₀) =
            insert (.inr (⟨s, Nat.lt_succ_self s⟩, true, z0))
              (Sum.inl '' (H.graph.neighborSet y₀ \ {x₀})) := by
          ext (y | ⟨r, b, i⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_insert_iff,
              Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, reduceCtorEq, false_or,
              Sum.inl.injEq, exists_eq_right]
            constructor
            · rintro ⟨hadj, hnot⟩
              refine ⟨hadj, fun hx ↦ hnot (Or.inr ⟨trivial, hx⟩)⟩
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hxy.ne' h1) (fun ⟨_, h2⟩ ↦ hne h2)⟩
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_insert_iff,
              Set.mem_image, reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq,
              Prod.mk.injEq]
            constructor
            · rintro (⟨hxy', _⟩ | ⟨_, hrs, hb, hi0⟩)
              · exact absurd hxy' hxy.ne'
              · exact ⟨Fin.ext hrs, hb, Fin.ext hi0⟩
            · rintro ⟨rfl, rfl, rfl⟩
              exact Or.inr (by simp [z0])
        have hnot_mem : (Sum.inr (⟨s, Nat.lt_succ_self s⟩, true, z0) :
            Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) ∉
            Sum.inl '' (H.graph.neighborSet y₀ \ {x₀}) := by
          rintro ⟨_, _, h⟩; exact nomatch h
        rw [hset, Set.ncard_insert_of_notMem hnot_mem,
          Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_sdiff_singleton_of_mem (show x₀ ∈ H.graph.neighborSet y₀ from hxy.symm),
          H.regular y₀]
        omega
      · have hset : G.neighborSet (.inl x) = Sum.inl '' H.graph.neighborSet x := by
          ext (y | ⟨r, b, i⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_image,
              Sum.inl.injEq, exists_eq_right]
            exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hx0 h1.symm)
              (fun ⟨h1, _⟩ ↦ hy0 h1.symm)⟩⟩
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_image,
              reduceCtorEq, and_false, exists_false, iff_false]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hx0 h1.symm
            · exact hy0 h1.symm
        rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, H.regular x]
  | inr a =>
    rcases a with ⟨r, b, i⟩
    cases b with
    | false =>
      by_cases hi : i.1 = 0
      · let extNbr : Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) :=
          if hr : r.1 = 0 then .inl x₀ else .inr (⟨r.1 - 1, by omega⟩, true, z0)
        let f : Fin Δ → Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) := fun j ↦
          if j.1 = 0 then extNbr else .inr (r, true, j)
        have hfinj : Function.Injective f := by
          intro j₁ j₂ hEq
          dsimp only [f, extNbr] at hEq
          by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceIte] at hEq
            by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceDIte] at hEq; exact nomatch hEq
            · simp only [hr, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
              have hv := congrArg Fin.val hEq.1; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceIte] at hEq
            by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceDIte] at hEq; exact nomatch hEq
            · simp only [hr, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
              have hv := congrArg Fin.val hEq.1; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
            exact hEq.2.2
        have hset : G.neighborSet (.inr (r, false, i)) = Set.range f := by
          ext (y | ⟨r', b', j'⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              extNbr]
            constructor
            · rintro (⟨rfl, hr0, _, _⟩ | ⟨_, _, hb, _⟩)
              · refine ⟨z0, ?_⟩; simp [z0, hr0]
              · exact Bool.noConfusion hb
            · rintro ⟨j, hj⟩
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceIte] at hj
                by_cases hr0 : r.1 = 0
                · simp only [hr0, ↓reduceDIte, Sum.inl.injEq] at hj
                  exact Or.inl (by simp [hj, hr0, hi])
                · simp only [hr0, ↓reduceDIte] at hj; exact nomatch hj
              · simp only [hj0, ↓reduceIte] at hj; exact nomatch hj
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              extNbr]
            constructor
            · rintro (⟨hr, hb, h0⟩ | ⟨hb, _⟩ | ⟨_, hb, _, hj0, hrr⟩)
              · have hb' : b' = true := by cases b' <;> simp_all
                have hj0' : j'.1 ≠ 0 := fun h ↦ h0 ⟨hi, h⟩
                refine ⟨j', ?_⟩; simp [hj0', hr, hb']
              · exact Bool.noConfusion hb
              · have hr0 : r.1 ≠ 0 := by omega
                refine ⟨z0, ?_⟩
                simp only [z0, ↓reduceIte, hr0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
                exact ⟨Fin.ext (by dsimp only; omega), hb.symm, Fin.ext hj0.symm⟩
            · rintro ⟨j, hj⟩
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceIte] at hj
                by_cases hr0 : r.1 = 0
                · simp only [hr0, ↓reduceDIte] at hj; exact nomatch hj
                · simp only [hr0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hj
                  rcases hj with ⟨rfl, rfl, rfl⟩
                  exact Or.inr (Or.inr (by simp [hi, z0]; omega))
              · simp only [hj0, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hj
                rcases hj with ⟨rfl, rfl, rfl⟩
                exact Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨_, h⟩ ↦ hj0 h⟩
        rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
      · let f : Fin Δ → Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) := fun j ↦ .inr (r, true, j)
        have hfinj : Function.Injective f := fun j₁ j₂ h ↦
          congrArg (fun x ↦ x.2.2) (Sum.inr.inj h)
        have hset : G.neighborSet (.inr (r, false, i)) = Set.range f := by
          ext (y | ⟨r', b', j'⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              reduceCtorEq, exists_false, iff_false]
            rintro (⟨_, _, _, hi0⟩ | ⟨_, _, _, hi0⟩) <;> exact hi hi0
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f]
            constructor
            · rintro (⟨hr, hb, _⟩ | ⟨hb, _⟩ | ⟨_, _, hi0, _⟩)
              · have hb' : b' = true := by cases b' <;> simp_all
                exact ⟨j', by simp [hr, hb']⟩
              · exact Bool.noConfusion hb
              · exact absurd hi0 hi
            · rintro ⟨j, hj⟩
              cases hj
              exact Or.inl ⟨rfl, Bool.false_ne_true, fun ⟨h, _⟩ ↦ hi h⟩
        rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    | true =>
      by_cases hi : i.1 = 0
      · let extNbr : Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) :=
          if hr : r.1 = s then .inl y₀ else .inr (⟨r.1 + 1, by omega⟩, false, z0)
        let f : Fin Δ → Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) := fun j ↦
          if j.1 = 0 then extNbr else .inr (r, false, j)
        have hfinj : Function.Injective f := by
          intro j₁ j₂ hEq
          dsimp only [f, extNbr] at hEq
          by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceIte] at hEq
            by_cases hr : r.1 = s
            · simp only [hr, ↓reduceDIte] at hEq; exact nomatch hEq
            · simp only [hr, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
              have hv := congrArg Fin.val hEq.1; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceIte] at hEq
            by_cases hr : r.1 = s
            · simp only [hr, ↓reduceDIte] at hEq; exact nomatch hEq
            · simp only [hr, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
              have hv := congrArg Fin.val hEq.1; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hEq
            exact hEq.2.2
        have hset : G.neighborSet (.inr (r, true, i)) = Set.range f := by
          ext (y | ⟨r', b', j'⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              extNbr]
            constructor
            · rintro (⟨_, _, hb, _⟩ | ⟨rfl, hrs, _, _⟩)
              · exact Bool.noConfusion hb
              · refine ⟨z0, ?_⟩; simp [z0, hrs]
            · rintro ⟨j, hj⟩
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceIte] at hj
                by_cases hrs : r.1 = s
                · simp only [hrs, ↓reduceDIte, Sum.inl.injEq] at hj
                  exact Or.inr (by simp [hj, hrs, hi])
                · simp only [hrs, ↓reduceDIte] at hj; exact nomatch hj
              · simp only [hj0, ↓reduceIte] at hj; exact nomatch hj
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              extNbr]
            constructor
            · rintro (⟨hr, hb, h0⟩ | ⟨_, hb, _, hj0, hrr⟩ | ⟨hb, _⟩)
              · have hb' : b' = false := by cases b' <;> simp_all
                have hj0' : j'.1 ≠ 0 := fun h ↦ h0 ⟨hi, h⟩
                refine ⟨j', ?_⟩; simp [hj0', hr, hb']
              · have hrs : r.1 ≠ s := by omega
                refine ⟨z0, ?_⟩
                simp only [z0, ↓reduceIte, hrs, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
                exact ⟨Fin.ext (by dsimp only; omega), hb.symm, Fin.ext hj0.symm⟩
              · exact Bool.noConfusion hb
            · rintro ⟨j, hj⟩
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceIte] at hj
                by_cases hrs : r.1 = s
                · simp only [hrs, ↓reduceDIte] at hj; exact nomatch hj
                · simp only [hrs, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hj
                  rcases hj with ⟨rfl, rfl, rfl⟩
                  exact Or.inr (Or.inl (by simp [hi, z0]))
              · simp only [hj0, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hj
                rcases hj with ⟨rfl, rfl, rfl⟩
                exact Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨_, h⟩ ↦ hj0 h⟩
        rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
      · let f : Fin Δ → Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ) := fun j ↦ .inr (r, false, j)
        have hfinj : Function.Injective f := fun j₁ j₂ h ↦
          congrArg (fun x ↦ x.2.2) (Sum.inr.inj h)
        have hset : G.neighborSet (.inr (r, true, i)) = Set.range f := by
          ext (y | ⟨r', b', j'⟩)
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f,
              reduceCtorEq, exists_false, iff_false]
            rintro (⟨_, _, _, hi0⟩ | ⟨_, _, _, hi0⟩) <;> exact hi hi0
          · simp only [SimpleGraph.mem_neighborSet, G, spliceTwinChainGraph, Set.mem_range, f]
            constructor
            · rintro (⟨hr, hb, _⟩ | ⟨_, _, hi0, _⟩ | ⟨hb, _⟩)
              · have hb' : b' = false := by cases b' <;> simp_all
                exact ⟨j', by simp [hr, hb']⟩
              · exact absurd hi0 hi
              · exact Bool.noConfusion hb
            · rintro ⟨j, hj⟩
              cases hj
              exact Or.inl ⟨rfl, Bool.false_ne_true.symm, fun ⟨h, _⟩ ↦ hi h⟩
        rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]

/-- Connected `Δ`-regular graph on `Fin (m + 2 * Δ * (s + 1))` obtained by splicing `s + 1`
false-twin `K_{Δ, Δ} - e` gadgets into an edge of `H : ConnectedRegularGraph m Δ` (`Δ ≥ 3`). -/
noncomputable def spliceTwinChainConnectedRegular {m Δ : ℕ} (hΔ : 3 ≤ Δ)
    (H : ConnectedRegularGraph m Δ) {x₀ y₀ : Fin m} (hxy : H.graph.Adj x₀ y₀) (s : ℕ) :
    ConnectedRegularGraph (m + 2 * Δ * (s + 1)) Δ :=
  let e : (Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) ≃ Fin (m + 2 * Δ * (s + 1)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
  let G := (spliceTwinChainGraph Δ H.graph x₀ y₀ s).map e.toEmbedding
  let iso : spliceTwinChainGraph Δ H.graph x₀ y₀ s ≃g G := SimpleGraph.Iso.map e _
  { graph := G
    connected := iso.connected_iff.mp (spliceTwinChainGraph_connected hΔ H hxy s)
    regular := fun v ↦ by
      have hset : G.neighborSet v =
          iso '' (spliceTwinChainGraph Δ H.graph x₀ y₀ s).neighborSet (iso.symm v) := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        constructor
        · intro hadj
          refine ⟨iso.symm u, iso.map_rel_iff.mp (by simpa using hadj), iso.apply_symm_apply u⟩
        · rintro ⟨w, hw, rfl⟩
          have h := iso.map_rel_iff.mpr hw
          simpa using h
      rw [hset, Set.ncard_image_of_injective _ iso.injective]
      exact spliceTwinChainGraph_regular hΔ H hxy s (iso.symm v) }

theorem spliceTwinChainConnectedRegular_nonterminating {m Δ : ℕ} (hΔ : 3 ≤ Δ)
    (H : ConnectedRegularGraph m Δ) {x₀ y₀ : Fin m} (hxy : H.graph.Adj x₀ y₀) (s : ℕ) :
    ∀ S : Fin s → Fin (m + 2 * Δ * (s + 1)),
      Δ * (m + 2 * Δ * (s + 1)) / 2 <
        (candidateEdges (spliceTwinChainConnectedRegular hΔ H hxy s).graph S).card := by
  let e : (Fin m ⊕ (Fin (s + 1) × Bool × Fin Δ)) ≃ Fin (m + 2 * Δ * (s + 1)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
  let G := spliceTwinChainConnectedRegular hΔ H hxy s
  let iso : spliceTwinChainGraph Δ H.graph x₀ y₀ s ≃g G.graph := SimpleGraph.Iso.map e _
  let z1 : Fin Δ := ⟨1, by omega⟩
  let z2 : Fin Δ := ⟨2, by omega⟩
  let f : Fin (s + 1) → Fin (m + 2 * Δ * (s + 1)) × Fin (m + 2 * Δ * (s + 1)) :=
    fun r ↦ (iso (.inr (r, false, z1)), iso (.inr (r, false, z2)))
  have htwin : ∀ r : Fin (s + 1), IsFalseTwin G.graph (f r).1 (f r).2 := by
    intro r
    refine ⟨fun h ↦ by
      have h' := Sum.inr.inj (iso.injective h)
      have hv := congrArg (fun x : Fin (s + 1) × Bool × Fin Δ ↦ x.2.2.1) h'
      simp [z1, z2] at hv, ?_, ?_⟩
    · intro hadj
      have h' := iso.map_rel_iff.mp hadj
      rcases h' with ⟨_, hne, _⟩ | ⟨hb, _⟩ | ⟨_, hb, _⟩
      · exact hne rfl
      · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
    · intro z
      have hz : z = iso (iso.symm z) := (iso.apply_symm_apply z).symm
      rw [hz, iso.map_rel_iff, iso.map_rel_iff]
      rcases iso.symm z with y | ⟨r', b', j'⟩
      · constructor <;> (rintro (⟨_, _, _, h0⟩ | ⟨_, _, _, h0⟩) <;> simp [z1, z2] at h0)
      · constructor <;> rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩)
        · exact Or.inl ⟨h1, h2, fun ⟨_, h⟩ ↦ by simp [z2] at h⟩
        · simp [z1] at h4
        · exact Bool.noConfusion h2
        · exact Or.inl ⟨h1, h2, fun ⟨_, h⟩ ↦ by simp [z1] at h⟩
        · simp [z2] at h4
        · exact Bool.noConfusion h2
  have hdisj : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ →
      (f r₁).1 ≠ (f r₂).1 ∧ (f r₁).1 ≠ (f r₂).2 ∧
      (f r₁).2 ≠ (f r₂).1 ∧ (f r₁).2 ≠ (f r₂).2 := by
    intro r₁ r₂ hne
    refine ⟨fun h ↦ hne (congrArg Prod.fst (Sum.inr.inj (iso.injective h))),
      fun h ↦ hne (congrArg Prod.fst (Sum.inr.inj (iso.injective h))),
      fun h ↦ hne (congrArg Prod.fst (Sum.inr.inj (iso.injective h))),
      fun h ↦ hne (congrArg Prod.fst (Sum.inr.inj (iso.injective h)))⟩
  exact fun S ↦ card_candidateEdges_gt_of_falseTwinPairs G f htwin hdisj S

private theorem exists_nonterminating_of_splice {m n Δ s : ℕ} (hΔ : 3 ≤ Δ)
    (H : ConnectedRegularGraph m Δ) {x₀ y₀ : Fin m} (hxy : H.graph.Adj x₀ y₀)
    (heq : m + 2 * Δ * (s + 1) = n) :
    ∃ G : ConnectedRegularGraph n Δ,
      ∀ S : Fin s → Fin n, Δ * n / 2 < (candidateEdges G.graph S).card := by
  subst heq
  exact ⟨spliceTwinChainConnectedRegular hΔ H hxy s,
    spliceTwinChainConnectedRegular_nonterminating hΔ H hxy s⟩

/-- **Asymptotic public disproof of the unconditional expectation in `\label{lem:variant}`**:
for every `Δ ≥ 3` and *every* sufficiently large `n` with `Even (Δ * n)`, the literal
`SIMPLE-MODIFIED` (`s = ⌊(log₂ n)^2⌋`) has unconditional expected iteration count equal to `⊤`. -/
theorem simpleModified_unconditional_expected_iters_paper_eq_top {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        simpleModifiedExpectedIters n Δ (paperSampleSize n) = ⊤ := by
  classical
  obtain ⟨N₀, hne_ge⟩ := nonempty_connectedRegular_of_ge hΔ
  have hlogsq_o : Tendsto (fun n : ℕ ↦ (log2 (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hscaled : Tendsto (fun n : ℕ ↦ ((Real.log 2)⁻¹ ^ 2) *
        ((Real.log (n : ℝ)) ^ 2 / (1 * (n : ℝ) + 0))) atTop (𝓝 (((Real.log 2)⁻¹ ^ 2) * 0)) :=
      Tendsto.const_mul _ (hbase.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [log2_eq_div_log, div_pow, one_mul, add_zero, div_eq_mul_inv (Real.log (n : ℝ) ^ 2), inv_pow]
    ring
  have hsmall := hlogsq_o.eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * (Δ : ℝ)) by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (max (2 * N₀ + 4 * Δ + 2) 4)] with n hrat hn heven _ _
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hsz_le : 2 * Δ * (paperSampleSize n + 1) ≤ n - N₀ := by
    have h1 : (log2 (n : ℝ)) ^ 2 ≤ (n : ℝ) / (4 * (Δ : ℝ)) := by
      have h := (div_le_iff₀ hn_pos).mp hrat
      rw [one_div_mul_eq_div] at h
      exact h
    have h2 : 2 * (Δ : ℝ) * (paperSampleSize n : ℝ) ≤ (n : ℝ) / 2 := by
      have hfl := paperSampleSize_le_log2_sq n
      have h3 : (2 * (Δ : ℝ)) * (log2 (n : ℝ)) ^ 2 ≤ (2 * (Δ : ℝ)) * ((n : ℝ) / (4 * (Δ : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : (2 * (Δ : ℝ)) * ((n : ℝ) / (4 * (Δ : ℝ))) = (n : ℝ) / 2 := by
        field_simp [hΔ_pos.ne']; ring
      nlinarith
    have hnat : 2 * Δ * paperSampleSize n ≤ n / 2 := by
      have h4R : ((2 * (2 * Δ * paperSampleSize n) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith
      have h4 : 2 * (2 * Δ * paperSampleSize n) ≤ n := by exact_mod_cast h4R
      omega
    have hn_big : 2 * N₀ + 4 * Δ + 2 ≤ n := le_trans (le_max_left _ _) hn
    have hexp : 2 * Δ * (paperSampleSize n + 1) = 2 * Δ * paperSampleSize n + 2 * Δ := by ring
    omega
  set s := paperSampleSize n
  set m := n - 2 * Δ * (s + 1)
  have hm_ge : N₀ ≤ m := by omega
  have hm_add : m + 2 * Δ * (s + 1) = n := by omega
  have hm_even : Even (Δ * m) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - Δ * (Δ * (s + 1)), ?_⟩
    have h1 : Δ * m + Δ * (2 * Δ * (s + 1)) = Δ * n := by
      rw [← Nat.mul_add, hm_add]
    have h2 : Δ * (2 * Δ * (s + 1)) = 2 * (Δ * (Δ * (s + 1))) := by ring
    omega
  obtain ⟨H⟩ := hne_ge hm_ge hm_even
  have hm_pos : 0 < m := by
    obtain ⟨x⟩ := H.connected.nonempty
    exact Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0] at x; exact x.elim0)
  let x₀ : Fin m := ⟨0, hm_pos⟩
  have hdeg : (H.graph.neighborSet x₀).ncard = Δ := H.regular x₀
  have hne_nbr : (H.graph.neighborSet x₀).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨y₀, hy₀⟩ := hne_nbr
  have hxy : H.graph.Adj x₀ y₀ := hy₀
  obtain ⟨Gstar, hgt⟩ := exists_nonterminating_of_splice hΔ H hxy hm_add
  have hp0 : singleIterSuccessProb Gstar s = 0 := by
    unfold singleIterSuccessProb
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hemp : (Finset.univ.filter fun S : Fin s → Fin n ↦
        S ∈ {S | (candidateEdges Gstar.graph S).card = Δ * n / 2}) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ hEq
      exact (hgt S).ne' hEq
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  exact simpleModifiedExpectedIters_eq_top_of_prob_zero Gstar hp0

end FalseTwinCounterexample

/-! ### Sharp Repairs of Lemma 7 -/

section SimpleModifiedRepairs

/-- **Sharp repair 1 of `\label{lem:variant}` (`Δ = 2`)**: for connected `2`-regular graphs,
`SIMPLE-MODIFIED` terminates in `1 + o(1)` expected iterations unconditionally. -/
theorem simpleModified_twoRegular_expected_iters {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [Nonempty (ConnectedRegularGraph n 2)] [Nonempty (Fin n)],
      simpleModifiedExpectedIters n 2 (paperSampleSize n) ≤ ENNReal.ofReal (1 + ε) := by
  classical
  have hgt4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (paperSampleSize n : ℝ) / log2 (n : ℝ) :=
    (isOmegaLog_iff.mp isOmegaLog_paperSampleSize).eventually (eventually_gt_atTop 4)
  have h1_pos : (0 : ℝ) < ε / (2 * (1 + ε)) := by positivity
  have h2n_tend : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
    refine h.congr fun n ↦ ?_
    simp [one_div]
  filter_upwards [hgt4, eventually_ge_atTop (16 : ℕ),
      tendsto_log2_nat.eventually (eventually_gt_atTop (0 : ℝ)),
      h2n_tend.eventually (eventually_le_nhds h1_pos)] with n h4 hn16 hlog h2n _ _
  have hs_pos : 1 ≤ paperSampleSize n := by
    have hlt : 4 * log2 (n : ℝ) < (paperSampleSize n : ℝ) := (lt_div_iff₀ hlog).mp h4
    by_contra h0
    have hs0 : paperSampleSize n = 0 := by omega
    rw [hs0, Nat.cast_zero] at hlt
    linarith
  have hgraph : ∀ G : ConnectedRegularGraph n 2,
      simpleModifiedExpectedItersForGraph G (paperSampleSize n) ≤ ENNReal.ofReal (1 + ε) := by
    intro G
    have hB0 : badPairs G.graph (paperSampleSize n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ v w =>
        rw [mem_badPairs_mk, Fintype.card_fin] at he
        have hdist : 2 ≤ G.graph.dist v w := by
          rw [← (G.connected v w).coe_dist_eq_edist] at he
          exact_mod_cast he.2.1
        have hD_ge := card_distinguishers_twoRegular_ge (by omega) G hdist
        have hD_geR : (n : ℝ) - 4 ≤ ((distinguishers G.graph v w).card : ℝ) := by
          have : ((n - 4 : ℕ) : ℝ) ≤ ((distinguishers G.graph v w).card : ℝ) := by
            exact_mod_cast hD_ge
          rw [Nat.cast_sub (by omega)] at this
          simpa using this
        have hsR : (0 : ℝ) < (paperSampleSize n : ℝ) := by positivity
        have hthresh : 3 * (n : ℝ) * log2 (n : ℝ) / (paperSampleSize n : ℝ) < (n : ℝ) - 4 := by
          rw [div_lt_iff₀ hsR]
          have h4' : 4 * log2 (n : ℝ) < (paperSampleSize n : ℝ) := (lt_div_iff₀ hlog).mp h4
          have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
          have h34 : 3 * (n : ℝ) ≤ 4 * ((n : ℝ) - 4) := by linarith
          nlinarith
        linarith [he.2.2]
    have hexp := expect_candidateEdges_sdiff_le G.graph G.connected hs_pos
    rw [Fintype.card_fin, hB0, Finset.card_empty, Nat.cast_zero, zero_add] at hexp
    have hexp' := hexp.trans (choose_two_mul_exp_neg_three_log2_le (by omega))
    have hfail : 1 - singleIterSuccessProb G (paperSampleSize n) ≤ 1 / (2 * (n : ℝ)) := by
      have hcompl : 1 - singleIterSuccessProb G (paperSampleSize n) =
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (paperSampleSize n) → Fin n)).toOuterMeasure
            {S | ¬ (candidateEdges G.graph S).card = 2 * n / 2}).toReal := by
        unfold singleIterSuccessProb
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
          Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
        have hdisj : Disjoint
            (Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | (candidateEdges G.graph S).card = 2 * n / 2})
            (Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | ¬ (candidateEdges G.graph S).card = 2 * n / 2}) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion :
            (Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | (candidateEdges G.graph S).card = 2 * n / 2}) ∪
            (Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | ¬ (candidateEdges G.graph S).card = 2 * n / 2}) = Finset.univ := by
          ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq, iff_true]; exact em _
        have hadd : ((Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | (candidateEdges G.graph S).card = 2 * n / 2}).card : ℝ) +
            ((Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
              S ∈ {S | ¬ (candidateEdges G.graph S).card = 2 * n / 2}).card : ℝ) =
            (Fintype.card (Fin (paperSampleSize n) → Fin n) : ℝ) := by
          have := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ] at this
          exact_mod_cast this.symm
        have hpos : (Fintype.card (Fin (paperSampleSize n) → Fin n) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [sub_eq_iff_eq_add, ← add_div, add_comm, hadd, div_self hpos]
      rw [hcompl]
      have hmarkov : ((Cslib.Probability.PMF.uniformOfFintype
          (Fin (paperSampleSize n) → Fin n)).toOuterMeasure
            {S | ¬ (candidateEdges G.graph S).card = 2 * n / 2}).toReal ≤
          ∑ S : Fin (paperSampleSize n) → Fin n,
            (Cslib.Probability.PMF.uniformOfFintype (Fin (paperSampleSize n) → Fin n) S).toReal *
              ((candidateEdges G.graph S \ G.graph.edgeFinset).card : ℝ) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← Finset.mul_sum, Set.mem_ofPred_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ((Finset.univ.filter fun S : Fin (paperSampleSize n) → Fin n ↦
            ¬ (candidateEdges G.graph S).card = 2 * n / 2).card : ℝ) =
            ∑ S : Fin (paperSampleSize n) → Fin n,
              if ¬ (candidateEdges G.graph S).card = 2 * n / 2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
        rw [h1]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hcard : (candidateEdges G.graph S).card = 2 * n / 2
        · simp only [hcard, not_true_eq_false, ↓reduceIte]
          exact Nat.cast_nonneg _
        · simp only [hcard, not_false_eq_true, ↓reduceIte]
          have hpos1 : 1 ≤ (candidateEdges G.graph S \ G.graph.edgeFinset).card := by
            by_contra h0
            have hz : (candidateEdges G.graph S \ G.graph.edgeFinset).card = 0 := by omega
            have hsub : candidateEdges G.graph S ⊆ G.graph.edgeFinset :=
              Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
            have heq := Finset.Subset.antisymm hsub (edgeFinset_subset_candidateEdges G.graph S)
            exact hcard ((candidateEdges_eq_edgeFinset_iff_card_eq G S).mp heq)
          exact_mod_cast hpos1
      exact hmarkov.trans hexp'
    have hinv_le : (1 + ε)⁻¹ ≤ singleIterSuccessProb G (paperSampleSize n) := by
      have hlt : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
        field_simp [(by linarith : (0 : ℝ) < 1 + ε).ne']; ring
      have hhalf : ε / (2 * (1 + ε)) ≤ ε / (1 + ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hp_pos : 0 < singleIterSuccessProb G (paperSampleSize n) :=
      lt_of_lt_of_le (by positivity) hinv_le
    rw [simpleModifiedExpectedItersForGraph_eq_inv]
    calc (ENNReal.ofReal (singleIterSuccessProb G (paperSampleSize n)))⁻¹
        ≤ (ENNReal.ofReal ((1 + ε)⁻¹))⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hinv_le)
      _ = ENNReal.ofReal (1 + ε) := by
          rw [ENNReal.ofReal_inv_of_pos (by linarith), inv_inv]
  unfold simpleModifiedExpectedIters
  calc ∑ G : ConnectedRegularGraph n 2,
        Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n 2) G *
          simpleModifiedExpectedItersForGraph G (paperSampleSize n)
      ≤ ∑ G : ConnectedRegularGraph n 2,
          Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n 2) G *
            ENNReal.ofReal (1 + ε) :=
        Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hgraph G) bot_le
    _ = (∑ G : ConnectedRegularGraph n 2,
          Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n 2) G) *
          ENNReal.ofReal (1 + ε) := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (1 + ε) := by
        have hsum1 : ∑ G : ConnectedRegularGraph n 2,
            Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n 2) G = 1 := by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)]
        rw [hsum1, one_mul]

/-- The high-probability good-graph event on which `SIMPLE-MODIFIED` terminates with probability at
least `1 - δ` per iteration. -/
def GoodSimpleModifiedGraph (n Δ s : ℕ) [Nonempty (Fin n)] (δ : ℝ) :
    Set (ConnectedRegularGraph n Δ) :=
  {G | 1 - δ ≤ singleIterSuccessProb G s}

/-- **Sharp repair 2 of `\label{lem:variant}` (all `Δ ≥ 2`)**: for every `Δ ≥ 2` and `ε > 0`,
there is a high-probability graph event `Good` of probability at least `1 - ε` on which every
graph `G ∈ Good` has expected iteration count `simpleModifiedExpectedItersForGraph G s ≤ 1 + ε`
(so the conditional expected number of iterations given `G ∈ Good` is `1 + o(1)`). -/
theorem simpleModified_highProb_expected_iters {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        let δ : ℝ := min (ε / 2) (ε / (1 + ε))
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
            (ConnectedRegularGraph n Δ)).toOuterMeasure
              (GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ)).toReal ∧
        ∀ G ∈ GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ,
          simpleModifiedExpectedItersForGraph G (paperSampleSize n) ≤ ENNReal.ofReal (1 + ε) := by
  classical
  let δ : ℝ := min (ε / 2) (ε / (1 + ε))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_eps : δ ≤ ε / (1 + ε) := min_le_right _ _
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ_le_eps ((div_lt_one (by linarith)).mpr (by linarith))
  have hsing := lemma_single_iteration hΔ (ε := ε * δ) (mul_pos hε hδ_pos)
  filter_upwards [hsing] with n hn heven _ _
  dsimp only
  refine ⟨?_, ?_⟩
  · have hjoint : ∑ G : ConnectedRegularGraph n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
          (1 - singleIterSuccessProb G (paperSampleSize n)) ≤ ε * δ := by
      have h1 : 1 - ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal ≤ ε * δ := by
        linarith [hn heven]
      have heq : ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal =
          ∑ G : ConnectedRegularGraph n Δ,
            (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
              singleIterSuccessProb G (paperSampleSize n) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
        have hnum : ((Finset.univ.filter fun p : ConnectedRegularGraph n Δ ×
            (Fin (paperSampleSize n) → Fin n) ↦
            p ∈ {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).card : ℝ) =
            ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
              if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole, Set.mem_ofPred_eq]
        rw [hnum]
        have hrew := expect_prod_uniform'
          (α := ConnectedRegularGraph n Δ) (β := Fin (paperSampleSize n) → Fin n)
          (fun G S ↦ if (candidateEdges G.graph S).card = Δ * n / 2 then (1 : ℝ) else 0)
        calc (Fintype.card (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n)) : ℝ)⁻¹ *
              ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
                (if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (1 : ℝ) else 0)
            = ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
                (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
                  (if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (1 : ℝ) else 0) := by
              simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
                ENNReal.toReal_natCast, ← Finset.mul_sum]
          _ = ∑ G : ConnectedRegularGraph n Δ,
                (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
                  ∑ S : Fin (paperSampleSize n) → Fin n,
                    (Cslib.Probability.PMF.uniformOfFintype
                      (Fin (paperSampleSize n) → Fin n) S).toReal *
                      (if (candidateEdges G.graph S).card = Δ * n / 2 then (1 : ℝ) else 0) := hrew
          _ = ∑ G : ConnectedRegularGraph n Δ,
                (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
                  singleIterSuccessProb G (paperSampleSize n) := by
              refine Finset.sum_congr rfl fun G _ ↦ congrArg _ ?_
              unfold singleIterSuccessProb
              rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
              simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
                ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_boole, Set.mem_ofPred_eq]
      have hsub : 1 - ∑ G : ConnectedRegularGraph n Δ,
          (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
            singleIterSuccessProb G (paperSampleSize n) =
          ∑ G : ConnectedRegularGraph n Δ,
            (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
              (1 - singleIterSuccessProb G (paperSampleSize n)) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_uniform_toReal]
      rw [← hsub, ← heq]
      exact h1
    have hmarkov : δ * ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ)).toOuterMeasure
          {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).toReal ≤ ε * δ := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
      have hLHS : δ * ((Fintype.card (ConnectedRegularGraph n Δ) : ℝ)⁻¹ *
          ((Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).card : ℝ)) =
          ∑ G : ConnectedRegularGraph n Δ,
            (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
              (if ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n) then δ else 0) := by
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, Set.mem_ofPred_eq]
        ring
      rw [hLHS]
      refine (Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
        hjoint
      by_cases hgood : 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)
      · simp only [hgood, not_true_eq_false, ↓reduceIte]
        linarith [singleIterSuccessProb_le_one G (paperSampleSize n)]
      · simp only [hgood, not_false_eq_true, ↓reduceIte]
        linarith
    have hbad_le : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ)).toOuterMeasure
          {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).toReal ≤ ε := by
      have : δ * ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ)).toOuterMeasure
            {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).toReal ≤ δ * ε := by
        linarith
      exact le_of_mul_le_mul_left this hδ_pos
    have hcompl : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ)).toOuterMeasure
          (GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ)).toReal =
        1 - ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ)).toOuterMeasure
            {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hdisj : Disjoint
          (Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ)
          (Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion :
          (Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ) ∪
          (Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}) = Finset.univ := by
        ext G
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, iff_true]
        by_cases h : 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)
        · exact Or.inl h
        · exact Or.inr h
      have hadd : ((Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ GoodSimpleModifiedGraph n Δ (paperSampleSize n) δ).card : ℝ) +
          ((Finset.univ.filter fun G : ConnectedRegularGraph n Δ ↦
            G ∈ {G | ¬ 1 - δ ≤ singleIterSuccessProb G (paperSampleSize n)}).card : ℝ) =
          (Fintype.card (ConnectedRegularGraph n Δ) : ℝ) := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at this
        exact_mod_cast this.symm
      have hpos : (Fintype.card (ConnectedRegularGraph n Δ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [eq_sub_iff_add_eq, ← add_div, hadd, div_self hpos]
    rw [hcompl]
    linarith
  · intro G hG
    have hinv_le : (1 + ε)⁻¹ ≤ singleIterSuccessProb G (paperSampleSize n) := by
      have h1 : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by
        field_simp [(by linarith : (0 : ℝ) < 1 + ε).ne']; ring
      have h2 : 1 - ε / (1 + ε) ≤ 1 - δ := by linarith
      exact (h1 ▸ h2).trans hG
    rw [simpleModifiedExpectedItersForGraph_eq_inv]
    calc (ENNReal.ofReal (singleIterSuccessProb G (paperSampleSize n)))⁻¹
        ≤ (ENNReal.ofReal ((1 + ε)⁻¹))⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hinv_le)
      _ = ENNReal.ofReal (1 + ε) := by
          rw [ENNReal.ofReal_inv_of_pos (by linarith), inv_inv]

end SimpleModifiedRepairs

end Papers.arxiv_2112_04549
