module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2105_00880.AntDefs

/-!
# Stopping Digraph $D_\tau$, Almost-Sure Finiteness of $\tau_\rho$, and Flow Properties

This module formalizes Lemma 5.1, Remark 5.2,
and Section 5.1 of Dirk Erhard and Guilherme Reis, *Stochastic
processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI
`10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.HasAntFlowInvariant`: vertex-flow conservation invariant
  $F(v) = \sum_{i=1}^N (\mathbf{1}_{\{x_0(i) = v\}} - \mathbf{1}_{\{x(i) = v\}})$ together with
  antisymmetry and graph support, preserved along every Ant RW jump and a.s. along `antLaw`.
- `Papers.arxiv_2105_00880.antStopDigraph_exists_adj`, `antStopDigraph_outDegree_ge_one`:
  every vertex $v \in V_\tau$ of the stopping digraph $D_\tau$ has
  $\deg^{\mathrm{out}}_{D_\tau}(v) \ge 1$.
- `Papers.arxiv_2105_00880.antStopDigraph_wcc_exists_directedCycle`: every weakly connected
  component of $D_\tau$ meeting $V_\tau$ contains a directed circuit of length at least `3`.
- `Papers.arxiv_2105_00880.antLaw_antTau_ne_top_eq_one`, `antLaw_antTauAfter_ne_top_eq_one`:
  almost-sure finiteness of $\tau$ and of $\tau_\rho$ for every a.s. finite stopping time $\rho$
  whenever $G$ is finite, connected, and contains at least one circuit.
- `antAuxLaw_stopDigraph_ae_alltimes`: Remark 5.2, showing that the auxiliary walk
  $\vec{Y}^\tau$ on $D_\tau$ remains
  inside $V_\tau$ and takes directed arc steps in $D_\tau$ at all times almost surely.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5 and Section 5.1.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Section 5.1: Flow-Conservation Invariant and Path-Support Preservation -/

section FlowInvariant

variable {V : Type*}

/-- Flow-conservation invariant for a multi-particle Ant RW state `(x, c)` relative to an initial
configuration `x₀`: `c` is antisymmetric, supported on edges of `G`, and satisfies
$F(v) = \sum_{i=1}^N (\mathbf{1}_{\{x_0(i) = v\}} - \mathbf{1}_{\{x(i) = v\}})$ at every vertex
`v` (`ER_Polynomial_Reinforcement_RW-R2.tex`). -/
def HasAntFlowInvariant [Fintype V] (G : SimpleGraph V) (N : ℕ) (x₀ x : Fin N → V)
    (c : V → V → ℤ) : Prop :=
  IsAntisymmCross c ∧ IsSupportedOnGraph G c ∧
    ∀ v : V, antTotalFlow G c v = by
      classical
      exact ∑ i : Fin N, ((if x₀ i = v then (1 : ℤ) else 0) - (if x i = v then (1 : ℤ) else 0))

theorem hasAntFlowInvariant_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N : ℕ)
    (x₀ x : Fin N → V) (c : V → V → ℤ) :
    HasAntFlowInvariant G N x₀ x c ↔
      IsAntisymmCross c ∧ IsSupportedOnGraph G c ∧
        ∀ v : V, antTotalFlow G c v =
          ∑ i : Fin N, ((if x₀ i = v then (1 : ℤ) else 0) -
            (if x i = v then (1 : ℤ) else 0)) := by
  classical
  simp only [HasAntFlowInvariant]
  congr!

theorem hasAntFlowInvariant_init [Fintype V] (G : SimpleGraph V) (N : ℕ) (x₀ : Fin N → V) :
    HasAntFlowInvariant G N x₀ x₀ (fun _ _ ↦ 0) := by
  classical
  rw [hasAntFlowInvariant_def]
  refine ⟨isAntisymmCross_zero, isSupportedOnGraph_zero G, fun v ↦ ?_⟩
  simp [antTotalFlow_def]

theorem hasAntFlowInvariant_antInitState [Fintype V] (G : SimpleGraph V) (N : ℕ)
    (x₀ : Fin N → V) :
    HasAntFlowInvariant G N x₀ (antInitState x₀).1 (antInitState x₀).2 := by
  simpa [antInitState_def] using hasAntFlowInvariant_init G N x₀

/-- A single graph-valid Ant RW jump preserves `HasAntFlowInvariant`. -/
theorem HasAntFlowInvariant.step [Fintype V] {G : SimpleGraph V} {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (h : HasAntFlowInvariant G N x₀ x c)
    {j : Fin N} {u : V} (hadj : G.Adj (x j) u) :
    HasAntFlowInvariant G N x₀ (Function.update x j u) (antCrossUpdate c (x j) u) := by
  classical
  rw [hasAntFlowInvariant_def] at h ⊢
  refine ⟨h.1.antCrossUpdate (x j) u, h.2.1.antCrossUpdate hadj, fun v ↦ ?_⟩
  rw [antTotalFlow_antCrossUpdate G c hadj v, h.2.2 v]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest :
      (∑ i ∈ Finset.univ.erase j,
          ((if x₀ i = v then (1 : ℤ) else 0) - (if Function.update x j u i = v then 1 else 0))) =
        ∑ i ∈ Finset.univ.erase j,
          ((if x₀ i = v then (1 : ℤ) else 0) - (if x i = v then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  have hne : x j ≠ u := G.ne_of_adj hadj
  by_cases h1 : v = x j
  · subst h1
    simp [hne, hne.symm]; omega
  · by_cases h2 : v = u
    · subst h2
      simp [hne, hne.symm]; omega
    · have h1' : x j ≠ v := fun heq ↦ h1 heq.symm
      have h2' : u ≠ v := fun heq ↦ h2 heq.symm
      simp [h1, h2, h1', h2']

/-- Flow bounds derived from `HasAntFlowInvariant` (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1312--1315): $-N \le F(v) \le N$ and $F(v) \ge 0$ when $v \notin \mathrm{End}$. -/
theorem HasAntFlowInvariant.flow_bounds [Fintype V] {G : SimpleGraph V} {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (h : HasAntFlowInvariant G N x₀ x c) (v : V) :
    -(N : ℤ) ≤ antTotalFlow G c v ∧ antTotalFlow G c v ≤ N ∧
      (v ∉ antEndSet x → 0 ≤ antTotalFlow G c v) := by
  classical
  rw [hasAntFlowInvariant_def] at h
  rw [h.2.2 v]
  refine ⟨?_, ?_, fun hv ↦ ?_⟩
  · calc -(N : ℤ) = ∑ _i : Fin N, (-1 : ℤ) := by simp
      _ ≤ ∑ i : Fin N, ((if x₀ i = v then (1 : ℤ) else 0) - (if x i = v then 1 else 0)) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
  · calc ∑ i : Fin N, ((if x₀ i = v then (1 : ℤ) else 0) - (if x i = v then 1 else 0))
        ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ = N := by simp
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    have hne : x i ≠ v := fun heq ↦ hv (mem_antEndSet_iff.mpr ⟨i, heq⟩)
    simp only [hne, ↓reduceIte, sub_zero]
    split_ifs <;> omega

/-- Under `antLaw`, almost every path advances by a single graph-valid neighbor jump at every time
`n`. -/
theorem antLaw_ae_step [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, ∀ n : ℕ, ∃ (j : Fin N) (u : V),
      G.Adj ((ω n).1 j) u ∧
        ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u) := by
  classical
  rw [ae_all_iff]
  intro n
  let S : ((Fin N → V) × (V → V → ℤ)) → Set ((Fin N → V) × (V → V → ℤ)) := fun s ↦
    {s' | ∃ (j : Fin N) (u : V), G.Adj (s.1 j) u ∧
      s' = (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)}
  have hzero : ∀ s, antKernel G hdeg N W₁ W₂ hW₁ hW₂ s (S s)ᶜ = 0 := fun s ↦ by
    have hcnt : ((S s)ᶜ).Countable := Set.to_countable _
    rw [← Set.biUnion_of_singleton (S s)ᶜ, measure_biUnion_null_iff hcnt]
    intro s' hs'
    refine antKernel_apply_eq_zero G hdeg N W₁ W₂ hW₁ hW₂ fun j u hadj heq ↦ ?_
    exact hs' ⟨j, u, hadj, heq⟩
  rw [ae_iff]
  let E : Set (((Fin N → V) × (V → V → ℤ)) × ((Fin N → V) × (V → V → ℤ))) :=
    {p | p.2 ∉ S p.1}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hpre : {ω : ℕ → (Fin N → V) × (V → V → ℤ) |
      ¬ ∃ (j : Fin N) (u : V), G.Adj ((ω n).1 j) u ∧
        ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u)} =
      (fun ω ↦ (ω n, ω (n + 1))) ⁻¹' E := by
    ext ω; rfl
  have hmeas : Measurable (fun ω : ℕ → (Fin N → V) × (V → V → ℤ) ↦ (ω n, ω (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [hpre, ← Measure.map_apply hmeas hE, antLaw_def, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hE]
  simp only [Set.preimage_ofPred_eq, E]
  have hfun : (fun a ↦ antKernel G hdeg N W₁ W₂ hW₁ hW₂ a {b | b ∉ S a}) = fun _ ↦ 0 := by
    ext a; exact hzero a
  rw [hfun, lintegral_zero]

/-- Any state predicate preserved by single graph-valid Ant RW jumps holds at all times almost
surely along `antLaw`. -/
theorem antLaw_ae_forall_invariant [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (P : (Fin N → V) × (V → V → ℤ) → Prop)
    (hinit : P ξ)
    (hstep : ∀ s, P s → ∀ (j : Fin N) (u : V), G.Adj (s.1 j) u →
      P (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, ∀ n : ℕ, P (ω n) := by
  have h0 : ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, ω 0 = ξ := by
    rw [antLaw_def]
    exact markovChainLaw_dirac_ae_apply_zero _ ξ
  have hs := antLaw_ae_step G hdeg N W₁ W₂ hW₁ hW₂ ξ
  filter_upwards [h0, hs] with ω hω0 hωs n
  induction n with
  | zero => exact hω0 ▸ hinit
  | succ n ih =>
    rcases hωs n with ⟨j, u, hadj, heq⟩
    rw [heq]
    exact hstep (ω n) ih j u hadj

/-- Antisymmetry of the crossing field is preserved at all times almost surely under `antLaw`. -/
theorem antLaw_ae_isAntisymmCross [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (hanti : IsAntisymmCross ξ.2) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, ∀ n : ℕ, IsAntisymmCross (ω n).2 :=
  antLaw_ae_forall_invariant G hdeg N W₁ W₂ hW₁ hW₂ (fun s ↦ IsAntisymmCross s.2) hanti
    fun _ hs _ u _ ↦ IsAntisymmCross.antCrossUpdate hs _ u

/-- Flow conservation `HasAntFlowInvariant` holds at all times almost surely under `antLaw`. -/
theorem antLaw_ae_hasAntFlowInvariant [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {ξ : (Fin N → V) × (V → V → ℤ)}
    (hinv : HasAntFlowInvariant G N x₀ ξ.1 ξ.2) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ,
      ∀ n : ℕ, HasAntFlowInvariant G N x₀ (ω n).1 (ω n).2 := by
  exact antLaw_ae_forall_invariant G hdeg N W₁ W₂ hW₁ hW₂
    (fun s ↦ HasAntFlowInvariant G N x₀ s.1 s.2) hinv
    fun _ hs _ _ hadj ↦ HasAntFlowInvariant.step hs hadj

end FlowInvariant

/-! ### Section 5.1: Stopping Digraph Out-Degree and Directed Circuits (Lemma 5.1, Parts 2--3) -/

section StoppingDigraphStructure

variable {V : Type*}

/-- Part 2 of Lemma 5.1 (`\label{lem:taufinite}`, `ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1317--1325): every vertex `v ∈ antStopVerts G x c` has an outgoing arc in
`antStopDigraph G x c`. -/
theorem antStopDigraph_exists_adj [Fintype V] (G : SimpleGraph V) {N : ℕ} (x : Fin N → V)
    (c : V → V → ℤ) (hanti : IsAntisymmCross c) (hsupp : IsSupportedOnGraph G c)
    (hstop : antEndSet x ⊆ antStrongSet N c)
    (hflow : ∀ v : V, -(N : ℤ) ≤ antTotalFlow G c v ∧ (v ∉ antEndSet x → 0 ≤ antTotalFlow G c v))
    {v : V} (hv : v ∈ antStopVerts G x c) :
    ∃ w : V, (antStopDigraph G x c).Adj v w := by
  classical
  have hmem_of_pos : ∀ {w : V}, G.Adj v w → 0 < c v w → w ∈ antStopVerts G x c := by
    intro w hadj hpos
    rw [antStopVerts_eq_union]
    right
    refine ⟨v, hadj.symm, ?_⟩
    have := (isAntisymmCross_def c).mp hanti w v
    omega
  suffices ∃ w : V, G.Adj v w ∧ 0 < c v w by
    rcases this with ⟨w, hadj, hpos⟩
    exact ⟨w, (antStopDigraph_adj G x c v w).mpr ⟨hv, hmem_of_pos hadj hpos, hadj, hpos⟩⟩
  by_contra hno
  push Not at hno
  by_cases hve : v ∈ antEndSet x
  · have hsv : v ∈ antStrongSet N c := hstop hve
    rw [mem_antStrongSet_iff] at hsv
    obtain ⟨u, hu⟩ := hsv
    have hne0 : c v u ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hu
      omega
    have hadj : G.Adj v u := by
      by_contra hna
      exact hne0 ((isSupportedOnGraph_def G c).mp hsupp v u hna)
    have hle : c v u ≤ 0 := hno u hadj
    have hcu : c v u ≤ -((N + 1 : ℕ) : ℤ) := by
      have hneg := abs_of_nonpos hle
      omega
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    have hsum_le : antTotalFlow G c v ≤ c v u := by
      rw [antTotalFlow_def, ← Finset.add_sum_erase _ _ hu_mem]
      have hrest : ∑ w ∈ (G.neighborFinset v).erase u, c v w ≤ 0 :=
        Finset.sum_nonpos fun w hw ↦
          hno w ((G.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw))
      omega
    have hlb := (hflow v).1
    omega
  · rw [antStopVerts_def] at hv
    rcases hv with hve' | ⟨_, u, hadj, hne0⟩
    · exact hve hve'
    · have hle : c v u ≤ 0 := hno u hadj
      have hneg : c v u < 0 := by omega
      have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
      have hsum_lt : antTotalFlow G c v < 0 := by
        rw [antTotalFlow_def, ← Finset.add_sum_erase _ _ hu_mem]
        have hrest : ∑ w ∈ (G.neighborFinset v).erase u, c v w ≤ 0 :=
          Finset.sum_nonpos fun w hw ↦
            hno w ((G.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw))
        omega
      have hlb := (hflow v).2 hve
      omega

/-- Out-degree version of Lemma 5.1 Part 2: every `v ∈ V_\tau` has
$\deg^{\mathrm{out}}_{D_\tau}(v) \ge 1$. -/
theorem antStopDigraph_outDegree_ge_one [Fintype V] (G : SimpleGraph V) {N : ℕ} (x : Fin N → V)
    (c : V → V → ℤ) (hanti : IsAntisymmCross c) (hsupp : IsSupportedOnGraph G c)
    (hstop : antEndSet x ⊆ antStrongSet N c)
    (hflow : ∀ v : V, -(N : ℤ) ≤ antTotalFlow G c v ∧ (v ∉ antEndSet x → 0 ≤ antTotalFlow G c v))
    {v : V} (hv : v ∈ antStopVerts G x c) :
    1 ≤ (antStopDigraph G x c).outDegree v := by
  exact Nat.succ_le_of_lt <| Digraph.outDegree_pos_iff.mpr <|
    antStopDigraph_exists_adj G x c hanti hsupp hstop hflow hv

/-- Out-degree bound directly from `HasAntFlowInvariant` and `(x, c) ∈ antTauTarget V N`. -/
theorem antStopDigraph_outDegree_ge_one_of_invariant [Fintype V] (G : SimpleGraph V) {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) {v : V} (hv : v ∈ antStopVerts G x c) :
    1 ≤ (antStopDigraph G x c).outDegree v :=
  antStopDigraph_outDegree_ge_one G x c hinv.1 hinv.2.1 hstop
    (fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩) hv

/-- Helper: in any finite digraph, if every vertex in the weakly connected component of `v₀` has
an outgoing arc, then that component contains a directed simple cycle (of length `≥ 3` when `D` is
oriented). -/
private theorem exists_directedCycle_in_wcc [Finite V] (D : Digraph V) (hori : D.IsOriented)
    (v₀ : V) (hout : ∀ u : V, u ∈ (D.toWCC v₀).carrier → ∃ w : V, D.Adj u w) :
    ∃ C : List V, D.IsDirectedCycle C ∧ 3 ≤ C.length ∧
      ∀ u ∈ C, u ∈ (D.toWCC v₀).carrier := by
  classical
  let step : {u : V // u ∈ (D.toWCC v₀).carrier} → {u : V // u ∈ (D.toWCC v₀).carrier} :=
    fun u ↦
      let h := hout u.1 u.2
      ⟨Classical.choose h, Digraph.WCC.mem_carrier_of_adj_left u.2 (Classical.choose_spec h)⟩
  let seq : ℕ → {u : V // u ∈ (D.toWCC v₀).carrier} :=
    fun n ↦ step^[n] ⟨v₀, Digraph.WCC.mem_carrier_self D v₀⟩
  have hseq_adj : ∀ k : ℕ, D.Adj (seq k).1 (seq (k + 1)).1 := fun k ↦ by
    have hnext : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
    rw [hnext]
    exact Classical.choose_spec (hout _ (seq k).2)
  have hrep : ∃ b : ℕ, ∃ a < b, (seq a).1 = (seq b).1 := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k ↦ (seq k).1)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j, i, hlt, heq⟩
    · exact ⟨i, j, hgt, heq.symm⟩
  let b := Nat.find hrep
  obtain ⟨a, hab, hseq_eq⟩ := Nat.find_spec hrep
  let C : List V := (List.range (b - a)).map (fun k ↦ (seq (a + k)).1)
  have hlen_pos : 0 < b - a := Nat.sub_pos_of_lt hab
  have hne : C ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [C, List.length_map, List.length_range, List.length_nil] at this
    omega
  have hnodup : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [C, List.length_map, List.length_range] at hi hj
    simp only [C, List.getElem_map, List.getElem_range] at heq
    apply Fin.ext
    dsimp only
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact Nat.find_min hrep (show a + j < b by omega) ⟨a + i, by omega, heq⟩
    · exact Nat.find_min hrep (show a + i < b by omega) ⟨a + j, by omega, heq.symm⟩
  have hchain : C.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [C, List.length_map, List.length_range] at hi
    simp only [C, List.getElem_map, List.getElem_range]
    simpa [Nat.add_assoc] using hseq_adj (a + i)
  have hclose : D.Adj (C.getLast hne) (C.head hne) := by
    have hlast : C.getLast hne = (seq (b - 1)).1 := by
      rw [List.getLast_eq_getElem]
      simp only [C, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 2
      omega
    have hhead : C.head hne = (seq a).1 := by
      rw [List.head_eq_getElem_zero]
      simp [C]
    rw [hlast, hhead, hseq_eq]
    have hb : b - 1 + 1 = b := by omega
    simpa [hb] using hseq_adj (b - 1)
  have hcyc : D.IsDirectedCycle C := ⟨hne, hnodup, hchain, hclose⟩
  have hlen3 : 3 ≤ C.length := by
    by_contra hlt3
    have hle2 : C.length ≤ 2 := by omega
    have h1 : 1 ≤ C.length := List.length_pos_of_ne_nil hne
    have hlen_cases : C.length = 1 ∨ C.length = 2 := by omega
    rcases hlen_cases with hlen1 | hlen2
    · obtain ⟨u, hu_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hget : C.getLast hne = u := by simp [hu_eq]
      have hhd : C.head hne = u := by simp [hu_eq]
      rw [hget, hhd] at hclose
      exact (Digraph.isOriented_iff.mp hori) hclose hclose
    · obtain ⟨u, v, huv_eq⟩ := List.length_eq_two.mp hlen2
      have hchain' : [u, v].IsChain D.Adj := huv_eq ▸ hchain
      have huv : D.Adj u v := (List.isChain_cons_cons.mp hchain').1
      have hget : C.getLast hne = v := by simp [huv_eq]
      have hhd : C.head hne = u := by simp [huv_eq]
      rw [hget, hhd] at hclose
      exact (Digraph.isOriented_iff.mp hori) huv hclose
  refine ⟨C, hcyc, hlen3, fun u hu ↦ ?_⟩
  simp only [C, List.mem_map, List.mem_range] at hu
  rcases hu with ⟨k, _, rfl⟩
  exact (seq (a + k)).2

/-- Part 3 of Lemma 5.1 (`\label{lem:taufinite}`, `ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1328--1335): every weakly connected component of `antStopDigraph G x c` meeting
`antStopVerts G x c` contains a directed circuit of length at least `3`. -/
theorem antStopDigraph_wcc_exists_directedCycle [Fintype V] (G : SimpleGraph V) {N : ℕ}
    (x : Fin N → V) (c : V → V → ℤ) (hanti : IsAntisymmCross c) (hsupp : IsSupportedOnGraph G c)
    (hstop : antEndSet x ⊆ antStrongSet N c)
    (hflow : ∀ v : V, -(N : ℤ) ≤ antTotalFlow G c v ∧ (v ∉ antEndSet x → 0 ≤ antTotalFlow G c v))
    {v₀ : V} (hv₀ : v₀ ∈ antStopVerts G x c) :
    ∃ C : List V, (antStopDigraph G x c).IsDirectedCycle C ∧ 3 ≤ C.length ∧
      (∀ u ∈ C, u ∈ ((antStopDigraph G x c).toWCC v₀).carrier) ∧
      (∀ u ∈ C, u ∈ antStopVerts G x c) := by
  let D := antStopDigraph G x c
  have hwcc_sub : ∀ u : V, u ∈ (D.toWCC v₀).carrier → u ∈ antStopVerts G x c := by
    intro u hu
    rw [Digraph.WCC.mem_carrier, Digraph.toWCC_eq_iff_reachable] at hu
    obtain ⟨w⟩ := hu
    induction w with
    | nil => exact hv₀
    | @cons a b _ hadj _ ih =>
      rcases hadj with ⟨_, hsym⟩
      rcases hsym with h1 | h2
      · exact ((antStopDigraph_adj G x c a b).mp h1).1
      · exact ((antStopDigraph_adj G x c b a).mp h2).2.1
  obtain ⟨C, hcyc, hlen3, hmem⟩ := exists_directedCycle_in_wcc D
    (antStopDigraph_isOriented G x hanti) v₀
    (fun u hu ↦ antStopDigraph_exists_adj G x c hanti hsupp hstop hflow (hwcc_sub u hu))
  exact ⟨C, hcyc, hlen3, hmem, fun u hu ↦ hwcc_sub u (hmem u hu)⟩

/-- Directed-circuit corollary directly from `HasAntFlowInvariant`. -/
theorem antStopDigraph_wcc_exists_directedCycle_of_invariant [Fintype V] (G : SimpleGraph V)
    {N : ℕ} {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) {v₀ : V} (hv₀ : v₀ ∈ antStopVerts G x c) :
    ∃ C : List V, (antStopDigraph G x c).IsDirectedCycle C ∧ 3 ≤ C.length ∧
      (∀ u ∈ C, u ∈ ((antStopDigraph G x c).toWCC v₀).carrier) ∧
      (∀ u ∈ C, u ∈ antStopVerts G x c) :=
  antStopDigraph_wcc_exists_directedCycle G x c hinv.1 hinv.2.1 hstop
    (fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩) hv₀

end StoppingDigraphStructure

/-! ### Section 5.1: Uniform Hitting Bound and Almost-Sure Finiteness of $\tau$ and $\tau_\rho$ -/

section TauFinite

variable {V : Type*}

private noncomputable def antApplyMove {N : ℕ} (s : (Fin N → V) × (V → V → ℤ))
    (m : Fin N × V) : (Fin N → V) × (V → V → ℤ) :=
  (Function.update s.1 m.1 m.2, antCrossUpdate s.2 (s.1 m.1) m.2)

private noncomputable def antApplyMoves {N : ℕ} (s : (Fin N → V) × (V → V → ℤ)) :
    List (Fin N × V) → (Fin N → V) × (V → V → ℤ)
  | [] => s
  | m :: ms => antApplyMoves (antApplyMove s m) ms

private theorem antApplyMoves_nil {N : ℕ} (s : (Fin N → V) × (V → V → ℤ)) :
    antApplyMoves s [] = s := rfl

private theorem antApplyMoves_cons {N : ℕ} (s : (Fin N → V) × (V → V → ℤ)) (m : Fin N × V)
    (ms : List (Fin N × V)) :
    antApplyMoves s (m :: ms) = antApplyMoves (antApplyMove s m) ms := rfl

private theorem antApplyMoves_append {N : ℕ} (s : (Fin N → V) × (V → V → ℤ))
    (ms₁ ms₂ : List (Fin N × V)) :
    antApplyMoves s (ms₁ ++ ms₂) = antApplyMoves (antApplyMoves s ms₁) ms₂ := by
  induction ms₁ generalizing s with
  | nil => rfl
  | cons m ms ih => exact ih (antApplyMove s m)

private def ValidMoves {N : ℕ} (G : SimpleGraph V) :
    (Fin N → V) × (V → V → ℤ) → List (Fin N × V) → Prop
  | _, [] => True
  | s, m :: ms => G.Adj (s.1 m.1) m.2 ∧ ValidMoves G (antApplyMove s m) ms

private theorem ValidMoves.append {N : ℕ} {G : SimpleGraph V} {s : (Fin N → V) × (V → V → ℤ)}
    {ms₁ ms₂ : List (Fin N × V)} (h₁ : ValidMoves G s ms₁)
    (h₂ : ValidMoves G (antApplyMoves s ms₁) ms₂) :
    ValidMoves G s (ms₁ ++ ms₂) := by
  induction ms₁ generalizing s with
  | nil => exact h₂
  | cons m ms ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private def ValidBoundedMoves {N : ℕ} (G : SimpleGraph V) (B : ℕ) :
    (Fin N → V) × (V → V → ℤ) → List (Fin N × V) → Prop
  | _, [] => True
  | s, m :: ms =>
      G.Adj (s.1 m.1) m.2 ∧
      (∀ w : V, G.Adj (s.1 m.1) w → |s.2 (s.1 m.1) w| ≤ (B : ℤ)) ∧
      ValidBoundedMoves G B (antApplyMove s m) ms

private theorem ValidBoundedMoves.mono {N : ℕ} {G : SimpleGraph V} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {s : (Fin N → V) × (V → V → ℤ)} {ms : List (Fin N × V)}
    (h : ValidBoundedMoves G B₁ s ms) : ValidBoundedMoves G B₂ s ms := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    exact ⟨h.1, fun w hw ↦ (h.2.1 w hw).trans (Int.ofNat_le.mpr hB), ih h.2.2⟩

private theorem ValidBoundedMoves.append {N : ℕ} {G : SimpleGraph V} {B : ℕ}
    {s : (Fin N → V) × (V → V → ℤ)} {ms₁ ms₂ : List (Fin N × V)}
    (h₁ : ValidBoundedMoves G B s ms₁) (h₂ : ValidBoundedMoves G B (antApplyMoves s ms₁) ms₂) :
    ValidBoundedMoves G B s (ms₁ ++ ms₂) := by
  induction ms₁ generalizing s with
  | nil => exact h₂
  | cons m ms ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

private theorem antCrossUpdate_abs_le (c : V → V → ℤ) (a b u v : V) :
    |antCrossUpdate c a b u v| ≤ |c u v| + 1 := by
  classical
  rw [antCrossUpdate_def]
  split_ifs with h1 h2 h3
  · omega
  · have := abs_add_le (c u v) (1 : ℤ); norm_num at this; omega
  · have hsub : c u v - 1 = c u v + (-1 : ℤ) := sub_eq_add_neg _ _
    have hle := abs_add_le (c u v) (-1 : ℤ)
    norm_num at hle
    rw [hsub]
    omega
  · omega

private theorem validBoundedMoves_of_validMoves_of_bound {N : ℕ} {G : SimpleGraph V}
    {s : (Fin N → V) × (V → V → ℤ)} {ms : List (Fin N × V)} {K : ℕ}
    (hvalid : ValidMoves G s ms) (hbound : ∀ u v : V, |s.2 u v| ≤ (K : ℤ)) :
    ValidBoundedMoves G (K + ms.length) s ms := by
  induction ms generalizing s K with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨hvalid.1, fun w _ ↦ (hbound (s.1 m.1) w).trans (by omega), ?_⟩
    have hbound' : ∀ u v : V, |(antApplyMove s m).2 u v| ≤ ((K + 1 : ℕ) : ℤ) := fun u v ↦ by
      have h1 : |(antApplyMove s m).2 u v| ≤ |s.2 u v| + 1 :=
        antCrossUpdate_abs_le s.2 (s.1 m.1) m.2 u v
      have h2 := hbound u v
      omega
    have hrec := ih hvalid.2 hbound'
    have hlen : K + 1 + ms.length = K + (m :: ms).length := by simp; omega
    rwa [hlen] at hrec

private theorem antApplyMoves_isAntisymmCross {N : ℕ} {s : (Fin N → V) × (V → V → ℤ)}
    (hanti : IsAntisymmCross s.2) (ms : List (Fin N × V)) :
    IsAntisymmCross (antApplyMoves s ms).2 := by
  induction ms generalizing s with
  | nil => exact hanti
  | cons m ms ih => exact ih (hanti.antCrossUpdate (s.1 m.1) m.2)

private def walkMoves {N : ℕ} {G : SimpleGraph V} (j : Fin N) :
    ∀ {a b : V}, G.Walk a b → List (Fin N × V)
  | _, _, .nil => []
  | _, _, .cons (v := b') _ q => (j, b') :: walkMoves j q

private theorem walkMoves_length {N : ℕ} {G : SimpleGraph V} (j : Fin N)
    {a b : V} (p : G.Walk a b) : (walkMoves j p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [walkMoves, ih]

private theorem walkMoves_valid {N : ℕ} {G : SimpleGraph V} (j : Fin N)
    {a b : V} (p : G.Walk a b) {s : (Fin N → V) × (V → V → ℤ)} (hs : s.1 j = a) :
    ValidMoves G s (walkMoves j p) ∧
      (antApplyMoves s (walkMoves j p)).1 = Function.update s.1 j b := by
  induction p generalizing s with
  | nil =>
    refine ⟨trivial, ?_⟩
    change (antApplyMoves s []).1 = Function.update s.1 j _
    rw [antApplyMoves_nil, ← hs, Function.update_eq_self]
  | @cons x y z hadj q ih =>
    have hadj' : G.Adj (s.1 j) y := hs ▸ hadj
    have hstep := ih (s := antApplyMove s (j, y)) (by simp [antApplyMove])
    refine ⟨⟨hadj', hstep.1⟩, ?_⟩
    rw [walkMoves, antApplyMoves_cons, hstep.2]
    simp [antApplyMove]

private theorem walkMoves_cross_unchanged {N : ℕ} {G : SimpleGraph V} (j : Fin N)
    {a b : V} (p : G.Walk a b) {s : (Fin N → V) × (V → V → ℤ)} (hs : s.1 j = a)
    {u v : V} (hnot : s(u, v) ∉ p.edges) :
    (antApplyMoves s (walkMoves j p)).2 u v = s.2 u v := by
  induction p generalizing s with
  | nil => rfl
  | @cons x y z hadj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hne1 : ¬ (u = x ∧ v = y) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    have hne2 : ¬ (u = y ∧ v = x) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 (Sym2.eq_swap)
    rw [walkMoves, antApplyMoves_cons, ih (by simp [antApplyMove]) hnot.2]
    change antCrossUpdate s.2 (s.1 j) y u v = s.2 u v
    rw [hs]
    exact antCrossUpdate_other s.2 hne1 hne2

/-- Case 1 helper: moving all `N` walkers to a target vertex `u₀` along simple paths takes at most
`N * Fintype.card V` valid steps. -/
private theorem exists_moves_all_to [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {N : ℕ} (u₀ : V) (s : (Fin N → V) × (V → V → ℤ)) :
    ∃ ms : List (Fin N × V),
      ms.length ≤ N * Fintype.card V ∧ ValidMoves G s ms ∧
        (antApplyMoves s ms).1 = fun _ ↦ u₀ := by
  classical
  suffices ∀ m : ℕ, ∀ s : (Fin N → V) × (V → V → ℤ),
      (Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀).card ≤ m →
      ∃ ms : List (Fin N × V), ms.length ≤ m * Fintype.card V ∧ ValidMoves G s ms ∧
        (antApplyMoves s ms).1 = fun _ ↦ u₀ by
    refine this N s ?_
    calc (Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := by simp
  intro m
  induction m with
  | zero =>
    intro s hm
    refine ⟨[], by simp, trivial, ?_⟩
    funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hpos : 0 < (Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ m ih =>
    intro s hm
    by_cases hall : ∀ i : Fin N, s.1 i = u₀
    · refine ⟨[], by simp, trivial, ?_⟩
      funext i; exact hall i
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      let p := (hconn (s.1 j) u₀).some.toPath
      have hplen : p.1.length ≤ Fintype.card V := Nat.le_of_lt p.2.length_lt
      let ms₁ := walkMoves j p.1
      have hval₁ := walkMoves_valid j p.1 (s := s) rfl
      let s₁ := antApplyMoves s ms₁
      have hcard₁ : (Finset.univ.filter fun i : Fin N ↦ s₁.1 i ≠ u₀).card ≤ m := by
        have hsub : (Finset.univ.filter fun i : Fin N ↦ s₁.1 i ≠ u₀) ⊆
            (Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀).erase j := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
          · intro hij; subst hij; rw [hval₁.2, Function.update_self] at hi; exact hi rfl
          · have hij : i ≠ j := by
              intro h; subst h; rw [hval₁.2, Function.update_self] at hi; exact hi rfl
            rwa [hval₁.2, Function.update_of_ne hij] at hi
        have hjmem : j ∈ Finset.univ.filter fun i : Fin N ↦ s.1 i ≠ u₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjmem] at hle
        omega
      obtain ⟨ms₂, hlen₂, hval₂, hend₂⟩ := ih s₁ hcard₁
      refine ⟨ms₁ ++ ms₂, ?_, hval₁.1.append hval₂, ?_⟩
      · rw [List.length_append, walkMoves_length]
        calc p.1.length + ms₂.length ≤ Fintype.card V + m * Fintype.card V :=
              Nat.add_le_add hplen hlen₂
          _ = (m + 1) * Fintype.card V := by ring
      · rw [antApplyMoves_append]; exact hend₂

/-- Repeating a cycle walk `T` times by walker `0` increases `c u₀ u₁` by `T` while keeping all
positions fixed. -/
private theorem repeat_cycle_moves {G : SimpleGraph V} {N : ℕ} [NeZero N] {u₀ u₁ : V}
    {hadj : G.Adj u₀ u₁} {q : G.Walk u₁ u₀} (hnot : s(u₀, u₁) ∉ q.edges)
    (T : ℕ) (s : (Fin N → V) × (V → V → ℤ)) (hs : s.1 0 = u₀) :
    ∃ ms : List (Fin N × V),
      ms.length = T * (SimpleGraph.Walk.cons hadj q).length ∧
      ValidMoves G s ms ∧
      (antApplyMoves s ms).1 = s.1 ∧
      (antApplyMoves s ms).2 u₀ u₁ = s.2 u₀ u₁ + T := by
  let C : G.Walk u₀ u₀ := SimpleGraph.Walk.cons hadj q
  induction T generalizing s with
  | zero => exact ⟨[], by simp, trivial, rfl, by simp [antApplyMoves_nil]⟩
  | succ T ih =>
    let ms₁ := walkMoves (0 : Fin N) C
    have hval₁ := walkMoves_valid (0 : Fin N) C hs
    have hpos₁ : (antApplyMoves s ms₁).1 = s.1 := by
      rw [hval₁.2, ← hs, Function.update_eq_self]
    have hcross₁ : (antApplyMoves s ms₁).2 u₀ u₁ = s.2 u₀ u₁ + 1 := by
      change (antApplyMoves (antApplyMove s (0, u₁)) (walkMoves (0 : Fin N) q)).2 u₀ u₁ = _
      rw [walkMoves_cross_unchanged (0 : Fin N) q (by simp [antApplyMove]) hnot]
      change antCrossUpdate s.2 (s.1 0) u₁ u₀ u₁ = s.2 u₀ u₁ + 1
      rw [hs, antCrossUpdate_self s.2 (G.ne_of_adj hadj)]
    obtain ⟨ms₂, hlen₂, hval₂, hpos₂, hcross₂⟩ := ih (antApplyMoves s ms₁) (hpos₁.symm ▸ hs)
    refine ⟨ms₁ ++ ms₂, ?_, hval₁.1.append hval₂, ?_, ?_⟩
    · rw [List.length_append, walkMoves_length, hlen₂]; ring
    · rw [antApplyMoves_append, hpos₂, hpos₁]
    · rw [antApplyMoves_append, hcross₂, hcross₁]; push_cast; ring

/-- Case 2 helper: shortest walk from `a` to a nonempty set `S`, keeping all intermediate vertices
outside `S` and bounding every crossing number along the walk. -/
private def IsMinWalkTo (G : SimpleGraph V) (S : Set V) {a b : V} (p : G.Walk a b) : Prop :=
  b ∈ S ∧ ∀ z ∈ S, ∀ q : G.Walk a z, p.length ≤ q.length

private theorem exists_minWalkTo [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Nonempty) (a : V) :
    ∃ (b : V) (p : G.Walk a b), IsMinWalkTo G S p ∧ p.length ≤ Fintype.card V := by
  classical
  obtain ⟨z₀, hz₀⟩ := hS
  let p₀ := (hconn a z₀).some.toPath
  have hex : ∃ n : ℕ, ∃ z ∈ S, ∃ p : G.Walk a z, p.length = n :=
    ⟨p₀.1.length, z₀, hz₀, p₀.1, rfl⟩
  let n := Nat.find hex
  obtain ⟨b, hb, p, hplen⟩ := Nat.find_spec hex
  refine ⟨b, p, ⟨hb, fun z hz q ↦ ?_⟩, ?_⟩
  · rw [hplen]
    exact Nat.find_min' hex ⟨z, hz, q, rfl⟩
  · rw [hplen]
    exact (Nat.find_min' hex ⟨z₀, hz₀, p₀.1, rfl⟩).trans (Nat.le_of_lt p₀.2.length_lt)

private theorem walkMoves_minWalkTo_props {G : SimpleGraph V} {N : ℕ} {S₀ : Set V}
    {a b : V} (p : G.Walk a b) (hmin : IsMinWalkTo G S₀ p)
    {j : Fin N} {s : (Fin N → V) × (V → V → ℤ)} (hs : s.1 j = a)
    {K : ℕ} (hout_bound : ∀ u v : V, u ∉ S₀ → |s.2 u v| ≤ (K : ℤ)) :
    ValidBoundedMoves G (K + p.length) s (walkMoves j p) ∧
      (∀ u v : V, u ∈ S₀ → v ∈ S₀ → (antApplyMoves s (walkMoves j p)).2 u v = s.2 u v) := by
  induction p generalizing s K with
  | nil => exact ⟨trivial, fun _ _ _ _ ↦ rfl⟩
  | @cons x y z hadj q ih =>
    have hx_not : x ∉ S₀ := by
      intro hx
      have hle := hmin.2 x hx SimpleGraph.Walk.nil
      simp at hle
    have hq_min : IsMinWalkTo G S₀ q := by
      refine ⟨hmin.1, fun w hw q' ↦ ?_⟩
      have hle := hmin.2 w hw (SimpleGraph.Walk.cons hadj q')
      simp only [SimpleGraph.Walk.length_cons] at hle
      omega
    have hadj' : G.Adj (s.1 j) y := hs ▸ hadj
    have hstep_bound : ∀ w : V, G.Adj (s.1 j) w →
        |s.2 (s.1 j) w| ≤ ((K + (SimpleGraph.Walk.cons hadj q).length : ℕ) : ℤ) := fun w _ ↦ by
      rw [hs]
      exact (hout_bound x w hx_not).trans (by omega)
    let s₁ := antApplyMove s (j, y)
    have hpres_step : ∀ u v : V, u ∈ S₀ → v ∈ S₀ → s₁.2 u v = s.2 u v := fun u v hu hv ↦ by
      change antCrossUpdate s.2 (s.1 j) y u v = s.2 u v
      rw [hs]
      refine antCrossUpdate_other s.2 ?_ ?_
      · rintro ⟨rfl, _⟩; exact hx_not hu
      · rintro ⟨_, rfl⟩; exact hx_not hv
    have hout₁ : ∀ u v : V, u ∉ S₀ → |s₁.2 u v| ≤ ((K + 1 : ℕ) : ℤ) := fun u v hu ↦ by
      have h1 : |s₁.2 u v| ≤ |s.2 u v| + 1 := antCrossUpdate_abs_le s.2 (s.1 j) y u v
      have h2 := hout_bound u v hu
      omega
    have hrec := ih hq_min (s := s₁) (by simp [s₁, antApplyMove]) (K := K + 1) hout₁
    have hlen : K + 1 + q.length = K + (SimpleGraph.Walk.cons hadj q).length := by
      simp [SimpleGraph.Walk.length_cons]; omega
    refine ⟨⟨hadj', hstep_bound, hlen ▸ hrec.1⟩, fun u v hu hv ↦ ?_⟩
    rw [walkMoves, antApplyMoves_cons, hrec.2 u v hu hv, hpres_step u v hu hv]

/-- Case 2 helper (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1272--1286): when `S(c)` is
nonempty, sequentially moving walkers outside `S` along shortest paths to `S` reaches
`antTauTarget V N` in at most `N * Fintype.card V` steps with crossing bound `N + Fintype.card V`.
-/
private theorem exists_moves_case2 [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {N : ℕ} (s : (Fin N → V) × (V → V → ℤ)) (hanti : IsAntisymmCross s.2)
    (hS : (antStrongSet N s.2).Nonempty) :
    ∃ ms : List (Fin N × V),
      ms.length ≤ N * Fintype.card V ∧
      ValidBoundedMoves G (N + Fintype.card V) s ms ∧
      antApplyMoves s ms ∈ antTauTarget V N := by
  classical
  suffices ∀ m : ℕ, ∀ s : (Fin N → V) × (V → V → ℤ),
      IsAntisymmCross s.2 → (antStrongSet N s.2).Nonempty →
      (Finset.univ.filter fun i : Fin N ↦ s.1 i ∉ antStrongSet N s.2).card ≤ m →
      ∃ ms : List (Fin N × V), ms.length ≤ m * Fintype.card V ∧
        ValidBoundedMoves G (N + Fintype.card V) s ms ∧
        antApplyMoves s ms ∈ antTauTarget V N by
    refine this N s hanti hS ?_
    calc (Finset.univ.filter fun i : Fin N ↦ s.1 i ∉ antStrongSet N s.2).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := by simp
  intro m
  induction m with
  | zero =>
    intro s _ _ hm
    refine ⟨[], by simp, trivial, ?_⟩
    rw [antApplyMoves_nil, mem_antTauTarget_iff]
    intro v hv
    rw [mem_antEndSet_iff] at hv
    rcases hv with ⟨j, rfl⟩
    by_contra hnot
    have hmem : j ∈ Finset.univ.filter fun i : Fin N ↦ s.1 i ∉ antStrongSet N s.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
    have hpos : 0 < (Finset.univ.filter fun i : Fin N ↦ s.1 i ∉ antStrongSet N s.2).card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  | succ m ih =>
    intro s hanti hS hm
    by_cases hall : antEndSet s.1 ⊆ antStrongSet N s.2
    · exact ⟨[], by simp, trivial, (mem_antTauTarget_iff.mpr hall)⟩
    · have hex : ∃ j : Fin N, s.1 j ∉ antStrongSet N s.2 := by
        by_contra hno
        push Not at hno
        refine hall fun v hv ↦ ?_
        rw [mem_antEndSet_iff] at hv
        rcases hv with ⟨j, hj⟩
        exact hj ▸ hno j
      obtain ⟨j, hj⟩ := hex
      let S₀ := antStrongSet N s.2
      obtain ⟨b, p, hmin, hplen⟩ := exists_minWalkTo hconn hS (s.1 j)
      have hout : ∀ u v : V, u ∉ S₀ → |s.2 u v| ≤ (N : ℤ) := fun u v hu ↦ by
        by_contra hgt
        exact hu (mem_antStrongSet_iff N |>.mpr ⟨v, by omega⟩)
      have hprops := walkMoves_minWalkTo_props p hmin (j := j) (s := s) rfl hout
      let ms₁ := walkMoves j p
      let s₁ := antApplyMoves s ms₁
      have hpos₁ : s₁.1 = Function.update s.1 j b := (walkMoves_valid j p rfl).2
      have hanti₁ : IsAntisymmCross s₁.2 := antApplyMoves_isAntisymmCross hanti ms₁
      have hSsub : S₀ ⊆ antStrongSet N s₁.2 := by
        intro u hu
        rw [mem_antStrongSet_iff] at hu ⊢
        rcases hu with ⟨w, hw⟩
        have hw_mem : w ∈ S₀ :=
          (mem_antStrongSet_iff N).mpr
            ⟨u, by rw [(isAntisymmCross_def s.2).mp hanti w u, abs_neg]; exact hw⟩
        refine ⟨w, ?_⟩
        rw [hprops.2 u w ((mem_antStrongSet_iff N).mpr ⟨w, hw⟩) hw_mem]
        exact hw
      have hS₁ : (antStrongSet N s₁.2).Nonempty := hS.mono hSsub
      let outS := Finset.univ.filter fun i : Fin N ↦ s.1 i ∉ S₀
      let outS₁ := Finset.univ.filter fun i : Fin N ↦ s₁.1 i ∉ antStrongSet N s₁.2
      have hcard₁ : outS₁.card ≤ m := by
        have hsub : outS₁ ⊆ outS.erase j := by
          intro i hi
          simp only [outS₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hij : i ≠ j := by
            intro h; subst h
            rw [hpos₁, Function.update_self] at hi
            exact hi (hSsub hmin.1)
          refine Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
          rw [hpos₁, Function.update_of_ne hij] at hi
          exact fun hmem ↦ hi (hSsub hmem)
        have hjmem : j ∈ outS := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hle : outS₁.card ≤ (outS.erase j).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjmem] at hle
        have hjcard : 1 ≤ outS.card := Finset.card_pos.mpr ⟨j, hjmem⟩
        have hm' : outS.card ≤ m + 1 := hm
        omega
      obtain ⟨ms₂, hlen₂, hvb₂, hend₂⟩ := ih s₁ hanti₁ hS₁ hcard₁
      have hvb₁ : ValidBoundedMoves G (N + Fintype.card V) s ms₁ :=
        hprops.1.mono (Nat.add_le_add_left hplen N)
      refine ⟨ms₁ ++ ms₂, ?_, hvb₁.append hvb₂, ?_⟩
      · rw [List.length_append, walkMoves_length]
        calc p.length + ms₂.length ≤ Fintype.card V + m * Fintype.card V :=
              Nat.add_le_add hplen hlen₂
          _ = (m + 1) * Fintype.card V := by ring
      · rw [antApplyMoves_append]; exact hend₂

/-- Uniform existence of a bounded valid move sequence of length `≤ M` hitting `antTauTarget V N`
from any antisymmetric state `s` (combining Case 1 and Case 2 of Section 5.1). -/
private theorem exists_uniform_moves_to_tauTarget {G : SimpleGraph V} [Finite V]
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) (N : ℕ) [NeZero N] :
    ∃ M : ℕ, ∀ s : (Fin N → V) × (V → V → ℤ), IsAntisymmCross s.2 →
      ∃ ms : List (Fin N × V),
        ms.length ≤ M ∧ ValidBoundedMoves G (N + M) s ms ∧
          antApplyMoves s ms ∈ antTauTarget V N := by
  let _ := Fintype.ofFinite V
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hcyc
  push Not at hcyc
  obtain ⟨u₀, C, hC⟩ := hcyc
  cases C with
  | nil => exact (hC.not_nil SimpleGraph.Walk.Nil.nil).elim
  | @cons _ u₁ _ hadj q =>
    have hnodup : (s(u₀, u₁) :: q.edges).Nodup := hC.isTrail.edges_nodup
    have hnot : s(u₀, u₁) ∉ q.edges := (List.nodup_cons.mp hnodup).1
    let T := 2 * N + N * Fintype.card V + 1
    let M := N * Fintype.card V + T * (SimpleGraph.Walk.cons hadj q).length
    refine ⟨M, fun s hanti ↦ ?_⟩
    by_cases hS : (antStrongSet N s.2).Nonempty
    · obtain ⟨ms, hlen, hvb, hend⟩ := exists_moves_case2 hconn s hanti hS
      have hN1 : 1 ≤ N := NeZero.one_le
      have hcard_le : Fintype.card V ≤ M := by
        have h1 : Fintype.card V ≤ N * Fintype.card V := Nat.le_mul_of_pos_left _ hN1
        omega
      refine ⟨ms, hlen.trans (Nat.le_add_right _ _), ?_, hend⟩
      exact hvb.mono (Nat.add_le_add_left hcard_le N)
    · have hbound : ∀ u v : V, |s.2 u v| ≤ (N : ℤ) := fun u v ↦ by
        by_contra hgt
        exact hS ⟨u, (mem_antStrongSet_iff N).mpr ⟨v, by omega⟩⟩
      obtain ⟨ms₁, hlen₁, hval₁, hpos₁⟩ := exists_moves_all_to hconn u₀ s
      let s₁ := antApplyMoves s ms₁
      have hs₁0 : s₁.1 0 = u₀ := by rw [hpos₁]
      obtain ⟨ms₂, hlen₂, hval₂, hpos₂, hcross₂⟩ := repeat_cycle_moves hnot T s₁ hs₁0
      have hval : ValidMoves G s (ms₁ ++ ms₂) := hval₁.append hval₂
      have hlen : (ms₁ ++ ms₂).length ≤ M := by
        rw [List.length_append, hlen₂]
        exact Nat.add_le_add_right hlen₁ _
      have hvb : ValidBoundedMoves G (N + M) s (ms₁ ++ ms₂) :=
        (validBoundedMoves_of_validMoves_of_bound hval hbound).mono (Nat.add_le_add_left hlen N)
      have hc1_lb : -((N + ms₁.length : ℕ) : ℤ) ≤ s₁.2 u₀ u₁ := by
        have hdiff : ∀ (st : (Fin N → V) × (V → V → ℤ)) (ls : List (Fin N × V)),
            |(antApplyMoves st ls).2 u₀ u₁| ≤ |st.2 u₀ u₁| + ls.length := by
          intro st ls
          induction ls generalizing st with
          | nil => simp [antApplyMoves_nil]
          | cons m ls ih =>
            have h1 := ih (antApplyMove st m)
            have h2 := antCrossUpdate_abs_le st.2 (st.1 m.1) m.2 u₀ u₁
            have h3 : (antApplyMove st m).2 u₀ u₁ = antCrossUpdate st.2 (st.1 m.1) m.2 u₀ u₁ :=
              rfl
            rw [antApplyMoves_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [h3] at h1
            omega
        have h1 : |s₁.2 u₀ u₁| ≤ |s.2 u₀ u₁| + ms₁.length := hdiff s ms₁
        have h2 := hbound u₀ u₁
        have h3 : -(N + ms₁.length : ℤ) ≤ s₁.2 u₀ u₁ := by
          have := neg_le_of_abs_le h1
          omega
        exact_mod_cast h3
      have hc2_ge : (N + 1 : ℤ) ≤ (antApplyMoves s (ms₁ ++ ms₂)).2 u₀ u₁ := by
        rw [antApplyMoves_append, hcross₂]
        have hle1 : (ms₁.length : ℤ) ≤ (N * Fintype.card V : ℕ) := Int.ofNat_le.mpr hlen₁
        have hT : (T : ℤ) = 2 * (N : ℤ) + (N * Fintype.card V : ℕ) + 1 := by
          simp only [T]; push_cast; ring
        have hlb : -((N : ℤ) + (ms₁.length : ℤ)) ≤ s₁.2 u₀ u₁ := by
          exact_mod_cast hc1_lb
        omega
      have hc2_abs : (N + 1 : ℤ) ≤ |(antApplyMoves s (ms₁ ++ ms₂)).2 u₀ u₁| :=
        hc2_ge.trans (le_abs_self _)
      have hend : antApplyMoves s (ms₁ ++ ms₂) ∈ antTauTarget V N := by
        rw [mem_antTauTarget_iff]
        intro v hv
        rw [mem_antEndSet_iff] at hv
        rcases hv with ⟨j, rfl⟩
        have hv : (antApplyMoves s (ms₁ ++ ms₂)).1 j = u₀ := by
          rw [antApplyMoves_append, hpos₂, hpos₁]
        rw [hv, mem_antStrongSet_iff]
        exact ⟨u₁, hc2_abs⟩
      exact ⟨ms₁ ++ ms₂, hlen, hvb, hend⟩

/-- Uniform positive real lower bound `ε(B) ∈ (0, 1]` on a single Ant RW transition probability
whenever all incident crossing numbers at the moving vertex are bounded in absolute value by `B`.
-/
private noncomputable def antStepEps [Fintype V] (N : ℕ) (W₁ W₂ : ℕ → ℝ) (B : ℕ) : ℝ :=
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let wmin := I.inf' hI (antSignedWeight W₁ W₂)
  let wmax := I.sup' hI (antSignedWeight W₁ W₂)
  wmin / ((N : ℝ) * (Fintype.card V : ℝ) * wmax)

private theorem antStepEps_pos_and_le_one [Fintype V] [Nonempty V] (N : ℕ) [NeZero N]
    {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (B : ℕ) :
    0 < antStepEps (V := V) N W₁ W₂ B ∧ antStepEps (V := V) N W₁ W₂ B ≤ 1 := by
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let wmin := I.inf' hI (antSignedWeight W₁ W₂)
  let wmax := I.sup' hI (antSignedWeight W₁ W₂)
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hI).mpr fun k _ ↦ antSignedWeight_pos hW₁ hW₂ k
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmin_le_max : wmin ≤ wmax := by
    exact (Finset.inf'_le (antSignedWeight W₁ W₂) h0I).trans
      (Finset.le_sup' (antSignedWeight W₁ W₂) h0I)
  have hwmax_pos : 0 < wmax := hwmin_pos.trans_le hmin_le_max
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.one_le (n := N))
  have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hden_pos : 0 < (N : ℝ) * (Fintype.card V : ℝ) * wmax := by positivity
  refine ⟨div_pos hwmin_pos hden_pos, (div_le_one hden_pos).mpr ?_⟩
  have h1 : wmax ≤ (N : ℝ) * (Fintype.card V : ℝ) * wmax := by
    have hNV : (1 : ℝ) ≤ (N : ℝ) * (Fintype.card V : ℝ) := by nlinarith
    nlinarith
  exact hmin_le_max.trans h1

private theorem antKernel_apply_step_ge_eps [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {B : ℕ} {s : (Fin N → V) × (V → V → ℤ)} {m : Fin N × V}
    (hadj : G.Adj (s.1 m.1) m.2)
    (hbound : ∀ w : V, G.Adj (s.1 m.1) w → |s.2 (s.1 m.1) w| ≤ (B : ℤ)) :
    ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B) ≤
      antKernel G hdeg N W₁ W₂ hW₁ hW₂ s {antApplyMove s m} := by
  classical
  rw [antApplyMove, antKernel_apply_step G hdeg N W₁ W₂ hW₁ hW₂ s hadj]
  apply ENNReal.ofReal_le_ofReal
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let wmin := I.inf' hI (antSignedWeight W₁ W₂)
  let wmax := I.sup' hI (antSignedWeight W₁ W₂)
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hI).mpr fun k _ ↦ antSignedWeight_pos hW₁ hW₂ k
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hwmax_pos : 0 < wmax :=
    hwmin_pos.trans_le ((Finset.inf'_le _ h0I).trans (Finset.le_sup' _ h0I))
  have hmem_m : s.2 (s.1 m.1) m.2 ∈ I :=
    Finset.mem_Icc.mpr (abs_le.mp (hbound m.2 hadj))
  have hnum : wmin ≤ antSignedWeight W₁ W₂ (s.2 (s.1 m.1) m.2) :=
    Finset.inf'_le (antSignedWeight W₁ W₂) hmem_m
  let Ssum := ∑ w ∈ G.neighborFinset (s.1 m.1), antSignedWeight W₁ W₂ (s.2 (s.1 m.1) w)
  have hSpos : 0 < Ssum := by
    obtain ⟨w₀, hw₀⟩ := hdeg (s.1 m.1)
    exact Finset.sum_pos (fun w _ ↦ antSignedWeight_pos hW₁ hW₂ _)
      ⟨w₀, (G.mem_neighborFinset _ _).mpr hw₀⟩
  have hS_le : Ssum ≤ (Fintype.card V : ℝ) * wmax := by
    calc Ssum ≤ ∑ _w ∈ G.neighborFinset (s.1 m.1), wmax := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hbw := hbound w ((G.mem_neighborFinset _ _).mp hw)
          exact Finset.le_sup' (antSignedWeight W₁ W₂) (Finset.mem_Icc.mpr (abs_le.mp hbw))
      _ = ((G.neighborFinset (s.1 m.1)).card : ℝ) * wmax := by simp
      _ ≤ (Fintype.card V : ℝ) * wmax := by
          gcongr
          exact_mod_cast Finset.card_le_univ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < (N : ℝ) * (Fintype.card V : ℝ) * wmax := by positivity
  have hw_nonneg : 0 ≤ antSignedWeight W₁ W₂ (s.2 (s.1 m.1) m.2) :=
    (antSignedWeight_pos hW₁ hW₂ _).le
  change wmin / ((N : ℝ) * (Fintype.card V : ℝ) * wmax) ≤
    (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.2 (s.1 m.1) m.2) / Ssum)
  calc wmin / ((N : ℝ) * (Fintype.card V : ℝ) * wmax)
      = (1 / (N : ℝ)) * (wmin / ((Fintype.card V : ℝ) * wmax)) := by ring
    _ ≤ (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.2 (s.1 m.1) m.2) / Ssum) := by
        gcongr

private theorem antLaw_hit_ge_of_validBoundedMoves [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {B M : ℕ} {s : (Fin N → V) × (V → V → ℤ)} {ms : List (Fin N × V)}
    (hlen : ms.length ≤ M) (hvb : ValidBoundedMoves G B s ms)
    (hend : antApplyMoves s ms ∈ antTauTarget V N) :
    (ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B)) ^ M ≤
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {ω | ∃ t ≤ M, ω t ∈ antTauTarget V N} := by
  let k := ms.length
  let tr : Fin (k + 1) → (Fin N → V) × (V → V → ℤ) := fun i ↦ antApplyMoves s (ms.take i.1)
  have htr0 : tr 0 = s := by simp [tr, antApplyMoves_nil]
  have htr_last : tr (Fin.last k) = antApplyMoves s ms := by simp [tr, k]
  have hstep : ∀ i : Fin k,
      ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B) ≤
        antKernel G hdeg N W₁ W₂ hW₁ hW₂ (tr i.castSucc) {tr i.succ} := by
    intro i
    have hsplit : ms = ms.take i.1 ++ ms[i.1] :: ms.drop (i.1 + 1) := by
      have h1 := List.take_append_drop i.1 ms
      have h2 := List.cons_getElem_drop_succ (h := i.2)
      rw [← h2] at h1
      exact h1.symm
    have hvb_drop : ValidBoundedMoves G B (tr i.castSucc) (ms[i.1] :: ms.drop (i.1 + 1)) := by
      have hrem : ∀ (st : (Fin N → V) × (V → V → ℤ)) (l₁ l₂ : List (Fin N × V)),
          ValidBoundedMoves G B st (l₁ ++ l₂) →
          ValidBoundedMoves G B (antApplyMoves st l₁) l₂ := by
        intro st l₁ l₂ h
        induction l₁ generalizing st with
        | nil => exact h
        | cons m l₁ ih => exact ih (antApplyMove st m) h.2.2
      exact hrem s (ms.take i.1) (ms[i.1] :: ms.drop (i.1 + 1)) (hsplit ▸ hvb)
    have htr_eq : tr i.succ = antApplyMove (tr i.castSucc) ms[i.1] := by
      simp only [tr, Fin.val_succ, Fin.val_castSucc]
      rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
        antApplyMoves_append, antApplyMoves_cons, antApplyMoves_nil]
    rw [htr_eq]
    exact antKernel_apply_step_ge_eps G hdeg N W₁ W₂ hW₁ hW₂ hvb_drop.1 hvb_drop.2.1
  have heps_le : ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (antStepEps_pos_and_le_one N hW₁ hW₂ B).2
  let cyl : Set (ℕ → (Fin N → V) × (V → V → ℤ)) :=
    (fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {tr}
  have hsub : cyl ⊆ {ω | ∃ t ≤ M, ω t ∈ antTauTarget V N} := by
    intro ω hω
    have hlast : ω k = tr (Fin.last k) := congrFun (Set.mem_singleton_iff.mp hω) (Fin.last k)
    exact ⟨k, hlen, by rw [hlast, htr_last]; exact hend⟩
  have hmeas_pre : Measurable (fun ω : ℕ → (Fin N → V) × (V → V → ℤ) ↦
      fun i : Fin (k + 1) ↦ ω i.1) := by fun_prop
  have hcyl_eq : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s cyl =
      ∏ i : Fin k, antKernel G hdeg N W₁ W₂ hW₁ hW₂ (tr i.castSucc) {tr i.succ} := by
    rw [← Measure.map_apply hmeas_pre (MeasurableSet.of_discrete), antLaw_def,
      markovChainLaw_map_prefix_apply_singleton, htr0, Measure.dirac_apply_of_mem (by simp),
      one_mul]
  calc (ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B)) ^ M
      ≤ (ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B)) ^ k :=
        pow_le_pow_right_of_le_one' heps_le hlen
    _ = ∏ _i : Fin k, ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ B) := by simp
    _ ≤ ∏ i : Fin k, antKernel G hdeg N W₁ W₂ hW₁ hW₂ (tr i.castSucc) {tr i.succ} :=
        Finset.prod_le_prod fun i _ ↦ hstep i
    _ = antLaw G hdeg N W₁ W₂ hW₁ hW₂ s cyl := hcyl_eq.symm
    _ ≤ antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {ω | ∃ t ≤ M, ω t ∈ antTauTarget V N} :=
        measure_mono hsub

/-- Part 1 of Lemma 5.1 (`\label{lem:taufinite}`, `ER_Polynomial_Reinforcement_RW-R2.tex`,
Section 5.1): if `G` is finite, connected, and contains at least one circuit, then `antTau` is
finite almost surely under `antLaw` from any antisymmetric initial state `ξ`. -/
theorem antLaw_antTau_ne_top_eq_one [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (hanti : IsAntisymmCross ξ.2) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | antTau V N ω ≠ ⊤} = 1 := by
  let _ := Fintype.ofFinite V
  have hneV : Nonempty V := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hcyc
    push Not at hcyc
    obtain ⟨u₀, _, _⟩ := hcyc
    exact ⟨u₀⟩
  obtain ⟨M, hM⟩ := exists_uniform_moves_to_tauTarget (G := G) hconn hcyc N
  let p₀ : ℝ≥0∞ := (ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ (N + M))) ^ M
  have hp₀_pos : 0 < p₀ := by
    have heps_pos : 0 < ENNReal.ofReal (antStepEps (V := V) N W₁ W₂ (N + M)) :=
      ENNReal.ofReal_pos.mpr (antStepEps_pos_and_le_one N hW₁ hW₂ (N + M)).1
    exact ENNReal.pow_pos heps_pos M
  let q : ℝ≥0∞ := 1 - p₀
  have hq_lt_one : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp₀_pos.ne'
  let noHit : ℕ → Set (ℕ → (Fin N → V) × (V → V → ℤ)) :=
    fun n ↦ {ω | ∀ t ≤ n, ω t ∉ antTauTarget V N}
  have hnoHit_step : ∀ s : (Fin N → V) × (V → V → ℤ), IsAntisymmCross s.2 →
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ s (noHit M) ≤ q := by
    intro s hs
    obtain ⟨ms, hlen, hvb, hend⟩ := hM s hs
    have hhit : p₀ ≤ antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {ω | ∃ t ≤ M, ω t ∈ antTauTarget V N} :=
      antLaw_hit_ge_of_validBoundedMoves G hdeg N W₁ W₂ hW₁ hW₂ hlen hvb hend
    have hcompl : noHit M = {ω | ∃ t ≤ M, ω t ∈ antTauTarget V N}ᶜ := by
      ext ω; simp [noHit]
    have hmeas_hit : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) |
        ∃ t ≤ M, ω t ∈ antTauTarget V N} := by
      have : {ω : ℕ → (Fin N → V) × (V → V → ℤ) | ∃ t ≤ M, ω t ∈ antTauTarget V N} =
          ⋃ t ∈ Finset.range (M + 1), (fun ω ↦ ω t) ⁻¹' antTauTarget V N := by
        ext ω; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun t _ ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
    rw [hcompl, prob_compl_eq_one_sub hmeas_hit]
    exact tsub_le_tsub_left hhit 1
  have hmeas_noHit : ∀ n : ℕ, MeasurableSet (noHit n) := fun n ↦ by
    have : noHit n = ⋂ t ∈ Finset.range (n + 1), (fun ω ↦ ω t) ⁻¹' (antTauTarget V N)ᶜ := by
      ext ω; simp [noHit]
    rw [this]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
  have hblock : ∀ k : ℕ, antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ (noHit (k * M)) ≤ q ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact prob_le_one
    | succ k ih =>
      let A : Set (Fin (k * M + 1) → (Fin N → V) × (V → V → ℤ)) :=
        {w | ∀ i : Fin (k * M + 1), w i ∉ antTauTarget V N}
      have hH_eq : noHit (k * M) = (fun ω (i : Fin (k * M + 1)) ↦ ω i.1) ⁻¹' A := by
        ext ω
        simp only [noHit, Set.mem_ofPred_eq, Set.mem_preimage, A]
        exact ⟨fun h i ↦ h i.1 (Nat.le_of_lt_succ i.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
      have hinter_eq : noHit ((k + 1) * M) =
          noHit (k * M) ∩ ((shift ((Fin N → V) × (V → V → ℤ)))^[k * M] ⁻¹' noHit M) := by
        ext ω
        simp only [noHit, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          shift_iterate_apply]
        constructor
        · intro h
          refine ⟨fun t ht ↦ h t (by nlinarith), fun s hs ↦ h (s + k * M) (by nlinarith)⟩
        · rintro ⟨h1, h2⟩ t ht
          by_cases hle : t ≤ k * M
          · exact h1 t hle
          · have hmul : (k + 1) * M = k * M + M := by ring
            have hsub : t - k * M ≤ M := by omega
            have hadd : t - k * M + k * M = t := by omega
            simpa [hadd] using h2 (t - k * M) hsub
      have hshift_meas : Measurable ((shift ((Fin N → V) × (V → V → ℤ)))^[k * M]) :=
        measurable_shift_iterate (k * M)
      have hstep_eq : antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ (noHit ((k + 1) * M)) =
          ∫⁻ ω in noHit (k * M),
            antLaw G hdeg N W₁ W₂ hW₁ hW₂ (ω (k * M)) (noHit M)
              ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ := by
        have hM_meas := (hmeas_noHit M).preimage hshift_meas
        rw [hinter_eq, Set.inter_comm, ← Measure.restrict_apply hM_meas,
          ← Measure.map_apply hshift_meas (hmeas_noHit M), hH_eq, antLaw_def,
          Measure.markovChainLaw_restrict_map_shift_iterate _ _ (k * M) MeasurableSet.of_discrete,
          Measure.markovChainLaw_eq_comp,
          Measure.bind_apply (hmeas_noHit M) (Kernel.aemeasurable _),
          lintegral_map (Kernel.measurable_coe _ (hmeas_noHit M)) (measurable_pi_apply (k * M))]
        simp [Kernel.markovChainKernel_apply, antLaw_def, ← hH_eq]
      have hae_anti : ∀ᵐ ω ∂(antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ).restrict (noHit (k * M)),
          antLaw G hdeg N W₁ W₂ hW₁ hW₂ (ω (k * M)) (noHit M) ≤ q := by
        refine ae_restrict_of_ae ?_
        filter_upwards [antLaw_ae_isAntisymmCross G hdeg N W₁ W₂ hW₁ hW₂ hanti] with ω hω
        exact hnoHit_step (ω (k * M)) (hω (k * M))
      calc antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ (noHit ((k + 1) * M))
          = ∫⁻ ω in noHit (k * M),
              antLaw G hdeg N W₁ W₂ hW₁ hW₂ (ω (k * M)) (noHit M)
                ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ := hstep_eq
        _ ≤ ∫⁻ _ in noHit (k * M), q ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ :=
            lintegral_mono_ae hae_anti
        _ = q * antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ (noHit (k * M)) := by
            rw [setLIntegral_const]
        _ ≤ q * q ^ k := mul_le_mul_right ih q
        _ = q ^ (k + 1) := by rw [pow_succ']
  have htop_le : ∀ k : ℕ, antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | antTau V N ω = ⊤} ≤ q ^ k := by
    intro k
    refine (measure_mono ?_).trans (hblock k)
    intro ω hω t _
    have htop : antTau V N ω = ⊤ := hω
    rw [antTau_def, hittingAfter_eq_top_iff] at htop
    exact htop t (Nat.zero_le t)
  have htop_zero : antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | antTau V N ω = ⊤} = 0 := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ q ^ k) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one
    exact le_antisymm (ge_of_tendsto' htend htop_le) bot_le
  have hmeas_top : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) | antTau V N ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage (isStoppingTime_antTau N).measurable'
  have hcompl_eq : {ω : ℕ → (Fin N → V) × (V → V → ℤ) | antTau V N ω ≠ ⊤} =
      {ω | antTau V N ω = ⊤}ᶜ := rfl
  rw [hcompl_eq, prob_compl_eq_one_sub hmeas_top, htop_zero, tsub_zero]

/-- Almost-everywhere formulation of `antLaw_antTau_ne_top_eq_one`. -/
theorem antLaw_ae_antTau_ne_top [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (hanti : IsAntisymmCross ξ.2) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, antTau V N ω ≠ ⊤ := by
  have h := antLaw_antTau_ne_top_eq_one G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂ hanti
  have hmeas_set : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) | antTau V N ω ≠ ⊤} :=
    ((measurableSet_singleton ⊤).preimage (isStoppingTime_antTau N).measurable').compl
  exact (mem_ae_iff_prob_eq_one hmeas_set).mpr h

/-- Full Lemma 5.1 Part 1: for any a.s. finite stopping time `ρ`, the
shifted stopping time `antTauAfter V N ρ` is finite almost surely under `antLaw`. -/
theorem antLaw_antTauAfter_ne_top_eq_one [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (hanti : IsAntisymmCross ξ.2)
    {ρ : (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ}
    (hρ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ))) ρ)
    (hρ_fin : antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | ρ ω ≠ ⊤} = 1) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | antTauAfter V N ρ ω ≠ ⊤} = 1 := by
  let B : Set (ℕ → (Fin N → V) × (V → V → ℤ)) := {ω | antTau V N ω ≠ ⊤}
  have hB : MeasurableSet B :=
    ((measurableSet_singleton ⊤).preimage (isStoppingTime_antTau N).measurable').compl
  have hset_eq : {ω | antTauAfter V N ρ ω ≠ ⊤} =
      Set.univ ∩ {ω | ρ ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift ((Fin N → V) × (V → V → ℤ)))^[n]) ρ ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.univ_inter, Set.mem_inter_iff, Set.mem_preimage, B]
    rw [antTauAfter_def]
    cases h : ρ ω with
    | top => simp
    | coe r =>
      have hstop : stoppedValue (fun n ↦ (shift ((Fin N → V) × (V → V → ℤ)))^[n]) ρ ω =
          pathTail ω r := by
        change (shift ((Fin N → V) × (V → V → ℤ)))^[(ρ ω).untopA] ω = pathTail ω r
        rw [h]
        exact (pathTail_eq_shift_iterate ω r).symm
      rw [hstop]
      simp [WithTop.add_eq_top]
  rw [hset_eq, antLaw_def,
    Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate _ _ hρ MeasurableSet.univ hB]
  have hae_one : ∀ᵐ ω ∂(antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ).restrict (Set.univ ∩ {ω | ρ ω ≠ ⊤}),
      markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) ρ ω))
        (antKernel G hdeg N W₁ W₂ hW₁ hW₂) B = 1 := by
    have hfin_ae : ∀ᵐ ω ∂(antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ).restrict (Set.univ ∩ {ω | ρ ω ≠ ⊤}),
        ρ ω ≠ ⊤ := by
      have hmeas_fin : MeasurableSet (Set.univ ∩ {ω | ρ ω ≠ ⊤}) :=
        MeasurableSet.univ.inter (((measurableSet_singleton ⊤).preimage hρ.measurable').compl)
      exact ae_restrict_of_forall_mem hmeas_fin fun _ hω ↦ hω.2
    have hanti_ae : ∀ᵐ ω ∂(antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ).restrict (Set.univ ∩ {ω | ρ ω ≠ ⊤}),
        ∀ n : ℕ, IsAntisymmCross (ω n).2 :=
      ae_restrict_of_ae (antLaw_ae_isAntisymmCross G hdeg N W₁ W₂ hW₁ hW₂ hanti)
    filter_upwards [hfin_ae, hanti_ae] with ω hωfin hωanti
    cases h : ρ ω with
    | top => exact (hωfin h).elim
    | coe r =>
      have hval : stoppedValue (fun n (x : ℕ → (Fin N → V) × (V → V → ℤ)) ↦ x n) ρ ω = ω r := by
        change ω (ρ ω).untopA = ω r
        rw [h]
        rfl
      rw [hval, ← antLaw_def]
      exact antLaw_antTau_ne_top_eq_one G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂ (hωanti r)
  have hae_one' :
      ∀ᵐ ω ∂(markovChainLaw (Measure.dirac ξ) (antKernel G hdeg N W₁ W₂ hW₁ hW₂)).restrict
        (Set.univ ∩ {ω | ρ ω ≠ ⊤}),
      markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) ρ ω))
        (antKernel G hdeg N W₁ W₂ hW₁ hW₂) B = 1 := by
    simpa [antLaw_def] using hae_one
  rw [lintegral_congr_ae hae_one', setLIntegral_const, one_mul, Set.univ_inter, ← antLaw_def,
    hρ_fin]

/-- Almost-everywhere formulation of `antLaw_antTauAfter_ne_top_eq_one`. -/
theorem antLaw_ae_antTauAfter_ne_top [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ξ : (Fin N → V) × (V → V → ℤ)} (hanti : IsAntisymmCross ξ.2)
    {ρ : (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ}
    (hρ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ))) ρ)
    (hρ_fin : antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | ρ ω ≠ ⊤} = 1) :
    ∀ᵐ ω ∂antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ, antTauAfter V N ρ ω ≠ ⊤ := by
  have h := antLaw_antTauAfter_ne_top_eq_one G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂ hanti hρ hρ_fin
  have hmeas_set : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) |
      antTauAfter V N ρ ω ≠ ⊤} := by
    have hB : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) | antTau V N ω ≠ ⊤} :=
      ((measurableSet_singleton ⊤).preimage (isStoppingTime_antTau N).measurable').compl
    have hθ : Measurable (stoppedValue (fun n ↦ (shift ((Fin N → V) × (V → V → ℤ)))^[n]) ρ) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hρ.measurable'
    have hset : {ω | antTauAfter V N ρ ω ≠ ⊤} =
        {ω | ρ ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift ((Fin N → V) × (V → V → ℤ)))^[n]) ρ ⁻¹'
            {ω | antTau V N ω ≠ ⊤} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      rw [antTauAfter_def]
      cases h' : ρ ω with
      | top => simp
      | coe r =>
        have hstop : stoppedValue (fun n ↦ (shift ((Fin N → V) × (V → V → ℤ)))^[n]) ρ ω =
            pathTail ω r := by
          change (shift ((Fin N → V) × (V → V → ℤ)))^[(ρ ω).untopA] ω = pathTail ω r
          rw [h']
          exact (pathTail_eq_shift_iterate ω r).symm
        rw [hstop]
        simp [WithTop.add_eq_top]
    rw [hset]
    exact (((measurableSet_singleton ⊤).preimage hρ.measurable').compl).inter (hB.preimage hθ)
  exact (mem_ae_iff_prob_eq_one hmeas_set).mpr h

end TauFinite

/-! ### Section 5: All-Times Well-Definedness of $\vec{Y}^\tau$ (Remark 5.2) -/

section AuxAllTimes

variable {V : Type*}

/-- General all-times support lemma for the auxiliary directed process `antAuxLaw`: on any digraph
`D` with a closed vertex set `W` whose vertices all have outgoing arcs in `D`, starting inside `W`
implies a.s. every walker remains in `W` and every transition is a genuine arc step of `D`. -/
theorem antAuxLaw_ae_mem_and_step [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {W : Set V} (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    {ξ : (Fin N → V) × (V → V → ℤ)} (hξ : ∀ j : Fin N, ξ.1 j ∈ W) :
    ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ,
      (∀ n : ℕ, ∀ j : Fin N, (ω n).1 j ∈ W) ∧
      (∀ n : ℕ, ∃ (j : Fin N) (u : V), D.Adj ((ω n).1 j) u ∧
        ω (n + 1) = (Function.update (ω n).1 j u, antAuxCrossUpdate (ω n).2 ((ω n).1 j) u)) := by
  classical
  let GoodS : Set ((Fin N → V) × (V → V → ℤ)) := {s | ∀ j : Fin N, s.1 j ∈ W}
  let Step : ((Fin N → V) × (V → V → ℤ)) → Set ((Fin N → V) × (V → V → ℤ)) := fun s ↦
    {s' | ∃ (j : Fin N) (u : V), D.Adj (s.1 j) u ∧
      s' = (Function.update s.1 j u, antAuxCrossUpdate s.2 (s.1 j) u)}
  have hzero : ∀ s ∈ GoodS, antAuxKernel D N W₁ hW₁ s (Step s)ᶜ = 0 := fun s hs ↦ by
    have hcnt : ((Step s)ᶜ).Countable := Set.to_countable _
    rw [← Set.biUnion_of_singleton (Step s)ᶜ, measure_biUnion_null_iff hcnt]
    intro s' hs'
    refine antAuxKernel_apply_eq_zero D N W₁ hW₁ (fun j ↦ hout (s.1 j) (hs j)) ?_
    intro j u hadj heq
    exact hs' ⟨j, u, hadj, heq⟩
  have hstep_ae : ∀ n : ℕ, ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ,
      ω n ∈ GoodS → ω (n + 1) ∈ Step (ω n) := by
    intro n
    rw [ae_iff]
    let E : Set (((Fin N → V) × (V → V → ℤ)) × ((Fin N → V) × (V → V → ℤ))) :=
      {p | p.1 ∈ GoodS ∧ p.2 ∉ Step p.1}
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have hpre : {ω : ℕ → (Fin N → V) × (V → V → ℤ) | ¬ (ω n ∈ GoodS → ω (n + 1) ∈ Step (ω n))} =
        (fun ω ↦ (ω n, ω (n + 1))) ⁻¹' E := by
      ext ω; simp [E]
    have hmeas : Measurable (fun ω : ℕ → (Fin N → V) × (V → V → ℤ) ↦ (ω n, ω (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    rw [hpre, ← Measure.map_apply hmeas hE, antAuxLaw_def, markovChainLaw_map_pair_succ,
      Measure.compProd_apply hE]
    have hfun : (fun a ↦ antAuxKernel D N W₁ hW₁ a (Prod.mk a ⁻¹' E)) = fun _ ↦ 0 := by
      ext a
      by_cases ha : a ∈ GoodS
      · have hset : Prod.mk a ⁻¹' E = (Step a)ᶜ := by ext b; simp [E, ha]
        rw [hset]; exact hzero a ha
      · have hset : Prod.mk a ⁻¹' E = ∅ := by ext b; simp [E, ha]
        rw [hset, measure_empty]
    rw [hfun, lintegral_zero]
  have h0 : ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ, ω 0 = ξ := by
    rw [antAuxLaw_def]
    exact markovChainLaw_dirac_ae_apply_zero _ ξ
  have hall_step : ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ, ∀ n : ℕ, ω n ∈ GoodS → ω (n + 1) ∈ Step (ω n) :=
    ae_all_iff.mpr hstep_ae
  filter_upwards [h0, hall_step] with ω hω0 hωs
  have hgood : ∀ n : ℕ, ω n ∈ GoodS := by
    intro n
    induction n with
    | zero => exact hω0 ▸ hξ
    | succ n ih =>
      rcases hωs n ih with ⟨j, u, hadj, heq⟩
      intro i
      rw [heq]
      by_cases hij : i = j
      · subst hij; simpa using hclosed _ _ hadj
      · simpa [Function.update_of_ne hij] using ih i
  exact ⟨hgood, fun n ↦ hωs n (hgood n)⟩

/-- Remark 5.2 (`\label{rem:alltimes}`, `ER_Polynomial_Reinforcement_RW-R2.tex`, line 1108):
at any stopping configuration `(x, c)` satisfying `HasAntFlowInvariant` and
`antEndSet x ⊆ antStrongSet N c`, the auxiliary walk $\vec{Y}^\tau$ on `antStopDigraph G x c`
remains inside `antStopVerts G x c` and belongs to `antAuxGoodTrajSet (antStopDigraph G x c) N`
almost surely. -/
theorem antAuxLaw_stopDigraph_ae_alltimes [Fintype V] (G : SimpleGraph V) {N : ℕ} [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    ∀ᵐ ω ∂antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c),
      (∀ n : ℕ, ∀ j : Fin N, (ω n).1 j ∈ antStopVerts G x c) ∧
      (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N := by
  have hout : ∀ v ∈ antStopVerts G x c, ∃ w : V, (antStopDigraph G x c).Adj v w :=
    fun v hv ↦ antStopDigraph_exists_adj G x c hinv.1 hinv.2.1 hstop
      (fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩) hv
  have hclosed : ∀ u v : V, (antStopDigraph G x c).Adj u v → v ∈ antStopVerts G x c :=
    fun u v h ↦ ((antStopDigraph_adj G x c u v).mp h).2.1
  have hξ : ∀ j : Fin N, x j ∈ antStopVerts G x c := fun j ↦ by
    rw [antStopVerts_eq_union]
    exact Or.inl (mem_antEndSet_iff.mpr ⟨j, rfl⟩)
  filter_upwards [antAuxLaw_ae_mem_and_step (antStopDigraph G x c) N W₁ hW₁ hout hclosed hξ]
    with ω ⟨hmem, hstep⟩
  refine ⟨hmem, ?_⟩
  rw [mem_antAuxGoodTrajSet_iff]
  intro n
  rcases hstep n with ⟨j, u, hadj, heq⟩
  rw [latticeDigraph_adj]
  refine ⟨j, fun i hij ↦ ?_, ?_⟩
  · rw [heq]; exact (Function.update_of_ne hij u (ω n).1).symm
  · rw [heq]; simpa using hadj

/-- Probability-one version of Remark 5.2:
$\mathbb{P}(\vec{Y}^\tau \in \mathcal{A}^\uparrow_\tau) = 1$. -/
theorem antAuxLaw_stopDigraph_antAuxGoodTrajSet_eq_one [Fintype V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N} = 1 := by
  have hae := (antAuxLaw_stopDigraph_ae_alltimes G W₁ hW₁ hinv hstop).mono fun _ h ↦ h.2
  have hmeas_set : MeasurableSet {ω : ℕ → (Fin N → V) × (V → V → ℤ) |
      (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N} := by
    have hset : {ω : ℕ → (Fin N → V) × (V → V → ℤ) |
        (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N} =
        ⋂ n : ℕ, (fun ω ↦ ((ω n).1, (ω (n + 1)).1)) ⁻¹'
          {p : (Fin N → V) × (Fin N → V) |
            (latticeDigraph (antStopDigraph G x c) N).Adj p.1 p.2} := by
      ext ω; simp [antAuxGoodTrajSet_def, isAuxStep_def]
    rw [hset]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.of_discrete.preimage
        ((measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_fst.comp (measurable_pi_apply (n + 1))))
  exact (mem_ae_iff_prob_eq_one hmeas_set).mp hae

end AuxAllTimes

end Papers.arxiv_2105_00880
