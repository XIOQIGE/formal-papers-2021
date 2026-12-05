module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_ipec_2021_25.OBDD
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Monotone 2-CNFs, Traces, and Induced-Matching Width Parameters

This module formalizes monotone 2-CNFs `φ(G)`, independent-set traces `TRACES_G(U)`, the
bijection `|BF_{φ(G)}(U)| = |TRACES_G(U)|` (Lemma 6), induced `(U, V \ U)`-matchings
(Definition 7), upper and bipartite cut subgraphs (Definition 8), and the three linear
induced-matching width parameters `lsimw(G) ≤ lu(G) ≤ lmimw(G)` (Definitions 9 and 23).

## Main definitions

* `Papers.«lipics-ipec-2021-25».monotoneTwoCNF`, `monotoneTwoCNFFn`: the monotone 2-CNF `φ(G)`
  and its Boolean semantics.
* `Papers.«lipics-ipec-2021-25».isets`, `trace`, `traces`: `ISET_G(U)`, `N_G(S) ∩ Uᶜ`, and
  `TRACES_G(U)` (Definition 4).
* `Papers.«lipics-ipec-2021-25».IsCutInducedMatching`, `matchingLeftEnds`,
  `EnablesInducedMatching`: induced `(U, V \ U)`-matchings and enabling sets (Definition 7).
* `Papers.«lipics-ipec-2021-25».upperSubgraph`, `cutSubgraph`: `G^U` and `G[U, V \ U]`
  (Definitions 8 and 23).
* `Papers.«lipics-ipec-2021-25».luMimWidth`, `lmimWidth`, `lsimWidth`: `lu(G)`, `lmimw(G)`, and
  `lsimw(G)` (Definitions 9 and 23).

## Main results

* `Papers.«lipics-ipec-2021-25».card_satResiduals_eq_card_traces`: Lemma 6.
* `Papers.«lipics-ipec-2021-25».lsimWidth_le_luMimWidth`,
  `Papers.«lipics-ipec-2021-25».luMimWidth_le_lmimWidth`: `lsimw(G) ≤ lu(G) ≤ lmimw(G)`.
* `Papers.«lipics-ipec-2021-25».luMimWidth_embedding_le`: induced-subgraph monotonicity of `lu`.
* `Papers.«lipics-ipec-2021-25».card_le_obddSize_of_no_isolated`: every non-isolated vertex is
  essential for `φ(G)`, so `|V(G)| ≤ obddSize (φ(G))`.
-/

public section

namespace Papers.lipics_ipec_2021_25

open Cslib.Logic.PL

section MonotoneTwoCNF

variable {V : Type*}

/-- The Boolean function of the monotone 2-CNF `φ(G) = ⋀_{{u, v} ∈ E(G)} (u ∨ v)`:
an assignment satisfies `φ(G)` iff no edge has both endpoints assigned `false`. -/
noncomputable def monotoneTwoCNFFn [Fintype V] (G : SimpleGraph V) (x : V → Bool) : Bool := by
  classical
  exact decide (∀ u v : V, G.Adj u v → x u = true ∨ x v = true)

theorem monotoneTwoCNFFn_eq_true_iff [Fintype V] (G : SimpleGraph V) (x : V → Bool) :
    monotoneTwoCNFFn G x = true ↔ ∀ u v : V, G.Adj u v → x u = true ∨ x v = true := by
  classical
  simp [monotoneTwoCNFFn]

/-- The monotone 2-CNF `φ(G)` represented explicitly as a `Cslib.Logic.PL.CNF V` formula whose
clauses are `(u ∨ v)` for every adjacent pair `(u, v)` of `G`. -/
noncomputable def monotoneTwoCNF [Fintype V] (G : SimpleGraph V) : CNF V := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).toList.map
    fun p => [(p.1, true), (p.2, true)]

/-- The explicit `Cslib.Logic.PL.CNF` formula `monotoneTwoCNF G` evaluates identically to
`monotoneTwoCNFFn G`. -/
theorem monotoneTwoCNF_eval_eq [Fintype V] (G : SimpleGraph V) (x : V → Bool) :
    (monotoneTwoCNF G).eval x = monotoneTwoCNFFn G x := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff, monotoneTwoCNFFn_eq_true_iff]
  simp only [monotoneTwoCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h u v huv
    have hc := h (u, v) huv
    rw [Clause.eval_eq_true_iff] at hc
    rcases hc with ⟨l, hl, hlv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hlv
    · exact Or.inr hlv
  · intro h p hp
    rw [Clause.eval_eq_true_iff]
    rcases h p.1 p.2 hp with hu | hv
    · exact ⟨(p.1, true), by simp, hu⟩
    · exact ⟨(p.2, true), by simp, hv⟩

/-- Every non-isolated vertex of `G` is an essential variable of `φ(G)`. -/
theorem isEssential_monotoneTwoCNFFn_of_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsEssential (monotoneTwoCNFFn G) u := by
  refine ⟨fun w => decide (w ≠ v), ?_⟩
  have h1 : monotoneTwoCNFFn G (Function.update (fun w => decide (w ≠ v)) u true) = true := by
    rw [monotoneTwoCNFFn_eq_true_iff]
    intro a b hab
    by_cases hau : a = u
    · subst hau; simp
    · by_cases hbu : b = u
      · subst hbu; simp
      · simp only [Function.update_of_ne hau, Function.update_of_ne hbu, decide_eq_true_eq]
        by_contra h
        push Not at h
        exact hab.ne (h.1.trans h.2.symm)
  have h2 : monotoneTwoCNFFn G (Function.update (fun w => decide (w ≠ v)) u false) = false := by
    cases h : monotoneTwoCNFFn G (Function.update (fun w => decide (w ≠ v)) u false)
    · rfl
    · rw [monotoneTwoCNFFn_eq_true_iff] at h
      have := h u v huv
      simp [Function.update_of_ne huv.ne.symm] at this
  rw [h1, h2]
  decide

/-- If `G` has no isolated vertices, then `obddSize (φ(G)) ≥ |V(G)|`. -/
theorem card_le_obddSize_of_no_isolated [Fintype V] {G : SimpleGraph V}
    (hno : ∀ u : V, ∃ v : V, G.Adj u v) :
    Fintype.card V ≤ obddSize (monotoneTwoCNFFn G) := by
  classical
  have h := card_essential_le_obddSize (monotoneTwoCNFFn G) Finset.univ fun u _ => by
    obtain ⟨v, huv⟩ := hno u
    exact isEssential_monotoneTwoCNFFn_of_adj huv
  simpa using h

end MonotoneTwoCNF

section TracesAndLemma6

variable {V : Type*}

/-- `ISET_G(U)`: the family of all independent subsets of `U` in `G` (Definition 4). -/
noncomputable def isets (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

theorem mem_isets {G : SimpleGraph V} {U S : Finset V} :
    S ∈ isets G U ↔ S ⊆ U ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  classical
  simp [isets]

theorem empty_mem_isets (G : SimpleGraph V) (U : Finset V) : ∅ ∈ isets G U := by
  rw [mem_isets]
  exact ⟨Finset.empty_subset U, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- The trace `N_G(S) ∩ (V \ U)` of a subset `S ⊆ U` into `V \ U`. -/
noncomputable def trace [Fintype V] (G : SimpleGraph V) (U S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∉ U ∧ ∃ u ∈ S, G.Adj u v

theorem mem_trace [Fintype V] {G : SimpleGraph V} {U S : Finset V} {v : V} :
    v ∈ trace G U S ↔ v ∉ U ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [trace]

theorem trace_empty [Fintype V] (G : SimpleGraph V) (U : Finset V) : trace G U ∅ = ∅ := by
  ext v
  simp [mem_trace]

theorem trace_union [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U S₁ S₂ : Finset V) :
    trace G U (S₁ ∪ S₂) = trace G U S₁ ∪ trace G U S₂ := by
  ext v
  simp only [mem_trace, Finset.mem_union]
  constructor
  · rintro ⟨hv, u, hu | hu, huv⟩
    · exact Or.inl ⟨hv, u, hu, huv⟩
    · exact Or.inr ⟨hv, u, hu, huv⟩
  · rintro (⟨hv, u, hu, huv⟩ | ⟨hv, u, hu, huv⟩)
    · exact ⟨hv, u, Or.inl hu, huv⟩
    · exact ⟨hv, u, Or.inr hu, huv⟩

theorem trace_mono [Fintype V] {G : SimpleGraph V} {U S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    trace G U S₁ ⊆ trace G U S₂ := by
  intro v hv
  rw [mem_trace] at hv ⊢
  obtain ⟨hvU, u, hu, huv⟩ := hv
  exact ⟨hvU, u, h hu, huv⟩

/-- `TRACES_G(U) = { N_G(S) ∩ (V \ U) | S ∈ ISET_G(U) }` (Definition 4). -/
noncomputable def traces [Fintype V] (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) := by
  classical
  exact (isets G U).image (trace G U)

theorem mem_traces [Fintype V] {G : SimpleGraph V} {U T : Finset V} :
    T ∈ traces G U ↔ ∃ S ∈ isets G U, trace G U S = T := by
  classical
  simp [traces]

/-- The assignment `A(S)` setting vertices in `S` to `false` and all others to `true`. -/
def assignOfNegSet [DecidableEq V] (S : Finset V) : V → Bool :=
  fun v => decide (v ∉ S)

theorem assignOfNegSet_eq_true [DecidableEq V] {S : Finset V} {v : V} :
    assignOfNegSet S v = true ↔ v ∉ S := by
  simp [assignOfNegSet]

theorem isExtendable_monotoneTwoCNFFn_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (a : V → Bool) :
    IsExtendable (monotoneTwoCNFFn G) U a ↔
      (U.filter fun v => a v = false) ∈ isets G U := by
  rw [isExtendable_iff, mem_isets]
  constructor
  · rintro ⟨b, hb⟩
    rw [monotoneTwoCNFFn_eq_true_iff] at hb
    refine ⟨Finset.filter_subset _ U, fun u hu v hv huv => ?_⟩
    simp only [Finset.mem_filter] at hu hv
    have h := hb u v huv
    simp [hu.1, hv.1, hu.2, hv.2] at h
  · rintro ⟨_, hind⟩
    refine ⟨fun _ => true, ?_⟩
    rw [monotoneTwoCNFFn_eq_true_iff]
    intro u v huv
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simp only [mergeAssign_of_mem hu, mergeAssign_of_mem hv]
      by_contra h
      push Not at h
      have hu' : a u = false := Bool.eq_false_iff.mpr h.1
      have hv' : a v = false := Bool.eq_false_iff.mpr h.2
      exact hind u (Finset.mem_filter.mpr ⟨hu, hu'⟩) v (Finset.mem_filter.mpr ⟨hv, hv'⟩) huv
    · simp [hv]
    · simp [hu]
    · simp [hu]

theorem residualFn_assignOfNegSet_eq_true_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {S : Finset V} (hS : S ∈ isets G U) (b : V → Bool) :
    residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S) b = true ↔
      (∀ v ∈ trace G U S, b v = true) ∧
      (∀ u v : V, u ∉ U → v ∉ U → G.Adj u v → b u = true ∨ b v = true) := by
  rw [residualFn_apply, monotoneTwoCNFFn_eq_true_iff]
  rw [mem_isets] at hS
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun u v hu hv huv => ?_⟩
    · rw [mem_trace] at hv
      obtain ⟨hvU, u, huS, huv⟩ := hv
      have := h u v huv
      simpa [hS.1 huS, hvU, assignOfNegSet, huS] using this
    · have := h u v huv
      simpa [hu, hv] using this
  · rintro ⟨htr, hout⟩ u v huv
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simp only [mergeAssign_of_mem hu, mergeAssign_of_mem hv, assignOfNegSet_eq_true]
      by_contra h
      push Not at h
      exact hS.2 u h.1 v h.2 huv
    · simp only [mergeAssign_of_mem hu, mergeAssign_of_notMem hv, assignOfNegSet_eq_true]
      by_cases huS : u ∈ S
      · exact Or.inr (htr v (mem_trace.mpr ⟨hv, u, huS, huv⟩))
      · exact Or.inl huS
    · simp only [mergeAssign_of_notMem hu, mergeAssign_of_mem hv, assignOfNegSet_eq_true]
      by_cases hvS : v ∈ S
      · exact Or.inl (htr u (mem_trace.mpr ⟨hu, v, hvS, huv.symm⟩))
      · exact Or.inr hvS
    · simp only [mergeAssign_of_notMem hu, mergeAssign_of_notMem hv]
      exact hout u v hu hv huv

theorem residualFn_assignOfNegSet_eq_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {S₁ S₂ : Finset V}
    (h₁ : S₁ ∈ isets G U) (h₂ : S₂ ∈ isets G U) :
    residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S₁) =
      residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S₂) ↔
      trace G U S₁ = trace G U S₂ := by
  constructor
  · intro hfun
    ext v
    constructor <;> intro hv
    · by_contra hv₂
      let b : V → Bool := fun w => decide (w ≠ v)
      have hb₂ : residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S₂) b = true := by
        rw [residualFn_assignOfNegSet_eq_true_iff G U h₂]
        refine ⟨fun w hw => ?_, fun x y _ _ hxy => ?_⟩
        · simp only [b, decide_eq_true_eq]
          rintro rfl
          exact hv₂ hw
        · simp only [b, decide_eq_true_eq]
          by_contra hxy'
          push Not at hxy'
          exact hxy.ne (hxy'.1.trans hxy'.2.symm)
      rw [← hfun] at hb₂
      rw [residualFn_assignOfNegSet_eq_true_iff G U h₁] at hb₂
      have := hb₂.1 v hv
      simp [b] at this
    · by_contra hv₁
      let b : V → Bool := fun w => decide (w ≠ v)
      have hb₁ : residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S₁) b = true := by
        rw [residualFn_assignOfNegSet_eq_true_iff G U h₁]
        refine ⟨fun w hw => ?_, fun x y _ _ hxy => ?_⟩
        · simp only [b, decide_eq_true_eq]
          rintro rfl
          exact hv₁ hw
        · simp only [b, decide_eq_true_eq]
          by_contra hxy'
          push Not at hxy'
          exact hxy.ne (hxy'.1.trans hxy'.2.symm)
      rw [hfun] at hb₁
      rw [residualFn_assignOfNegSet_eq_true_iff G U h₂] at hb₁
      have := hb₁.1 v hv
      simp [b] at this
  · intro htr
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [residualFn_assignOfNegSet_eq_true_iff G U h₁,
      residualFn_assignOfNegSet_eq_true_iff G U h₂, htr]

/-- **Lemma 6**: For `φ = φ(G)` and any subset `U ⊆ V(G)`, `|BF_φ(U)| = |TRACES_G(U)|`. -/
theorem card_satResiduals_eq_card_traces [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    (satResiduals (monotoneTwoCNFFn G) U).card = (traces G U).card := by
  classical
  have hsat : satResiduals (monotoneTwoCNFFn G) U =
      (isets G U).image (fun S => residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S)) := by
    ext g
    rw [mem_satResiduals, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [isExtendable_monotoneTwoCNFFn_iff] at ha
      refine ⟨U.filter fun v => a v = false, ha, ?_⟩
      refine residualFn_congr fun v hv => ?_
      simp only [assignOfNegSet, Finset.mem_filter, hv, true_and]
      cases a v <;> rfl
    · rintro ⟨S, hS, rfl⟩
      refine ⟨assignOfNegSet S, ?_, rfl⟩
      rw [isExtendable_monotoneTwoCNFFn_iff]
      have hsub : (U.filter fun v => assignOfNegSet S v = false) = S := by
        ext v
        simp only [Finset.mem_filter, assignOfNegSet, decide_eq_false_iff_not, not_not]
        exact ⟨fun h => h.2, fun hv => ⟨(mem_isets.mp hS).1 hv, hv⟩⟩
      rwa [hsub]
  rw [hsat]
  have htr_eq : traces G U = (isets G U).image (trace G U) := by
    ext T
    rw [mem_traces, Finset.mem_image]
  rw [htr_eq]
  let f₁ : Finset V → ((V → Bool) → Bool) := fun S =>
    residualFn (monotoneTwoCNFFn G) U (assignOfNegSet S)
  let f₂ : Finset V → Finset V := trace G U
  refine Finset.card_bij (fun g hg => f₂ (Finset.mem_image.mp hg).choose) ?_ ?_ ?_
  · intro g hg
    exact Finset.mem_image_of_mem f₂ (Finset.mem_image.mp hg).choose_spec.1
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 := (Finset.mem_image.mp hg₁).choose_spec
    have h2 := (Finset.mem_image.mp hg₂).choose_spec
    rw [← h1.2, ← h2.2]
    exact (residualFn_assignOfNegSet_eq_iff G U h1.1 h2.1).mpr heq
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨f₁ S, Finset.mem_image_of_mem f₁ hS, ?_⟩
    have hc := (Finset.mem_image.mp (Finset.mem_image_of_mem f₁ hS)).choose_spec
    exact (residualFn_assignOfNegSet_eq_iff G U hc.1 hS).mp hc.2

end TracesAndLemma6

section InducedMatchingsAndWidths

variable {V : Type*}

/-- An edge set `M` is an induced matching of `G` if every element of `M` is an edge of `G`,
and distinct edges of `M` share no vertices and have no cross-edges in `G`. -/
@[expose] def IsInducedMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v

/-- `M` is an induced `(U, V \ U)`-matching of `G` (Definition 7): `M` is an induced matching of
`G` and every edge of `M` has one endpoint in `U` and one endpoint outside `U`. -/
@[expose] def IsCutInducedMatching (G : SimpleGraph V) (U : Finset V)
    (M : Finset (Sym2 V)) : Prop :=
  IsInducedMatching G M ∧ ∀ e ∈ M, ∃ u ∈ U, ∃ v, v ∉ U ∧ e = s(u, v)

theorem isCutInducedMatching_empty (G : SimpleGraph V) (U : Finset V) :
    IsCutInducedMatching G U ∅ :=
  ⟨⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩,
    fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsCutInducedMatching.subset {G : SimpleGraph V} {U : Finset V}
    {M₁ M₂ : Finset (Sym2 V)} (h : IsCutInducedMatching G U M₂) (hsub : M₁ ⊆ M₂) :
    IsCutInducedMatching G U M₁ :=
  ⟨⟨fun e he => h.1.1 e (hsub he),
    fun _ he₁ _ he₂ hne _ hu _ hv => h.1.2 (hsub he₁) (hsub he₂) hne hu hv⟩,
    fun e he => h.2 e (hsub he)⟩

/-- `U(M)`: the endpoints in `U` of the edges of a `(U, V \ U)`-matching `M` (Definition 7). -/
noncomputable def matchingLeftEnds (U : Finset V) (M : Finset (Sym2 V)) : Finset V := by
  classical
  exact U.filter fun u => ∃ e ∈ M, u ∈ e

theorem mem_matchingLeftEnds {U : Finset V} {M : Finset (Sym2 V)} {u : V} :
    u ∈ matchingLeftEnds U M ↔ u ∈ U ∧ ∃ e ∈ M, u ∈ e := by
  classical
  simp [matchingLeftEnds]

/-- The `U`-endpoints of any induced `(U, V \ U)`-matching form an independent subset of `U`. -/
theorem matchingLeftEnds_mem_isets {G : SimpleGraph V} {U : Finset V} {M : Finset (Sym2 V)}
    (hM : IsCutInducedMatching G U M) :
    matchingLeftEnds U M ∈ isets G U := by
  rw [mem_isets]
  refine ⟨fun u hu => (mem_matchingLeftEnds.mp hu).1, fun u₁ hu₁ u₂ hu₂ hadj => ?_⟩
  rw [mem_matchingLeftEnds] at hu₁ hu₂
  obtain ⟨hu₁U, e₁, he₁, hu₁e⟩ := hu₁
  obtain ⟨hu₂U, e₂, he₂, hu₂e⟩ := hu₂
  by_cases he : e₁ = e₂
  · subst he
    obtain ⟨a, haU, b, hbU, rfl⟩ := hM.2 e₁ he₁
    rcases Sym2.mem_iff.mp hu₁e with rfl | rfl <;> rcases Sym2.mem_iff.mp hu₂e with rfl | rfl
    · exact hadj.ne rfl
    · exact hbU hu₂U
    · exact hbU hu₁U
    · exact hbU hu₁U
  · exact (hM.1.2 he₁ he₂ he hu₁e hu₂e).2 hadj

/-- The cardinality of `U(M)` equals `|M|` for any induced `(U, V \ U)`-matching `M`. -/
theorem card_matchingLeftEnds {G : SimpleGraph V} {U : Finset V} {M : Finset (Sym2 V)}
    (hM : IsCutInducedMatching G U M) :
    (matchingLeftEnds U M).card = M.card := by
  classical
  refine Finset.card_bij (fun u hu => (mem_matchingLeftEnds.mp hu).2.choose) ?_ ?_ ?_
  · intro u hu
    exact (mem_matchingLeftEnds.mp hu).2.choose_spec.1
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (mem_matchingLeftEnds.mp hu₁).2.choose_spec
    have h2 := (mem_matchingLeftEnds.mp hu₂).2.choose_spec
    have hu₁U := (mem_matchingLeftEnds.mp hu₁).1
    have hu₂U := (mem_matchingLeftEnds.mp hu₂).1
    obtain ⟨a, haU, b, hbU, hab⟩ := hM.2 _ h1.1
    have hm1 : u₁ ∈ s(a, b) := hab ▸ h1.2
    have hm2 : u₂ ∈ s(a, b) := hab ▸ (heq ▸ h2.2)
    rcases Sym2.mem_iff.mp hm1 with rfl | rfl
    · rcases Sym2.mem_iff.mp hm2 with rfl | rfl
      · rfl
      · exact absurd hu₂U hbU
    · exact absurd hu₁U hbU
  · intro e he
    obtain ⟨u, huU, v, hvU, rfl⟩ := hM.2 e he
    have hu : u ∈ matchingLeftEnds U M := mem_matchingLeftEnds.mpr ⟨huU, s(u, v), he, by simp⟩
    refine ⟨u, hu, ?_⟩
    have hc := (mem_matchingLeftEnds.mp hu).2.choose_spec
    by_contra hne
    exact (hM.1.2 hc.1 he hne hc.2 (by simp)).1 rfl

/-- An independent subset `S ⊆ U` enables an induced `(U, V \ U)`-matching if `S = U(M)` for some
induced `(U, V \ U)`-matching `M` (Definition 7). -/
@[expose] def EnablesInducedMatching (G : SimpleGraph V) (U S : Finset V) : Prop :=
  S ∈ isets G U ∧ ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧ matchingLeftEnds U M = S

theorem enablesInducedMatching_empty (G : SimpleGraph V) (U : Finset V) :
    EnablesInducedMatching G U ∅ :=
  ⟨empty_mem_isets G U, ∅, isCutInducedMatching_empty G U, by
    ext u
    simp [mem_matchingLeftEnds]⟩

/-- Any subset of a set enabling an induced `(U, V \ U)`-matching also enables one. -/
theorem EnablesInducedMatching.subset {G : SimpleGraph V} {U S₁ S₂ : Finset V}
    (h : EnablesInducedMatching G U S₂) (hsub : S₁ ⊆ S₂) :
    EnablesInducedMatching G U S₁ := by
  classical
  obtain ⟨hS₂, M, hM, rfl⟩ := h
  let M₁ := M.filter fun e => ∃ u ∈ S₁, u ∈ e
  have hM₁_sub : M₁ ⊆ M := Finset.filter_subset _ M
  have hM₁ : IsCutInducedMatching G U M₁ := hM.subset hM₁_sub
  refine ⟨?_, M₁, hM₁, ?_⟩
  · rw [mem_isets] at hS₂ ⊢
    exact ⟨hsub.trans hS₂.1, fun u hu v hv => hS₂.2 u (hsub hu) v (hsub hv)⟩
  · ext u
    rw [mem_matchingLeftEnds]
    constructor
    · rintro ⟨huU, e, heM₁, hue⟩
      obtain ⟨heM, w, hwS₁, hwe⟩ := Finset.mem_filter.mp heM₁
      have hwU : w ∈ U := (mem_matchingLeftEnds.mp (hsub hwS₁)).1
      obtain ⟨a, haU, b, hbU, rfl⟩ := hM.2 e heM
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact hwS₁
        · exact absurd hwU hbU
      · exact absurd huU hbU
    · intro huS₁
      obtain ⟨huU, e, heM, hue⟩ := mem_matchingLeftEnds.mp (hsub huS₁)
      exact ⟨huU, e, Finset.mem_filter.mpr ⟨heM, u, huS₁, hue⟩, hue⟩

/-- `G^U`, the upper subgraph of `G` with respect to `U` (Definition 8):
obtained from `G` by deleting all edges with both endpoints outside `U`. -/
@[expose] def upperSubgraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ U ∨ y ∈ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `G[U, V \ U]`, the bipartite cut subgraph of `G` with respect to `U` (Definition 23):
retaining only edges with one endpoint in `U` and the other outside `U`. -/
@[expose] def cutSubgraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cutSubgraph_le_upperSubgraph (G : SimpleGraph V) (U : Finset V) :
    cutSubgraph G U ≤ upperSubgraph G U := by
  intro x y ⟨hxy, hcut⟩
  exact ⟨hxy, hcut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩

theorem upperSubgraph_le (G : SimpleGraph V) (U : Finset V) :
    upperSubgraph G U ≤ G :=
  fun _ _ h => h.1

/-- `V \ U` is an independent set in `G^U`. -/
theorem upperSubgraph_compl_indep (G : SimpleGraph V) (U : Finset V) :
    ∀ u v : V, u ∉ U → v ∉ U → ¬ (upperSubgraph G U).Adj u v := by
  intro u v hu hv ⟨_, hor⟩
  rcases hor with h | h
  · exact hu h
  · exact hv h

/-- `G` and `G^U` have identical traces from `U`. -/
theorem traces_upperSubgraph [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    traces (upperSubgraph G U) U = traces G U := by
  have hisets : isets (upperSubgraph G U) U = isets G U := by
    ext S
    simp only [mem_isets, upperSubgraph]
    constructor
    · rintro ⟨hsub, hind⟩
      exact ⟨hsub, fun u hu v hv hadj => hind u hu v hv ⟨hadj, Or.inl (hsub hu)⟩⟩
    · rintro ⟨hsub, hind⟩
      exact ⟨hsub, fun u hu v hv hadj => hind u hu v hv hadj.1⟩
  have htr : ∀ S ⊆ U, trace (upperSubgraph G U) U S = trace G U S := by
    intro S hsub
    ext v
    simp only [mem_trace, upperSubgraph]
    constructor
    · rintro ⟨hv, u, hu, hadj, _⟩
      exact ⟨hv, u, hu, hadj⟩
    · rintro ⟨hv, u, hu, hadj⟩
      exact ⟨hv, u, hu, hadj, Or.inl (hsub hu)⟩
  ext T
  simp only [mem_traces, hisets]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, (htr S (mem_isets.mp hS).1).symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, htr S (mem_isets.mp hS).1⟩

/-- Every induced `(U, V \ U)`-matching of `G` is also one of `G^U`. -/
theorem IsCutInducedMatching.to_upperSubgraph {G : SimpleGraph V} {U : Finset V}
    {M : Finset (Sym2 V)} (hM : IsCutInducedMatching G U M) :
    IsCutInducedMatching (upperSubgraph G U) U M := by
  refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv => ?_⟩, hM.2⟩
  · obtain ⟨u, huU, v, _, rfl⟩ := hM.2 e he
    have hadj : G.Adj u v := hM.1.1 s(u, v) he
    exact ⟨hadj, Or.inl huU⟩
  · obtain ⟨huv, hnadj⟩ := hM.1.2 he₁ he₂ hne hu hv
    exact ⟨huv, fun h => hnadj h.1⟩

/-- Every induced `(U, V \ U)`-matching of `G^U` is also one of `G[U, V \ U]`. -/
theorem IsCutInducedMatching.to_cutSubgraph {G : SimpleGraph V} {U : Finset V}
    {M : Finset (Sym2 V)} (hM : IsCutInducedMatching (upperSubgraph G U) U M) :
    IsCutInducedMatching (cutSubgraph G U) U M := by
  refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv => ?_⟩, hM.2⟩
  · obtain ⟨u, huU, v, hvU, rfl⟩ := hM.2 e he
    have hadj : (upperSubgraph G U).Adj u v := hM.1.1 s(u, v) he
    exact ⟨hadj.1, Or.inl ⟨huU, hvU⟩⟩
  · obtain ⟨huv, hnadj⟩ := hM.1.2 he₁ he₂ hne hu hv
    exact ⟨huv, fun h => hnadj (cutSubgraph_le_upperSubgraph G U h)⟩

/-- Size of the largest induced `(U, V \ U)`-matching of `G`. -/
noncomputable def maxCutInducedMatching (G : SimpleGraph V) (U : Finset V) : ℕ :=
  sSup { k : ℕ | ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧ M.card = k }

theorem bddAbove_cutInducedMatching_sizes (G : SimpleGraph V) (U : Finset V) :
    BddAbove { k : ℕ | ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧ M.card = k } := by
  refine ⟨U.card, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  rw [← card_matchingLeftEnds hM]
  exact Finset.card_le_card fun u hu => (mem_matchingLeftEnds.mp hu).1

theorem maxCutInducedMatching_le_iff {G : SimpleGraph V} {U : Finset V} {k : ℕ} :
    maxCutInducedMatching G U ≤ k ↔
      ∀ M : Finset (Sym2 V), IsCutInducedMatching G U M → M.card ≤ k := by
  have hne : { m : ℕ | ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧ M.card = m }.Nonempty :=
    ⟨0, ∅, isCutInducedMatching_empty G U, rfl⟩
  rw [maxCutInducedMatching, csSup_le_iff (bddAbove_cutInducedMatching_sizes G U) hne]
  constructor
  · intro h M hM
    exact h M.card ⟨M, hM, rfl⟩
  · rintro h m ⟨M, hM, rfl⟩
    exact h M hM

theorem le_maxCutInducedMatching_of_matching {G : SimpleGraph V} {U : Finset V}
    {M : Finset (Sym2 V)} (hM : IsCutInducedMatching G U M) :
    M.card ≤ maxCutInducedMatching G U :=
  le_csSup (bddAbove_cutInducedMatching_sizes G U) ⟨M, hM, rfl⟩

theorem exists_maxCutInducedMatching (G : SimpleGraph V) (U : Finset V) :
    ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧
      M.card = maxCutInducedMatching G U := by
  have hne : { m : ℕ | ∃ M : Finset (Sym2 V), IsCutInducedMatching G U M ∧ M.card = m }.Nonempty :=
    ⟨0, ∅, isCutInducedMatching_empty G U, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_cutInducedMatching_sizes G U)

/-- Width of a vertex permutation `π` with respect to a prefix-subgraph map `sub`. -/
noncomputable def permWidth [Fintype V] (sub : Finset V → SimpleGraph V)
    (π : Fin (Fintype.card V) ≃ V) : ℕ :=
  Finset.univ.sup fun i : Fin (Fintype.card V + 1) =>
    maxCutInducedMatching (sub (prefixSet π i.val)) (prefixSet π i.val)

theorem permWidth_le_iff [Fintype V] {sub : Finset V → SimpleGraph V}
    {π : Fin (Fintype.card V) ≃ V} {k : ℕ} :
    permWidth sub π ≤ k ↔
      ∀ i ≤ Fintype.card V,
        maxCutInducedMatching (sub (prefixSet π i)) (prefixSet π i) ≤ k := by
  rw [permWidth, Finset.sup_le_iff]
  constructor
  · intro h i hi
    exact h ⟨i, Nat.lt_succ_of_le hi⟩ (Finset.mem_univ _)
  · intro h i _
    exact h i.val (Nat.le_of_lt_succ i.isLt)

theorem exists_prefix_le_permWidth [Fintype V] (sub : Finset V → SimpleGraph V)
    (π : Fin (Fintype.card V) ≃ V) :
    ∃ i ≤ Fintype.card V,
      permWidth sub π = maxCutInducedMatching (sub (prefixSet π i)) (prefixSet π i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin (Fintype.card V + 1))) Finset.univ_nonempty
    (fun i : Fin (Fintype.card V + 1) =>
      maxCutInducedMatching (sub (prefixSet π i.val)) (prefixSet π i.val))
  exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩

/-- Linear Upper Maximum Induced Matching Width `lu(G)` (Definition 9). -/
noncomputable def luMimWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, permWidth (upperSubgraph G) π = k }

/-- Linear Maximum Induced Matching Width `lmimw(G)` (Definition 23). -/
noncomputable def lmimWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, permWidth (cutSubgraph G) π = k }

/-- Linear Special Induced Matching Width `lsimw(G)` (Definition 23). -/
noncomputable def lsimWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, permWidth (fun _ => G) π = k }

private theorem width_set_nonempty [Fintype V] (sub : Finset V → SimpleGraph V) :
    { k : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, permWidth sub π = k }.Nonempty :=
  ⟨permWidth sub (Fintype.equivFin V).symm, (Fintype.equivFin V).symm, rfl⟩

theorem exists_perm_luMimWidth [Fintype V] (G : SimpleGraph V) :
    ∃ π : Fin (Fintype.card V) ≃ V, permWidth (upperSubgraph G) π = luMimWidth G :=
  Nat.sInf_mem (width_set_nonempty (upperSubgraph G))

theorem luMimWidth_le_permWidth [Fintype V] (G : SimpleGraph V) (π : Fin (Fintype.card V) ≃ V) :
    luMimWidth G ≤ permWidth (upperSubgraph G) π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem le_luMimWidth_of_forall_perm [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ π : Fin (Fintype.card V) ≃ V, k ≤ permWidth (upperSubgraph G) π) :
    k ≤ luMimWidth G := by
  refine le_csInf (width_set_nonempty (upperSubgraph G)) ?_
  rintro m ⟨π, rfl⟩
  exact h π

theorem lmimWidth_le_permWidth [Fintype V] (G : SimpleGraph V) (π : Fin (Fintype.card V) ≃ V) :
    lmimWidth G ≤ permWidth (cutSubgraph G) π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem le_lmimWidth_of_forall_perm [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ π : Fin (Fintype.card V) ≃ V, k ≤ permWidth (cutSubgraph G) π) :
    k ≤ lmimWidth G := by
  refine le_csInf (width_set_nonempty (cutSubgraph G)) ?_
  rintro m ⟨π, rfl⟩
  exact h π

theorem lsimWidth_le_permWidth [Fintype V] (G : SimpleGraph V) (π : Fin (Fintype.card V) ≃ V) :
    lsimWidth G ≤ permWidth (fun _ => G) π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem le_lsimWidth_of_forall_perm [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ π : Fin (Fintype.card V) ≃ V, k ≤ permWidth (fun _ => G) π) :
    k ≤ lsimWidth G := by
  refine le_csInf (width_set_nonempty (fun _ => G)) ?_
  rintro m ⟨π, rfl⟩
  exact h π

/-- Section 3 ordering: `lsimw(G) ≤ lu(G)`. -/
theorem lsimWidth_le_luMimWidth [Fintype V] (G : SimpleGraph V) :
    lsimWidth G ≤ luMimWidth G := by
  obtain ⟨π, hπ⟩ := exists_perm_luMimWidth G
  refine (lsimWidth_le_permWidth G π).trans (hπ ▸ ?_)
  rw [permWidth_le_iff]
  intro i hi
  rw [maxCutInducedMatching_le_iff]
  intro M hM
  calc
    M.card ≤ maxCutInducedMatching (upperSubgraph G (prefixSet π i)) (prefixSet π i) :=
      le_maxCutInducedMatching_of_matching hM.to_upperSubgraph
    _ ≤ permWidth (upperSubgraph G) π :=
      permWidth_le_iff.mp (le_refl (permWidth (upperSubgraph G) π)) i hi

/-- Section 3 ordering: `lu(G) ≤ lmimw(G)`. -/
theorem luMimWidth_le_lmimWidth [Fintype V] (G : SimpleGraph V) :
    luMimWidth G ≤ lmimWidth G := by
  obtain ⟨π, hπ⟩ := Nat.sInf_mem (width_set_nonempty (cutSubgraph G))
  have hπ' : permWidth (cutSubgraph G) π = lmimWidth G := hπ
  refine (luMimWidth_le_permWidth G π).trans (hπ' ▸ ?_)
  rw [permWidth_le_iff]
  intro i hi
  rw [maxCutInducedMatching_le_iff]
  intro M hM
  calc
    M.card ≤ maxCutInducedMatching (cutSubgraph G (prefixSet π i)) (prefixSet π i) :=
      le_maxCutInducedMatching_of_matching hM.to_cutSubgraph
    _ ≤ permWidth (cutSubgraph G) π :=
      permWidth_le_iff.mp (le_refl (permWidth (cutSubgraph G) π)) i hi

/-- If `G` has at least one edge, then `1 ≤ lsimw(G)`. -/
theorem one_le_lsimWidth_of_adj [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    1 ≤ lsimWidth G := by
  refine le_lsimWidth_of_forall_perm fun π => ?_
  have hne : (π.symm u).val ≠ (π.symm v).val := fun h =>
    huv.ne (π.symm.injective (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · let k := (π.symm u).val + 1
    have hk : k ≤ Fintype.card V := (π.symm u).isLt
    have hu : u ∈ prefixSet π k := by simp [k]
    have hv : v ∉ prefixSet π k := by simp [k]; omega
    have hM : IsCutInducedMatching G (prefixSet π k) {s(u, v)} := by
      refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩, fun e he => ?_⟩
      · rw [Finset.mem_singleton.mp he]; exact huv
      · exfalso; exact hne ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm)
      · rw [Finset.mem_singleton.mp he]
        exact ⟨u, hu, v, hv, rfl⟩
    calc
      1 = ({s(u, v)} : Finset (Sym2 V)).card := by simp
      _ ≤ maxCutInducedMatching G (prefixSet π k) := le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (fun _ => G) π :=
        permWidth_le_iff.mp (le_refl (permWidth (fun _ => G) π)) k hk
  · let k := (π.symm v).val + 1
    have hk : k ≤ Fintype.card V := (π.symm v).isLt
    have hv : v ∈ prefixSet π k := by simp [k]
    have hu : u ∉ prefixSet π k := by simp [k]; omega
    have hM : IsCutInducedMatching G (prefixSet π k) {s(v, u)} := by
      refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩, fun e he => ?_⟩
      · rw [Finset.mem_singleton.mp he]; exact huv.symm
      · exfalso; exact hne ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm)
      · rw [Finset.mem_singleton.mp he]
        exact ⟨v, hv, u, hu, rfl⟩
    calc
      1 = ({s(v, u)} : Finset (Sym2 V)).card := by simp
      _ ≤ maxCutInducedMatching G (prefixSet π k) := le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (fun _ => G) π :=
        permWidth_le_iff.mp (le_refl (permWidth (fun _ => G) π)) k hk

theorem one_le_luMimWidth_of_adj [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    1 ≤ luMimWidth G :=
  (one_le_lsimWidth_of_adj huv).trans (lsimWidth_le_luMimWidth G)

/-- Induced-subgraph monotonicity of `luMimWidth`: if `f : H ↪g G` is an induced subgraph
embedding, then `lu(H) ≤ lu(G)`. -/
theorem luMimWidth_embedding_le [Fintype V] {W : Type*} [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    luMimWidth H ≤ luMimWidth G := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_luMimWidth G
  let linOrd : LinearOrder W :=
    LinearOrder.lift' (fun w => (π.symm (f w)).val) fun w₁ w₂ h =>
      f.injective (π.symm.injective (Fin.ext h))
  let πH : Fin (Fintype.card W) ≃ W :=
    let _ := linOrd
    (monoEquivOfFin W rfl).toEquiv
  have hmono : StrictMono (fun i : Fin (Fintype.card W) => (π.symm (f (πH i))).val) := by
    let _ := linOrd
    intro i j hij
    exact (monoEquivOfFin W rfl).strictMono hij
  refine (luMimWidth_le_permWidth H πH).trans (hπ ▸ ?_)
  rw [permWidth_le_iff]
  intro i hi
  rw [maxCutInducedMatching_le_iff]
  intro M hM
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hM0 : M = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨u, hu, _, _, _⟩ := hM.2 e he
      simp [prefixSet_zero] at hu
    simp [hM0]
  · have hi1 : i - 1 < Fintype.card W := by omega
    let k := (π.symm (f (πH ⟨i - 1, hi1⟩))).val + 1
    have hk : k ≤ Fintype.card V := (π.symm (f (πH ⟨i - 1, hi1⟩))).isLt
    have hmem_iff : ∀ w : W, f w ∈ prefixSet π k ↔ w ∈ prefixSet πH i := by
      intro w
      rw [mem_prefixSet, mem_prefixSet]
      have hw : πH (πH.symm w) = w := πH.apply_symm_apply w
      constructor
      · intro hlt
        by_contra hge
        have hlt' : (⟨i - 1, hi1⟩ : Fin (Fintype.card W)) < πH.symm w := by
          change i - 1 < (πH.symm w).val
          omega
        have h1 : (π.symm (f (πH ⟨i - 1, hi1⟩))).val < (π.symm (f (πH (πH.symm w)))).val :=
          hmono hlt'
        rw [hw] at h1
        omega
      · intro hlt
        have hle : πH.symm w ≤ ⟨i - 1, hi1⟩ := by
          change (πH.symm w).val ≤ i - 1
          omega
        have h1 : (π.symm (f (πH (πH.symm w)))).val ≤ (π.symm (f (πH ⟨i - 1, hi1⟩))).val :=
          hmono.monotone hle
        rw [hw] at h1
        omega
    let M' : Finset (Sym2 V) := M.image (Sym2.map f)
    have hcard : M'.card = M.card :=
      Finset.card_image_of_injective M (Sym2.map.injective f.injective)
    have hM' : IsCutInducedMatching (upperSubgraph G (prefixSet π k)) (prefixSet π k) M' := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨u, hu, v, hv, rfl⟩ := hM.2 e he
        have hadj : (upperSubgraph H (prefixSet πH i)).Adj u v := hM.1.1 s(u, v) he
        exact ⟨f.map_adj_iff.mpr hadj.1, Or.inl ((hmem_iff u).mpr hu)⟩
      · intro e₁' he₁' e₂' he₂' hne' x hx y hy
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
        have hne : e₁ ≠ e₂ := fun h => hne' (congrArg (Sym2.map f) h)
        rw [Sym2.mem_map] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        obtain ⟨huv, hnadj⟩ := hM.1.2 he₁ he₂ hne hu hv
        refine ⟨f.injective.ne huv, fun hadj => hnadj ?_⟩
        refine ⟨f.map_adj_iff.mp hadj.1, ?_⟩
        rcases hadj.2 with hfu | hfv
        · exact Or.inl ((hmem_iff u).mp hfu)
        · exact Or.inr ((hmem_iff v).mp hfv)
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨u, hu, v, hv, rfl⟩ := hM.2 e he
        exact ⟨f u, (hmem_iff u).mpr hu, f v, fun hfv => hv ((hmem_iff v).mp hfv), rfl⟩
    calc
      M.card = M'.card := hcard.symm
      _ ≤ maxCutInducedMatching (upperSubgraph G (prefixSet π k)) (prefixSet π k) :=
        le_maxCutInducedMatching_of_matching hM'
      _ ≤ permWidth (upperSubgraph G) π :=
        permWidth_le_iff.mp (le_refl (permWidth (upperSubgraph G) π)) k hk

end InducedMatchingsAndWidths

end Papers.lipics_ipec_2021_25
