module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Degeneracy Bounds for List and Correspondence Packing

This module formalizes the degeneracy bounds and extremal constructions for list packing and
correspondence (DP) packing using standard Lean axioms:

- Greedy Hall-marriage upper bounds `χ_c⋆(G) ≤ 2 δ⋆(G)` and `χ_ℓ⋆(G) ≤ 2 δ⋆(G)` for graphs with
  `1 ≤ δ⋆(G)` (repaired from the unguarded statement), together with the nonempty edgeless
  counterexample `K_1` (`δ⋆ = 0`, `χ_ℓ⋆ = χ_c⋆ = 1`).
- Tightness of the correspondence packing degeneracy bound on canonical complete bipartite graphs
  `K_{d, ((2d - 1)!)^{d - 1}}` for `d ≥ 2`.
- Existence of `d`-degenerate graphs with `χ_ℓ⋆(G) ≥ d + 2` for every `d ≥ 2` via iterated
  shift layers implementing cyclic permutations.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset

section Degeneracy

variable {V : Type*}

/-- Every `d`-degenerate graph is `(2 * d)`-correspondence-packable, proved by greedy induction
along a degeneracy ordering using Hall's marriage theorem. -/
theorem isDPPackable_two_mul_of_isDegenerate {G : SimpleGraph V} {d : ℕ}
    (hdeg : G.IsDegenerate d) :
    IsDPPackable G (2 * d) := by
  classical
  rw [isDPPackable_iff]
  intro C
  rw [SimpleGraph.isDegenerate_iff] at hdeg
  obtain ⟨ord, hord⟩ := hdeg
  rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le] at hord
  let n := Nat.card V
  have hprefix :
      ∀ m : ℕ, m ≤ n →
        ∃ c : Fin (2 * d) → {j : Fin n // j.val < m} → Fin (2 * d),
          (∀ r : Fin (2 * d), ∀ u w : {j : Fin n // j.val < m},
            G.Adj (ord u.1) (ord w.1) →
              ¬ C.graph.Adj ⟨ord u.1, c r u⟩ ⟨ord w.1, c r w⟩) ∧
          (∀ u : {j : Fin n // j.val < m}, Function.Injective (fun r ↦ c r u)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ u ↦ (Nat.not_lt_zero _ u.2).elim,
        fun _ u ↦ (Nat.not_lt_zero _ u.2).elim,
        fun u ↦ (Nat.not_lt_zero _ u.2).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc_ind, hc_inj⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨m, hm⟩
      let v : V := ord i
      let N : Finset (Fin n) := G.earlierNeighborFinset ord i
      have hN_card : N.card ≤ d := hord i
      let Ξ : Fin (2 * d) → Finset (Fin (2 * d)) := fun x ↦
        Finset.univ.filter fun r ↦
          ∀ (u : Fin n) (hu : u ∈ N),
            ¬ C.graph.Adj
              ⟨ord u, c r ⟨u, (SimpleGraph.mem_earlierNeighborFinset.mp hu).1⟩⟩ ⟨v, x⟩
      have hΞ_card : ∀ x : Fin (2 * d), d ≤ (Ξ x).card := by
        intro x
        let bad : Finset (Fin (2 * d)) := Finset.univ.filter fun r ↦ r ∉ Ξ x
        have hbad_ex : ∀ r : bad, ∃ (u : Fin n) (hu : u ∈ N),
            C.graph.Adj ⟨ord u, c r.1 ⟨u, (SimpleGraph.mem_earlierNeighborFinset.mp hu).1⟩⟩
              ⟨v, x⟩ := by
          intro ⟨r, hr⟩
          simpa only [bad, Ξ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
            not_not] using hr
        choose φ hφN hφAdj using hbad_ex
        have hφ_inj : Function.Injective φ := by
          intro r₁ r₂ hEq
          have hmem := SimpleGraph.mem_earlierNeighborFinset.mp (hφN r₁)
          have hadj₂' : C.graph.Adj ⟨ord (φ r₁), c r₂.1 ⟨φ r₁, hmem.1⟩⟩ ⟨v, x⟩ := by
            have h' := hφAdj r₂
            simp only [← hEq] at h'
            exact h'
          exact Subtype.ext (hc_inj ⟨φ r₁, hmem.1⟩
            (C.adj_unique_left hmem.2 _ _ x (hφAdj r₁) hadj₂'))
        have hbad_le : bad.card ≤ N.card := by
          simpa using Fintype.card_le_of_injective (fun r : bad ↦ (⟨φ r, hφN r⟩ : N))
            (fun r₁ r₂ h ↦ hφ_inj (congrArg Subtype.val h))
        have hsum : (Ξ x).card + bad.card = 2 * d := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * d)))) (p := fun r ↦ r ∈ Ξ x)
          have h1 : Finset.univ.filter (fun r ↦ r ∈ Ξ x) = Ξ x := by ext r; simp
          rw [h1] at h; simpa [bad] using h
        omega
      have hΞinv_card :
          ∀ r : Fin (2 * d), d ≤ (Finset.univ.filter fun x ↦ r ∈ Ξ x).card := by
        intro r
        let bad : Finset (Fin (2 * d)) := Finset.univ.filter fun x ↦ r ∉ Ξ x
        have hbad_ex : ∀ x : bad, ∃ (u : Fin n) (hu : u ∈ N),
            C.graph.Adj ⟨ord u, c r ⟨u, (SimpleGraph.mem_earlierNeighborFinset.mp hu).1⟩⟩
              ⟨v, x.1⟩ := by
          intro ⟨x, hx⟩
          simpa only [bad, Ξ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
            not_not] using hx
        choose φ hφN hφAdj using hbad_ex
        have hφ_inj : Function.Injective φ := by
          intro x₁ x₂ hEq
          have hmem := SimpleGraph.mem_earlierNeighborFinset.mp (hφN x₁)
          have hadj₂' : C.graph.Adj ⟨ord (φ x₁), c r ⟨φ x₁, hmem.1⟩⟩ ⟨v, x₂.1⟩ := by
            have h' := hφAdj x₂
            simp only [← hEq] at h'
            exact h'
          exact Subtype.ext (C.adj_unique_right hmem.2 _ x₁.1 x₂.1 (hφAdj x₁) hadj₂')
        have hbad_le : bad.card ≤ N.card := by
          simpa using Fintype.card_le_of_injective (fun x : bad ↦ (⟨φ x, hφN x⟩ : N))
            (fun x₁ x₂ h ↦ hφ_inj (congrArg Subtype.val h))
        have hsum : (Finset.univ.filter fun x ↦ r ∈ Ξ x).card + bad.card = 2 * d := by
          simpa [bad] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * d)))) (p := fun x ↦ r ∈ Ξ x)
        omega
      have hhall : ∀ S : Finset (Fin (2 * d)), S.card ≤ (S.biUnion Ξ).card := by
        intro S
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · by_cases hSd : S.card ≤ d
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
            exact le_trans hSd (le_trans (hΞ_card x)
              (Finset.card_le_card (Finset.subset_biUnion_of_mem Ξ hx)))
          · push Not at hSd
            have huniv : S.biUnion Ξ = Finset.univ := by
              ext r
              simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
              let T := Finset.univ.filter fun x ↦ r ∈ Ξ x
              have hT : d ≤ T.card := hΞinv_card r
              by_contra hnone
              push Not at hnone
              have hdisj : Disjoint S T := by
                rw [Finset.disjoint_left]
                intro x hxS hxT
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
                exact hnone x hxS hxT
              have hcard := Finset.card_union_of_disjoint hdisj
              have hle : (S ∪ T).card ≤ 2 * d := by simpa using Finset.card_le_univ (S ∪ T)
              omega
            rw [huniv]
            simpa using Finset.card_le_univ S
      obtain ⟨f, hfinj, hfΞ⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' Ξ).mp hhall
      let e : Equiv.Perm (Fin (2 * d)) :=
        Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
      let c' : Fin (2 * d) → {j : Fin n // j.val < m + 1} → Fin (2 * d) :=
        fun r u ↦ if hlt : u.1.val < m then c r ⟨u.1, hlt⟩ else e.symm r
      have hrΞ : ∀ r : Fin (2 * d),
          ∀ (u : Fin n) (hu : u ∈ N),
            ¬ C.graph.Adj
              ⟨ord u, c r ⟨u, (SimpleGraph.mem_earlierNeighborFinset.mp hu).1⟩⟩
              ⟨v, e.symm r⟩ := by
        intro r
        have hmem := hfΞ (e.symm r)
        have hfe : f (e.symm r) = r := e.apply_symm_apply r
        rw [hfe] at hmem
        exact (Finset.mem_filter.mp hmem).2
      refine ⟨c', ?_, ?_⟩
      · intro r u w hGadj
        by_cases hu : u.1.val < m <;> by_cases hw : w.1.val < m
        · simp only [c', hu, hw, ↓reduceDIte]
          exact hc_ind r ⟨u.1, hu⟩ ⟨w.1, hw⟩ hGadj
        · have hwm : w.1 = i := Fin.ext (by have := w.2; dsimp only [i]; omega)
          have huN : u.1 ∈ N :=
            SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hu, by simpa [hwm] using hGadj⟩
          simp only [c', hu, hw, ↓reduceDIte]
          simpa [hwm, v] using hrΞ r u.1 huN
        · have hum : u.1 = i := Fin.ext (by have := u.2; dsimp only [i]; omega)
          have hwN : w.1 ∈ N :=
            SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hw, by simpa [hum] using hGadj.symm⟩
          simp only [c', hu, hw, ↓reduceDIte]
          intro hadj
          exact (hrΞ r w.1 hwN) (by simpa [hum, v] using hadj.symm)
        · have heq : u.1 = w.1 := Fin.ext (by have := u.2; have := w.2; omega)
          exact False.elim (G.loopless.irrefl (ord u.1) (heq ▸ hGadj))
      · intro u r₁ r₂ hEq
        by_cases hu : u.1.val < m
        · simp only [c', hu, ↓reduceDIte] at hEq
          exact hc_inj ⟨u.1, hu⟩ hEq
        · simp only [c', hu, ↓reduceDIte] at hEq
          exact e.symm.injective hEq
  obtain ⟨c, hc_ind, hc_inj⟩ := hprefix n le_rfl
  rw [hasProperDPPacking_iff]
  refine ⟨fun r v ↦ c r ⟨ord.symm v, (ord.symm v).isLt⟩, isProperDPPacking_iff.mpr ⟨?_, ?_⟩⟩
  · intro r u w hGadj
    have hGadj' : G.Adj (ord (ord.symm u)) (ord (ord.symm w)) := by simpa using hGadj
    simpa using hc_ind r ⟨ord.symm u, (ord.symm u).isLt⟩
      ⟨ord.symm w, (ord.symm w).isLt⟩ hGadj'
  · intro v r₁ r₂ hEq
    exact hc_inj ⟨ord.symm v, (ord.symm v).isLt⟩ hEq

/-- Repaired correspondence-packing degeneracy bound: `χ_c⋆(G) ≤ 2 δ⋆(G)` whenever
`1 ≤ δ⋆(G)`. -/
theorem thm_degeneracycorr [Finite V] {G : SimpleGraph V} (hd : 1 ≤ G.degeneracy) :
    dpPackingNumber G ≤ 2 * G.degeneracy :=
  dpPackingNumber_le_of_isDPPackable (by omega)
    (isDPPackable_two_mul_of_isDegenerate (SimpleGraph.isDegenerate_degeneracy_of_finite G))

/-- Repaired list-packing degeneracy bound: `χ_ℓ⋆(G) ≤ 2 δ⋆(G)` whenever `1 ≤ δ⋆(G)`. -/
theorem thm_degeneracy [Finite V] {G : SimpleGraph V} (hd : 1 ≤ G.degeneracy) :
    listPackingNumber G ≤ 2 * G.degeneracy :=
  listPackingNumber_le_of_isListPackable (by omega)
    (isListPackable_of_isDPPackable
      (isDPPackable_two_mul_of_isDegenerate (SimpleGraph.isDegenerate_degeneracy_of_finite G)))

/-- Counterexample showing the unguarded degeneracy bounds fail for nonempty edgeless graphs:
the single-vertex graph has `δ⋆ = 0` and `χ_ℓ⋆ = χ_c⋆ = 1`. -/
theorem counterexample_degeneracy_edgeless :
    (⊥ : SimpleGraph (Fin 1)).degeneracy = 0 ∧
    listPackingNumber (⊥ : SimpleGraph (Fin 1)) = 1 ∧
    dpPackingNumber (⊥ : SimpleGraph (Fin 1)) = 1 ∧
    ¬ (listPackingNumber (⊥ : SimpleGraph (Fin 1)) ≤
        2 * (⊥ : SimpleGraph (Fin 1)).degeneracy) ∧
    ¬ (dpPackingNumber (⊥ : SimpleGraph (Fin 1)) ≤
        2 * (⊥ : SimpleGraph (Fin 1)).degeneracy) := by
  have hdeg : (⊥ : SimpleGraph (Fin 1)).degeneracy = 0 := SimpleGraph.degeneracy_bot
  have hdp1 : IsDPPackable (⊥ : SimpleGraph (Fin 1)) 1 :=
    isDPPackable_iff.mpr fun _ ↦ hasProperDPPacking_iff.mpr
      ⟨fun _ _ ↦ 0, isProperDPPacking_iff.mpr
        ⟨fun _ _ _ h ↦ False.elim h, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hdp_le : dpPackingNumber (⊥ : SimpleGraph (Fin 1)) ≤ 1 :=
    dpPackingNumber_le_of_isDPPackable Nat.one_pos hdp1
  have hdp_pos : 0 < dpPackingNumber (⊥ : SimpleGraph (Fin 1)) := by
    rw [dpPackingNumber_def]
    exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsDPPackable (⊥ : SimpleGraph (Fin 1)) k})
      ⟨1, Nat.one_pos, hdp1⟩).1
  have hlp1 : IsListPackable (⊥ : SimpleGraph (Fin 1)) 1 :=
    isListPackable_of_isDPPackable hdp1
  have hlp_le : listPackingNumber (⊥ : SimpleGraph (Fin 1)) ≤ 1 :=
    listPackingNumber_le_of_isListPackable Nat.one_pos hlp1
  have hlp_pos : 0 < listPackingNumber (⊥ : SimpleGraph (Fin 1)) :=
    listPackingNumber_pos_of_exists ⟨1, Nat.one_pos, hlp1⟩
  refine ⟨hdeg, by omega, by omega, ?_, ?_⟩ <;> omega

private lemma exists_perm_map_eq {α β : Type*} [Finite β]
    (f g : α ↪ β) : ∃ π : Equiv.Perm β, ∀ a : α, π (f a) = g a := by
  classical
  have : Finite α := Finite.of_injective f f.injective
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let e1 : {b : β // b ∈ Set.range f} ≃ {b : β // b ∈ Set.range g} :=
    (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
  have hcard1 : Fintype.card {b : β // b ∈ Set.range f} = Fintype.card α := by
    rw [Fintype.card_congr (Equiv.ofInjective f f.injective).symm]
  have hcard2 : Fintype.card {b : β // b ∈ Set.range g} = Fintype.card α := by
    rw [Fintype.card_congr (Equiv.ofInjective g g.injective).symm]
  have hcomp :
      Fintype.card {b : β // b ∉ Set.range f} = Fintype.card {b : β // b ∉ Set.range g} := by
    have hf := Fintype.card_subtype_compl (p := fun b : β ↦ b ∈ Set.range f)
    have hg := Fintype.card_subtype_compl (p := fun b : β ↦ b ∈ Set.range g)
    omega
  let π : Equiv.Perm β :=
    (Equiv.sumCompl (· ∈ Set.range f)).symm.trans
      ((e1.sumCongr (Fintype.equivOfCardEq hcomp)).trans (Equiv.sumCompl (· ∈ Set.range g)))
  refine ⟨π, fun a ↦ ?_⟩
  have hsymm :
      (Equiv.sumCompl (· ∈ Set.range f)).symm (f a) = Sum.inl ⟨f a, ⟨a, rfl⟩⟩ :=
    (Equiv.sumCompl (· ∈ Set.range f)).injective (by simp)
  simp [π, hsymm, e1]

/-- Sharpness of the correspondence packing degeneracy bound: for every `d ≥ 2`, the complete
bipartite graph `K_{d, ((2d - 1)!)^{d - 1}}` has degeneracy `d` and correspondence packing
number `2 * d`. -/
theorem prop_degeneracyDP {d : ℕ} (hd : 2 ≤ d) :
    let G := completeBipartiteGraph (Fin d) (Fin (((2 * d - 1).factorial) ^ (d - 1)))
    G.degeneracy = d ∧ dpPackingNumber G = 2 * d := by
  classical
  set B : ℕ := ((2 * d - 1).factorial) ^ (d - 1)
  set G : SimpleGraph (Fin d ⊕ Fin B) := completeBipartiteGraph (Fin d) (Fin B)
  have hd_le_B : d ≤ B := le_trans (by omega)
    (le_trans (Nat.self_le_factorial (2 * d - 1)) (Nat.le_self_pow (by omega) _))
  have hB_pos : 0 < B := lt_of_lt_of_le (by omega) hd_le_B
  have hdeg_le : G.degeneracy ≤ d := by
    apply SimpleGraph.IsSubgraphDegenerate.degeneracy_le
    apply SimpleGraph.IsDegenerate.isSubgraphDegenerate
    rw [SimpleGraph.isDegenerate_iff_exists_equiv_fin]
    refine ⟨d + B, finSumFinEquiv.symm, ?_⟩
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro i
    have hcast : ∀ (k : Fin (d + B)) (hk : k.val < d),
        finSumFinEquiv.symm k = Sum.inl ⟨k.val, hk⟩ := fun k hk ↦
      finSumFinEquiv_symm_apply_castAdd ⟨k.val, hk⟩
    have hnat : ∀ (k : Fin (d + B)) (hk : ¬ k.val < d),
        finSumFinEquiv.symm k = Sum.inr ⟨k.val - d, by omega⟩ := by
      intro k hk
      have hkEq : k = Fin.natAdd d ⟨k.val - d, by omega⟩ := by
        ext; simp [Fin.natAdd]; omega
      conv_lhs => rw [hkEq]
      exact finSumFinEquiv_symm_apply_natAdd ⟨k.val - d, by omega⟩
    by_cases hi : i.val < d
    · have hemp : G.earlierNeighborFinset finSumFinEquiv.symm i = ∅ := by
        ext j
        simp only [SimpleGraph.mem_earlierNeighborFinset, Finset.notMem_empty, iff_false,
          not_and]
        intro hji hadj
        rw [hcast j (lt_trans hji hi), hcast i hi] at hadj
        simp [G, completeBipartiteGraph] at hadj
      rw [hemp]; simp
    · have hsub :
          G.earlierNeighborFinset finSumFinEquiv.symm i ⊆
            Finset.univ.image (Fin.castAdd B) := by
        intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj
        by_cases hjlt : j.val < d
        · exact Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · rw [hnat j hjlt, hnat i hi] at hj
          simp [G, completeBipartiteGraph] at hj
      calc #(G.earlierNeighborFinset finSumFinEquiv.symm i)
          ≤ #(Finset.univ.image (Fin.castAdd B)) := Finset.card_le_card hsub
        _ ≤ #(Finset.univ : Finset (Fin d)) := Finset.card_image_le
        _ = d := by simp
  have hdeg_ge : d ≤ G.degeneracy := by
    have : Nonempty (Fin d ⊕ Fin B) := ⟨Sum.inl ⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hmin : d ≤ G.minDegree := by
      rw [hv]
      cases v with
      | inl a =>
        have hsub : Finset.univ.image (Sum.inr : Fin B → Fin d ⊕ Fin B) ⊆
            G.neighborFinset (Sum.inl a) := fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          simp [G, completeBipartiteGraph]
        exact le_trans hd_le_B (by
          simpa [Finset.card_image_of_injective _ Sum.inr_injective] using
            Finset.card_le_card hsub)
      | inr b =>
        have hsub : Finset.univ.image (Sum.inl : Fin d → Fin d ⊕ Fin B) ⊆
            G.neighborFinset (Sum.inr b) := fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          simp [G, completeBipartiteGraph]
        simpa [Finset.card_image_of_injective _ Sum.inl_injective] using
          Finset.card_le_card hsub
    exact le_trans hmin G.minDegree_le_degeneracy
  have hdeg_eq : G.degeneracy = d := le_antisymm hdeg_le hdeg_ge
  have hdp_le : dpPackingNumber G ≤ 2 * d := by
    have h1 : dpPackingNumber G ≤ 2 * G.degeneracy := thm_degeneracycorr (by omega)
    omega
  have hdp_ge : 2 * d ≤ dpPackingNumber G := by
    have hex : ∃ k : ℕ, 0 < k ∧ IsDPPackable G k :=
      ⟨2 * G.degeneracy, by omega, isDPPackable_two_mul_of_isDegenerate
        (SimpleGraph.isDegenerate_degeneracy_of_finite G)⟩
    have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsDPPackable G k}) hex
    rw [← dpPackingNumber_def] at hmem
    set k := dpPackingNumber G
    obtain ⟨hk_pos, hk_pack⟩ := hmem
    by_contra hlt
    push Not at hlt
    let P := Fin (d - 1) → Equiv.Perm (Fin k)
    have hP_card : Fintype.card P ≤ B := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.factorial_le (by omega)) (d - 1)
    let ι : P ↪ Fin B :=
      (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb hP_card)
    let π : Fin B → Fin d → Equiv.Perm (Fin k) := fun b r ↦
      if h : (∃ p : P, ι p = b) ∧ r.val ≠ 0 then h.1.choose ⟨r.val - 1, by omega⟩
      else Equiv.refl (Fin k)
    have hπ_zero : ∀ b : Fin B, π b ⟨0, by omega⟩ = Equiv.refl (Fin k) := fun b ↦ by simp [π]
    have hπ_apply : ∀ (p : P) (s : Fin (d - 1)),
        π (ι p) ⟨s.val + 1, by omega⟩ = p s := by
      intro p s
      dsimp only [π]
      split_ifs with h
      · rw [ι.injective h.1.choose_spec]
        rfl
      · exact False.elim (h ⟨⟨p, rfl⟩, Nat.succ_ne_zero s.val⟩)
    let C : G.DPCover (fun _ ↦ k) :=
      { graph :=
          { Adj := fun p q ↦
              (∃ (r : Fin d) (b : Fin B),
                p.1 = Sum.inl r ∧ q.1 = Sum.inr b ∧ π b r p.2 = q.2) ∨
              (∃ (r : Fin d) (b : Fin B),
                p.1 = Sum.inr b ∧ q.1 = Sum.inl r ∧ π b r q.2 = p.2)
            symm := ⟨by
              rintro p q (⟨r, b, hp, hq, h⟩ | ⟨r, b, hp, hq, h⟩)
              · exact Or.inr ⟨r, b, hq, hp, h⟩
              · exact Or.inl ⟨r, b, hq, hp, h⟩⟩
            loopless := ⟨by
              rintro p (⟨r, b, hp1, hp2, _⟩ | ⟨r, b, hp1, hp2, _⟩) <;>
                rw [hp1] at hp2 <;> cases hp2⟩ }
        not_adj_same_fiber := by
          rintro v i j (⟨r, b, h1, h2, _⟩ | ⟨r, b, h1, h2, _⟩) <;>
            rw [h1] at h2 <;> cases h2
        not_adj_of_not_adj := by
          rintro u v i j hnot (⟨r, b, hu, hv, _⟩ | ⟨r, b, hu, hv, _⟩) <;>
            subst hu <;> subst hv <;> exact hnot (by simp [G, completeBipartiteGraph])
        adj_unique_right := by
          rintro u v _ i j₁ j₂ h₁ h₂
          rcases h₁ with ⟨r₁, b₁, hu₁, hv₁, heq₁⟩ | ⟨r₁, b₁, hu₁, hv₁, heq₁⟩ <;>
            rcases h₂ with ⟨r₂, b₂, hu₂, hv₂, heq₂⟩ | ⟨r₂, b₂, hu₂, hv₂, heq₂⟩
          · rw [hu₁] at hu₂; rw [hv₁] at hv₂
            cases hu₂; cases hv₂; exact heq₁.symm.trans heq₂
          · rw [hu₁] at hu₂; cases hu₂
          · rw [hu₁] at hu₂; cases hu₂
          · rw [hu₁] at hu₂; rw [hv₁] at hv₂
            cases hu₂; cases hv₂; exact (π b₁ r₁).injective (heq₁.trans heq₂.symm) }
    obtain ⟨c, hc⟩ := hasProperDPPacking_iff.mp ((isDPPackable_iff.mp hk_pack) C)
    obtain ⟨hc_ind, hc_inj⟩ := isProperDPPacking_iff.mp hc
    by_cases hkd : k < d
    · let j₀ : Fin k := ⟨0, hk_pos⟩
      let p : P := fun s ↦
        if hs : s.val < k then
          Equiv.swap (c j₀ (Sum.inl ⟨s.val + 1, by omega⟩)) ⟨s.val, hs⟩
        else Equiv.refl (Fin k)
      let b : Fin B := ι p
      let y : Fin k := c j₀ (Sum.inr b)
      let s : Fin (d - 1) := ⟨y.val, by omega⟩
      let r : Fin d := ⟨s.val + 1, by omega⟩
      refine hc_ind j₀ (by simp [G, completeBipartiteGraph] : G.Adj (Sum.inl r) (Sum.inr b)) ?_
      left
      refine ⟨r, b, rfl, rfl, ?_⟩
      rw [hπ_apply p s]
      simp only [p, s, y.isLt, ↓reduceDIte]
      exact Equiv.swap_apply_left _ _
    · push Not at hkd
      let σ₀ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective (fun j ↦ c j (Sum.inl ⟨0, by omega⟩))
          ((Finite.injective_iff_bijective).mp (hc_inj (Sum.inl ⟨0, by omega⟩)))
      let jOf : Fin d → Fin k := fun t ↦ σ₀.symm ⟨t.val, by omega⟩
      have hjOf_inj : Function.Injective jOf :=
        fun t₁ t₂ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) (σ₀.symm.injective h))
      have hjOf_zero : ∀ t : Fin d, c (jOf t) (Sum.inl ⟨0, by omega⟩) = ⟨t.val, by omega⟩ :=
        fun t ↦ σ₀.apply_symm_apply ⟨t.val, by omega⟩
      have hex_p : ∀ s : Fin (d - 1), ∃ πs : Equiv.Perm (Fin k),
          ∀ t : Fin d,
            πs (c (jOf t) (Sum.inl ⟨s.val + 1, by omega⟩)) =
              ⟨(t.val + (s.val + 1)) % d,
                lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkd⟩ := by
        intro s
        let f : Fin d ↪ Fin k :=
          ⟨fun t ↦ c (jOf t) (Sum.inl ⟨s.val + 1, by omega⟩),
            fun t₁ t₂ h ↦ hjOf_inj (hc_inj _ h)⟩
        let g : Fin d ↪ Fin k :=
          ⟨fun t ↦ ⟨(t.val + (s.val + 1)) % d,
              lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkd⟩,
            by
              intro t₁ t₂ h
              have hval : (t₁.val + (s.val + 1)) % d = (t₂.val + (s.val + 1)) % d :=
                congrArg Fin.val h
              have hshift :
                  (t₁.val + (s.val + 1) + (d - (s.val + 1))) % d =
                    (t₂.val + (s.val + 1) + (d - (s.val + 1))) % d := by
                rw [Nat.add_mod, hval, ← Nat.add_mod]
              have h1 : t₁.val + (s.val + 1) + (d - (s.val + 1)) = t₁.val + d := by omega
              have h2 : t₂.val + (s.val + 1) + (d - (s.val + 1)) = t₂.val + d := by omega
              rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hshift
              exact Fin.ext hshift⟩
        exact exists_perm_map_eq f g
      choose p hp using hex_p
      let b : Fin B := ι p
      have hge_d : ∀ t : Fin d, d ≤ (c (jOf t) (Sum.inr b)).val := by
        intro t
        by_contra hlt_d
        push Not at hlt_d
        set x := (c (jOf t) (Sum.inr b)).val
        let rVal : ℕ := if t.val ≤ x then x - t.val else x + d - t.val
        have hrVal_lt : rVal < d := by dsimp only [rVal]; split_ifs <;> omega
        have hrVal_mod : (t.val + rVal) % d = x := by
          dsimp only [rVal]
          split_ifs with htx
          · rw [show t.val + (x - t.val) = x by omega, Nat.mod_eq_of_lt hlt_d]
          · rw [show t.val + (x + d - t.val) = x + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt_d]
        by_cases hr0 : rVal = 0
        · have htx : t.val = x := by
            rwa [hr0, add_zero, Nat.mod_eq_of_lt t.isLt] at hrVal_mod
          refine hc_ind (jOf t)
            (by simp [G, completeBipartiteGraph] : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr b)) ?_
          left
          refine ⟨⟨0, by omega⟩, b, rfl, rfl, ?_⟩
          rw [hπ_zero b, Equiv.refl_apply, hjOf_zero t]
          exact Fin.ext htx
        · let s : Fin (d - 1) := ⟨rVal - 1, by omega⟩
          let r : Fin d := ⟨s.val + 1, by omega⟩
          have hr_eq : s.val + 1 = rVal := by dsimp only [s]; omega
          refine hc_ind (jOf t)
            (by simp [G, completeBipartiteGraph] : G.Adj (Sum.inl r) (Sum.inr b)) ?_
          left
          refine ⟨r, b, rfl, rfl, ?_⟩
          rw [hπ_apply p s, hp s t]
          exact Fin.ext (by simpa [hr_eq] using hrVal_mod)
      let toTail : Fin d → Fin (k - d) := fun t ↦
        ⟨(c (jOf t) (Sum.inr b)).val - d, by
          have := (c (jOf t) (Sum.inr b)).isLt; have := hge_d t; omega⟩
      have htoTail_inj : Function.Injective toTail := by
        intro t₁ t₂ hEq
        have hval : (c (jOf t₁) (Sum.inr b)).val - d = (c (jOf t₂) (Sum.inr b)).val - d :=
          congrArg Fin.val hEq
        have h1 := hge_d t₁; have h2 := hge_d t₂
        have hcEq : c (jOf t₁) (Sum.inr b) = c (jOf t₂) (Sum.inr b) := Fin.ext (by omega)
        exact hjOf_inj (hc_inj (Sum.inr b) hcEq)
      have hcard := Fintype.card_le_of_injective toTail htoTail_inj
      simp only [Fintype.card_fin] at hcard
      omega
  exact ⟨hdeg_eq, le_antisymm hdp_le hdp_ge⟩

private def shiftColor (a b x : ℕ) : ℕ :=
  if x = a then b else x

private def swapPrefix : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => Equiv.swap t (t + 1) (swapPrefix t x)

private lemma swapPrefix_spec (t x : ℕ) :
    swapPrefix t x =
      if x = 0 then t else if x ≤ t then x - 1 else x := by
  induction t with
  | zero => simp only [swapPrefix]; split_ifs <;> omega
  | succ t ih =>
    simp only [swapPrefix, ih]
    by_cases hx0 : x = 0
    · subst hx0; simp [Equiv.swap_apply_left]
    · by_cases hxt : x ≤ t
      · simp [hx0, hxt, show x ≤ t + 1 by omega,
          Equiv.swap_apply_of_ne_of_ne (show x - 1 ≠ t by omega) (show x - 1 ≠ t + 1 by omega)]
      · by_cases hxeq : x = t + 1
        · subst hxeq; simp [show ¬ t + 1 ≤ t by omega, Equiv.swap_apply_right]
        · simp [hx0, hxt, show ¬ x ≤ t + 1 by omega,
            Equiv.swap_apply_of_ne_of_ne (show x ≠ t by omega) hxeq]

private lemma swapPrefix_mod {d x : ℕ} (hd : 2 ≤ d) (hx : x < d) :
    swapPrefix (d - 1) x = (x + (d - 1)) % d := by
  rw [swapPrefix_spec]
  by_cases hx0 : x = 0
  · subst hx0; simp only [↓reduceIte, zero_add]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [hx0, show x ≤ d - 1 by omega, ↓reduceIte]
    rw [show x + (d - 1) = (x - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma swapPrefix_iterate_mod {d p x : ℕ} (hd : 2 ≤ d) (hx : x < d) :
    (swapPrefix (d - 1))^[p] x = (x + p * (d - 1)) % d := by
  induction p generalizing x with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ p ih =>
    rw [Function.iterate_succ_apply, swapPrefix_mod hd hx,
      ih (Nat.mod_lt _ (by omega)), Nat.mod_add_mod]
    congr 1; ring

/-- For every `d ≥ 2`, there exists a finite graph `G` with degeneracy `d` and list packing
number at least `d + 2`. -/
theorem thm_degeneracyexample {d : ℕ} (hd : 2 ≤ d) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.degeneracy = d ∧ d + 2 ≤ listPackingNumber G := by
  classical
  set M : ℕ := 3 * (d - 1) * (d - 1)
  let V₀ := (Fin (M + 1) × Fin (d + 1)) ⊕ Unit
  let adj₀ : V₀ → V₀ → Prop := fun u v ↦
    match u, v with
    | Sum.inl (m₁, i₁), Sum.inl (m₂, i₂) =>
        (m₁.val = 0 ∧ m₂.val = 0 ∧ i₁ ≠ i₂) ∨
        (m₂.val = m₁.val + 1 ∧ i₁ ≠ i₂) ∨
        (m₁.val = m₂.val + 1 ∧ i₁ ≠ i₂)
    | Sum.inl (m, i), Sum.inr () =>
        i.val = 0 ∧ ∃ p : Fin d, m.val = 3 * (d - 1) * p.val
    | Sum.inr (), Sum.inl (m, i) =>
        i.val = 0 ∧ ∃ p : Fin d, m.val = 3 * (d - 1) * p.val
    | Sum.inr (), Sum.inr () => False
  let G₀ : SimpleGraph V₀ :=
    { Adj := adj₀
      symm := ⟨by
        rintro (⟨m₁, i₁⟩ | ⟨⟩) (⟨m₂, i₂⟩ | ⟨⟩) h
        · rcases h with ⟨h1, h2, hne⟩ | ⟨h1, hne⟩ | ⟨h1, hne⟩
          · exact Or.inl ⟨h2, h1, hne.symm⟩
          · exact Or.inr (Or.inr ⟨h1, hne.symm⟩)
          · exact Or.inr (Or.inl ⟨h1, hne.symm⟩)
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by
        rintro (⟨m, i⟩ | ⟨⟩) h
        · rcases h with ⟨_, _, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne rfl
        · exact h⟩ }
  have hG₀_deg_le : G₀.degeneracy ≤ d := by
    apply SimpleGraph.IsSubgraphDegenerate.degeneracy_le
    apply SimpleGraph.IsDegenerate.isSubgraphDegenerate
    rw [SimpleGraph.isDegenerate_iff_exists_equiv_fin]
    let eUnit : Fin 1 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
    let ord : Fin ((M + 1) * (d + 1) + 1) ≃ V₀ :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm eUnit)
    have hord_inl : ∀ (m : Fin (M + 1)) (i : Fin (d + 1)),
        ord (Fin.castAdd 1 (finProdFinEquiv (m, i))) = Sum.inl (m, i) := fun m i ↦ by
      change (finProdFinEquiv.symm.sumCongr eUnit)
        (finSumFinEquiv.symm (Fin.castAdd 1 (finProdFinEquiv (m, i)))) = Sum.inl (m, i)
      rw [finSumFinEquiv_symm_apply_castAdd]
      simp
    have hord_symm_inl : ∀ (m : Fin (M + 1)) (i : Fin (d + 1)),
        ord.symm (Sum.inl (m, i)) = Fin.castAdd 1 (finProdFinEquiv (m, i)) := fun m i ↦
      ord.injective (by simp [hord_inl])
    have hord_val : ∀ (m : Fin (M + 1)) (i : Fin (d + 1)),
        (ord.symm (Sum.inl (m, i))).val = m.val * (d + 1) + i.val := fun m i ↦ by
      rw [hord_symm_inl]
      simp [finProdFinEquiv]
      ring
    refine ⟨(M + 1) * (d + 1) + 1, ord, ?_⟩
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro idx
    cases hord : ord idx with
    | inr u =>
      cases u
      let chk : Fin d → Fin ((M + 1) * (d + 1) + 1) := fun p ↦
        ord.symm (Sum.inl (⟨3 * (d - 1) * p.val, by
          have : 3 * (d - 1) * p.val ≤ M := Nat.mul_le_mul_left _ (by omega)
          omega⟩, ⟨0, by omega⟩))
      have hsub : G₀.earlierNeighborFinset ord idx ⊆ Finset.univ.image chk := by
        intro j hj
        have hadj := (SimpleGraph.mem_earlierNeighborFinset.mp hj).2
        rw [hord] at hadj
        cases hjord : ord j with
        | inr u' => cases u'; rw [hjord] at hadj; exact False.elim hadj
        | inl mi =>
          rcases mi with ⟨m, i⟩
          rw [hjord] at hadj
          rcases hadj with ⟨hi0, p, hm⟩
          refine Finset.mem_image.mpr ⟨p, Finset.mem_univ _, ord.injective ?_⟩
          rw [hjord]; simp only [chk, Equiv.apply_symm_apply]
          congr 1; exact Prod.ext (Fin.ext hm.symm) (Fin.ext hi0.symm)
      calc #(G₀.earlierNeighborFinset ord idx)
          ≤ #(Finset.univ.image chk) := Finset.card_le_card hsub
        _ ≤ #(Finset.univ : Finset (Fin d)) := Finset.card_image_le
        _ = d := by simp
    | inl mi =>
      rcases mi with ⟨m, i⟩
      have hidx_eq : idx = ord.symm (Sum.inl (m, i)) := by
        rw [← hord]; exact (ord.symm_apply_apply _).symm
      have hidx_val : idx.val = m.val * (d + 1) + i.val := by rw [hidx_eq, hord_val]
      have hidx_lt : idx.val < (M + 1) * (d + 1) := by
        rw [hidx_eq, hord_symm_inl]
        exact (finProdFinEquiv (m, i)).isLt
      let mPrev : Fin (M + 1) := ⟨m.val - 1, by omega⟩
      have hsub : G₀.earlierNeighborFinset ord idx ⊆
          (Finset.univ.erase i).image (fun i' ↦ ord.symm (Sum.inl (mPrev, i'))) := by
        intro j hj
        obtain ⟨hji, hadj⟩ := SimpleGraph.mem_earlierNeighborFinset.mp hj
        have hj_lt : j.val < (M + 1) * (d + 1) := lt_trans hji hidx_lt
        have hjEq : ord j = Sum.inl (finProdFinEquiv.symm ⟨j.val, hj_lt⟩) := by
          have hj1 : j = Fin.castAdd 1 ⟨j.val, hj_lt⟩ := Fin.ext rfl
          conv_lhs => rw [hj1]
          change (finProdFinEquiv.symm.sumCongr eUnit)
            (finSumFinEquiv.symm (Fin.castAdd 1 ⟨j.val, hj_lt⟩)) = _
          rw [finSumFinEquiv_symm_apply_castAdd]
          rfl
        set mi' := finProdFinEquiv.symm ⟨j.val, hj_lt⟩
        rcases mi' with ⟨m', i'⟩
        have hj_val : j.val = m'.val * (d + 1) + i'.val := by
          have : j = ord.symm (Sum.inl (m', i')) := by
            rw [← hjEq]; exact (ord.symm_apply_apply _).symm
          rw [this, hord_val]
        rw [hjEq, hord] at hadj
        have hmeq : m' = mPrev ∧ i' ≠ i := by
          rcases hadj with ⟨h1, h2, hne⟩ | ⟨h1, hne⟩ | ⟨h1, _⟩
          · exact ⟨Fin.ext (by dsimp only [mPrev]; omega), hne⟩
          · exact ⟨Fin.ext (by dsimp only [mPrev]; omega), hne⟩
          · have hi_lt : i.val < d + 1 := i.isLt
            have hmul : (m.val + 1) * (d + 1) = m.val * (d + 1) + (d + 1) := by ring
            rw [h1, hmul] at hj_val; omega
        refine Finset.mem_image.mpr
          ⟨i', Finset.mem_erase.mpr ⟨hmeq.2, Finset.mem_univ _⟩, ord.injective ?_⟩
        rw [hjEq, Equiv.apply_symm_apply, hmeq.1]
      calc #(G₀.earlierNeighborFinset ord idx)
          ≤ #((Finset.univ.erase i).image (fun i' ↦ ord.symm (Sum.inl (mPrev, i')))) :=
            Finset.card_le_card hsub
        _ ≤ #(Finset.univ.erase i) := Finset.card_image_le
        _ = d := by simp
  have hG₀_deg_ge : d ≤ G₀.degeneracy := by
    let emb : completeGraph (Fin (d + 1)) ↪g G₀ :=
      ⟨⟨fun i ↦ Sum.inl (⟨0, Nat.zero_lt_succ M⟩, i), fun _ _ h ↦ by cases h; rfl⟩,
        fun {i₁ i₂} ↦ by simp [G₀, adj₀]⟩
    have hle := SimpleGraph.degeneracy_le_of_embedding emb
    have htop : (completeGraph (Fin (d + 1))).degeneracy = d := by
      simpa using SimpleGraph.degeneracy_top_of_finite (V := Fin (d + 1))
    omega
  have hG₀_deg_eq : G₀.degeneracy = d := le_antisymm hG₀_deg_le hG₀_deg_ge
  have hG₀_lp : d + 2 ≤ listPackingNumber G₀ := by
    have hex : ∃ k : ℕ, 0 < k ∧ IsListPackable G₀ k :=
      ⟨2 * G₀.degeneracy, by omega, isListPackable_of_isDPPackable
        (isDPPackable_two_mul_of_isDegenerate
          (SimpleGraph.isDegenerate_degeneracy_of_finite G₀))⟩
    have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsListPackable G₀ k}) hex
    rw [← listPackingNumber_def] at hmem
    set k := listPackingNumber G₀
    obtain ⟨hk_pos, hk_pack⟩ := hmem
    by_contra hlt
    push Not at hlt
    by_cases hkd : k ≤ d
    · obtain ⟨c, hc⟩ := hasProperListPacking_iff.mp
        ((isListPackable_iff.mp hk_pack) (fun _ ↦ Finset.range k) (fun _ ↦ Finset.card_range k))
      obtain ⟨hc_col, _⟩ := isProperListPacking_iff.mp hc
      let f : Fin (d + 1) → Fin k := fun i ↦
        ⟨c ⟨0, hk_pos⟩ (Sum.inl (⟨0, Nat.zero_lt_succ M⟩, i)),
          Finset.mem_range.mp ((hc_col ⟨0, hk_pos⟩).1 _)⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ hEq ↦ by
        by_contra hne
        exact (hc_col ⟨0, hk_pos⟩).2 (Or.inl ⟨rfl, rfl, hne⟩) (congrArg Fin.val hEq)
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hcard; omega
    · have hk_eq : k = d + 1 := by omega
      rw [hk_eq] at hk_pack
      let layerList : ℕ → Finset ℕ := fun m ↦
        let t := (m / 3) % (d - 1)
        if m % 3 = 0 then Finset.range (d + 1)
        else if m % 3 = 1 then insert (d + 1) ((Finset.range (d + 1)).erase t)
        else insert (d + 1) ((Finset.range (d + 1)).erase (t + 1))
      have hlayerList_card : ∀ m : ℕ, (layerList m).card = d + 1 := by
        intro m
        dsimp only [layerList]
        set t := (m / 3) % (d - 1)
        have ht_lt : t < d - 1 := Nat.mod_lt _ (by omega)
        split_ifs
        · exact Finset.card_range (d + 1)
        · rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
          omega
        · rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
          omega
      let L : V₀ → Finset ℕ := fun v ↦
        match v with
        | Sum.inl (m, _) => layerList m.val
        | Sum.inr () => Finset.range (d + 1)
      have hL_card : ∀ v : V₀, (L v).card = d + 1 := by
        rintro (⟨m, _⟩ | ⟨⟩)
        · exact hlayerList_card m.val
        · exact Finset.card_range (d + 1)
      obtain ⟨c, hc⟩ := hasProperListPacking_iff.mp ((isListPackable_iff.mp hk_pack) L hL_card)
      obtain ⟨hc_col, hc_inj⟩ := isProperListPacking_iff.mp hc
      let mkL (m : ℕ) (hm : m ≤ M) : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have hshift_step : ∀ (m : ℕ) (hm : m + 1 ≤ M) (a b : ℕ),
          a ∈ layerList m → b ∉ layerList m →
          layerList (m + 1) = insert b ((layerList m).erase a) →
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL m (by omega), i)))) →
          (∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (m + 1) hm, i)) =
              shiftColor a b (c j (Sum.inl (mkL m (by omega), i)))) ∧
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL (m + 1) hm, i)))) := by
        intro m hm a b ha hb hnext hrow_inj
        have hcol_or : ∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (m + 1) hm, i)) = b ∨
            c j (Sum.inl (mkL (m + 1) hm, i)) = c j (Sum.inl (mkL m (by omega), i)) := by
          intro j i
          have hmem : c j (Sum.inl (mkL (m + 1) hm, i)) ∈
              insert b ((layerList m).erase a) :=
            hnext ▸ (hc_col j).1 (Sum.inl (mkL (m + 1) hm, i))
          rcases Finset.mem_insert.mp hmem with hEqb | hmem_er
          · exact Or.inl hEqb
          · right
            have hmem_m := Finset.mem_of_mem_erase hmem_er
            have himg : Finset.univ.image (fun i' : Fin (d + 1) ↦
                c j (Sum.inl (mkL m (by omega), i'))) = layerList m := by
              refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
              · rcases Finset.mem_image.mp hy with ⟨i', _, rfl⟩
                exact (hc_col j).1 (Sum.inl (mkL m (by omega), i'))
              · rw [Finset.card_image_of_injective _ (hrow_inj j), Finset.card_fin,
                  hlayerList_card m]
            rw [← himg] at hmem_m
            rcases Finset.mem_image.mp hmem_m with ⟨i', _, hi'⟩
            by_cases hne : i' = i
            · rw [← hi', hne]
            · exact False.elim ((hc_col j).2 (Or.inr (Or.inl ⟨rfl, hne⟩)) hi')
        have hstep_eq : ∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (m + 1) hm, i)) =
              shiftColor a b (c j (Sum.inl (mkL m (by omega), i))) := by
          intro j i
          have hsurj : Finset.univ.image (fun j' : Fin (d + 1) ↦
              c j' (Sum.inl (mkL m (by omega), i))) = layerList m := by
            refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
            · rcases Finset.mem_image.mp hy with ⟨j', _, rfl⟩
              exact (hc_col j').1 (Sum.inl (mkL m (by omega), i))
            · rw [Finset.card_image_of_injective _ (hc_inj _), Finset.card_fin,
                hlayerList_card m]
          rcases Finset.mem_image.mp (hsurj.symm ▸ ha) with ⟨ja, _, hja⟩
          have hja_b : c ja (Sum.inl (mkL (m + 1) hm, i)) = b := by
            rcases hcol_or ja i with hEq | hEq
            · exact hEq
            · have hmem : c ja (Sum.inl (mkL (m + 1) hm, i)) ∈
                  insert b ((layerList m).erase a) :=
                hnext ▸ (hc_col ja).1 (Sum.inl (mkL (m + 1) hm, i))
              rw [hEq, hja] at hmem
              rcases Finset.mem_insert.mp hmem with hab | ha_er
              · exact False.elim (hb (hab ▸ ha))
              · exact False.elim ((Finset.mem_erase.mp ha_er).1 rfl)
          dsimp only [shiftColor]
          split_ifs with hEq_a
          · rw [hc_inj _ (hEq_a.trans hja.symm), hja_b]
          · rcases hcol_or j i with hEqb | hEq
            · exact False.elim (hEq_a (hc_inj _ (hEqb.trans hja_b.symm) ▸ hja))
            · exact hEq
        refine ⟨hstep_eq, fun j i₁ i₂ hEq ↦ ?_⟩
        dsimp only at hEq
        rw [hstep_eq j i₁, hstep_eq j i₂] at hEq
        have h1 : c j (Sum.inl (mkL m (by omega), i₁)) ∈ layerList m :=
          (hc_col j).1 (Sum.inl (mkL m (by omega), i₁))
        have h2 : c j (Sum.inl (mkL m (by omega), i₂)) ∈ layerList m :=
          (hc_col j).1 (Sum.inl (mkL m (by omega), i₂))
        dsimp only [shiftColor] at hEq
        split_ifs at hEq with ha₁ ha₂ ha₂
        · exact hrow_inj j (ha₁.trans ha₂.symm)
        · exact False.elim (hb (hEq ▸ h2))
        · exact False.elim (hb (hEq.symm ▸ h1))
        · exact hrow_inj j hEq
      have hlayer0_inj : ∀ j : Fin (d + 1),
          Function.Injective (fun i ↦ c j (Sum.inl (mkL 0 (Nat.zero_le M), i))) := by
        intro j i₁ i₂ hEq
        by_contra hne
        exact (hc_col j).2 (Or.inl ⟨rfl, rfl, hne⟩) hEq
      have hblock_step : ∀ (q : ℕ) (hq : 3 * (q + 1) ≤ M),
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL (3 * q) (by omega), i)))) →
          (∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (3 * (q + 1)) hq, i)) =
              Equiv.swap (q % (d - 1)) (q % (d - 1) + 1)
                (c j (Sum.inl (mkL (3 * q) (by omega), i)))) ∧
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL (3 * (q + 1)) hq, i)))) := by
        intro q hq hq_inj
        set t := q % (d - 1)
        have ht_lt : t < d - 1 := Nat.mod_lt _ (by omega)
        have hL0 : layerList (3 * q) = Finset.range (d + 1) := by
          simp [layerList, show 3 * q % 3 = 0 by omega]
        have hL1 : layerList (3 * q + 1) =
            insert (d + 1) ((Finset.range (d + 1)).erase t) := by
          simp [layerList, show (3 * q + 1) % 3 = 1 by omega,
            show (3 * q + 1) / 3 = q by omega, t]
        have hL2 : layerList (3 * q + 2) =
            insert (d + 1) ((Finset.range (d + 1)).erase (t + 1)) := by
          simp [layerList, show (3 * q + 2) % 3 = 2 by omega,
            show (3 * q + 2) / 3 = q by omega, t]
        have hL3 : layerList (3 * q + 3) = Finset.range (d + 1) := by
          simp [layerList, show (3 * q + 3) % 3 = 0 by omega]
        have hs0 := hshift_step (3 * q) (by omega) t (d + 1)
          (by rw [hL0]; exact Finset.mem_range.mpr (by omega))
          (by rw [hL0]; simp) (by rw [hL0, hL1]) hq_inj
        have hs1 := hshift_step (3 * q + 1) (by omega) (t + 1) t
          (by
            rw [hL1]
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩))
          (by rw [hL1]; simp; omega)
          (by
            rw [hL1, hL2]; ext x
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega) hs0.2
        have hs2 := hshift_step (3 * q + 2) (by omega) (d + 1) (t + 1)
          (by rw [hL2]; exact Finset.mem_insert_self _ _)
          (by rw [hL2]; simp; omega)
          (by
            rw [hL2, hL3]; ext x
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega) hs1.2
        have hfin : mkL (3 * (q + 1)) hq = mkL (3 * q + 2 + 1) (by omega) :=
          Fin.ext (by dsimp only [mkL]; omega)
        refine ⟨fun j i ↦ ?_, fun j i₁ i₂ hEq ↦ by rw [hfin] at hEq; exact hs2.2 j hEq⟩
        have hx_lt : c j (Sum.inl (mkL (3 * q) (by omega), i)) < d + 1 := by
          have hmem := (hc_col j).1 (Sum.inl (mkL (3 * q) (by omega), i))
          change c j (Sum.inl (mkL (3 * q) (by omega), i)) ∈ layerList (3 * q) at hmem
          rw [hL0] at hmem; exact Finset.mem_range.mp hmem
        rw [hfin, hs2.1 j i, hs1.1 j i, hs0.1 j i]
        set x := c j (Sum.inl (mkL (3 * q) (by omega), i))
        dsimp only [shiftColor]
        by_cases hxt : x = t
        · rw [hxt]; simp [show d ≠ t by omega, Equiv.swap_apply_left]
        · by_cases hxt1 : x = t + 1
          · rw [hxt1]
            simp [show t ≠ d + 1 by omega, Equiv.swap_apply_right]
          · simp [hxt, hxt1, show x ≠ d + 1 by omega, Equiv.swap_apply_of_ne_of_ne hxt hxt1]
      have hle_pr : ∀ p r : ℕ, p + 1 ≤ d - 1 → r ≤ d - 1 → 3 * ((d - 1) * p + r) ≤ M := by
        intro p r hp hr
        have h1 : (d - 1) * p + r ≤ (d - 1) * (d - 1) := by
          calc (d - 1) * p + r ≤ (d - 1) * p + (d - 1) := Nat.add_le_add_left hr _
            _ = (d - 1) * (p + 1) := by ring
            _ ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_left _ hp
        simpa [M, Nat.mul_assoc] using Nat.mul_le_mul_left 3 h1
      have hle_p : ∀ p : ℕ, p ≤ d - 1 → 3 * (d - 1) * p ≤ M :=
        fun p hp ↦ Nat.mul_le_mul_left _ hp
      have hcycle_step : ∀ (p : ℕ) (hp : p + 1 ≤ d - 1),
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL (3 * (d - 1) * p)
              (hle_p p (by omega)), i)))) →
          (∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (3 * (d - 1) * (p + 1)) (hle_p (p + 1) hp), i)) =
              swapPrefix (d - 1)
                (c j (Sum.inl (mkL (3 * (d - 1) * p) (hle_p p (by omega)), i)))) ∧
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦ c j (Sum.inl (mkL (3 * (d - 1) * (p + 1))
              (hle_p (p + 1) hp), i)))) := by
        intro p hp hp_inj
        have hsub : ∀ r : ℕ, (hr : r ≤ d - 1) →
            (∀ (j i : Fin (d + 1)),
              c j (Sum.inl (mkL (3 * ((d - 1) * p + r)) (hle_pr p r hp hr), i)) =
                swapPrefix r
                  (c j (Sum.inl (mkL (3 * (d - 1) * p) (hle_p p (by omega)), i)))) ∧
            (∀ j : Fin (d + 1),
              Function.Injective (fun i ↦
                c j (Sum.inl (mkL (3 * ((d - 1) * p + r)) (hle_pr p r hp hr), i)))) := by
          intro r
          induction r with
          | zero =>
            intro hr
            have hfin : mkL (3 * ((d - 1) * p + 0)) (hle_pr p 0 hp hr) =
                mkL (3 * (d - 1) * p) (hle_p p (by omega)) := Fin.ext (by ring)
            exact ⟨fun j i ↦ by rw [hfin]; rfl,
              fun j i₁ i₂ hEq ↦ by rw [hfin] at hEq; exact hp_inj j hEq⟩
          | succ r ih =>
            intro hr
            obtain ⟨ih_eq, ih_inj⟩ := ih (Nat.le_of_succ_le hr)
            have hq_le : 3 * ((d - 1) * p + r + 1) ≤ M := by
              simpa [Nat.add_assoc] using hle_pr p (r + 1) hp hr
            have hb := hblock_step ((d - 1) * p + r) hq_le ih_inj
            have hmod : ((d - 1) * p + r) % (d - 1) = r := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hfin : mkL (3 * ((d - 1) * p + (r + 1))) (hle_pr p (r + 1) hp hr) =
                mkL (3 * ((d - 1) * p + r + 1)) hq_le := Fin.ext (by ring)
            refine ⟨fun j i ↦ ?_, fun j i₁ i₂ hEq ↦ by rw [hfin] at hEq; exact hb.2 j hEq⟩
            rw [hfin, hb.1 j i, hmod, ih_eq j i]; rfl
        have hres := hsub (d - 1) le_rfl
        have hfin : mkL (3 * (d - 1) * (p + 1)) (hle_p (p + 1) hp) =
            mkL (3 * ((d - 1) * p + (d - 1))) (hle_pr p (d - 1) hp le_rfl) := Fin.ext (by ring)
        exact ⟨fun j i ↦ by rw [hfin]; exact hres.1 j i,
          fun j i₁ i₂ hEq ↦ by rw [hfin] at hEq; exact hres.2 j hEq⟩
      have hckpt : ∀ p : Fin d,
          (∀ (j i : Fin (d + 1)),
            c j (Sum.inl (mkL (3 * (d - 1) * p.val) (hle_p p.val (by omega)), i)) =
              (swapPrefix (d - 1))^[p.val]
                (c j (Sum.inl (mkL 0 (Nat.zero_le M), i)))) ∧
          (∀ j : Fin (d + 1),
            Function.Injective (fun i ↦
              c j (Sum.inl (mkL (3 * (d - 1) * p.val) (hle_p p.val (by omega)), i)))) := by
        intro ⟨p, hp⟩
        induction p with
        | zero =>
          have hfin : mkL (3 * (d - 1) * 0) (hle_p 0 (by omega)) = mkL 0 (Nat.zero_le M) :=
            Fin.ext (by simp)
          exact ⟨fun j i ↦ by rw [hfin]; rfl,
            fun j i₁ i₂ hEq ↦ by rw [hfin] at hEq; exact hlayer0_inj j hEq⟩
        | succ p ih =>
          obtain ⟨ih_eq, ih_inj⟩ := ih (by omega)
          obtain ⟨hstep_eq, hstep_inj⟩ := hcycle_step p (by omega) ih_inj
          refine ⟨fun j i ↦ ?_, hstep_inj⟩
          rw [hstep_eq j i, ih_eq j i, Function.iterate_succ_apply']
      have hsurj0 : Finset.univ.image (fun j : Fin (d + 1) ↦
          c j (Sum.inl (mkL 0 (Nat.zero_le M), ⟨0, by omega⟩))) = Finset.range (d + 1) := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
        · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          simpa [L, layerList, mkL] using
            (hc_col j).1 (Sum.inl (mkL 0 (Nat.zero_le M), ⟨0, by omega⟩))
        · rw [Finset.card_image_of_injective _ (hc_inj _), Finset.card_fin, Finset.card_range]
      rcases Finset.mem_image.mp (hsurj0.symm ▸ Finset.mem_range.mpr (by omega : 0 < d + 1))
        with ⟨j₀, _, hj₀⟩
      rcases Finset.mem_image.mp (hsurj0.symm ▸ Finset.mem_range.mpr (by omega : 1 < d + 1))
        with ⟨j₁, _, hj₁⟩
      have hj_ne : j₀ ≠ j₁ := fun hEq ↦ by rw [hEq, hj₁] at hj₀; omega
      have hforce_d : ∀ j : Fin (d + 1),
          c j (Sum.inl (mkL 0 (Nat.zero_le M), ⟨0, by omega⟩)) < d →
          c j (Sum.inr ()) = d := by
        intro j hxlt
        set x := c j (Sum.inl (mkL 0 (Nat.zero_le M), ⟨0, by omega⟩))
        have hmem_x : c j (Sum.inr ()) < d + 1 :=
          Finset.mem_range.mp ((hc_col j).1 (Sum.inr ()))
        set y := c j (Sum.inr ())
        by_contra hne_d
        have hylt : y < d := by omega
        let pVal : ℕ := if y ≤ x then x - y else x + d - y
        let p : Fin d := ⟨pVal, by dsimp only [pVal]; split_ifs <;> omega⟩
        have hhit : (swapPrefix (d - 1))^[p.val] x = y := by
          rw [swapPrefix_iterate_mod hd hxlt]
          dsimp only [p, pVal]
          split_ifs with hyx
          · have hmul : x + (x - y) * (d - 1) = y + (x - y) * d := by
              zify [hyx, show 1 ≤ d by omega]; ring
            rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hylt]
          · have hmul : x + (x + d - y) * (d - 1) = y + (x + d - y - 1) * d := by
              zify [show y ≤ x + d by omega, show 1 ≤ d by omega,
                show 1 ≤ x + d - y by omega]; ring
            rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hylt]
        have hckpt_val := (hckpt p).1 j ⟨0, by omega⟩
        rw [hhit] at hckpt_val
        have hadj : G₀.Adj
            (Sum.inl (mkL (3 * (d - 1) * p.val) (hle_p p.val (by omega)), ⟨0, by omega⟩))
            (Sum.inr ()) := ⟨rfl, ⟨p, rfl⟩⟩
        exact (hc_col j).2 hadj hckpt_val
      have hd0 : c j₀ (Sum.inr ()) = d := hforce_d j₀ (by omega)
      have hd1 : c j₁ (Sum.inr ()) = d := hforce_d j₁ (by omega)
      exact hj_ne (hc_inj (Sum.inr ()) (hd0.trans hd1.symm))
  let N := Fintype.card V₀
  let e : V₀ ≃ Fin N := Fintype.equivFin V₀
  let G : SimpleGraph (Fin N) := G₀.comap e.symm
  let iso : G₀ ≃g G := ⟨e, fun {u v} ↦ by simp [G]⟩
  exact ⟨N, G, iso.degeneracy_eq ▸ hG₀_deg_eq, listPackingNumber_iso_eq iso ▸ hG₀_lp⟩

end Degeneracy

end Papers.arxiv_2110_05230
