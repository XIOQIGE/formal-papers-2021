module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.GeometricCrux
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Semantic Cutting Planes Depth Lower Bounds from Boundary Expansion

This module formalizes Section 5.2 (`DirectDepthBound.tex`) of `arXiv:2102.05019` together with
bottom-up `sCP` relaxation midpoint survival for boundary expanders:

## Main definitions

* `freeGraph`: constraint-variable bipartite graph restricted to variables left free by `ρ`.
* `SatisfiesEq`: partial-assignment satisfaction of an `𝔽₂`-linear equation.
* `cnfHalfspaces`: initial halfspace system associated with a CNF formula.

## Main results

* `boundary_cleanup`: satisfying a small subset of equations in a `(r, s)`-boundary expander
  (`s > 1`) while preserving halfspace goodness (`lem:boundary-cleanup`,
  `DirectDepthBound.tex:29-60`).
* `scpDepth_expander_ge`: every Semantic Cutting Planes refutation of an `(r, s + 3)`-boundary
  expanding system of `𝔽₂`-linear equations has depth at least `r * s / 2` (`thm:expander-lb`,
  `DirectDepthBound.tex:19-21`).
* `half_mem_scpRelaxation_of_expander`: the midpoint `(1/2)^n` survives every bottom-up `sCP`
  relaxation of depth `d` with `2 * d < r * s` for any `(r, s + 3)`-boundary expander.
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset

/-! ### Greedy Boolean Extension Inside a Good Halfspace -/

/-- If `midpointVec ρ ∈ H`, then `ρ` extends to a total `{0, 1}` assignment `σ` with
`boolVec σ ∈ H`. -/
private theorem exists_boolVec_mem_of_midpoint {n : ℕ} (H : RealHalfspace n) (ρ : PartialAssign n)
    (hgood : H.mem (RealHalfspace.midpointVec ρ)) :
    ∃ σ : Fin n → Bool, (∀ i b, ρ i = some b → σ i = b) ∧ H.mem (boolVec σ) := by
  let σ : Fin n → Bool := fun i =>
    match ρ i with
    | some b => b
    | none => decide (0 ≤ H.w i)
  refine ⟨σ, fun i b hi => by simp [σ, hi], ?_⟩
  rw [RealHalfspace.mem_iff] at hgood ⊢
  refine hgood.trans (Finset.sum_le_sum fun i _ => ?_)
  cases h : ρ i with
  | some b => cases b <;> simp [σ, h]
  | none =>
    simp only [σ, h, RealHalfspace.midpointVec_eq_match, boolVec_eq_ite]
    by_cases hw : 0 ≤ H.w i
    · simp only [hw, decide_true, ↓reduceIte]; linarith
    · push Not at hw
      simp only [not_le.2 hw, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

private theorem decide_add_mod_two (a b : ℕ) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

private theorem parityOn_union_disjoint {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (f : ι → Bool) :
    parityOn (s ∪ t) f = (parityOn s f ^^ parityOn t f) := by
  simp only [parityOn, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  exact decide_add_mod_two _ _

/-! ### Lemma `lem:boundary-cleanup` and Theorem `thm:expander-lb` -/

/-- The restricted constraint-variable bipartite graph of `F` on the currently free variables of
`ρ`. -/
@[expose] def freeGraph {n : ℕ} (F : ParitySystem (Fin n)) (ρ : PartialAssign n) :
    Fin F.length → Fin n → Prop :=
  fun e j => j ∈ F[e].vars ∧ ρ j = none

instance {n : ℕ} (F : ParitySystem (Fin n)) (ρ : PartialAssign n)
    (e : Fin F.length) (j : Fin n) : Decidable (freeGraph F ρ e j) :=
  inferInstanceAs (Decidable (j ∈ F[e].vars ∧ ρ j = none))

/-- A partial assignment `ρ` satisfies parity equation `e`: all variables of `e` are fixed by `ρ`
and their parity equals `e.rhs`. -/
@[expose] def SatisfiesEq {n : ℕ} (ρ : PartialAssign n) (e : ParityEquation (Fin n)) : Prop :=
  e.vars ⊆ fixSet ρ ∧ parityOn e.vars (fun i => (ρ i).getD false) = e.rhs

/-- **Lemma `lem:boundary-cleanup` (`DirectDepthBound.tex:29-60`)**: given a partial assignment
`ρ₀` keeping `H` good, and a subset `W` of equations such that every nonempty subset `U ⊆ W`
has strictly more than `|U|` unique free neighbors under `ρ₀`, there exists an extension `ρ` of
`ρ₀` fixing exactly the free neighbors of `W` such that every equation in `W` is satisfied by `ρ`
and `H ↾ ρ` remains good. -/
theorem boundary_cleanup {n : ℕ} (F : ParitySystem (Fin n)) (H : RealHalfspace n)
    (ρ₀ : PartialAssign n) (hgood : H.mem (RealHalfspace.midpointVec ρ₀))
    (W : Finset (Fin F.length))
    (hexp : ∀ U ⊆ W, U.Nonempty → U.card < (Bipartite.uniqueNeighbors (freeGraph F ρ₀) U).card) :
    ∃ ρ : PartialAssign n,
      (∀ i, ρ₀ i ≠ none → ρ i = ρ₀ i) ∧
      fixSet ρ = fixSet ρ₀ ∪ Bipartite.neighbors (freeGraph F ρ₀) W ∧
      (∀ e ∈ W, SatisfiesEq ρ F[e]) ∧
      H.mem (RealHalfspace.midpointVec ρ) := by
  classical
  -- Induct on `W.card`, peeling an equation `e₀ ∈ W` with ≥ 2 unique free neighbors in `W`.
  induction hcard : W.card generalizing W ρ₀ with
  | zero =>
    have hW : W = ∅ := Finset.card_eq_zero.1 hcard
    subst hW
    refine ⟨ρ₀, fun _ _ => rfl, ?_, by simp, hgood⟩
    ext i; simp
  | succ k ih =>
    have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    set U := Bipartite.uniqueNeighbors (freeGraph F ρ₀) W
    have hUgt : W.card < U.card := hexp W (Finset.Subset.refl W) hWne
    -- By pigeonhole, some `e₀ ∈ W` has at least two unique neighbors in `U`.
    have hex_e : ∃ e₀ ∈ W, 2 ≤ (U.filter fun j => freeGraph F ρ₀ e₀ j).card := by
      by_contra hall
      push Not at hall
      have hcov : U ⊆ W.biUnion fun e => U.filter fun j => freeGraph F ρ₀ e j := by
        intro j hj
        have hj1 : (W.bipartiteBelow (freeGraph F ρ₀) j).card = 1 :=
          Bipartite.mem_uniqueNeighbors.1 hj
        obtain ⟨e, he⟩ := Finset.card_pos.1
          (by omega : 0 < (W.bipartiteBelow (freeGraph F ρ₀) j).card)
        rw [Finset.mem_bipartiteBelow] at he
        exact Finset.mem_biUnion.2 ⟨e, he.1, Finset.mem_filter.2 ⟨hj, he.2⟩⟩
      have hle : U.card ≤ W.card := calc
        U.card ≤ ∑ e ∈ W, (U.filter fun j => freeGraph F ρ₀ e j).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ W, 1 := Finset.sum_le_sum fun e he => Nat.le_of_lt_succ (hall e he)
        _ = W.card := by simp
      omega
    obtain ⟨e₀, he₀W, he₀2⟩ := hex_e
    set P₀ : Finset (Fin n) := U.filter fun j => freeGraph F ρ₀ e₀ j
    -- Every `j ∈ P₀` appears ONLY in `e₀` among all equations of `W`.
    have hP₀_only : ∀ j ∈ P₀, ∀ e ∈ W, j ∈ F[e].vars → e = e₀ := by
      intro j hj e heW hjv
      have hjU : j ∈ U := (Finset.mem_filter.1 hj).1
      have hje₀ : freeGraph F ρ₀ e₀ j := (Finset.mem_filter.1 hj).2
      have hcard1 : (W.bipartiteBelow (freeGraph F ρ₀) j).card = 1 :=
        Bipartite.mem_uniqueNeighbors.1 hjU
      have hm1 : e ∈ W.bipartiteBelow (freeGraph F ρ₀) j :=
        (Finset.mem_bipartiteBelow _).2 ⟨heW, hjv, hje₀.2⟩
      have hm2 : e₀ ∈ W.bipartiteBelow (freeGraph F ρ₀) j :=
        (Finset.mem_bipartiteBelow _).2 ⟨he₀W, hje₀⟩
      exact Finset.card_le_one.1 hcard1.le e hm1 e₀ hm2
    -- Remaining free variables of `e₀` outside `P₀` (and outside `W.erase e₀`).
    set W' := W.erase e₀
    have hW'card : W'.card = k := by rw [Finset.card_erase_of_mem he₀W, hcard]; simp
    have hW'exp : ∀ V ⊆ W', V.Nonempty →
        V.card < (Bipartite.uniqueNeighbors (freeGraph F ρ₀) V).card :=
      fun V hV hVne => hexp V (hV.trans (Finset.erase_subset _ _)) hVne
    obtain ⟨ρ₁, hρ₁_ext, hρ₁_fix, hρ₁_sat, hρ₁_good⟩ := ih ρ₀ hgood W' hW'exp hW'card
    -- Note that `P₀` is disjoint from `fixSet ρ₁`!
    have hP₀_disj : Disjoint P₀ (fixSet ρ₁) := by
      rw [hρ₁_fix, Finset.disjoint_left]
      intro j hjP hmem
      have hje₀ : freeGraph F ρ₀ e₀ j := (Finset.mem_filter.1 hjP).2
      rcases Finset.mem_union.1 hmem with hfix0 | hnbr
      · have hsome := mem_fixSet.1 hfix0
        rw [hje₀.2] at hsome
        simp at hsome
      · obtain ⟨e, heW', hje⟩ := Bipartite.mem_neighbors.1 hnbr
        have heq := hP₀_only j hjP e (Finset.mem_of_mem_erase heW') hje.1
        exact (Finset.mem_erase.1 heW').1 heq
    -- Now fix any remaining free variables `R` of `e₀` outside `P₀` greedily to keep `H` good.
    set R : Finset (Fin n) := (F[e₀].vars \ P₀) ∩ freeSet ρ₁
    let ρ₂ : PartialAssign n := fun i =>
      if i ∈ R then some (decide (0 ≤ H.w i)) else ρ₁ i
    have hρ₂_good : H.mem (RealHalfspace.midpointVec ρ₂) := by
      rw [RealHalfspace.mem_iff] at hρ₁_good ⊢
      refine hρ₁_good.trans (Finset.sum_le_sum fun i _ => ?_)
      by_cases hiR : i ∈ R
      · have hnone1 : ρ₁ i = none := mem_freeSet.1 (Finset.mem_inter.1 hiR).2
        simp only [ρ₂, hiR, ↓reduceIte, RealHalfspace.midpointVec_eq_match, hnone1]
        by_cases hw : 0 ≤ H.w i
        · simp only [hw, decide_true, ↓reduceIte]; linarith
        · push Not at hw
          simp only [not_le.2 hw, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
      · simp [ρ₂, RealHalfspace.midpointVec_eq_match, hiR]
    have hP₀_disj2 : Disjoint P₀ (fixSet ρ₂) := by
      rw [Finset.disjoint_left]
      intro j hjP hj2
      have hjnotR : j ∉ R := fun h => (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).1).2 hjP
      have hj1 : j ∈ fixSet ρ₁ := by
        rw [mem_fixSet] at hj2 ⊢
        simpa [ρ₂, hjnotR] using hj2
      exact Finset.disjoint_left.1 hP₀_disj hjP hj1
    -- Finally apply `exists_consistent_extension` to `P₀` (`|P₀| ≥ 2`) to satisfy `F[e₀]`.
    set Q₀ : Finset (Fin n) := F[e₀].vars \ P₀
    have hQ₀_sub_fix2 : Q₀ ⊆ fixSet ρ₂ := by
      intro i hi
      by_cases h1 : i ∈ fixSet ρ₁
      · rw [mem_fixSet] at h1 ⊢
        by_cases hiR : i ∈ R
        · simp [ρ₂, hiR]
        · simpa [ρ₂, hiR] using h1
      · have hnone1 : ρ₁ i = none := by
          cases h : ρ₁ i
          · rfl
          · exact absurd (by simp [mem_fixSet, h]) h1
        have hiR : i ∈ R := Finset.mem_inter.2 ⟨hi, mem_freeSet.2 hnone1⟩
        simp [mem_fixSet, ρ₂, hiR]
    let b_rem : Bool := parityOn Q₀ fun i => (ρ₂ i).getD false
    obtain ⟨τ, hτfix, hτpar, hgood_final⟩ :=
      exists_consistent_extension H ρ₂ hρ₂_good hP₀_disj2 he₀2 (xor F[e₀].rhs b_rem)
    set ρ := extendPartial ρ₂ τ
    have hρ_ext_ρ₁ : ∀ i, ρ₁ i ≠ none → ρ i = ρ₁ i := by
      intro i hi
      have hnotR : i ∉ R := fun h => hi (mem_freeSet.1 (Finset.mem_inter.1 h).2)
      have hρ₂i : ρ₂ i = ρ₁ i := by simp [ρ₂, hnotR]
      cases h : ρ₁ i with
      | none => exact absurd h hi
      | some b => simp [ρ, hρ₂i, h]
    refine ⟨ρ, fun i hi => (hρ_ext_ρ₁ i (by rw [hρ₁_ext i hi]; exact hi)).trans (hρ₁_ext i hi),
      ?_, ?_, hgood_final⟩
    · -- `fixSet ρ = fixSet ρ₀ ∪ neighbors (freeGraph F ρ₀) W`
      ext i
      simp only [Finset.mem_union]
      rw [Bipartite.mem_neighbors]
      constructor
      · intro hi
        rw [mem_fixSet] at hi
        by_cases h2 : i ∈ fixSet ρ₂
        · by_cases hiR : i ∈ R
          · right
            have hvars : i ∈ F[e₀].vars := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hiR).1).1
            have hnone1 : ρ₁ i = none := mem_freeSet.1 (Finset.mem_inter.1 hiR).2
            have hnone0 : ρ₀ i = none := by
              by_contra hne
              have := hρ₁_ext i hne
              rw [hnone1] at this
              exact hne this.symm
            exact ⟨e₀, he₀W, hvars, hnone0⟩
          · have hi1 : i ∈ fixSet ρ₁ := by
              rw [mem_fixSet] at h2 ⊢
              simpa [ρ₂, hiR] using h2
            rw [hρ₁_fix] at hi1
            rcases Finset.mem_union.1 hi1 with h0 | hnbr
            · exact Or.inl h0
            · obtain ⟨e, heW', hje⟩ := Bipartite.mem_neighbors.1 hnbr
              exact Or.inr ⟨e, Finset.mem_of_mem_erase heW', hje⟩
        · have hnone2 : ρ₂ i = none := by
            cases h : ρ₂ i
            · rfl
            · exact absurd (by simp [mem_fixSet, h]) h2
          have hiτ : i ∈ fixSet τ := by
            rw [mem_fixSet]
            simpa [ρ, extendPartial_eq_or, hnone2] using hi
          rw [hτfix] at hiτ
          exact Or.inr ⟨e₀, he₀W, (Finset.mem_filter.1 hiτ).2⟩
      · intro hi
        rcases hi with h0 | ⟨e, heW, hvars, hnone0⟩
        · have hne0 : ρ₀ i ≠ none := by
            have := mem_fixSet.1 h0; cases h : ρ₀ i <;> simp_all
          rw [mem_fixSet, hρ_ext_ρ₁ i (by rw [hρ₁_ext i hne0]; exact hne0), hρ₁_ext i hne0]
          exact mem_fixSet.1 h0
        · by_cases he : e = e₀
          · subst he
            by_cases hiP : i ∈ P₀
            · have hnone2 : ρ₂ i = none := by
                have := Finset.disjoint_left.1 hP₀_disj2 hiP
                cases h : ρ₂ i
                · rfl
                · exact absurd (by simp [mem_fixSet, h]) this
              rw [mem_fixSet]
              simpa [ρ, extendPartial_eq_or, hnone2] using mem_fixSet.1 (hτfix.symm ▸ hiP)
            · have hiQ : i ∈ Q₀ := Finset.mem_sdiff.2 ⟨hvars, hiP⟩
              have hi2 := hQ₀_sub_fix2 hiQ
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 hi2)
              simp [mem_fixSet, ρ, hb]
          · have heW' : e ∈ W' := Finset.mem_erase.2 ⟨he, heW⟩
            have hi1 : i ∈ fixSet ρ₁ := hρ₁_fix.symm ▸
              Finset.mem_union_right _ (Bipartite.mem_neighbors.2 ⟨e, heW', hvars, hnone0⟩)
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 hi1)
            rw [mem_fixSet, hρ_ext_ρ₁ i (by simp [hb]), hb]
            rfl
    · intro e heW
      by_cases he : e = e₀
      · subst e
        have hP₀_sub : P₀ ⊆ F[e₀].vars := fun j hj => (Finset.mem_filter.1 hj).2.1
        have hvars_sub : F[e₀].vars ⊆ fixSet ρ := by
          intro i hi
          by_cases hiP : i ∈ P₀
          · have hnone2 : ρ₂ i = none := by
              have := Finset.disjoint_left.1 hP₀_disj2 hiP
              cases h : ρ₂ i
              · rfl
              · exact absurd (by simp [mem_fixSet, h]) this
            rw [mem_fixSet]
            simpa [ρ, extendPartial_eq_or, hnone2] using mem_fixSet.1 (hτfix.symm ▸ hiP)
          · have hi2 := hQ₀_sub_fix2 (Finset.mem_sdiff.2 ⟨hi, hiP⟩)
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 hi2)
            simp [mem_fixSet, ρ, hb]
        refine ⟨hvars_sub, ?_⟩
        have hunion : P₀ ∪ Q₀ = F[e₀].vars := Finset.union_sdiff_of_subset hP₀_sub
        have hpar_split : parityOn F[e₀].vars (fun i => (ρ i).getD false) =
            xor (parityOn P₀ (fun i => (ρ i).getD false))
                (parityOn Q₀ (fun i => (ρ i).getD false)) :=
          hunion ▸ parityOn_union_disjoint disjoint_sdiff_self_right _
        have hpar_P : parityOn P₀ (fun i => (ρ i).getD false) =
            parityOn P₀ (fun i => (τ i).getD false) :=
          parityOn_congr fun i hi => by
            have hnone2 : ρ₂ i = none := by
              have := Finset.disjoint_left.1 hP₀_disj2 hi
              cases h : ρ₂ i
              · rfl
              · exact absurd (by simp [mem_fixSet, h]) this
            simp [ρ, hnone2]
        have hpar_Q : parityOn Q₀ (fun i => (ρ i).getD false) = b_rem :=
          parityOn_congr fun i hi => by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hQ₀_sub_fix2 hi))
            simp [ρ, hb]
        rw [hpar_split, hpar_P, hpar_Q, hτpar]
        cases F[e₀].rhs <;> cases b_rem <;> rfl
      · have hsat1 := hρ₁_sat e (Finset.mem_erase.2 ⟨he, heW⟩)
        refine ⟨fun i hi => ?_, ?_⟩
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hsat1.1 hi))
          rw [mem_fixSet, hρ_ext_ρ₁ i (by simp [hb]), hb]; rfl
        · rw [← hsat1.2]
          exact parityOn_congr fun i hi => by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hsat1.1 hi))
            rw [hρ_ext_ρ₁ i (by simp [hb]), hb]

/-- The expander walk state invariant for both top-down `SCPDAG` and bottom-up `SCPDerivesInDepth`
proofs on a parity system `F`. -/
private structure ExpanderState {n : ℕ} (F : ParitySystem (Fin n)) (r : ℕ) where
  ρ : PartialAssign n
  W_done : Finset (Fin F.length)
  M : Finset (Fin n)
  hW_lt : W_done.card < r
  hfix_sub : ∀ i ∈ fixSet ρ, i ∈ M ∨ ∃ e ∈ W_done, i ∈ F[e].vars
  hsat : ∀ e ∈ W_done, SatisfiesEq ρ F[e]
  hexp : ∀ W ⊆ Finset.univ \ W_done, W.Nonempty → W.card ≤ r - W_done.card →
    3 * W.card < (Bipartite.uniqueNeighbors (freeGraph F ρ) W).card
  hpot : ((Bipartite.uniqueNeighbors (constraintGraph F) W_done) \ M).card ≤ 3 * W_done.card

/-- In a valid `ExpanderState`, no clause of `paritySystemCNF F` can be falsified by every
`{0, 1}` point of a good halfspace `H` (`H.mem (midpointVec st.ρ)`). -/
private theorem exists_sat_in_halfspace_of_expanderState {n r : ℕ} {F : ParitySystem (Fin n)}
    (st : ExpanderState F r) (H : RealHalfspace n)
    (hgood : H.mem (RealHalfspace.midpointVec st.ρ)) (e : Fin F.length) :
    ∃ σ : Fin n → Bool, H.mem (boolVec σ) ∧ parityOn F[e].vars σ = F[e].rhs := by
  classical
  by_cases he : e ∈ st.W_done
  · obtain ⟨σ, hσext, hσmem⟩ := exists_boolVec_mem_of_midpoint H st.ρ hgood
    refine ⟨σ, hσmem, ?_⟩
    have hsat := st.hsat e he
    rw [← hsat.2]
    exact parityOn_congr fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hsat.1 hi))
      rw [hσext i b hb, hb]; rfl
  · have hsub : ({e} : Finset (Fin F.length)) ⊆ Finset.univ \ st.W_done := by
      simp [he]
    have h1 : 1 ≤ r - st.W_done.card := by have := st.hW_lt; omega
    have hexp1 : ∀ U ⊆ ({e} : Finset (Fin F.length)), U.Nonempty →
        U.card < (Bipartite.uniqueNeighbors (freeGraph F st.ρ) U).card := by
      intro U hU hUne
      have hUeq : U = {e} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨hUne, fun x hx => Finset.mem_singleton.1 (hU hx)⟩
      subst hUeq
      have h3 := st.hexp {e} hsub (Finset.singleton_nonempty e) (by simpa using h1)
      simp only [Finset.card_singleton] at h3 ⊢
      omega
    obtain ⟨ρ', -, -, hsat', hgood'⟩ := boundary_cleanup F H st.ρ hgood {e} hexp1
    obtain ⟨σ, hσext, hσmem⟩ := exists_boolVec_mem_of_midpoint H ρ' hgood'
    refine ⟨σ, hσmem, ?_⟩
    have hsat := hsat' e (Finset.mem_singleton_self e)
    rw [← hsat.2]
    exact parityOn_congr fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hsat.1 hi))
      rw [hσext i b hb, hb]; rfl

/-- One move + cleanup step of the expander walk: given a valid state `st`, a good halfspace `H`,
and two halfspaces `H₁, H₂` covering `H ∩ {0, 1}^n`, either `r * s ≤ |M| + 2` (exhausting `k`
when `F` is an `(r, s + 3)`-boundary expander), or we advance to a child `H' ∈ {H₁, H₂}` with a
new valid `ExpanderState` whose `M'` satisfies `|M'| ≤ |M| + 2`. -/
private theorem expander_walk_step {n r : ℕ} {s : ℝ} {F : ParitySystem (Fin n)}
    (hF : IsBoundaryExpander (constraintGraph F) r (s + 3))
    (st : ExpanderState F r) (H H₁ H₂ : RealHalfspace n)
    (hgood : H.mem (RealHalfspace.midpointVec st.ρ))
    (hcover : ∀ σ : Fin n → Bool, H.mem (boolVec σ) → H₁.mem (boolVec σ) ∨ H₂.mem (boolVec σ)) :
    s * (r : ℝ) ≤ (st.M.card : ℝ) + 2 ∨
    ∃ (st' : ExpanderState F r),
      st'.M.card ≤ st.M.card + 2 ∧
      (H₁.mem (RealHalfspace.midpointVec st'.ρ) ∨ H₂.mem (RealHalfspace.midpointVec st'.ρ)) := by
  classical
  obtain ⟨τ, hdisjτ, hτcard, hmem_child⟩ := crux_bool_restrict H H₁ H₂ st.ρ hgood
    (fun σ _ hσ => hcover σ hσ)
  set ρ₁ := extendPartial st.ρ τ
  set M' := st.M ∪ fixSet τ
  have hM'card : M'.card ≤ st.M.card + 2 := (Finset.card_union_le _ _).trans (by omega)
  -- Pick the good child `H' ∈ {H₁, H₂}`.
  obtain ⟨H', hH'choice, hH'good⟩ :
      ∃ H' : RealHalfspace n, (H' = H₁ ∨ H' = H₂) ∧ H'.mem (RealHalfspace.midpointVec ρ₁) := by
    rcases hmem_child with h1 | h2
    · exact ⟨H₁, Or.inl rfl, h1⟩
    · exact ⟨H₂, Or.inr rfl, h2⟩
  -- Every nonempty `U ⊆ univ \ W_done` with `|U| ≤ r - |W_done|` still has `|U| < |δ_{ρ₁}(U)|`.
  have hdrop : ∀ U ⊆ Finset.univ \ st.W_done, U.Nonempty → U.card ≤ r - st.W_done.card →
      U.card < (Bipartite.uniqueNeighbors (freeGraph F ρ₁) U).card := by
    intro U hU hUne hUle
    have hprev := st.hexp U hU hUne hUle
    have hsub : Bipartite.uniqueNeighbors (freeGraph F st.ρ) U \ fixSet τ ⊆
        Bipartite.uniqueNeighbors (freeGraph F ρ₁) U := by
      intro j hj
      have hjU := (Finset.mem_sdiff.1 hj).1
      have hjnotτ := (Finset.mem_sdiff.1 hj).2
      have hnoneτ : τ j = none := by
        cases h : τ j
        · rfl
        · exact absurd (by simp [mem_fixSet, h]) hjnotτ
      rw [Bipartite.mem_uniqueNeighbors] at hjU ⊢
      obtain ⟨e, he⟩ := Finset.card_pos.1
        (by omega : 0 < (U.bipartiteBelow (freeGraph F st.ρ) j).card)
      have hnoneρ : st.ρ j = none := ((Finset.mem_bipartiteBelow _).1 he).2.2
      have hfilt_eq : U.bipartiteBelow (freeGraph F ρ₁) j =
          U.bipartiteBelow (freeGraph F st.ρ) j := by
        ext e'
        simp [Finset.mem_bipartiteBelow, freeGraph, ρ₁, hnoneρ, hnoneτ]
      rw [hfilt_eq]
      exact hjU
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.le_card_sdiff (fixSet τ) (Bipartite.uniqueNeighbors (freeGraph F st.ρ) U)
    have hUpos : 1 ≤ U.card := Finset.card_pos.2 hUne
    omega
  -- Choose `W_new ⊆ univ \ W_done` of MAXIMUM cardinality among subsets with
  -- `|W_new| ≤ r - |W_done|` and `|δ_{ρ₁}(W_new)| ≤ 3 * |W_new|`.
  set cand : Finset (Finset (Fin F.length)) :=
    (Finset.univ \ st.W_done).powerset.filter fun W =>
      W.card ≤ r - st.W_done.card ∧
      (Bipartite.uniqueNeighbors (freeGraph F ρ₁) W).card ≤ 3 * W.card
  have hcand_ne : cand.Nonempty := ⟨∅, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.empty_subset _), Nat.zero_le _, by
      simp [Bipartite.uniqueNeighbors, Finset.bipartiteBelow]⟩⟩
  obtain ⟨W_new, hWnew_mem, hWnew_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  have hWnew_sub : W_new ⊆ Finset.univ \ st.W_done :=
    Finset.mem_powerset.1 (Finset.mem_filter.1 hWnew_mem).1
  have hWnew_le : W_new.card ≤ r - st.W_done.card := (Finset.mem_filter.1 hWnew_mem).2.1
  have hWnew_bd : (Bipartite.uniqueNeighbors (freeGraph F ρ₁) W_new).card ≤ 3 * W_new.card :=
    (Finset.mem_filter.1 hWnew_mem).2.2
  have hdisjW : Disjoint st.W_done W_new := by
    rw [Finset.disjoint_right]
    intro e he
    exact (Finset.mem_sdiff.1 (hWnew_sub he)).2
  set W_done' := st.W_done ∪ W_new
  -- Verify the potential invariant on `(W_done', M')`.
  have hpot' : ((Bipartite.uniqueNeighbors (constraintGraph F) W_done') \ M').card ≤
      3 * W_done'.card := by
    have hsub_pot : (Bipartite.uniqueNeighbors (constraintGraph F) W_done') \ M' ⊆
        ((Bipartite.uniqueNeighbors (constraintGraph F) st.W_done) \ st.M) ∪
        Bipartite.uniqueNeighbors (freeGraph F ρ₁) W_new := by
      intro j hj
      have hjU := (Finset.mem_sdiff.1 hj).1
      have hjnotM' := (Finset.mem_sdiff.1 hj).2
      have hjnotM : j ∉ st.M := fun h => hjnotM' (Finset.mem_union_left _ h)
      have hjnotτ : j ∉ fixSet τ := fun h => hjnotM' (Finset.mem_union_right _ h)
      have hcard1 : (W_done'.bipartiteBelow (constraintGraph F) j).card = 1 :=
        Bipartite.mem_uniqueNeighbors.1 hjU
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.1
        (by omega : 0 < (W_done'.bipartiteBelow (constraintGraph F) j).card)
      have he₀W : e₀ ∈ W_done' := ((Finset.mem_bipartiteBelow _).1 he₀).1
      have he₀j : j ∈ F[e₀].vars := ((Finset.mem_bipartiteBelow _).1 he₀).2
      have huniq : ∀ e ∈ W_done', j ∈ F[e].vars → e = e₀ := fun e he hjv =>
        Finset.card_le_one.1 hcard1.le e ((Finset.mem_bipartiteBelow _).2 ⟨he, hjv⟩) e₀ he₀
      rcases Finset.mem_union.1 he₀W with he_old | he_new
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.2
          ⟨Bipartite.mem_uniqueNeighbors.2 ?_, hjnotM⟩)
        have hfeq : st.W_done.bipartiteBelow (constraintGraph F) j = {e₀} := by
          ext e
          simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton, constraintGraph_iff]
          exact ⟨fun h => huniq e (Finset.mem_union_left _ h.1) h.2,
            fun h => h ▸ ⟨he_old, he₀j⟩⟩
        rw [hfeq, Finset.card_singleton]
      · refine Finset.mem_union_right _ ?_
        have hnot_old : ∀ e ∈ st.W_done, j ∉ F[e].vars := fun e he hjv => by
          have heq := huniq e (Finset.mem_union_left _ he) hjv
          exact Finset.disjoint_left.1 hdisjW (heq ▸ he) he_new
        have hnoneρ : st.ρ j = none := by
          by_contra hne
          have hfix : j ∈ fixSet st.ρ := by
            rw [mem_fixSet]; cases h : st.ρ j <;> simp_all
          rcases st.hfix_sub j hfix with hM | ⟨e, he, hjv⟩
          · exact hjnotM hM
          · exact hnot_old e he hjv
        have hnoneτ : τ j = none := by
          cases h : τ j
          · rfl
          · exact absurd (by simp [mem_fixSet, h]) hjnotτ
        have hnone1 : ρ₁ j = none := by simp [ρ₁, hnoneρ, hnoneτ]
        refine Bipartite.mem_uniqueNeighbors.2 ?_
        have hfeq : W_new.bipartiteBelow (freeGraph F ρ₁) j = {e₀} := by
          ext e
          simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton, freeGraph]
          exact ⟨fun h => huniq e (Finset.mem_union_right _ h.1) h.2.1,
            fun h => h ▸ ⟨he_new, he₀j, hnone1⟩⟩
        rw [hfeq, Finset.card_singleton]
    calc ((Bipartite.uniqueNeighbors (constraintGraph F) W_done') \ M').card
        ≤ ((Bipartite.uniqueNeighbors (constraintGraph F) st.W_done) \ st.M).card +
            (Bipartite.uniqueNeighbors (freeGraph F ρ₁) W_new).card :=
          (Finset.card_le_card hsub_pot).trans (Finset.card_union_le _ _)
      _ ≤ 3 * st.W_done.card + 3 * W_new.card := Nat.add_le_add st.hpot hWnew_bd
      _ = 3 * W_done'.card := by rw [Finset.card_union_of_disjoint hdisjW]; ring
  -- Check whether `W_done'.card = r` (we exhausted the expansion budget!).
  by_cases hfull : W_done'.card = r
  · left
    have hF_bd := hF W_done' (le_of_eq hfull)
    have hcard_split : (Bipartite.uniqueNeighbors (constraintGraph F) W_done').card ≤
        ((Bipartite.uniqueNeighbors (constraintGraph F) W_done') \ M').card + M'.card := by
      have hsub : Bipartite.uniqueNeighbors (constraintGraph F) W_done' ⊆
          (Bipartite.uniqueNeighbors (constraintGraph F) W_done' \ M') ∪ M' :=
        fun j hj => by by_cases h : j ∈ M' <;> simp [hj, h]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 : ((Bipartite.uniqueNeighbors (constraintGraph F) W_done').card : ℝ) ≤
        3 * (r : ℝ) + ((st.M.card : ℝ) + 2) := by
      have : (Bipartite.uniqueNeighbors (constraintGraph F) W_done').card ≤
          3 * r + (st.M.card + 2) := by
        rw [hfull] at hpot'
        omega
      exact_mod_cast this
    rw [hfull] at hF_bd
    linarith
  · right
    have hW_lt' : W_done'.card < r := by
      have := st.hW_lt
      have : W_done'.card = st.W_done.card + W_new.card := Finset.card_union_of_disjoint hdisjW
      omega
    -- Clean up `W_new` using `boundary_cleanup`.
    obtain ⟨ρ', hρ'_ext, hρ'_fix, hρ'_sat, hρ'_good⟩ :=
      boundary_cleanup F H' ρ₁ hH'good W_new fun U hU hUne =>
        hdrop U (hU.trans hWnew_sub) hUne ((Finset.card_le_card hU).trans hWnew_le)
    have hfix_sub' : ∀ i ∈ fixSet ρ', i ∈ M' ∨ ∃ e ∈ W_done', i ∈ F[e].vars := by
      intro i hi
      rw [hρ'_fix] at hi
      rcases Finset.mem_union.1 hi with h1 | hnbr
      · have : i ∈ fixSet st.ρ ∨ i ∈ fixSet τ := by
          rw [mem_fixSet] at h1
          cases h : st.ρ i with
          | some b => exact Or.inl (by simp [mem_fixSet, h])
          | none =>
            right
            rw [mem_fixSet]
            simpa [ρ₁, extendPartial_eq_or, h] using h1
        rcases this with hρ | hτ
        · rcases st.hfix_sub i hρ with hM | ⟨e, he, hjv⟩
          · exact Or.inl (Finset.mem_union_left _ hM)
          · exact Or.inr ⟨e, Finset.mem_union_left _ he, hjv⟩
        · exact Or.inl (Finset.mem_union_right _ hτ)
      · obtain ⟨e, he, hjv, -⟩ := Bipartite.mem_neighbors.1 hnbr
        exact Or.inr ⟨e, Finset.mem_union_right _ he, hjv⟩
    have hsat' : ∀ e ∈ W_done', SatisfiesEq ρ' F[e] := by
      intro e he
      rcases Finset.mem_union.1 he with he_old | he_new
      · have hs := st.hsat e he_old
        refine ⟨fun i hi => ?_, ?_⟩
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hs.1 hi))
          have h1 : ρ₁ i = some b := by simp [ρ₁, hb]
          rw [mem_fixSet, hρ'_ext i (by simp [h1]), h1]; rfl
        · rw [← hs.2]
          exact parityOn_congr fun i hi => by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_fixSet.1 (hs.1 hi))
            have h1 : ρ₁ i = some b := by simp [ρ₁, hb]
            rw [hρ'_ext i (by simp [h1]), h1, hb]
      · exact hρ'_sat e he_new
    -- Verify the `(r - |W_done'|, > 3)` boundary expansion invariant by maximality of `W_new`.
    have hexp' : ∀ W ⊆ Finset.univ \ W_done', W.Nonempty → W.card ≤ r - W_done'.card →
        3 * W.card < (Bipartite.uniqueNeighbors (freeGraph F ρ') W).card := by
      intro W hW hWne hWle
      by_contra hle3
      push Not at hle3
      have hdisj_WW : Disjoint W_new W := by
        rw [Finset.disjoint_right]
        intro e he
        have := (Finset.mem_sdiff.1 (hW he)).2
        exact fun h => this (Finset.mem_union_right _ h)
      have hUW_sub : Bipartite.uniqueNeighbors (freeGraph F ρ₁) (W_new ∪ W) ⊆
          Bipartite.uniqueNeighbors (freeGraph F ρ₁) W_new ∪
          Bipartite.uniqueNeighbors (freeGraph F ρ') W := by
        intro j hj
        have hcard1 : ((W_new ∪ W).bipartiteBelow (freeGraph F ρ₁) j).card = 1 :=
          Bipartite.mem_uniqueNeighbors.1 hj
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.1
          (by omega : 0 < ((W_new ∪ W).bipartiteBelow (freeGraph F ρ₁) j).card)
        have he₀U := ((Finset.mem_bipartiteBelow _).1 he₀).1
        have he₀j := ((Finset.mem_bipartiteBelow _).1 he₀).2
        have huniq : ∀ e ∈ W_new ∪ W, freeGraph F ρ₁ e j → e = e₀ := fun e he hfj =>
          Finset.card_le_one.1 hcard1.le e ((Finset.mem_bipartiteBelow _).2 ⟨he, hfj⟩) e₀ he₀
        rcases Finset.mem_union.1 he₀U with he1 | he2
        · refine Finset.mem_union_left _ (Bipartite.mem_uniqueNeighbors.2 ?_)
          have hfeq : W_new.bipartiteBelow (freeGraph F ρ₁) j = {e₀} := by
            ext e
            simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton]
            exact ⟨fun h => huniq e (Finset.mem_union_left _ h.1) h.2,
              fun h => h ▸ ⟨he1, he₀j⟩⟩
          rw [hfeq, Finset.card_singleton]
        · refine Finset.mem_union_right _ ?_
          -- `j` has no neighbor in `W_new`, so `j ∉ neighbors (freeGraph F ρ₁) W_new`,
          -- hence `ρ' j = none`!
          have hnotnbr : j ∉ Bipartite.neighbors (freeGraph F ρ₁) W_new := by
            intro hnbr
            obtain ⟨e, he1, hfj⟩ := Bipartite.mem_neighbors.1 hnbr
            have heq := huniq e (Finset.mem_union_left _ he1) hfj
            exact Finset.disjoint_left.1 hdisj_WW (heq ▸ he1) he2
          have hnone' : ρ' j = none := by
            by_contra hne
            have hfix' : j ∈ fixSet ρ' := by
              rw [mem_fixSet]; cases h : ρ' j <;> simp_all
            rw [hρ'_fix] at hfix'
            rcases Finset.mem_union.1 hfix' with hfix1 | hnbr
            · have := mem_fixSet.1 hfix1
              simp [he₀j.2] at this
            · exact hnotnbr hnbr
          refine Bipartite.mem_uniqueNeighbors.2 ?_
          have hfeq : W.bipartiteBelow (freeGraph F ρ') j = {e₀} := by
            ext e
            simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton, freeGraph]
            exact ⟨fun h => huniq e (Finset.mem_union_right _ h.1) ⟨h.2.1, he₀j.2⟩,
              fun h => h ▸ ⟨he2, he₀j.1, hnone'⟩⟩
          rw [hfeq, Finset.card_singleton]
      have hUW_bd : (Bipartite.uniqueNeighbors (freeGraph F ρ₁) (W_new ∪ W)).card ≤
          3 * (W_new ∪ W).card := by
        calc (Bipartite.uniqueNeighbors (freeGraph F ρ₁) (W_new ∪ W)).card
            ≤ (Bipartite.uniqueNeighbors (freeGraph F ρ₁) W_new).card +
                (Bipartite.uniqueNeighbors (freeGraph F ρ') W).card :=
              (Finset.card_le_card hUW_sub).trans (Finset.card_union_le _ _)
          _ ≤ 3 * W_new.card + 3 * W.card := Nat.add_le_add hWnew_bd hle3
          _ = 3 * (W_new ∪ W).card := by rw [Finset.card_union_of_disjoint hdisj_WW]; ring
      have hUW_cand : W_new ∪ W ∈ cand := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, hUW_bd⟩
        · exact Finset.union_subset hWnew_sub (hW.trans (Finset.sdiff_subset_sdiff
            (Finset.Subset.refl _) Finset.subset_union_left))
        · rw [Finset.card_union_of_disjoint hdisj_WW]
          have : W_done'.card = st.W_done.card + W_new.card := Finset.card_union_of_disjoint hdisjW
          omega
      have hmax := hWnew_max (W_new ∪ W) hUW_cand
      rw [Finset.card_union_of_disjoint hdisj_WW] at hmax
      have hWpos := Finset.card_pos.2 hWne
      omega
    refine ⟨⟨ρ', W_done', M', hW_lt', hfix_sub', hsat', hexp', hpot'⟩, hM'card, ?_⟩
    rcases hH'choice with rfl | rfl
    · exact Or.inl hρ'_good
    · exact Or.inr hρ'_good

/-- Initial `ExpanderState` at `ρ = *^n`, `W_done = ∅`, `M = ∅`. -/
private def initExpanderState {n r : ℕ} {s : ℝ} (F : ParitySystem (Fin n)) (hr : 0 < r)
    (hs : 0 < s) (hF : IsBoundaryExpander (constraintGraph F) r (s + 3)) :
    ExpanderState F r where
  ρ := fun _ => none
  W_done := ∅
  M := ∅
  hW_lt := by simpa using hr
  hfix_sub := by simp [fixSet_none]
  hsat := by simp
  hexp := fun W _ hWne hWle => by
    have hbd := hF W (by simpa using hWle)
    have hfg : Bipartite.uniqueNeighbors (freeGraph F fun _ => none) W =
        Bipartite.uniqueNeighbors (constraintGraph F) W := by
      ext j
      simp only [Bipartite.mem_uniqueNeighbors]
      have hbb : W.bipartiteBelow (freeGraph F fun _ => none) j =
          W.bipartiteBelow (constraintGraph F) j := by
        ext e
        simp [Finset.mem_bipartiteBelow, freeGraph, constraintGraph_iff]
      rw [hbb]
    rw [hfg]
    have hpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hWne)
    have hlt : 3 * (W.card : ℝ) < ((Bipartite.uniqueNeighbors (constraintGraph F) W).card : ℝ) := by
      nlinarith
    exact_mod_cast hlt
  hpot := by simp [Bipartite.uniqueNeighbors, Finset.bipartiteBelow]

private theorem scpDAG_walk_expander {n r : ℕ} {s : ℝ} {F : ParitySystem (Fin n)}
    (hF : IsBoundaryExpander (constraintGraph F) r (s + 3))
    (D : SCPDAG (paritySystemCNF F)) :
    ∀ (d : ℕ) (u : Fin D.numNodes) (st : ExpanderState F r),
      D.nodeDepth u ≤ d →
      (D.label u).mem (RealHalfspace.midpointVec st.ρ) →
      s * (r : ℝ) ≤ (st.M.card : ℝ) + 2 * (d : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro u st hdepth hgood
    exfalso
    have hleaf : D.children u = none := by
      cases hc : D.children u with
      | none => rfl
      | some vw =>
        have := D.nodeDepth_internal hc
        omega
    obtain ⟨c, hc_mem, hc_fals⟩ := D.leaf_sound u hleaf
    rw [mem_paritySystemCNF_iff] at hc_mem
    obtain ⟨eq_item, heq_mem, hc_in⟩ := hc_mem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heq_mem
    obtain ⟨σ, hσmem, hσholds⟩ :=
      exists_sat_in_halfspace_of_expanderState st (D.label u) hgood ⟨idx, hidx⟩
    have hc_true : c.eval σ = true := by
      have hpar := (CNF.eval_parityOnEq_eq_true_iff F[idx].vars F[idx].rhs σ).2 hσholds
      exact ((CNF.eval_eq_true_iff _ _).1 hpar) c hc_in
    have hc_false := hc_fals σ hσmem
    simp [hc_true] at hc_false
  | succ d ih =>
    intro u st hdepth hgood
    cases hc : D.children u with
    | none =>
      have h0 : D.nodeDepth u = 0 := D.nodeDepth_leaf hc
      have h := ih u st (by omega) hgood
      push_cast at h ⊢
      linarith
    | some vw =>
      rcases vw with ⟨v, w⟩
      have hdu := D.nodeDepth_internal hc
      rcases expander_walk_step hF st (D.label u) (D.label v) (D.label w) hgood
          (D.internal_sound u v w hc) with hstop | ⟨st', hM'le, hmem'⟩
      · push_cast
        linarith
      · have hM'R : (st'.M.card : ℝ) ≤ (st.M.card : ℝ) + 2 := by exact_mod_cast hM'le
        rcases hmem' with hv | hw
        · have hrec := ih v st' (by omega) hv
          push_cast at hrec ⊢
          linarith
        · have hrec := ih w st' (by omega) hw
          push_cast at hrec ⊢
          linarith

/-- **Theorem `thm:expander-lb` (`DirectDepthBound.tex:19-21`)**: if a system `F` of `𝔽₂`-linear
equations is an `(r, s + 3)`-boundary expander (`s ≥ 0`), then every Semantic Cutting Planes
refutation of `paritySystemCNF F` has depth at least `r * s / 2`. -/
theorem scpDepth_expander_ge {n r d : ℕ} {s : ℝ} (F : ParitySystem (Fin n)) (hs : 0 ≤ s)
    (hF : IsBoundaryExpander (constraintGraph F) r (s + 3))
    (h : SCPRefutableInDepth (paritySystemCNF F) d) :
    (r : ℝ) * s / 2 ≤ (d : ℝ) := by
  by_cases hrs : r = 0 ∨ s = 0
  · rcases hrs with rfl | rfl <;> simp
  push Not at hrs
  have hrpos : 0 < r := Nat.pos_of_ne_zero hrs.1
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hrs.2)
  obtain ⟨D, hDd⟩ := h
  let st₀ := initExpanderState F hrpos hspos hF
  have hwalk := scpDAG_walk_expander hF D d D.root st₀ hDd (D.root_univ _)
  have hM0 : st₀.M.card = 0 := rfl
  rw [hM0] at hwalk
  simp only [Nat.cast_zero, zero_add] at hwalk
  linarith

/-! ### Bottom-Up `sCP` Relaxation Survival (`half_mem_scpRelaxation_of_expander`) -/

/-- The initial halfspace family associated with a CNF formula: box halfspaces `0 ≤ x_i ≤ 1`
together with the clause halfspaces `RealHalfspace.ofIneq c.toIneq`. -/
@[expose] def cnfHalfspaces {n : ℕ} (φ : CNF (Fin n)) : Set (RealHalfspace n) :=
  {H | ∃ I ∈ cnfSystem φ, H = RealHalfspace.ofIneq I}

/-- Negating a halfspace `w·x ≥ b` strictly away from a finite set of Boolean points `{0, 1}^n`
and a single real witness point `p` with `¬ H.mem p`, producing a closed halfspace `Hneg`
containing `p` and agreeing with `¬ H` on all of `{0, 1}^n`. -/
private theorem exists_closed_neg_halfspace {n : ℕ} (H : RealHalfspace n) (p : Fin n → ℝ)
    (hp : ¬ H.mem p) :
    ∃ Hneg : RealHalfspace n,
      Hneg.mem p ∧ ∀ σ : Fin n → Bool, Hneg.mem (boolVec σ) ↔ ¬ H.mem (boolVec σ) := by
  classical
  have hp_lt : ∑ i : Fin n, H.w i * p i < H.b := not_le.1 hp
  let gaps : Finset ℝ :=
    insert (H.b - ∑ i : Fin n, H.w i * p i)
      ((Finset.univ.filter fun σ : Fin n → Bool => ¬ H.mem (boolVec σ)).image
        fun σ => H.b - ∑ i : Fin n, H.w i * boolVec σ i)
  have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨ε, hε_mem, hε_min⟩ := Finset.exists_min_image gaps id hgaps_ne
  have hε_pos : 0 < ε := by
    rcases Finset.mem_insert.1 hε_mem with rfl | himg
    · linarith
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 himg
      have hlt := not_le.1 (Finset.mem_filter.1 hσ).2
      linarith
  let Hneg : RealHalfspace n := ⟨fun i => -H.w i, -H.b + ε⟩
  refine ⟨Hneg, ?_, fun σ => ?_⟩
  · rw [RealHalfspace.mem_iff]
    have hle : ε ≤ H.b - ∑ i : Fin n, H.w i * p i :=
      hε_min _ (Finset.mem_insert_self _ _)
    simp only [Hneg, neg_mul, Finset.sum_neg_distrib]
    linarith
  · simp only [Hneg, RealHalfspace.mem_iff, neg_mul, Finset.sum_neg_distrib, not_le]
    constructor
    · intro h
      linarith
    · intro hlt
      have hmem_f : σ ∈ Finset.univ.filter fun σ' : Fin n → Bool => ¬ H.mem (boolVec σ') :=
        Finset.mem_filter.2 ⟨Finset.mem_univ σ, not_le.2 hlt⟩
      have hle : ε ≤ H.b - ∑ i : Fin n, H.w i * boolVec σ i :=
        hε_min _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨σ, hmem_f, rfl⟩))
      linarith

/-- Bottom-up induction matching `scpDAG_walk_expander`: if `H` is derived in bottom-up `sCP`
depth `d` from `cnfHalfspaces (paritySystemCNF F)`, and `Hneg` separates `H` on `{0, 1}^n` while
containing `midpointVec st.ρ`, then `s * r ≤ |st.M| + 2 * d`. -/
private theorem scpDerives_walk_expander {n r : ℕ} {s : ℝ} {F : ParitySystem (Fin n)}
    (hF : IsBoundaryExpander (constraintGraph F) r (s + 3)) :
    ∀ {H : RealHalfspace n} {d : ℕ},
      SCPDerivesInDepth (cnfHalfspaces (paritySystemCNF F)) H d →
      ∀ (st : ExpanderState F r) (Hneg : RealHalfspace n),
        Hneg.mem (RealHalfspace.midpointVec st.ρ) →
        (∀ σ : Fin n → Bool, Hneg.mem (boolVec σ) → ¬ H.mem (boolVec σ)) →
        s * (r : ℝ) ≤ (st.M.card : ℝ) + 2 * (d : ℝ) := by
  intro H d hder
  induction hder with
  | @hyp H hH =>
    intro st Hneg hgood hsep
    exfalso
    obtain ⟨I, hI, rfl⟩ := hH
    rcases List.mem_append.1 hI with hbox | hcl
    · obtain ⟨σ, -, hσmem⟩ := exists_boolVec_mem_of_midpoint Hneg st.ρ hgood
      have hnot := hsep σ hσmem
      rw [RealHalfspace.mem_ofIneq, holdsReal_boolVec_iff] at hnot
      rcases mem_unitCubeIneqs_iff.1 hbox with ⟨i, rfl | rfl⟩
      · exact hnot (Ineq.holds_nonneg σ i)
      · exact hnot (Ineq.holds_leOne σ i)
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hcl
      rw [mem_paritySystemCNF_iff] at hc_mem
      obtain ⟨eq_item, heq_mem, hc_in⟩ := hc_mem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heq_mem
      obtain ⟨σ, hσmem, hσholds⟩ :=
        exists_sat_in_halfspace_of_expanderState st Hneg hgood ⟨idx, hidx⟩
      have hnot := hsep σ hσmem
      rw [RealHalfspace.mem_ofIneq, holdsReal_boolVec_iff, Clause.holds_toIneq_iff] at hnot
      have hpar := (CNF.eval_parityOnEq_eq_true_iff F[idx].vars F[idx].rhs σ).2 hσholds
      exact hnot (((CNF.eval_eq_true_iff _ _).1 hpar) c hc_in)
  | @deduct H₁ H₂ H d₁ d₂ h₁ h₂ hsound ih₁ ih₂ =>
    intro st Hneg hgood hsep
    -- Build closed negations `Hneg₁, Hneg₂` covering `Hneg ∩ {0, 1}^n`?
    -- Directly construct `Hneg₁ = ⟨-H₁.w, -H₁.b + ε₁⟩` and `Hneg₂ = ⟨-H₂.w, -H₂.b + ε₂⟩`
    -- valid on all `{0, 1}^n` points violating `H₁`, `H₂` respectively.
    have mkNeg : ∀ K : RealHalfspace n, ∃ Kneg : RealHalfspace n,
        ∀ σ : Fin n → Bool, Kneg.mem (boolVec σ) ↔ ¬ K.mem (boolVec σ) := by
      intro K
      classical
      let bad : Finset (Fin n → Bool) := Finset.univ.filter fun σ => ¬ K.mem (boolVec σ)
      by_cases hne : bad.Nonempty
      · obtain ⟨σ₀, hσ₀, hmin⟩ :=
          Finset.exists_min_image bad (fun σ => K.b - ∑ i, K.w i * boolVec σ i) hne
        set ε := K.b - ∑ i, K.w i * boolVec σ₀ i
        have hε : 0 < ε := by
          have := not_le.1 (Finset.mem_filter.1 hσ₀).2
          linarith
        refine ⟨⟨fun i => -K.w i, -K.b + ε⟩, fun σ => ?_⟩
        simp only [RealHalfspace.mem_iff, neg_mul, Finset.sum_neg_distrib, not_le]
        constructor
        · intro h; linarith
        · intro hlt
          have hle := hmin σ (Finset.mem_filter.2 ⟨Finset.mem_univ σ, not_le.2 hlt⟩)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨⟨0, 1⟩, fun σ => ?_⟩
        have hmem : K.mem (boolVec σ) := by
          by_contra h
          have : σ ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_univ σ, h⟩
          rw [hne] at this
          exact Finset.notMem_empty σ this
        constructor
        · intro h
          simp only [RealHalfspace.mem_iff, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
          linarith
        · intro h
          exact absurd hmem h
    obtain ⟨Hneg₁, hHneg₁⟩ := mkNeg H₁
    obtain ⟨Hneg₂, hHneg₂⟩ := mkNeg H₂
    have hcov : ∀ σ : Fin n → Bool, Hneg.mem (boolVec σ) →
        Hneg₁.mem (boolVec σ) ∨ Hneg₂.mem (boolVec σ) := by
      intro σ hσ
      rw [hHneg₁, hHneg₂]
      by_contra hboth
      push Not at hboth
      exact hsep σ hσ (hsound σ hboth.1 hboth.2)
    rcases expander_walk_step hF st Hneg Hneg₁ Hneg₂ hgood hcov with hstop | ⟨st', hM'le, hmem'⟩
    · have hge : (0 : ℝ) ≤ max (d₁ : ℝ) (d₂ : ℝ) := le_max_of_le_left (Nat.cast_nonneg d₁)
      push_cast
      linarith
    · have hM'R : (st'.M.card : ℝ) ≤ (st.M.card : ℝ) + 2 := by exact_mod_cast hM'le
      rcases hmem' with h1' | h2'
      · have hrec := ih₁ st' Hneg₁ h1' fun σ hσ => (hHneg₁ σ).1 hσ
        have hdle : (d₁ : ℝ) ≤ (max d₁ d₂ : ℝ) := by exact_mod_cast le_max_left d₁ d₂
        push_cast at hrec ⊢
        linarith
      · have hrec := ih₂ st' Hneg₂ h2' fun σ hσ => (hHneg₂ σ).1 hσ
        have hdle : (d₂ : ℝ) ≤ (max d₁ d₂ : ℝ) := by exact_mod_cast le_max_right d₁ d₂
        push_cast at hrec ⊢
        linarith

/-- **Midpoint survival for `sCP` relaxations of boundary expanders**: if `F` is an
`(r, s + 3)`-boundary expander (`r > 0`, `s > 0`), then the all-`1/2` point lies in the `d`-round
bottom-up Semantic Cutting Planes relaxation `scpRelaxation (cnfHalfspaces (paritySystemCNF F)) d`
whenever `2 * d < r * s`. -/
theorem half_mem_scpRelaxation_of_expander {n r d : ℕ} {s : ℝ} (F : ParitySystem (Fin n))
    (hr : 0 < r) (hs : 0 < s) (hF : IsBoundaryExpander (constraintGraph F) r (s + 3))
    (hd : 2 * (d : ℝ) < (r : ℝ) * s) :
    (fun _ : Fin n => (1 / 2 : ℝ)) ∈ scpRelaxation (cnfHalfspaces (paritySystemCNF F)) d := by
  intro H d' hd' hder
  by_contra hnot
  obtain ⟨Hneg, hHneg_half, hHneg_bool⟩ :=
    exists_closed_neg_halfspace H (fun _ => (1 / 2 : ℝ)) hnot
  let st₀ := initExpanderState F hr hs hF
  have hmid0 : RealHalfspace.midpointVec st₀.ρ = fun _ => (1 / 2 : ℝ) := by
    funext i; rfl
  have hgood0 : Hneg.mem (RealHalfspace.midpointVec st₀.ρ) := by
    rw [hmid0]; exact hHneg_half
  have hwalk := scpDerives_walk_expander hF hder st₀ Hneg hgood0 fun σ hσ => (hHneg_bool σ).1 hσ
  have hM0 : st₀.M.card = 0 := rfl
  rw [hM0] at hwalk
  have hd'R : (d' : ℝ) ≤ (d : ℝ) := Nat.cast_le.2 hd'
  simp only [Nat.cast_zero, zero_add] at hwalk
  linarith

end Papers.arxiv_2102_05019
