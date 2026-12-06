module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.PCSP
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shapley Value of Monotone Boolean Functions

Formalizes Definition 8 (Shapley value `Φ_f(i)` via uniform permutations), the coordinate boundary
`ℬ_f(i)`, Proposition 9 (the sandwich property of `ℬ_f(i)`), Equation (1) expressing `Φ_f(i)` as
the average level density `μ_f(j)^{(i)}`, and the integral representation
`Φ_f(i) = ∫₀¹ Pr_p[i is pivotal for f] dp`, together with total-mass and symmetry identities.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString MeasureTheory
open scoped BigOperators

public section

/-- Indicator Boolean vector of a finite subset `S ⊆ Fin n`. -/
@[expose] def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Pointwise evaluation of `indVec S`. -/
theorem indVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indVec S i = decide (i ∈ S) :=
  rfl

/-- `indVec` is monotone in `S`. -/
theorem monotone_indVec {n : ℕ} : Monotone (indVec (n := n)) := by
  intro S T hST i
  simp only [indVec]
  by_cases hi : i ∈ S
  · simp [hi, hST hi]
  · simp [hi]

/-- Prefix set `P_j(σ) = {σ(0), ..., σ(j - 1)}` of a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k => (σ.symm k).1 < j

/-- Adding the `(σ.symm i)`-th element inserts `i` into the preceding prefix. -/
theorem permPrefix_succ_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permPrefix σ ((σ.symm i).1 + 1) = insert i (permPrefix σ (σ.symm i).1) := by
  ext k
  simp only [permPrefix, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
    · exact Or.inr hlt
    · left
      exact σ.symm.injective (Fin.ext heq)
  · rintro (rfl | hlt)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hlt

/-- `i` is not in the prefix strictly preceding `i` in `σ`. -/
theorem notMem_permPrefix_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ permPrefix σ (σ.symm i).1 := by
  simp [permPrefix]

/-- The cardinality of `permPrefix σ (σ.symm i).1` is `(σ.symm i).1`. -/
theorem card_permPrefix_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permPrefix σ (σ.symm i).1).card = (σ.symm i).1 := by
  have hbij : (permPrefix σ (σ.symm i).1).card =
      (Finset.univ.filter fun t : Fin n => t.1 < (σ.symm i).1).card := by
    refine Finset.card_bij (fun k _ => σ.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [permPrefix, mem_filter, mem_univ, true_and] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact σ.symm.injective h
    · intro t ht
      refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
      simp only [permPrefix, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at ht ⊢
      exact ht
  rw [hbij]
  have hfin : (Finset.univ.filter fun t : Fin n => t.1 < (σ.symm i).1).card =
      (Finset.range (σ.symm i).1).card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and, mem_range] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [mem_range] at hm
      exact ⟨⟨m, hm.trans (σ.symm i).2⟩, by simp only [mem_filter, mem_univ, true_and]; exact hm,
        rfl⟩
  rw [hfin, card_range]

/-- The Shapley value `Φ_f(i)` of coordinate `i` in a Boolean function `f : (Fin n → Bool) → Bool`
(Definition 8): the probability over a uniformly random permutation `σ ∈ S_n` that `f` turns from
`false` to `true` when `i` is flipped to `true` along the path induced by `σ`. -/
noncomputable def shapleyValue {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      f (indVec (permPrefix σ (σ.symm i).1)) = false ∧
      f (indVec (permPrefix σ ((σ.symm i).1 + 1))) = true).card : ℝ) / (Nat.factorial n : ℝ)

/-- The Shapley value is always nonnegative. -/
theorem shapleyValue_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    0 ≤ shapleyValue f i := by
  unfold shapleyValue
  positivity

/-- The boundary `ℬ_f(i)` of coordinate `i` (Section 2): subsets `S ⊆ Fin n \ {i}` where
`f(S) = false` and `f(insert i S) = true`. -/
@[expose] def boundary {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S =>
    i ∉ S ∧ f (indVec S) = false ∧ f (indVec (insert i S)) = true

/-- Membership characterization for `boundary f i`. -/
theorem mem_boundary_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} {S : Finset (Fin n)} :
    S ∈ boundary f i ↔ i ∉ S ∧ f (indVec S) = false ∧ f (indVec (insert i S)) = true := by
  simp [boundary]

/-- **Proposition 9 (Sandwich property of `ℬ_f(i)`).** For a monotone Boolean function `f` and
coordinate `i`, if `S₁, S₂ ∈ ℬ_f(i)` with `S₁ ⊆ S ⊆ S₂`, then `S ∈ ℬ_f(i)`. -/
theorem boundary_sandwich {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) (i : Fin n)
    {S₁ S S₂ : Finset (Fin n)} (h₁ : S₁ ∈ boundary f i) (h₂ : S₂ ∈ boundary f i)
    (h1S : S₁ ⊆ S) (hS2 : S ⊆ S₂) : S ∈ boundary f i := by
  rw [mem_boundary_iff] at h₁ h₂ ⊢
  refine ⟨fun hi => h₂.1 (hS2 hi), ?_, ?_⟩
  · have hle : f (indVec S) ≤ f (indVec S₂) := hf (monotone_indVec hS2)
    rw [h₂.2.1] at hle
    cases h : f (indVec S)
    · rfl
    · rw [h] at hle; exact absurd hle (by decide)
  · have hle : f (indVec (insert i S₁)) ≤ f (indVec (insert i S)) :=
      hf (monotone_indVec (insert_subset_insert i h1S))
    rw [h₁.2.2] at hle
    cases h : f (indVec (insert i S))
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl

/-- The level density `μ_f(j)^{(i)}` (Section 2): the fraction of `j`-element subsets of
`Fin n \ {i}` that lie in `ℬ_f(i)`. -/
@[expose] noncomputable def levelDensity {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (j : ℕ) : ℝ :=
  (((boundary f i).filter fun S => S.card = j).card : ℝ) / ((n - 1).choose j : ℝ)

/-- Semantic characterization of `levelDensity`. -/
theorem levelDensity_eq_div {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (j : ℕ) :
    levelDensity f i j =
      (((boundary f i).filter fun S => S.card = j).card : ℝ) / ((n - 1).choose j : ℝ) :=
  rfl

/-- Every `S ∈ boundary f i` has cardinality at most `n - 1`. -/
theorem card_le_sub_one_of_mem_boundary {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n}
    {S : Finset (Fin n)} (hS : S ∈ boundary f i) : S.card ≤ n - 1 := by
  have hi : i ∉ S := (mem_boundary_iff.1 hS).1
  have hsub : S ⊆ Finset.univ.erase i := subset_erase.2 ⟨subset_univ S, hi⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hc
  exact hc

/-- Counting permutations with a prescribed prefix `S` immediately before `i`: there are exactly
`S.card ! * (n - 1 - S.card) !` permutations `σ ∈ S_n` with `permPrefix σ (σ.symm i).1 = S`. -/
private theorem card_perm_with_prefix {n : ℕ} (i : Fin n) {S : Finset (Fin n)} (hi : i ∉ S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permPrefix σ (σ.symm i).1 = S).card =
      Nat.factorial S.card * Nat.factorial (n - 1 - S.card) := by
  classical
  have hSsub : S ⊆ Finset.univ.erase i := subset_erase.2 ⟨subset_univ S, hi⟩
  have hScard_le : S.card ≤ n - 1 := by
    have := card_le_card hSsub
    rwa [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  have hScard_lt : S.card < n := by
    have hn : 0 < n := Fin.pos i
    omega
  let j := S.card
  let A : Finset (Fin n) := Finset.univ.filter fun t : Fin n => t.1 < j
  let B : Finset (Fin n) := Finset.univ.filter fun t : Fin n => j < t.1
  let T : Finset (Fin n) := (Finset.univ.erase i) \ S
  have hAcard : A.card = j := by
    have hbij : A.card = (Finset.range j).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht; exact mem_range.2 (mem_filter.1 ht).2
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro m hm; rw [mem_range] at hm
        exact ⟨⟨m, hm.trans hScard_lt⟩, by simp [A, hm], rfl⟩
    rw [hbij, card_range]
  have hTcard : T.card = n - 1 - j := by
    rw [card_sdiff, Finset.inter_eq_left.2 hSsub, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
  have hBcard : B.card = n - 1 - j := by
    have hdisj : Disjoint (insert (⟨j, hScard_lt⟩ : Fin n) A) B := by
      rw [disjoint_left]
      intro t ht₁ ht₂
      simp only [A, B, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff] at ht₁ ht₂
      omega
    have hunion : insert (⟨j, hScard_lt⟩ : Fin n) A ∪ B = Finset.univ := by
      ext t
      simp only [A, B, mem_union, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff, iff_true]
      omega
    have hnotA : (⟨j, hScard_lt⟩ : Fin n) ∉ A := by simp [A]
    have htot := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hnotA, hAcard, card_univ,
      Fintype.card_fin] at htot
    omega
  -- Construct an explicit equivalence between valid permutations and `(A ≃ S) × (B ≃ T)`.
  let Pset := {σ : Equiv.Perm (Fin n) // permPrefix σ (σ.symm i).1 = S}
  have hEquiv : Pset ≃ (↥A ≃ ↥S) × (↥B ≃ ↥T) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hpos : σ.symm i = ⟨j, hScard_lt⟩ := by
          apply Fin.ext
          have := card_permPrefix_symm σ i
          rw [hσ] at this
          exact this.symm
        have hσj : σ ⟨j, hScard_lt⟩ = i := by
          rw [← hpos, Equiv.apply_symm_apply]
        have hAmap : ∀ t : ↥A, σ t.1 ∈ S := fun t => by
          rw [← hσ]
          simp only [permPrefix, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
          have ht : t.1.1 < j := (mem_filter.1 t.2).2
          rw [hpos]
          exact ht
        have hSmap : ∀ s : ↥S, σ.symm s.1 ∈ A := fun s => by
          have hs : s.1 ∈ permPrefix σ (σ.symm i).1 := hσ.symm ▸ s.2
          simp only [permPrefix, mem_filter, mem_univ, true_and] at hs
          rw [hpos] at hs
          exact mem_filter.2 ⟨mem_univ _, hs⟩
        have hBmap : ∀ t : ↥B, σ t.1 ∈ T := fun t => by
          have ht : j < t.1.1 := (mem_filter.1 t.2).2
          have hne_i : σ t.1 ≠ i := fun h => by
            have := σ.injective (h.trans hσj.symm)
            have : t.1.1 = j := congrArg Fin.val this
            omega
          have hnotS : σ t.1 ∉ S := fun h => by
            have := hSmap ⟨σ t.1, h⟩
            simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at this
            omega
          exact mem_sdiff.2 ⟨mem_erase.2 ⟨hne_i, mem_univ _⟩, hnotS⟩
        have hTmap : ∀ u : ↥T, σ.symm u.1 ∈ B := fun u => by
          have hu := mem_sdiff.1 u.2
          have hne_i : u.1 ≠ i := (mem_erase.1 hu.1).1
          have hnotS : u.1 ∉ S := hu.2
          have hne_j : (σ.symm u.1).1 ≠ j := fun h => by
            have : σ.symm u.1 = σ.symm i := by rw [hpos]; exact Fin.ext h
            exact hne_i (σ.symm.injective this)
          have hnotlt : ¬ (σ.symm u.1).1 < j := fun h => by
            have : u.1 ∈ permPrefix σ (σ.symm i).1 := by
              simp only [permPrefix, mem_filter, mem_univ, true_and]
              rw [hpos]
              exact h
            exact hnotS (hσ ▸ this)
          exact mem_filter.2 ⟨mem_univ _, by omega⟩
        (⟨fun t => ⟨σ t.1, hAmap t⟩, fun s => ⟨σ.symm s.1, hSmap s⟩,
          fun t => Subtype.ext (σ.symm_apply_apply t.1),
          fun s => Subtype.ext (σ.apply_symm_apply s.1)⟩,
         ⟨fun t => ⟨σ t.1, hBmap t⟩, fun u => ⟨σ.symm u.1, hTmap u⟩,
          fun t => Subtype.ext (σ.symm_apply_apply t.1),
          fun u => Subtype.ext (σ.apply_symm_apply u.1)⟩)
      invFun := fun ⟨eA, eB⟩ =>
        let fwd : Fin n → Fin n := fun t =>
          if h1 : t.1 < j then (eA ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩⟩).1
          else if h2 : j < t.1 then (eB ⟨t, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1
          else i
        let bwd : Fin n → Fin n := fun u =>
          if h1 : u ∈ S then (eA.symm ⟨u, h1⟩).1
          else if h2 : u = i then ⟨j, hScard_lt⟩
          else (eB.symm ⟨u, mem_sdiff.2 ⟨mem_erase.2 ⟨h2, mem_univ _⟩, h1⟩⟩).1
        have hleft : Function.LeftInverse bwd fwd := by
          intro t
          dsimp only [fwd]
          by_cases h1 : t.1 < j
          · simp only [dite_eq_left h1]
            have hmem : (eA ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩⟩).1 ∈ S := (eA _).2
            simp only [bwd, dite_eq_left hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [dite_eq_right h1]
            by_cases h2 : j < t.1
            · simp only [dite_eq_left h2]
              have hmem : (eB ⟨t, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1 ∈ T := (eB _).2
              have hnotS : (eB ⟨t, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1 ∉ S := (mem_sdiff.1 hmem).2
              have hnei : (eB ⟨t, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1 ≠ i :=
                (mem_erase.1 (mem_sdiff.1 hmem).1).1
              simp only [bwd, dite_eq_right hnotS, dite_eq_right hnei, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            · simp only [dite_eq_right h2]
              have ht : t = ⟨j, hScard_lt⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.not_lt.1 h2) (Nat.not_lt.1 h1))
              rw [ht]
              simp [bwd, hi]
        have hright : Function.RightInverse bwd fwd := by
          intro u
          dsimp only [bwd]
          by_cases h1 : u ∈ S
          · simp only [dite_eq_left h1]
            have hlt : (eA.symm ⟨u, h1⟩).1.1 < j := (mem_filter.1 (eA.symm ⟨u, h1⟩).2).2
            simp only [fwd, dite_eq_left hlt, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp only [dite_eq_right h1]
            by_cases h2 : u = i
            · simp only [dite_eq_left h2]
              have hnotlt : ¬ j < j := Nat.lt_irrefl j
              simp only [fwd, dite_eq_right hnotlt, h2]
            · simp only [dite_eq_right h2]
              have hgt :
                  j < (eB.symm ⟨u, mem_sdiff.2 ⟨mem_erase.2 ⟨h2, mem_univ _⟩, h1⟩⟩).1.1 :=
                (mem_filter.1 (eB.symm _).2).2
              have hnotlt :
                  ¬ (eB.symm ⟨u, mem_sdiff.2 ⟨mem_erase.2 ⟨h2, mem_univ _⟩, h1⟩⟩).1.1 < j := by
                omega
              simp only [fwd, dite_eq_right hnotlt, dite_eq_left hgt, Subtype.coe_eta,
                Equiv.apply_symm_apply]
        let σ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hleft, hright⟩
        have hσsymm : σ.symm i = ⟨j, hScard_lt⟩ := by
          change bwd i = ⟨j, hScard_lt⟩
          simp [bwd, hi]
        have hpref : permPrefix σ (σ.symm i).1 = S := by
          rw [hσsymm]
          ext u
          simp only [permPrefix, mem_filter, mem_univ, true_and]
          change (bwd u).1 < j ↔ u ∈ S
          dsimp only [bwd]
          split_ifs with h1 h2
          · exact iff_of_true (mem_filter.1 (eA.symm ⟨u, h1⟩).2).2 h1
          · exact iff_of_false (Nat.lt_irrefl j) h1
          · have hgt : j < (eB.symm ⟨u, mem_sdiff.2 ⟨mem_erase.2 ⟨h2, mem_univ _⟩, h1⟩⟩).1.1 :=
              (mem_filter.1 (eB.symm _).2).2
            exact iff_of_false (by omega) h1
        ⟨σ, hpref⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext t
        have hpos : σ.symm i = ⟨j, hScard_lt⟩ := by
          apply Fin.ext
          have := card_permPrefix_symm σ i
          rw [hσ] at this
          exact this.symm
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with h1 h2
        · rfl
        · rfl
        · have ht : t = ⟨j, hScard_lt⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.not_lt.1 h2) (Nat.not_lt.1 h1))
          rw [ht, ← hpos, Equiv.apply_symm_apply]
      right_inv := fun ⟨eA, eB⟩ => by
        apply Prod.ext
        · ext t
          have ht : t.1.1 < j := (mem_filter.1 t.2).2
          dsimp only
          simp [ht]
        · ext t
          have ht : j < t.1.1 := (mem_filter.1 t.2).2
          have hnotlt : ¬ t.1.1 < j := by omega
          dsimp only
          simp [hnotlt, ht] }
  have hcardP : Fintype.card Pset =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permPrefix σ (σ.symm i).1 = S).card := by
    rw [Fintype.card_subtype]
  rw [← hcardP, Fintype.card_congr hEquiv, Fintype.card_prod]
  have heA : Fintype.card (↥A ≃ ↥S) = Nat.factorial j := by
    have hAS : Fintype.card ↥A = Fintype.card ↥S := by simp [hAcard, j]
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hAS) (Equiv.refl ↥S)),
      Fintype.card_perm, Fintype.card_coe]
  have heB : Fintype.card (↥B ≃ ↥T) = Nat.factorial (n - 1 - j) := by
    have hBT : Fintype.card ↥B = Fintype.card ↥T := by simp [hBcard, hTcard]
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hBT) (Equiv.refl ↥T)),
      Fintype.card_perm, Fintype.card_coe, hTcard]
  rw [heA, heB]

/-- **Equation (1):** The Shapley value of coordinate `i` equals the average over levels
`j = 0, ..., n - 1` of the level density `μ_f(j)^{(i)}`. -/
theorem shapleyValue_eq_avg_levelDensity {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    shapleyValue f i = (∑ j ∈ Finset.range n, levelDensity f i j) / (n : ℝ) := by
  have hn : 0 < n := Fin.pos i
  have hperm_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      f (indVec (permPrefix σ (σ.symm i).1)) = false ∧
      f (indVec (permPrefix σ ((σ.symm i).1 + 1))) = true) =
      (boundary f i).biUnion (fun S =>
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPrefix σ (σ.symm i).1 = S) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_boundary_iff,
      permPrefix_succ_symm]
    constructor
    · intro h
      exact ⟨permPrefix σ (σ.symm i).1, ⟨notMem_permPrefix_symm σ i, h⟩, rfl⟩
    · rintro ⟨S, ⟨_, hS⟩, rfl⟩
      exact hS
  have hdisj : Set.PairwiseDisjoint (boundary f i : Set (Finset (Fin n)))
      (fun S => Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permPrefix σ (σ.symm i).1 = S) := by
    intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hcount : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      f (indVec (permPrefix σ (σ.symm i).1)) = false ∧
      f (indVec (permPrefix σ ((σ.symm i).1 + 1))) = true).card : ℝ) =
      ∑ S ∈ boundary f i, (Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℝ) := by
    rw [hperm_eq, card_biUnion hdisj, Nat.cast_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [card_perm_with_prefix i (mem_boundary_iff.1 hS).1, Nat.cast_mul]
  -- Group `∑ S ∈ boundary f i` by `S.card ∈ range n`.
  have hgroup : ∑ S ∈ boundary f i,
      (Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℝ) =
      ∑ j ∈ Finset.range n,
        (((boundary f i).filter fun S => S.card = j).card : ℝ) *
          (Nat.factorial j * Nat.factorial (n - 1 - j) : ℝ) := by
    have hmap : ∀ S ∈ boundary f i, S.card ∈ Finset.range n := fun S hS => by
      have := card_le_sub_one_of_mem_boundary hS
      rw [mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (fun S hS => by rw [(mem_filter.1 hS).2]), sum_const, nsmul_eq_mul]
  unfold shapleyValue levelDensity
  rw [hcount, hgroup, sum_div, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hle : j ≤ n - 1 := by omega
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hchoose_pos : (0 : ℝ) < ((n - 1).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hident : ((n - 1).choose j : ℝ) * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n =
      (Nat.factorial n : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    have hfactn : n * Nat.factorial (n - 1) = Nat.factorial n := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have : (n - 1).choose j * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n =
        Nat.factorial n := by
      calc (n - 1).choose j * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n
          = (n - 1).choose j * Nat.factorial j * Nat.factorial (n - 1 - j) * n := by ring
        _ = Nat.factorial (n - 1) * n := by rw [hnat]
        _ = n * Nat.factorial (n - 1) := by ring
        _ = Nat.factorial n := hfactn
    exact_mod_cast this
  field_simp
  linear_combination (((boundary f i).filter fun S => S.card = j).card : ℝ) * hident

/-- Probability under the `p`-biased product distribution that coordinate `i` is pivotal for `f`
(meaning `f(x^{i ↦ false}) = false` and `f(x^{i ↦ true}) = true`). -/
@[expose] noncomputable def pivotalProb {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (p : ℝ) : ℝ :=
  bernoulliAverage p fun x =>
    if f (Function.update x i false) = false ∧ f (Function.update x i true) = true then 1 else 0

/-- Semantic characterization of `pivotalProb`. -/
theorem pivotalProb_eq_bernoulliAverage {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (p : ℝ) :
    pivotalProb f i p =
      bernoulliAverage p fun x =>
        if f (Function.update x i false) = false ∧ f (Function.update x i true) = true then 1
        else 0 :=
  rfl

/-- `pivotalProb f i p` equals the sum of `p^{|S|} (1 - p)^{n - 1 - |S|}` over `S ∈ ℬ_f(i)`. -/
theorem pivotalProb_eq_sum_boundary {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (p : ℝ) :
    pivotalProb f i p =
      ∑ S ∈ boundary f i, p ^ S.card * (1 - p) ^ (n - 1 - S.card) := by
  classical
  let g : (Fin n → Bool) → ℝ := fun x =>
    if f (Function.update x i false) = false ∧ f (Function.update x i true) = true then 1 else 0
  have hg_indep : ∀ x : Fin n → Bool, g (Function.update x i false) = g x ∧
      g (Function.update x i true) = g x := fun x => by
    simp [g, Function.update_idem]
  -- Pair `x^{i ↦ false}` and `x^{i ↦ true}` via `sum_update_false_add_update_true`.
  have hsum : pivotalProb f i p =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        (∏ j ∈ Finset.univ.erase i, if j ∈ S then p else 1 - p) * g (indVec S) := by
    let e : {x : Fin n → Bool // x i = false} ≃ {S : Finset (Fin n) // i ∉ S} :=
      { toFun := fun ⟨x, hx⟩ => ⟨Finset.univ.filter fun j => x j = true, by simp [hx]⟩
        invFun := fun ⟨S, hS⟩ => ⟨indVec S, by simp [indVec, hS]⟩
        left_inv := fun ⟨x, _⟩ => by
          apply Subtype.ext; funext j; simp [indVec]
        right_inv := fun ⟨S, _⟩ => by
          apply Subtype.ext; ext j; simp [indVec] }
    have hsplit : pivotalProb f i p =
        ∑ x : {x : Fin n → Bool // x i = false},
          (∏ j ∈ Finset.univ.erase i, if x.1 j then p else 1 - p) * g x.1 := by
      unfold pivotalProb bernoulliAverage
      have hpair : ∑ x : Fin n → Bool, bernoulliWeight p x * g x =
          ∑ x : {x : Fin n → Bool // x i = false},
            (bernoulliWeight p x.1 * g x.1 +
              bernoulliWeight p (Function.update x.1 i true) *
                g (Function.update x.1 i true)) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin n → Bool => x i = false)]
        have hfalse : ∑ x : {x : Fin n → Bool // ¬ x i = false}, bernoulliWeight p x.1 * g x.1 =
            ∑ x : {x : Fin n → Bool // x i = false},
              bernoulliWeight p (Function.update x.1 i true) * g (Function.update x.1 i true) := by
          refine Fintype.sum_equiv
            { toFun := fun x => ⟨Function.update x.1 i false, by simp⟩
              invFun := fun x => ⟨Function.update x.1 i true, by simp⟩
              left_inv := fun ⟨x, hx⟩ => by
                apply Subtype.ext; funext j
                by_cases hj : j = i
                · subst hj; cases hxi : x j <;> simp_all
                · simp [hj]
              right_inv := fun ⟨x, hx⟩ => by
                apply Subtype.ext; funext j
                by_cases hj : j = i
                · subst hj; simp [hx]
                · simp [hj] } _ _ fun ⟨x, hx⟩ => ?_
          have hxt : Function.update (Function.update x i false) i true = x := by
            funext j
            by_cases hj : j = i
            · subst hj; cases hxi : x j <;> simp_all
            · simp [hj]
          simp [hxt]
        rw [hfalse, ← Finset.sum_add_distrib]
      rw [hpair]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
      have hW0 : bernoulliWeight p x =
          (1 - p) * ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p := by
        rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), hx]
        simp
      have hW1 : bernoulliWeight p (Function.update x i true) =
          p * ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p := by
        rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
        simp only [ite_true]
        congr 1
        refine prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hW0, hW1, (hg_indep x).2]
      ring
    rw [hsplit]
    have hpow : ∑ S ∈ (Finset.univ.erase i).powerset,
          (∏ j ∈ Finset.univ.erase i, if j ∈ S then p else 1 - p) * g (indVec S) =
        ∑ S : {S : Finset (Fin n) // i ∉ S},
          (∏ j ∈ Finset.univ.erase i, if j ∈ S.1 then p else 1 - p) * g (indVec S.1) := by
      rw [← Finset.sum_coe_sort ((Finset.univ.erase i).powerset)]
      refine Fintype.sum_equiv
        { toFun := fun S => ⟨S.1, (subset_erase.1 (mem_powerset.1 S.2)).2⟩
          invFun := fun S => ⟨S.1, mem_powerset.2 (subset_erase.2 ⟨subset_univ _, S.2⟩)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [hpow]
    refine Fintype.sum_equiv e _ _ fun ⟨x, hx⟩ => ?_
    have hind : indVec (e ⟨x, hx⟩).1 = x := by
      funext j; simp [e, indVec]
    rw [hind]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    simp [e]
  rw [hsum]
  have hprod_pow : ∀ S ∈ (Finset.univ.erase i).powerset,
      (∏ j ∈ Finset.univ.erase i, if j ∈ S then p else 1 - p) =
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) := fun S hS => by
    have hsub : S ⊆ Finset.univ.erase i := mem_powerset.1 hS
    rw [← prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j ∈ S)]
    have h1 : (Finset.univ.erase i).filter (fun j => j ∈ S) = S := by
      ext j; simp only [mem_filter]; exact ⟨fun h => h.2, fun hj => ⟨hsub hj, hj⟩⟩
    have h2 : ((Finset.univ.erase i).filter (fun j => j ∉ S)).card = n - 1 - S.card := by
      have hcard := card_filter_add_card_filter_not (s := Finset.univ.erase i) (p := fun j => j ∈ S)
      rw [h1, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcard
      omega
    have hp1 : ∏ j ∈ (Finset.univ.erase i).filter (fun j => j ∈ S),
        (if j ∈ S then p else 1 - p) = p ^ S.card := by
      rw [prod_congr rfl (g := fun _ => p) (fun j hj => ite_eq_left (mem_filter.1 hj).2),
        prod_const, h1]
    have hp2 : ∏ j ∈ (Finset.univ.erase i).filter (fun j => j ∉ S),
        (if j ∈ S then p else 1 - p) = (1 - p) ^ (n - 1 - S.card) := by
      rw [prod_congr rfl (g := fun _ => 1 - p) (fun j hj => ite_eq_right (mem_filter.1 hj).2),
        prod_const, h2]
    rw [hp1, hp2]
  have hfilt : ∑ S ∈ (Finset.univ.erase i).powerset,
        (∏ j ∈ Finset.univ.erase i, if j ∈ S then p else 1 - p) * g (indVec S) =
      ∑ S ∈ boundary f i, p ^ S.card * (1 - p) ^ (n - 1 - S.card) := by
    have hsubB : boundary f i ⊆ (Finset.univ.erase i).powerset := fun S hS =>
      mem_powerset.2 (subset_erase.2 ⟨subset_univ _, (mem_boundary_iff.1 hS).1⟩)
    rw [← Finset.sum_subset hsubB]
    · refine sum_congr rfl fun S hS => ?_
      rw [hprod_pow S (hsubB hS)]
      have hB := mem_boundary_iff.1 hS
      have h0 : Function.update (indVec S) i false = indVec S := by
        funext j; by_cases hj : j = i
        · subst hj; simp [indVec, hB.1]
        · simp [hj]
      have h1 : Function.update (indVec S) i true = indVec (insert i S) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [indVec]
        · simp [hj, indVec]
      simp [g, h0, h1, hB.2.1, hB.2.2]
    · intro S hS hnotB
      have hi : i ∉ S := (subset_erase.1 (mem_powerset.1 hS)).2
      have h0 : Function.update (indVec S) i false = indVec S := by
        funext j; by_cases hj : j = i
        · subst hj; simp [indVec, hi]
        · simp [hj]
      have h1 : Function.update (indVec S) i true = indVec (insert i S) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [indVec]
        · simp [hj, indVec]
      have hnot : ¬ (f (indVec S) = false ∧ f (indVec (insert i S)) = true) := fun h =>
        hnotB (mem_boundary_iff.2 ⟨hi, h⟩)
      simp [g, h0, h1, hnot]
  exact hfilt

/-- Elementary Beta integral on `[0, 1]`:
`∫₀¹ p^a (1 - p)^b dp = a! b! / (a + b + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b =
      (Nat.factorial a * Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have hfact : (Nat.factorial (a + 1) : ℝ) = (a + 1 : ℝ) * (Nat.factorial a : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    rw [hfact]
    field_simp
    norm_num
  | succ b ih =>
    have hderiv : ∀ p : ℝ,
        HasDerivAt (fun x => x ^ (a + 1) * (1 - x) ^ (b + 1))
          ((a + 1 : ℝ) * p ^ a * (1 - p) ^ (b + 1) -
            (b + 1 : ℝ) * p ^ (a + 1) * (1 - p) ^ b) p := fun p => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ (a + 1)) ((a + 1 : ℝ) * p ^ a) p := by
        simpa using hasDerivAt_pow (a + 1) p
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
          (((b + 1 : ℝ) * (1 - p) ^ b) * (-1)) p := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
          simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
        simpa using HasDerivAt.fun_pow hsub (b + 1)
      convert h1.mul h2 using 1
      ring
    have hcont : Continuous fun p : ℝ =>
        (a + 1 : ℝ) * p ^ a * (1 - p) ^ (b + 1) -
          (b + 1 : ℝ) * p ^ (a + 1) * (1 - p) ^ b := by
      fun_prop
    have hint : ∫ p in (0 : ℝ)..1,
        ((a + 1 : ℝ) * p ^ a * (1 - p) ^ (b + 1) -
          (b + 1 : ℝ) * p ^ (a + 1) * (1 - p) ^ b) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hderiv p)
        (hcont.intervalIntegrable 0 1)]
      simp
    have hcont1 : Continuous fun p : ℝ => (a + 1 : ℝ) * (p ^ a * (1 - p) ^ (b + 1)) := by
      fun_prop
    have hcont2 : Continuous fun p : ℝ => (b + 1 : ℝ) * (p ^ (a + 1) * (1 - p) ^ b) := by
      fun_prop
    have hsplit : ∫ p in (0 : ℝ)..1,
        ((a + 1 : ℝ) * p ^ a * (1 - p) ^ (b + 1) -
          (b + 1 : ℝ) * p ^ (a + 1) * (1 - p) ^ b) =
        (a + 1 : ℝ) * (∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1)) -
        (b + 1 : ℝ) * (∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b) := by
      have hsub := intervalIntegral.integral_sub
        (hcont1.intervalIntegrable (μ := volume) 0 1)
        (hcont2.intervalIntegrable (μ := volume) 0 1)
      simp only [← mul_assoc] at hsub
      rw [hsub]
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hsplit] at hint
    have hrec : ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1) =
        ((b + 1 : ℝ) / (a + 1 : ℝ)) * (∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b) := by
      have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [hrec, ih (a + 1)]
    have hfa : (Nat.factorial (a + 1) : ℝ) = (a + 1 : ℝ) * (Nat.factorial a : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfb : (Nat.factorial (b + 1) : ℝ) = (b + 1 : ℝ) * (Nat.factorial b : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, hfa, hfb]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    field_simp

/-- **Integral representation of the Shapley value**:
`Φ_f(i) = ∫₀¹ Pr_p[i is pivotal for f] dp`. -/
theorem shapleyValue_eq_integral_pivotal {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    shapleyValue f i = ∫ p in (0 : ℝ)..1, pivotalProb f i p := by
  have hsum : ∫ p in (0 : ℝ)..1, pivotalProb f i p =
      ∑ S ∈ boundary f i,
        (Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℝ) / (Nat.factorial n : ℝ) := by
    simp_rw [pivotalProb_eq_sum_boundary]
    rw [intervalIntegral.integral_finsetSum (fun S _ =>
      (show Continuous fun p : ℝ => p ^ S.card * (1 - p) ^ (n - 1 - S.card) by
        fun_prop).intervalIntegrable 0 1)]
    refine sum_congr rfl fun S hS => ?_
    rw [integral_pow_mul_one_sub_pow]
    have hle := card_le_sub_one_of_mem_boundary hS
    have hn : 0 < n := Fin.pos i
    have hidx : S.card + (n - 1 - S.card) + 1 = n := by omega
    rw [hidx]
  rw [hsum, shapleyValue_eq_avg_levelDensity]
  have hmap : ∀ S ∈ boundary f i, S.card ∈ Finset.range n := fun S hS => by
    have := card_le_sub_one_of_mem_boundary hS
    have hn : 0 < n := Fin.pos i
    rw [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hle : j ≤ n - 1 := by omega
  have hconst : ∑ S ∈ (boundary f i).filter (fun S => S.card = j),
      (Nat.factorial S.card * Nat.factorial (n - 1 - S.card) : ℝ) / (Nat.factorial n : ℝ) =
      (((boundary f i).filter fun S => S.card = j).card : ℝ) *
        ((Nat.factorial j * Nat.factorial (n - 1 - j) : ℝ) / (Nat.factorial n : ℝ)) := by
    rw [sum_congr rfl (fun S hS => by rw [(mem_filter.1 hS).2]), sum_const, nsmul_eq_mul]
  rw [hconst]
  unfold levelDensity
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hchoose_pos : (0 : ℝ) < ((n - 1).choose j : ℝ) := by exact_mod_cast Nat.choose_pos hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Fin.pos i)
  have hident : ((n - 1).choose j : ℝ) * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n =
      (Nat.factorial n : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    have hfactn : n * Nat.factorial (n - 1) = Nat.factorial n := by
      cases n with
      | zero => exact absurd (Fin.pos i) (Nat.lt_irrefl 0)
      | succ m => simp [Nat.factorial_succ]
    have : (n - 1).choose j * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n =
        Nat.factorial n := by
      calc (n - 1).choose j * (Nat.factorial j * Nat.factorial (n - 1 - j)) * n
          = (n - 1).choose j * Nat.factorial j * Nat.factorial (n - 1 - j) * n := by ring
        _ = Nat.factorial (n - 1) * n := by rw [hnat]
        _ = n * Nat.factorial (n - 1) := by ring
        _ = Nat.factorial n := hfactn
    exact_mod_cast this
  field_simp
  linear_combination -(((boundary f i).filter fun S => S.card = j).card : ℝ) * hident

/-- For a monotone Boolean function `f`, the sum of Shapley values over all coordinates equals
`bitVal ℝ (f (fun _ => true)) - bitVal ℝ (f (fun _ => false))`. -/
theorem sum_shapleyValue_eq_of_monotone {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    ∑ i : Fin n, shapleyValue f i =
      bitVal ℝ (f fun _ => true) - bitVal ℝ (f fun _ => false) := by
  simp_rw [shapleyValue_eq_integral_pivotal]
  have hcont_piv : ∀ i : Fin n, Continuous (pivotalProb f i) := fun i => by
    have : pivotalProb f i = fun p =>
        ∑ S ∈ boundary f i, p ^ S.card * (1 - p) ^ (n - 1 - S.card) := by
      funext p; exact pivotalProb_eq_sum_boundary f i p
    rw [this]
    fun_prop
  have hint_piv : ∀ i : Fin n, IntervalIntegrable (pivotalProb f i) volume 0 1 :=
    fun i => (hcont_piv i).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_piv i)]
  have hderiv : ∀ p : ℝ,
      HasDerivAt (fun q => bernoulliAverage q fun x => bitVal ℝ (f x))
        (∑ i : Fin n, pivotalProb f i p) p := fun p => by
    refine (hasDerivAt_bernoulliAverage_bitVal_of_monotone hf p).congr_deriv ?_
    refine sum_congr rfl fun i _ => ?_
    unfold pivotalProb
    congr 1
    funext x
    have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
      hf (Function.update_mono (by decide))
    revert hle
    cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> simp
  have hcont_sum : Continuous fun p : ℝ => ∑ i : Fin n, pivotalProb f i p := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hderiv p)
    (hcont_sum.intervalIntegrable 0 1)]
  have h0 : bernoulliAverage 0 (fun x : Fin n → Bool => bitVal ℝ (f x)) =
      bitVal ℝ (f fun _ => false) := by
    simpa using bernoulliAverage_zero (fun x : Fin n → Bool => bitVal ℝ (f x))
  have h1 : bernoulliAverage 1 (fun x : Fin n → Bool => bitVal ℝ (f x)) =
      bitVal ℝ (f fun _ => true) := by
    have h := bernoulliAverage_one_sub 0 (fun x : Fin n → Bool => bitVal ℝ (f x))
    rw [sub_zero, bernoulliAverage_zero] at h
    simpa using h
  rw [h0, h1]

/-- For a non-constant monotone Boolean function `f`, the Shapley values sum to `1`. -/
theorem sum_shapleyValue_eq_one {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) : ∑ i : Fin n, shapleyValue f i = 1 := by
  rw [sum_shapleyValue_eq_of_monotone hf]
  obtain ⟨x, y, hxy⟩ := hnc
  have h0 : f (fun _ => false) = false := by
    by_contra h
    have htrue : f (fun _ => false) = true := Bool.eq_true_of_not_eq_false h
    have hxle : true ≤ f x := htrue ▸ hf fun _ => Bool.false_le _
    have hyle : true ≤ f y := htrue ▸ hf fun _ => Bool.false_le _
    have hx : f x = true := by
      cases hfx : f x
      · rw [hfx] at hxle; exact absurd hxle (by decide)
      · rfl
    have hy : f y = true := by
      cases hfy : f y
      · rw [hfy] at hyle; exact absurd hyle (by decide)
      · rfl
    exact hxy (hx.trans hy.symm)
  have h1 : f (fun _ => true) = true := by
    by_contra h
    have hfalse : f (fun _ => true) = false := Bool.eq_false_of_not_eq_true h
    have hxle : f x ≤ false := hfalse ▸ hf fun _ => Bool.le_true _
    have hyle : f y ≤ false := hfalse ▸ hf fun _ => Bool.le_true _
    have hx : f x = false := by
      cases hfx : f x
      · rfl
      · rw [hfx] at hxle; exact absurd hxle (by decide)
    have hy : f y = false := by
      cases hfy : f y
      · rfl
      · rw [hfy] at hyle; exact absurd hyle (by decide)
    exact hxy (hx.trans hy.symm)
  simp [h0, h1]

/-- For any monotone Boolean function `f`, the Shapley values sum to at most `1`. -/
theorem sum_shapleyValue_le_one {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    ∑ i : Fin n, shapleyValue f i ≤ 1 := by
  rw [sum_shapleyValue_eq_of_monotone hf]
  cases f (fun _ => true) <;> cases f (fun _ => false) <;> norm_num

/-- A constant Boolean function has Shapley value `0` on every coordinate. -/
theorem shapleyValue_const {n : ℕ} (b : Bool) (i : Fin n) :
    shapleyValue (fun _ : Fin n → Bool => b) i = 0 := by
  unfold shapleyValue
  cases b <;> simp

/-- Permuting the coordinates of `f` permutes the Shapley values accordingly:
`Φ_{x ↦ f(x ∘ τ)}(i) = Φ_f(τ⁻¹ i)`. -/
theorem shapleyValue_comp_perm {n : ℕ} (f : (Fin n → Bool) → Bool) (τ : Equiv.Perm (Fin n))
    (i : Fin n) : shapleyValue (fun x => f (x ∘ τ)) i = shapleyValue f (τ.symm i) := by
  rw [shapleyValue_eq_integral_pivotal, shapleyValue_eq_integral_pivotal]
  congr 1
  funext p
  unfold pivotalProb
  have hre := bernoulliAverage_reindex τ.symm p (fun y =>
    if f (Function.update y (τ.symm i) false) = false ∧
        f (Function.update y (τ.symm i) true) = true
    then (1 : ℝ) else 0)
  rw [← hre]
  congr 1
  funext x
  have hupd (b : Bool) : (Function.update x i b) ∘ τ =
      Function.update (fun j => x (τ j)) (τ.symm i) b := by
    funext j
    by_cases hj : j = τ.symm i
    · subst hj; simp
    · have hτj : τ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [hj, hτj]
  simp only [Equiv.symm_symm, hupd]

/-- Every symmetric monotone Boolean function has all Shapley values equal, hence at most `1 / n`.
-/
theorem shapleyValue_le_inv_of_isSymmetric {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : Monotone f) (hsym : IsSymmetric f) (i : Fin n) :
    shapleyValue f i ≤ 1 / (n : ℝ) := by
  have hall : ∀ j : Fin n, shapleyValue f j = shapleyValue f i := fun j => by
    let τ := Equiv.swap i j
    have h1 := shapleyValue_comp_perm f τ j
    have hfeq : (fun x => f (x ∘ τ)) = f := funext fun x => hsym τ x
    rw [hfeq] at h1
    simpa [τ] using h1
  have hsum := sum_shapleyValue_le_one hf
  have hconst : ∑ j : Fin n, shapleyValue f j = (n : ℝ) * shapleyValue f i := by
    rw [sum_congr rfl fun j _ => hall j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Fin.pos i)
  rw [le_div_iff₀ hn]
  linarith

/-- Every threshold function `THR_{L, τ}` has Shapley value at most `1 / L` on every coordinate. -/
theorem shapleyValue_thresholdFn_le (L τ : ℕ) (i : Fin L) :
    shapleyValue (thresholdFn L τ) i ≤ 1 / (L : ℝ) :=
  shapleyValue_le_inv_of_isSymmetric (monotone_thresholdFn L τ) (isSymmetric_thresholdFn L τ) i

end

end Papers.lipics_icalp_2021_37
