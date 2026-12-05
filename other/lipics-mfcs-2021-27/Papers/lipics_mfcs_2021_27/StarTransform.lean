module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.Defs
public import Papers.lipics_mfcs_2021_27.FractionalIso

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Star Transformation `*_k` and Lemma 1

Proves:
- **Lemma 1** (`lemma_1`): for `1 ≤ k`, `SA^k(A, B)` is feasible if and only if
  `SA^1(A_k^*, B_k^*)` is feasible.
- Equivalence-relation properties of `k`-level fractional isomorphism `FracIsoK` (`≡_k`)
  and the identification `FracIsoK 1 A B ↔ FracIso A B`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Helper Lemmas for `SASolution` and `StarCarrier` -/

private theorem sa_pCon_sum_eq_one {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β] {k : ℕ} (hk : 1 ≤ k)
    {A : RelStructure σ α} {B : RelStructure σ β} (sol : SASolution k A B)
    (c : Constraint A) :
    ∑ g : ↥(constraintVars c) → β, sol.pCon c g = 1 := by
  let i0 : Fin (σ.arity c.rel) := ⟨0, σ.arity_pos c.rel⟩
  let U : Finset α := {c.tuple i0}
  have hU1 : 1 ≤ U.card := by simp [U]
  have hUk : U.card ≤ k := by simpa [U] using hk
  have hUc : U ⊆ constraintVars c := by
    intro x hx
    simp only [U, Finset.mem_singleton] at hx
    subst hx
    exact tuple_mem_constraintVars c i0
  have hsum : ∑ f : ↥U → β, sol.pVar U hU1 hUk f = 1 := sol.sa1 U hU1 hUk
  rw [← hsum]
  have hpart : ∑ f : ↥U → β, sol.pVar U hU1 hUk f =
      ∑ f : ↥U → β,
        ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
          (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUc u.2⟩ = f u), sol.pCon c g :=
    Finset.sum_congr rfl fun f _ ↦ sol.sa3 c U hU1 hUk hUc f
  rw [hpart]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (↥(constraintVars c) → β)))
    (t := (Finset.univ : Finset (↥U → β)))
    (g := fun (h : ↥(constraintVars c) → β) (u : ↥U) ↦ h ⟨u.1, hUc u.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun g ↦ sol.pCon c g)
  rw [← hfib]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]

private theorem sum_starCarrier {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ)
    (f : StarCarrier A k → ℝ) :
    ∑ x : StarCarrier A k, f x =
      (∑ j : Fin k, ∑ t : Fin (j.1 + 1) → α, f (.tuple j t)) +
        ∑ c : Constraint A, f (.constraint c) := by
  let e : ((Σ j : Fin k, Fin (j.1 + 1) → α) ⊕ Constraint A) ≃ StarCarrier A k :=
    { toFun := Sum.elim (fun p ↦ .tuple p.1 p.2) .constraint
      invFun := fun
        | .tuple j t => Sum.inl ⟨j, t⟩
        | .constraint c => Sum.inr c
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- Image finset of a nonempty `Fin (j.1 + 1)`-tuple in `α`. -/
private abbrev tupleVars {α : Type v} [DecidableEq α] {k : ℕ} (_j : Fin k)
    (t : Fin (_j.1 + 1) → α) : Finset α :=
  Finset.univ.image t

private theorem tupleVars_card_pos {α : Type v} [DecidableEq α] {k : ℕ} (j : Fin k)
    (t : Fin (j.1 + 1) → α) : 1 ≤ (tupleVars j t).card := by
  have hmem : t ⟨0, Nat.zero_lt_succ j.1⟩ ∈ tupleVars j t :=
    Finset.mem_image.2 ⟨⟨0, Nat.zero_lt_succ j.1⟩, Finset.mem_univ _, rfl⟩
  exact Finset.one_le_card.2 ⟨_, hmem⟩

private theorem tupleVars_card_le {α : Type v} [DecidableEq α] {k : ℕ} (j : Fin k)
    (t : Fin (j.1 + 1) → α) : (tupleVars j t).card ≤ k := by
  calc (tupleVars j t).card ≤ (Finset.univ : Finset (Fin (j.1 + 1))).card := Finset.card_image_le
    _ = j.1 + 1 := Fintype.card_fin _
    _ ≤ k := j.2

private theorem mem_tupleVars {α : Type v} [DecidableEq α] {k : ℕ} (j : Fin k)
    (t : Fin (j.1 + 1) → α) (i : Fin (j.1 + 1)) : t i ∈ tupleVars j t :=
  Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

/-- Factor a tuple `tB` through `tA` on `Finset.univ.image tA` when `tB` respects `tA`'s kernel. -/
private noncomputable def factorTuple {α : Type v} {β : Type w} [DecidableEq α] {m : ℕ}
    (tA : Fin m → α) (tB : Fin m → β) : ↥(Finset.univ.image tA) → β :=
  fun v ↦ tB (Finset.mem_image.1 v.2).choose

private theorem factorTuple_comp {α : Type v} {β : Type w} [DecidableEq α] {m : ℕ}
    {tA : Fin m → α} {tB : Fin m → β}
    (hker : ∀ i₁ i₂, tA i₁ = tA i₂ → tB i₁ = tB i₂) (i : Fin m) :
    factorTuple tA tB ⟨tA i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩ = tB i := by
  unfold factorTuple
  exact hker _ i (Finset.mem_image.1 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2

private theorem factorTuple_eq_of_comp {α : Type v} {β : Type w} [DecidableEq α] {m : ℕ}
    {tA : Fin m → α} {tB : Fin m → β} {g : ↥(Finset.univ.image tA) → β}
    (hg : ∀ i, g ⟨tA i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩ = tB i) :
    factorTuple tA tB = g := by
  funext ⟨a, ha⟩
  unfold factorTuple
  have hspec := (Finset.mem_image.1 ha).choose_spec
  rw [← hg (Finset.mem_image.1 ha).choose]
  congr 1
  exact Subtype.ext hspec.2

/-- Factor a tuple `tB` through `c.tuple` on `constraintVars c`. -/
private noncomputable def factorConstraint {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    (tB : Fin (σ.arity c.rel) → β) : ↥(constraintVars c) → β :=
  fun v ↦ tB (mem_constraintVars_iff.1 v.2).choose

private theorem factorConstraint_comp {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    {tB : Fin (σ.arity c.rel) → β}
    (hker : ∀ i₁ i₂, c.tuple i₁ = c.tuple i₂ → tB i₁ = tB i₂) (i : Fin (σ.arity c.rel)) :
    factorConstraint c tB ⟨c.tuple i, tuple_mem_constraintVars c i⟩ = tB i := by
  unfold factorConstraint
  exact hker _ i (mem_constraintVars_iff.1 (tuple_mem_constraintVars c i)).choose_spec

private theorem factorConstraint_eq_of_comp {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    {tB : Fin (σ.arity c.rel) → β} {g : ↥(constraintVars c) → β}
    (hg : ∀ i, g ⟨c.tuple i, tuple_mem_constraintVars c i⟩ = tB i) :
    factorConstraint c tB = g := by
  funext ⟨a, ha⟩
  unfold factorConstraint
  have hspec := (mem_constraintVars_iff.1 ha).choose_spec
  rw [← hg (mem_constraintVars_iff.1 ha).choose]
  congr 1
  exact Subtype.ext hspec

/-! ### 2. Lemma 1: Forward Direction `SA^k(A, B) → SA^1(A_k^*, B_k^*)` -/

/-- Element-level probability distribution on `StarCarrier A k × StarCarrier B k` induced by
`sol : SASolution k A B`. -/
private noncomputable def starPElem {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) : StarCarrier A k → StarCarrier B k → ℝ
  | .tuple j tA, .tuple j' tB =>
      if hj : j' = j then
        if ∀ i₁ i₂, tA i₁ = tA i₂ → tB (hj ▸ i₁) = tB (hj ▸ i₂) then
          sol.pVar (tupleVars j tA) (tupleVars_card_pos j tA) (tupleVars_card_le j tA)
            (factorTuple tA (fun i ↦ tB (hj ▸ i)))
        else 0
      else 0
  | .constraint cA, .constraint cB =>
      if hR : cB.rel = cA.rel then
        if ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
            cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂) then
          sol.pCon cA (factorConstraint cA (fun i ↦ cB.tuple (hR ▸ i)))
        else 0
      else 0
  | _, _ => 0

private theorem starPElem_nonneg {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) (x : StarCarrier A k) (y : StarCarrier B k) :
    0 ≤ starPElem sol x y := by
  cases x <;> cases y <;> simp only [starPElem]
  · split_ifs
    · exact sol.pVar_nonneg _ _ _ _
    · exact le_rfl
    · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs
    · exact sol.pCon_nonneg _ _
    · exact le_rfl
    · exact le_rfl

private theorem starPElem_le_one {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) (x : StarCarrier A k) (y : StarCarrier B k) :
    starPElem sol x y ≤ 1 := by
  cases x <;> cases y <;> simp only [starPElem]
  · split_ifs
    · exact sol.pVar_le_one _ _ _ _
    · exact zero_le_one
    · exact zero_le_one
  · exact zero_le_one
  · exact zero_le_one
  · split_ifs
    · exact sol.pCon_le_one _ _
    · exact zero_le_one
    · exact zero_le_one

private theorem eq_of_constraint_mk_eq {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} {B : RelStructure σ β}
    {cA : Constraint A} {g₁ g₂ : ↥(constraintVars cA) → β}
    {m₁ : (fun i ↦ g₁ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel}
    {m₂ : (fun i ↦ g₂ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel}
    (heq : (⟨cA.rel, fun i ↦ g₁ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩, m₁⟩ : Constraint B) =
      ⟨cA.rel, fun i ↦ g₂ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩, m₂⟩) :
    g₁ = g₂ := by
  have ht : (fun i ↦ g₁ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) =
      (fun i ↦ g₂ ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) :=
    eq_of_heq (Constraint.mk.inj heq).2
  funext ⟨a, ha⟩
  rcases mem_constraintVars_iff.1 ha with ⟨i, rfl⟩
  exact congrFun ht i

private theorem starPElem_sum_eq_one {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) (x : StarCarrier A k) :
    ∑ y : StarCarrier B k, starPElem sol x y = 1 := by
  classical
  rw [sum_starCarrier B k]
  cases x with
  | tuple j tA =>
    have hcon0 : ∑ c : Constraint B, starPElem sol (.tuple j tA) (.constraint c) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hcon0, add_zero]
    rw [Finset.sum_eq_single j]
    · rw [← sol.sa1 (tupleVars j tA) (tupleVars_card_pos j tA) (tupleVars_card_le j tA)]
      rw [← Finset.sum_filter_of_ne (p := fun tB : Fin (j.1 + 1) → β ↦
          ∀ i₁ i₂, tA i₁ = tA i₂ → tB i₁ = tB i₂)]
      · symm
        refine Finset.sum_bij
          (fun (g : ↥(tupleVars j tA) → β) _ ↦ fun i ↦ g ⟨tA i, mem_tupleVars j tA i⟩)
          ?_ ?_ ?_ ?_
        · intro g _
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i₁ i₂ h ↦ by simp [h]⟩
        · intro g₁ _ g₂ _ heq
          funext ⟨a, ha⟩
          rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
          exact congrFun heq i
        · intro tB htB
          have hker := (Finset.mem_filter.1 htB).2
          refine ⟨factorTuple tA tB, Finset.mem_univ _, funext fun i ↦ factorTuple_comp hker i⟩
        · intro g _
          simp only [starPElem, dite_true]
          split_ifs with hker
          · rw [factorTuple_eq_of_comp (g := g) (fun _ ↦ rfl)]
          · exfalso; exact hker fun i₁ i₂ h ↦ by simp [h]
      · intro tB _ hne
        simp only [starPElem, dite_true] at hne
        split_ifs at hne with hker
        · exact hker
        · exact (hne rfl).elim
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun tB _ ↦ by simp [starPElem, hj']
    · intro hne; exact (hne (Finset.mem_univ j)).elim
  | constraint cA =>
    have htup0 : ∑ j : Fin k, ∑ t : Fin (j.1 + 1) → β,
        starPElem sol (.constraint cA) (.tuple j t) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [htup0, zero_add]
    rw [← sa_pCon_sum_eq_one hk sol cA]
    have hfiltA : ∑ g : ↥(constraintVars cA) → β, sol.pCon cA g =
        ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
          (fun g ↦ (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel),
          sol.pCon cA g := by
      symm
      refine Finset.sum_filter_of_ne fun g _ hne ↦ ?_
      by_contra hnot
      exact hne (sol.sa4 cA g hnot)
    rw [hfiltA]
    rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
        ∃ hR : cB.rel = cA.rel,
          ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂))]
    · symm
      refine Finset.sum_bij
        (fun (g : ↥(constraintVars cA) → β) hg ↦
          ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
            (Finset.mem_filter.1 hg).2⟩)
        ?_ ?_ ?_ ?_
      · intro g hg
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨rfl, fun i₁ i₂ h ↦ by simp [h]⟩⟩
      · intro g₁ _ g₂ _ heq
        exact eq_of_constraint_mk_eq heq
      · intro cB hcB
        rcases (Finset.mem_filter.1 hcB).2 with ⟨hR, hker⟩
        cases cB with | mk RB tB mB =>
        dsimp only at hR; subst hR
        dsimp only at hker
        let g : ↥(constraintVars cA) → β := factorConstraint cA tB
        have hcomp : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
          funext fun i ↦ factorConstraint_comp cA hker i
        refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcomp.symm ▸ mB⟩, ?_⟩
        exact Constraint.ext rfl (heq_of_eq hcomp)
      · intro g _
        simp only [starPElem, dite_true]
        split_ifs with hker
        · rw [factorConstraint_eq_of_comp cA (g := g) (fun _ ↦ rfl)]
        · exfalso; exact hker fun i₁ i₂ h ↦ by simp [h]
    · intro cB _ hne
      simp only [starPElem] at hne
      split_ifs at hne with hR hker
      · exact ⟨hR, hker⟩
      · exact (hne rfl).elim
      · exact (hne rfl).elim

/-- Deterministic target of a binary star-constraint (`tupleProj` or `conProj`) in `B_k^*`. -/
private def starProjTarget {σ : RelSignature.{u}}
    {β : Type w} {k : ℕ} {B : RelStructure σ β} :
    StarRel σ k → StarCarrier B k → Option (StarCarrier B k)
  | .tupleProj j j' idx, .tuple j₀ tB =>
      if hj : j₀ = j then some (.tuple j' (fun i ↦ tB (hj ▸ idx i))) else none
  | .conProj R j' idx, .constraint cB =>
      if hR : cB.rel = R then some (.tuple j' (fun i ↦ cB.tuple (hR ▸ idx i))) else none
  | _, _ => none

private theorem starPElem_tupleProj_marginal {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) (j j' : Fin k) (idx : Fin (j'.1 + 1) → Fin (j.1 + 1))
    (tA : Fin (j.1 + 1) → α) (y₁ : StarCarrier B k) :
    ∑ y₀ : StarCarrier B k,
        (if starProjTarget (B := B) (.tupleProj j j' idx) y₀ = some y₁ then
          starPElem sol (.tuple j tA) y₀ else 0) =
      starPElem sol (.tuple j' (tA ∘ idx)) y₁ := by
  classical
  rw [sum_starCarrier B k]
  have hcon0 : ∑ c : Constraint B,
      (if starProjTarget (B := B) (.tupleProj j j' idx) (.constraint c) = some y₁ then
        starPElem sol (.tuple j tA) (.constraint c) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [starProjTarget]
  rw [hcon0, add_zero]
  rw [Finset.sum_eq_single j]
  · cases y₁ with
    | constraint cB =>
      simp only [starPElem]
      exact Finset.sum_eq_zero fun tB _ ↦ by simp [starProjTarget]
    | tuple j₁ tB₁ =>
      by_cases hj₁ : j₁ = j'
      · subst j₁
        simp only [starPElem, dite_true]
        split_ifs with hker₁
        · have hsub : tupleVars j' (tA ∘ idx) ⊆ tupleVars j tA := by
            intro a ha
            rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
            exact mem_tupleVars j tA (idx i)
          rw [sol.sa2 (tupleVars j' (tA ∘ idx)) (tupleVars j tA)
            (tupleVars_card_pos j' (tA ∘ idx)) (tupleVars_card_le j tA) hsub
            (factorTuple (tA ∘ idx) tB₁)]
          rw [← Finset.sum_filter_of_ne (p := fun tB : Fin (j.1 + 1) → β ↦
              tB ∘ idx = tB₁ ∧ ∀ i₁ i₂, tA i₁ = tA i₂ → tB i₁ = tB i₂)]
          · symm
            refine Finset.sum_bij
              (fun (g : ↥(tupleVars j tA) → β) _ ↦ fun i ↦ g ⟨tA i, mem_tupleVars j tA i⟩)
              ?_ ?_ ?_ ?_
            · intro g hg
              have hres := (Finset.mem_filter.1 hg).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i ↦ ?_,
                fun i₁ i₂ h ↦ by simp [h]⟩
              change g ⟨tA (idx i), mem_tupleVars j tA (idx i)⟩ = tB₁ i
              exact (hres ⟨(tA ∘ idx) i, mem_tupleVars j' (tA ∘ idx) i⟩).trans
                (factorTuple_comp hker₁ i)
            · intro g₁ _ g₂ _ heq
              funext ⟨a, ha⟩
              rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
              exact congrFun heq i
            · intro tB htB
              rcases (Finset.mem_filter.1 htB).2 with ⟨hcomp, hker⟩
              refine ⟨factorTuple tA tB, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                funext fun i ↦ factorTuple_comp hker i⟩
              rintro ⟨a, ha⟩
              rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
              change factorTuple tA tB ⟨tA (idx i), _⟩ =
                factorTuple (tA ∘ idx) tB₁ ⟨(tA ∘ idx) i, _⟩
              rw [factorTuple_comp hker (idx i), factorTuple_comp hker₁ i]
              exact congrFun hcomp i
            · intro g hg
              have hres := (Finset.mem_filter.1 hg).2
              have hcomp : (fun i ↦ g ⟨tA (idx i), mem_tupleVars j tA (idx i)⟩) = tB₁ :=
                funext fun i ↦
                  (hres ⟨(tA ∘ idx) i, mem_tupleVars j' (tA ∘ idx) i⟩).trans
                    (factorTuple_comp hker₁ i)
              simp only [starProjTarget, dite_true, hcomp, ite_true]
              split_ifs with hker
              · rw [factorTuple_eq_of_comp (g := g) (fun _ ↦ rfl)]
              · exfalso; exact hker fun i₁ i₂ h ↦ by simp [h]
          · intro tB _ hne
            simp only [starProjTarget, dite_true] at hne
            by_cases hproj : some (StarCarrier.tuple (A := B) j' (fun i ↦ tB (idx i))) =
                some (StarCarrier.tuple (A := B) j' tB₁)
            · simp only [hproj, ite_true] at hne
              split_ifs at hne with hker
              · exact ⟨eq_of_heq (StarCarrier.tuple.inj (Option.some.inj hproj)).2, hker⟩
              · exact (hne rfl).elim
            · simp only [hproj, ite_false] at hne
              exact (hne rfl).elim
        · refine Finset.sum_eq_zero fun tB _ ↦ ?_
          simp only [starProjTarget, dite_true]
          refine ite_eq_right_iff.2 fun hproj ↦ ?_
          refine ite_eq_right_iff.2 fun hker ↦ (hker₁ fun i₁ i₂ h ↦ ?_).elim
          have hcomp : tB ∘ idx = tB₁ :=
            eq_of_heq (StarCarrier.tuple.inj (Option.some.inj hproj)).2
          rw [← congrFun hcomp i₁, ← congrFun hcomp i₂]
          exact hker (idx i₁) (idx i₂) h
      · simp only [starPElem, hj₁, dite_false]
        refine Finset.sum_eq_zero fun tB _ ↦ ?_
        simp only [starProjTarget, dite_true]
        exact ite_eq_right_iff.2 fun hproj ↦
          (hj₁ (StarCarrier.tuple.inj (Option.some.inj hproj)).1.symm).elim
  · intro j₀ _ hj₀
    exact Finset.sum_eq_zero fun tB _ ↦ by simp [starProjTarget, hj₀]
  · intro hne; exact (hne (Finset.mem_univ j)).elim

private theorem starPElem_conProj_marginal {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution k A B) (cA : Constraint A) (j' : Fin k)
    (idx : Fin (j'.1 + 1) → Fin (σ.arity cA.rel)) (y₁ : StarCarrier B k) :
    ∑ y₀ : StarCarrier B k,
        (if starProjTarget (B := B) (.conProj cA.rel j' idx) y₀ = some y₁ then
          starPElem sol (.constraint cA) y₀ else 0) =
      starPElem sol (.tuple j' (cA.tuple ∘ idx)) y₁ := by
  classical
  rw [sum_starCarrier B k]
  have htup0 : ∑ j : Fin k, ∑ t : Fin (j.1 + 1) → β,
      (if starProjTarget (B := B) (.conProj cA.rel j' idx) (.tuple j t) = some y₁ then
        starPElem sol (.constraint cA) (.tuple j t) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [starProjTarget]
  rw [htup0, zero_add]
  cases y₁ with
  | constraint cB =>
    simp only [starPElem]
    refine Finset.sum_eq_zero fun c₀ _ ↦ ite_eq_right_iff.2 fun hproj ↦ ?_
    by_cases hR : c₀.rel = cA.rel
    · simp only [starProjTarget, hR, dite_true] at hproj; cases Option.some.inj hproj
    · simp only [starProjTarget, hR, dite_false] at hproj; cases hproj
  | tuple j₁ tB₁ =>
    by_cases hj₁ : j₁ = j'
    · subst j₁
      simp only [starPElem, dite_true]
      split_ifs with hker₁
      · have hsub : tupleVars j' (cA.tuple ∘ idx) ⊆ constraintVars cA := by
          intro a ha
          rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
          exact tuple_mem_constraintVars cA (idx i)
        rw [sol.sa3 cA (tupleVars j' (cA.tuple ∘ idx))
          (tupleVars_card_pos j' (cA.tuple ∘ idx)) (tupleVars_card_le j' (cA.tuple ∘ idx)) hsub
          (factorTuple (cA.tuple ∘ idx) tB₁)]
        have hfiltA : ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
              (fun g ↦ ∀ u : ↥(tupleVars j' (cA.tuple ∘ idx)),
                g ⟨u.1, hsub u.2⟩ = factorTuple (cA.tuple ∘ idx) tB₁ u), sol.pCon cA g =
            ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
              (fun g ↦ (∀ u : ↥(tupleVars j' (cA.tuple ∘ idx)),
                g ⟨u.1, hsub u.2⟩ = factorTuple (cA.tuple ∘ idx) tB₁ u) ∧
                (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel),
              sol.pCon cA g := by
          rw [← Finset.filter_filter]
          symm
          refine Finset.sum_filter_of_ne fun g _ hne ↦ ?_
          by_contra hnot
          exact hne (sol.sa4 cA g hnot)
        rw [hfiltA]
        rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
            ∃ hR : cB.rel = cA.rel,
              (fun i ↦ cB.tuple (hR ▸ idx i)) = tB₁ ∧
              ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
                cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂))]
        · symm
          refine Finset.sum_bij
            (fun (g : ↥(constraintVars cA) → β) hg ↦
              ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
                (Finset.mem_filter.1 hg).2.2⟩)
            ?_ ?_ ?_ ?_
          · intro g hg
            have hres := (Finset.mem_filter.1 hg).2.1
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨rfl, funext fun i ↦ ?_,
              fun i₁ i₂ h ↦ by simp [h]⟩⟩
            change g ⟨cA.tuple (idx i), _⟩ = tB₁ i
            exact (hres ⟨(cA.tuple ∘ idx) i, mem_tupleVars j' (cA.tuple ∘ idx) i⟩).trans
              (factorTuple_comp hker₁ i)
          · intro g₁ _ g₂ _ heq
            exact eq_of_constraint_mk_eq heq
          · intro cB hcB
            rcases (Finset.mem_filter.1 hcB).2 with ⟨hR, hcomp, hker⟩
            cases cB with | mk RB tB mB =>
            dsimp only at hR; subst hR
            dsimp only at hcomp hker
            let g : ↥(constraintVars cA) → β := factorConstraint cA tB
            have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
              funext fun i ↦ factorConstraint_comp cA hker i
            refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hgc.symm ▸ mB⟩,
              Constraint.ext rfl (heq_of_eq hgc)⟩
            rintro ⟨a, ha⟩
            rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
            change factorConstraint cA tB ⟨cA.tuple (idx i), _⟩ =
              factorTuple (cA.tuple ∘ idx) tB₁ ⟨(cA.tuple ∘ idx) i, _⟩
            rw [factorConstraint_comp cA hker (idx i), factorTuple_comp hker₁ i]
            exact congrFun hcomp i
          · intro g hg
            have hres := (Finset.mem_filter.1 hg).2.1
            have hcomp : (fun i ↦ g ⟨cA.tuple (idx i), tuple_mem_constraintVars cA (idx i)⟩) =
                tB₁ := funext fun i ↦
              (hres ⟨(cA.tuple ∘ idx) i, mem_tupleVars j' (cA.tuple ∘ idx) i⟩).trans
                (factorTuple_comp hker₁ i)
            simp only [starProjTarget, dite_true, hcomp, ite_true]
            split_ifs with hker
            · rw [factorConstraint_eq_of_comp cA (g := g) (fun _ ↦ rfl)]
            · exfalso; exact hker fun i₁ i₂ h ↦ by simp [h]
        · intro cB _ hne
          by_cases hR : cB.rel = cA.rel
          · simp only [starProjTarget, hR, dite_true] at hne
            by_cases hproj : some (StarCarrier.tuple (A := B) j' (fun i ↦ cB.tuple (hR ▸ idx i))) =
                some (StarCarrier.tuple (A := B) j' tB₁)
            · simp only [hproj, ite_true] at hne
              split_ifs at hne with hker
              · exact ⟨hR, eq_of_heq (StarCarrier.tuple.inj (Option.some.inj hproj)).2, hker⟩
              · exact (hne rfl).elim
            · simp only [hproj, ite_false] at hne
              exact (hne rfl).elim
          · simp only [starProjTarget, hR, dite_false] at hne
            have hnone : ¬ (none = some (StarCarrier.tuple (A := B) j' tB₁)) := by simp
            simp only [hnone, ite_false] at hne
            exact (hne rfl).elim
      · refine Finset.sum_eq_zero fun cB _ ↦ ite_eq_right_iff.2 fun hproj ↦ ?_
        by_cases hR : cB.rel = cA.rel
        · simp only [starProjTarget, hR, dite_true] at hproj
          simp only [hR, dite_true]
          refine ite_eq_right_iff.2 fun hker ↦ (hker₁ fun i₁ i₂ h ↦ ?_).elim
          have hcomp : (fun i ↦ cB.tuple (hR ▸ idx i)) = tB₁ :=
            eq_of_heq (StarCarrier.tuple.inj (Option.some.inj hproj)).2
          rw [← congrFun hcomp i₁, ← congrFun hcomp i₂]
          exact hker (idx i₁) (idx i₂) h
        · simp only [starProjTarget, hR, dite_false] at hproj; cases hproj
    · simp only [starPElem, hj₁, dite_false]
      refine Finset.sum_eq_zero fun cB _ ↦ ?_
      by_cases hR : cB.rel = cA.rel
      · simp only [starProjTarget, hR, dite_true]
        exact ite_eq_right_iff.2 fun hproj ↦
          (hj₁ (StarCarrier.tuple.inj (Option.some.inj hproj)).1.symm).elim
      · simp [starProjTarget, hR]

private theorem isSAFeasible_star_of_isSAFeasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {k : ℕ} (hk : 1 ≤ k)
    {A : RelStructure σ α} {B : RelStructure σ β} (h : IsSAFeasible k A B) :
    IsSAFeasible 1 (starStructure A k) (starStructure B k) := by
  classical
  rcases isSAFeasible_iff.1 h with ⟨sol⟩
  let pickElem : ∀ (V : Finset (StarCarrier A k)), 1 ≤ V.card → V.card ≤ 1 →
      {x : StarCarrier A k // x ∈ V} := fun V h1 _ ↦
    let hex := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    ⟨hex.choose, hex.choose_spec⟩
  have hpick_eq : ∀ (V : Finset (StarCarrier A k)) (h1 : 1 ≤ V.card) (hk1 : V.card ≤ 1)
      (x : StarCarrier A k) (hx : x ∈ V), (pickElem V h1 hk1).1 = x := by
    intro V h1 hk1 x hx
    exact Finset.card_le_one.1 hk1 _ (pickElem V h1 hk1).2 _ hx
  let pVarStar : ∀ (V : Finset (StarCarrier A k)), 1 ≤ V.card → V.card ≤ 1 →
      (↥V → StarCarrier B k) → ℝ :=
    fun V h1 hk1 f ↦ starPElem sol (pickElem V h1 hk1).1 (f (pickElem V h1 hk1))
  let pConStar : ∀ (c : Constraint (starStructure A k)),
      (↥(constraintVars c) → StarCarrier B k) → ℝ := fun c f ↦
    match hrel : c.rel with
    | .tupleEq j S =>
        starPElem sol (c.tuple (hrel ▸ (0 : Fin 1)))
          (f ⟨c.tuple (hrel ▸ (0 : Fin 1)), tuple_mem_constraintVars c _⟩)
    | .conEq R S =>
        starPElem sol (c.tuple (hrel ▸ (0 : Fin 1)))
          (f ⟨c.tuple (hrel ▸ (0 : Fin 1)), tuple_mem_constraintVars c _⟩)
    | .tupleProj j j' idx =>
        if starProjTarget (B := B) (.tupleProj j j' idx)
            (f ⟨c.tuple (hrel ▸ (0 : Fin 2)), tuple_mem_constraintVars c _⟩) =
          some (f ⟨c.tuple (hrel ▸ (1 : Fin 2)), tuple_mem_constraintVars c _⟩) then
          starPElem sol (c.tuple (hrel ▸ (0 : Fin 2)))
            (f ⟨c.tuple (hrel ▸ (0 : Fin 2)), tuple_mem_constraintVars c _⟩)
        else 0
    | .conProj R j' idx =>
        if starProjTarget (B := B) (.conProj R j' idx)
            (f ⟨c.tuple (hrel ▸ (0 : Fin 2)), tuple_mem_constraintVars c _⟩) =
          some (f ⟨c.tuple (hrel ▸ (1 : Fin 2)), tuple_mem_constraintVars c _⟩) then
          starPElem sol (c.tuple (hrel ▸ (0 : Fin 2)))
            (f ⟨c.tuple (hrel ▸ (0 : Fin 2)), tuple_mem_constraintVars c _⟩)
        else 0
  refine isSAFeasible_iff.2 ⟨⟨pVarStar, pConStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro V h1 hk1 f; exact starPElem_nonneg sol _ _
  · intro V h1 hk1 f; exact starPElem_le_one sol _ _
  · intro c f
    cases c with | mk R t m =>
    cases R <;> dsimp only [pConStar]
    · exact starPElem_nonneg sol _ _
    · split_ifs
      · exact starPElem_nonneg sol _ _
      · exact le_rfl
    · exact starPElem_nonneg sol _ _
    · split_ifs
      · exact starPElem_nonneg sol _ _
      · exact le_rfl
  · intro c f
    cases c with | mk R t m =>
    cases R <;> dsimp only [pConStar]
    · exact starPElem_le_one sol _ _
    · split_ifs
      · exact starPElem_le_one sol _ _
      · exact zero_le_one
    · exact starPElem_le_one sol _ _
    · split_ifs
      · exact starPElem_le_one sol _ _
      · exact zero_le_one
  · intro V h1 hk1
    let x := pickElem V h1 hk1
    let eV : (↥V → StarCarrier B k) ≃ StarCarrier B k :=
      { toFun := fun f ↦ f x
        invFun := fun y _ ↦ y
        left_inv := fun f ↦ funext fun v ↦ congrArg f (Subtype.ext (hpick_eq V h1 hk1 v.1 v.2))
        right_inv := fun _ ↦ rfl }
    rw [← eV.symm.sum_comp]
    exact starPElem_sum_eq_one hk sol x.1
  · intro U V hU1 hV1 hUV f
    have hUV_eq : U = V := Finset.eq_of_subset_of_card_le hUV (hV1.trans hU1)
    subst hUV_eq
    have hfilt : (Finset.univ : Finset (↥U → StarCarrier B k)).filter
        (fun g ↦ ∀ u : ↥U, g u = f u) = {f} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
    rw [hfilt, Finset.sum_singleton]
  · intro c U hU1 hU1' hUc f
    let x := pickElem U hU1 hU1'
    have hxU : x.1 ∈ U := x.2
    have hU_eq : ∀ u : ↥U, u = x := fun u ↦ Subtype.ext (hpick_eq U hU1 hU1' u.1 u.2).symm
    cases c with | mk R t m =>
    have hx_mem : x.1 ∈ constraintVars ⟨R, t, m⟩ := hUc hxU
    cases R with
    | tupleEq j S =>
      let Vc := constraintVars (A := starStructure A k) ⟨StarRel.tupleEq j S, t, m⟩
      have ht0 : t 0 = x.1 := by
        rcases mem_constraintVars_iff.1 hx_mem with ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi; exact hi
      have hV_eq : ∀ v : ↥Vc, v.1 = x.1 := by
        rintro ⟨v, hv⟩; dsimp only
        rcases mem_constraintVars_iff.1 hv with ⟨i, hi⟩
        rw [← hi, Fin.eq_zero i]; exact ht0
      let g0 : ↥Vc → StarCarrier B k := fun _ ↦ f x
      have hfilt : (Finset.univ : Finset (↥Vc → StarCarrier B k)).filter
          (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUc u.2⟩ = f u) = {g0} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hg; funext v
          have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hV_eq v)
          rw [hv]; exact hg x
        · rintro rfl u; rw [hU_eq u]
      rw [hfilt, Finset.sum_singleton]
      dsimp only [pVarStar, pConStar, g0]
      rw [ht0]
    | conEq R₀ S =>
      let Vc := constraintVars (A := starStructure A k) ⟨StarRel.conEq R₀ S, t, m⟩
      have ht0 : t 0 = x.1 := by
        rcases mem_constraintVars_iff.1 hx_mem with ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi; exact hi
      have hV_eq : ∀ v : ↥Vc, v.1 = x.1 := by
        rintro ⟨v, hv⟩; dsimp only
        rcases mem_constraintVars_iff.1 hv with ⟨i, hi⟩
        rw [← hi, Fin.eq_zero i]; exact ht0
      let g0 : ↥Vc → StarCarrier B k := fun _ ↦ f x
      have hfilt : (Finset.univ : Finset (↥Vc → StarCarrier B k)).filter
          (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUc u.2⟩ = f u) = {g0} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hg; funext v
          have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hV_eq v)
          rw [hv]; exact hg x
        · rintro rfl u; rw [hU_eq u]
      rw [hfilt, Finset.sum_singleton]
      dsimp only [pVarStar, pConStar, g0]
      rw [ht0]
    | tupleProj j j' idx =>
      let Vc := constraintVars (A := starStructure A k) ⟨StarRel.tupleProj j j' idx, t, m⟩
      rcases (mem_starStructure_tupleProj A k j j' idx t).1 m with ⟨tA, ht0, ht1⟩
      have hv_or : ∀ v : ↥Vc, v.1 = t 0 ∨ v.1 = t 1 := by
        rintro ⟨v, hv⟩
        rcases mem_constraintVars_iff.1 hv with ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases heq01 : t 0 = t 1
      · have hx0 : x.1 = t 0 := by
          rcases hv_or ⟨x.1, hx_mem⟩ with h0 | h1
          · exact h0
          · exact h1.trans heq01.symm
        let g0 : ↥Vc → StarCarrier B k := fun _ ↦ f x
        have hfilt : (Finset.univ : Finset (↥Vc → StarCarrier B k)).filter
            (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUc u.2⟩ = f u) = {g0} := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hg; funext v
            have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (by
              rcases hv_or v with h0 | h1
              · exact h0.trans hx0.symm
              · exact h1.trans (heq01.symm.trans hx0.symm))
            rw [hv]; exact hg x
          · rintro rfl u; rw [hU_eq u]
        rw [hfilt, Finset.sum_singleton]
        dsimp only [pVarStar, pConStar, g0]
        rw [hx0]
        split_ifs with hproj
        · rfl
        · rw [ht0]
          have hjeq : j = j' := (StarCarrier.tuple.inj (ht0.symm.trans (heq01.trans ht1))).1
          subst hjeq
          have htA_eq : tA = tA ∘ idx :=
            eq_of_heq (StarCarrier.tuple.inj (ht0.symm.trans (heq01.trans ht1))).2
          cases hy : f x with
          | constraint _ => rfl
          | tuple j₂ tB₂ =>
            simp only [starPElem]
            split_ifs with hj₂ hker
            · subst hj₂
              exfalso; apply hproj
              rw [hy]; simp only [starProjTarget, dite_true, Option.some.injEq]
              congr 1; funext i
              exact hker (idx i) i (congrFun htA_eq.symm i)
            · rfl
            · rfl
      · rcases hv_or ⟨x.1, hx_mem⟩ with hx0 | hx1
        · dsimp only at hx0
          let y0 := f x
          symm
          rw [Finset.sum_bij (fun g _ ↦ g ⟨t 1, tuple_mem_constraintVars _ 1⟩)
            (t := (Finset.univ : Finset (StarCarrier B k)))
            (g := fun y1 ↦ if starProjTarget (B := B) (.tupleProj j j' idx) y0 = some y1 then
              starPElem sol (t 0) y0 else 0)]
          · dsimp only [pVarStar]
            change _ = starPElem sol x.1 y0
            rw [hx0, ht0]
            cases hy0 : y0 with
            | constraint _ =>
              simp only [starProjTarget, starPElem]
              exact Finset.sum_eq_zero fun _ _ ↦ by simp
            | tuple j₀ tB₀ =>
              by_cases hj₀ : j₀ = j
              · subst hj₀
                simp only [starProjTarget, dite_true, Option.some.injEq]
                rw [Finset.sum_eq_single (StarCarrier.tuple j' (tB₀ ∘ idx))]
                · simp only [Function.comp_def, ite_true]
                · intro y₁ _ hy₁
                  exact ite_eq_right_iff.2 fun h ↦ (hy₁ h.symm).elim
                · intro hne; exact (hne (Finset.mem_univ _)).elim
              · simp only [starProjTarget, starPElem, hj₀, dite_false]
                exact Finset.sum_eq_zero fun _ _ ↦ by simp
          · intro _ _; exact Finset.mem_univ _
          · intro g₁ hg₁ g₂ hg₂ h1
            have h0₁ := (Finset.mem_filter.1 hg₁).2 x
            have h0₂ := (Finset.mem_filter.1 hg₂).2 x
            funext v
            rcases hv_or v with hv0 | hv1
            · have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hv0.trans hx0.symm)
              rw [hv, h0₁, h0₂]
            · have hv : v = ⟨t 1, tuple_mem_constraintVars _ 1⟩ := Subtype.ext hv1
              rw [hv, h1]
          · intro y₁ _
            let g : ↥Vc → StarCarrier B k := fun v ↦ if v.1 = t 0 then y0 else y₁
            refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u ↦ ?_⟩, ?_⟩
            · rw [hU_eq u]; simp [g, hx0, y0]
            · simp [g, Ne.symm heq01]
          · intro g hg
            have h0 : g ⟨t 0, tuple_mem_constraintVars _ 0⟩ = y0 := by
              have hx' : (⟨t 0, tuple_mem_constraintVars _ 0⟩ : ↥Vc) = ⟨x.1, hx_mem⟩ :=
                Subtype.ext hx0.symm
              rw [hx']; exact (Finset.mem_filter.1 hg).2 x
            dsimp only [pConStar]; rw [h0]
        · dsimp only at hx1
          let y1 := f x
          symm
          rw [Finset.sum_bij (fun g _ ↦ g ⟨t 0, tuple_mem_constraintVars _ 0⟩)
            (t := (Finset.univ : Finset (StarCarrier B k)))
            (g := fun y0 ↦ if starProjTarget (B := B) (.tupleProj j j' idx) y0 = some y1 then
              starPElem sol (t 0) y0 else 0)]
          · dsimp only [pVarStar]
            rw [hx1, ht0, ht1]
            exact starPElem_tupleProj_marginal sol j j' idx tA y1
          · intro _ _; exact Finset.mem_univ _
          · intro g₁ hg₁ g₂ hg₂ h0
            have h1₁ := (Finset.mem_filter.1 hg₁).2 x
            have h1₂ := (Finset.mem_filter.1 hg₂).2 x
            funext v
            rcases hv_or v with hv0 | hv1
            · have hv : v = ⟨t 0, tuple_mem_constraintVars _ 0⟩ := Subtype.ext hv0
              rw [hv, h0]
            · have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hv1.trans hx1.symm)
              rw [hv, h1₁, h1₂]
          · intro y₀ _
            let g : ↥Vc → StarCarrier B k := fun v ↦ if v.1 = t 0 then y₀ else y1
            refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u ↦ ?_⟩, ?_⟩
            · rw [hU_eq u]; simp [g, hx1, Ne.symm heq01, y1]
            · simp [g]
          · intro g hg
            have h1 : g ⟨t 1, tuple_mem_constraintVars _ 1⟩ = y1 := by
              have hx' : (⟨t 1, tuple_mem_constraintVars _ 1⟩ : ↥Vc) = ⟨x.1, hx_mem⟩ :=
                Subtype.ext hx1.symm
              rw [hx']; exact (Finset.mem_filter.1 hg).2 x
            dsimp only [pConStar]; rw [h1]
    | conProj R₀ j' idx =>
      let Vc := constraintVars (A := starStructure A k) ⟨StarRel.conProj R₀ j' idx, t, m⟩
      rcases (mem_starStructure_conProj A k R₀ j' idx t).1 m with ⟨tA, htA, ht0, ht1⟩
      have heq01 : t 0 ≠ t 1 := by rw [ht0, ht1]; intro h; cases h
      have hv_or : ∀ v : ↥Vc, v.1 = t 0 ∨ v.1 = t 1 := by
        rintro ⟨v, hv⟩
        rcases mem_constraintVars_iff.1 hv with ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv_or ⟨x.1, hx_mem⟩ with hx0 | hx1
      · dsimp only at hx0
        let y0 := f x
        symm
        rw [Finset.sum_bij (fun g _ ↦ g ⟨t 1, tuple_mem_constraintVars _ 1⟩)
          (t := (Finset.univ : Finset (StarCarrier B k)))
          (g := fun y1 ↦ if starProjTarget (B := B) (.conProj R₀ j' idx) y0 = some y1 then
            starPElem sol (t 0) y0 else 0)]
        · dsimp only [pVarStar]
          change _ = starPElem sol x.1 y0
          rw [hx0, ht0]
          cases hy0 : y0 with
          | tuple _ _ =>
            simp only [starProjTarget, starPElem]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp
          | constraint cB =>
            by_cases hR : cB.rel = R₀
            · subst hR
              simp only [starProjTarget, dite_true, Option.some.injEq]
              rw [Finset.sum_eq_single (StarCarrier.tuple j' (cB.tuple ∘ idx))]
              · simp only [Function.comp_def, ite_true]
              · intro y₁ _ hy₁
                exact ite_eq_right_iff.2 fun h ↦ (hy₁ h.symm).elim
              · intro hne; exact (hne (Finset.mem_univ _)).elim
            · simp only [starProjTarget, starPElem, hR, dite_false]
              exact Finset.sum_eq_zero fun _ _ ↦ by simp
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ hg₁ g₂ hg₂ h1
          have h0₁ := (Finset.mem_filter.1 hg₁).2 x
          have h0₂ := (Finset.mem_filter.1 hg₂).2 x
          funext v
          rcases hv_or v with hv0 | hv1
          · have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hv0.trans hx0.symm)
            rw [hv, h0₁, h0₂]
          · have hv : v = ⟨t 1, tuple_mem_constraintVars _ 1⟩ := Subtype.ext hv1
            rw [hv, h1]
        · intro y₁ _
          let g : ↥Vc → StarCarrier B k := fun v ↦ if v.1 = t 0 then y0 else y₁
          refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u ↦ ?_⟩, ?_⟩
          · rw [hU_eq u]; simp [g, hx0, y0]
          · simp [g, Ne.symm heq01]
        · intro g hg
          have h0 : g ⟨t 0, tuple_mem_constraintVars _ 0⟩ = y0 := by
            have hx' : (⟨t 0, tuple_mem_constraintVars _ 0⟩ : ↥Vc) = ⟨x.1, hx_mem⟩ :=
              Subtype.ext hx0.symm
            rw [hx']; exact (Finset.mem_filter.1 hg).2 x
          dsimp only [pConStar]; rw [h0]
      · dsimp only at hx1
        let y1 := f x
        symm
        rw [Finset.sum_bij (fun g _ ↦ g ⟨t 0, tuple_mem_constraintVars _ 0⟩)
          (t := (Finset.univ : Finset (StarCarrier B k)))
          (g := fun y0 ↦ if starProjTarget (B := B) (.conProj R₀ j' idx) y0 = some y1 then
            starPElem sol (t 0) y0 else 0)]
        · dsimp only [pVarStar]
          rw [hx1, ht0, ht1]
          exact starPElem_conProj_marginal sol ⟨R₀, tA, htA⟩ j' idx y1
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ hg₁ g₂ hg₂ h0
          have h1₁ := (Finset.mem_filter.1 hg₁).2 x
          have h1₂ := (Finset.mem_filter.1 hg₂).2 x
          funext v
          rcases hv_or v with hv0 | hv1
          · have hv : v = ⟨t 0, tuple_mem_constraintVars _ 0⟩ := Subtype.ext hv0
            rw [hv, h0]
          · have hv : v = ⟨x.1, hx_mem⟩ := Subtype.ext (hv1.trans hx1.symm)
            rw [hv, h1₁, h1₂]
        · intro y₀ _
          let g : ↥Vc → StarCarrier B k := fun v ↦ if v.1 = t 0 then y₀ else y1
          refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u ↦ ?_⟩, ?_⟩
          · rw [hU_eq u]; simp [g, hx1, Ne.symm heq01, y1]
          · simp [g]
        · intro g hg
          have h1 : g ⟨t 1, tuple_mem_constraintVars _ 1⟩ = y1 := by
            have hx' : (⟨t 1, tuple_mem_constraintVars _ 1⟩ : ↥Vc) = ⟨x.1, hx_mem⟩ :=
              Subtype.ext hx1.symm
            rw [hx']; exact (Finset.mem_filter.1 hg).2 x
          dsimp only [pConStar]; rw [h1]
  · intro c f hbad
    cases c with | mk R t m =>
    cases R with
    | tupleEq j S =>
      dsimp only [pConStar]
      rcases (mem_starStructure_tupleEq A k j S t).1 m with ⟨tA, ht0, hS⟩
      conv_lhs => arg 2; rw [ht0]
      cases hy : f ⟨t 0, tuple_mem_constraintVars _ 0⟩ with
      | constraint _ => rfl
      | tuple j' tB =>
        simp only [starPElem]
        split_ifs with hj' hker
        · subst hj'
          exfalso; apply hbad
          rw [mem_starStructure_tupleEq]
          exact ⟨tB, hy, fun i hi i' hi' ↦ hker i i' (hS i hi i' hi')⟩
        · rfl
        · rfl
    | conEq R₀ S =>
      dsimp only [pConStar]
      rcases (mem_starStructure_conEq A k R₀ S t).1 m with ⟨tA, htA, ht0, hS⟩
      conv_lhs => arg 2; rw [ht0]
      cases hy : f ⟨t 0, tuple_mem_constraintVars _ 0⟩ with
      | tuple _ _ => rfl
      | constraint cB =>
        simp only [starPElem]
        split_ifs with hR hker
        · cases cB with | mk RB tB mB =>
          dsimp only at hR; subst hR
          exfalso; apply hbad
          rw [mem_starStructure_conEq]
          exact ⟨tB, mB, hy, fun i hi i' hi' ↦ hker i i' (hS i hi i' hi')⟩
        · rfl
        · rfl
    | tupleProj j j' idx =>
      dsimp only [pConStar]
      split_ifs with hproj
      · cases hy0 : f ⟨t 0, tuple_mem_constraintVars _ 0⟩ with
        | constraint _ => simp [starProjTarget, hy0] at hproj
        | tuple j₀ tB₀ =>
          simp only [starProjTarget, hy0] at hproj
          split_ifs at hproj with hj₀
          · subst hj₀
            exfalso; apply hbad
            rw [mem_starStructure_tupleProj]
            exact ⟨tB₀, hy0, (Option.some.inj hproj).symm⟩
      · rfl
    | conProj R₀ j' idx =>
      dsimp only [pConStar]
      split_ifs with hproj
      · cases hy0 : f ⟨t 0, tuple_mem_constraintVars _ 0⟩ with
        | tuple _ _ => simp [starProjTarget, hy0] at hproj
        | constraint cB =>
          simp only [starProjTarget, hy0] at hproj
          split_ifs at hproj with hR
          · cases cB with | mk RB tB mB =>
            dsimp only at hR; subst hR
            exfalso; apply hbad
            rw [mem_starStructure_conProj]
            exact ⟨tB, mB, hy0, (Option.some.inj hproj).symm⟩
      · rfl

/-! ### 3. Lemma 1: Backward Direction `SA^1(A_k^*, B_k^*) → SA^k(A, B)` -/

private theorem sa1_unary_support {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β} (sol : SASolution 1 A B)
    (R : σ.Rel) (a : α) (hm : (fun _ : Fin (σ.arity R) ↦ a) ∈ A.rel R)
    (b : β) (hpos : sol.pVar {a} (by simp) (by simp) (fun _ ↦ b) ≠ 0) :
    (fun _ : Fin (σ.arity R) ↦ b) ∈ B.rel R := by
  let c : Constraint A := ⟨R, fun _ ↦ a, hm⟩
  have hUc : ({a} : Finset α) ⊆ constraintVars c := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact tuple_mem_constraintVars c ⟨0, σ.arity_pos R⟩
  have hsa3 := sol.sa3 c {a} (by simp) (by simp) hUc (fun _ ↦ b)
  have hV_eq : ∀ v : ↥(constraintVars c), v.1 = a := by
    rintro ⟨v, hv⟩
    rcases mem_constraintVars_iff.1 hv with ⟨_, rfl⟩
    rfl
  let g0 : ↥(constraintVars c) → β := fun _ ↦ b
  have hfilt : (Finset.univ : Finset (↥(constraintVars c) → β)).filter
      (fun g ↦ ∀ u : ↥({a} : Finset α), g ⟨u.1, hUc u.2⟩ = b) = {g0} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hg; funext v
      have hv : v = ⟨a, hUc (Finset.mem_singleton_self a)⟩ := Subtype.ext (hV_eq v)
      rw [hv]; exact hg ⟨a, Finset.mem_singleton_self a⟩
    · rintro rfl _; rfl
  rw [hfilt, Finset.sum_singleton] at hsa3
  by_contra hnot
  exact hpos (hsa3.trans (sol.sa4 c g0 hnot))

private theorem isSAFeasible_of_isSAFeasible_star {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : IsSAFeasible 1 (starStructure A k) (starStructure B k)) :
    IsSAFeasible k A B := by
  classical
  rcases isSAFeasible_iff.1 h with ⟨sol⟩
  let px : StarCarrier A k → StarCarrier B k → ℝ :=
    fun x y ↦ sol.pVar {x} (by simp) (by simp) (fun _ ↦ y)
  have hpx_nonneg : ∀ x y, 0 ≤ px x y := fun x y ↦ sol.pVar_nonneg _ _ _ _
  have hpx_le_one : ∀ x y, px x y ≤ 1 := fun x y ↦ sol.pVar_le_one _ _ _ _
  have hpx_sum : ∀ x, ∑ y : StarCarrier B k, px x y = 1 := fun x ↦ by
    let e : (↥({x} : Finset (StarCarrier A k)) → StarCarrier B k) ≃ StarCarrier B k :=
      { toFun := fun f ↦ f ⟨x, Finset.mem_singleton_self x⟩
        invFun := fun y _ ↦ y
        left_inv := fun f ↦ funext fun ⟨v, hv⟩ ↦ by
          simp only [Finset.mem_singleton] at hv; subst hv; rfl
        right_inv := fun _ ↦ rfl }
    rw [← sol.sa1 {x} (by simp) (by simp)]
    exact e.symm.sum_comp (fun f ↦ sol.pVar {x} (by simp) (by simp) f)
  have hpx_tup : ∀ (j : Fin k) (tA : Fin (j.1 + 1) → α) (y : StarCarrier B k),
      px (.tuple j tA) y ≠ 0 →
      ∃ tB : Fin (j.1 + 1) → β, y = .tuple j tB ∧
        ∀ i₁ i₂, tA i₁ = tA i₂ → tB i₁ = tB i₂ := by
    intro j tA y hne
    have hm0 : (fun _ : Fin 1 ↦ StarCarrier.tuple j tA) ∈
        (starStructure A k).rel (.tupleEq j ∅) :=
      (mem_starStructure_tupleEq A k j ∅ _).2 ⟨tA, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    have hsup0 := sa1_unary_support sol (.tupleEq j ∅) (.tuple j tA) hm0 y hne
    rcases (mem_starStructure_tupleEq B k j ∅ _).1 hsup0 with ⟨tB, hy, _⟩
    refine ⟨tB, hy, fun i₁ i₂ heq ↦ ?_⟩
    have hm12 : (fun _ : Fin 1 ↦ StarCarrier.tuple j tA) ∈
        (starStructure A k).rel (.tupleEq j {i₁, i₂}) := by
      rw [mem_starStructure_tupleEq]
      refine ⟨tA, rfl, fun a ha b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    have hsup12 := sa1_unary_support sol (.tupleEq j {i₁, i₂}) (.tuple j tA) hm12 y hne
    rcases (mem_starStructure_tupleEq B k j {i₁, i₂} _).1 hsup12 with ⟨tB', hy', hS⟩
    have htBeq : tB' = tB := eq_of_heq (StarCarrier.tuple.inj (hy'.symm.trans hy)).2
    rw [← htBeq]
    exact hS i₁ (Finset.mem_insert_self _ _) i₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hpx_con : ∀ (cA : Constraint A) (y : StarCarrier B k),
      px (.constraint cA) y ≠ 0 →
      ∃ (tB : Fin (σ.arity cA.rel) → β) (htB : tB ∈ B.rel cA.rel),
        y = .constraint ⟨cA.rel, tB, htB⟩ ∧
        ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → tB i₁ = tB i₂ := by
    intro cA y hne
    cases cA with | mk R tA mA =>
    have hm0 : (fun _ : Fin 1 ↦ StarCarrier.constraint ⟨R, tA, mA⟩) ∈
        (starStructure A k).rel (.conEq R ∅) :=
      (mem_starStructure_conEq A k R ∅ _).2
        ⟨tA, mA, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    have hsup0 := sa1_unary_support sol (.conEq R ∅) (.constraint ⟨R, tA, mA⟩) hm0 y hne
    rcases (mem_starStructure_conEq B k R ∅ _).1 hsup0 with ⟨tB, htB, hy, _⟩
    refine ⟨tB, htB, hy, fun i₁ i₂ heq ↦ ?_⟩
    have hm12 : (fun _ : Fin 1 ↦ StarCarrier.constraint ⟨R, tA, mA⟩) ∈
        (starStructure A k).rel (.conEq R {i₁, i₂}) := by
      rw [mem_starStructure_conEq]
      refine ⟨tA, mA, rfl, fun a ha b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    have hsup12 := sa1_unary_support sol (.conEq R {i₁, i₂})
      (.constraint ⟨R, tA, mA⟩) hm12 y hne
    rcases (mem_starStructure_conEq B k R {i₁, i₂} _).1 hsup12 with ⟨tB', htB', hy', hS⟩
    have htBeq : tB' = tB :=
      eq_of_heq (Constraint.mk.inj (StarCarrier.constraint.inj (hy'.symm.trans hy))).2
    rw [← htBeq]
    exact hS i₁ (Finset.mem_insert_self _ _) i₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Binary projection marginal helper
  have hbin_marg : ∀ (R : StarRel σ k) (har : (starSignature σ k).arity R = 2)
      (x₀ x₁ : StarCarrier A k) (t : Fin ((starSignature σ k).arity R) → StarCarrier A k)
      (ht0 : t (har ▸ (0 : Fin 2)) = x₀) (ht1 : t (har ▸ (1 : Fin 2)) = x₁)
      (hm : t ∈ (starStructure A k).rel R)
      (hne : x₀ ≠ x₁)
      (proj : StarCarrier B k → Option (StarCarrier B k))
      (hrelB : ∀ (y₀ y₁ : StarCarrier B k),
        (fun i : Fin ((starSignature σ k).arity R) ↦
          if i = har ▸ (0 : Fin 2) then y₀ else y₁) ∈ (starStructure B k).rel R →
        proj y₀ = some y₁)
      (y₁ : StarCarrier B k),
      px x₁ y₁ =
        ∑ y₀ : StarCarrier B k, if proj y₀ = some y₁ then px x₀ y₀ else 0 := by
    intro R har x₀ x₁ t ht0 ht1 hm hne proj hrelB y₁
    have hfin2_aux : ∀ (n : ℕ) (h : n = 2) (i : Fin n),
        i = h ▸ (0 : Fin 2) ∨ i = h ▸ (1 : Fin 2) := fun n h i ↦ by
      subst h; fin_cases i <;> simp
    have hfin2 : ∀ i : Fin ((starSignature σ k).arity R),
        i = har ▸ (0 : Fin 2) ∨ i = har ▸ (1 : Fin 2) := hfin2_aux _ har
    let c : Constraint (starStructure A k) := ⟨R, t, hm⟩
    have hx₀c : x₀ ∈ constraintVars c := ht0 ▸ tuple_mem_constraintVars c (har ▸ (0 : Fin 2))
    have hx₁c : x₁ ∈ constraintVars c := ht1 ▸ tuple_mem_constraintVars c (har ▸ (1 : Fin 2))
    have hv_or : ∀ v : ↥(constraintVars c), v.1 = x₀ ∨ v.1 = x₁ := by
      rintro ⟨v, hv⟩
      rcases mem_constraintVars_iff.1 hv with ⟨i, rfl⟩
      rcases hfin2 i with rfl | rfl
      · exact Or.inl ht0
      · exact Or.inr ht1
    let pairFn : StarCarrier B k → StarCarrier B k → ↥(constraintVars c) → StarCarrier B k :=
      fun y₀ y₁' v ↦ if v.1 = x₀ then y₀ else y₁'
    have hpair_zero : ∀ y₀ y₁', proj y₀ ≠ some y₁' → sol.pCon c (pairFn y₀ y₁') = 0 := by
      intro y₀ y₁' hbad
      apply sol.sa4 c (pairFn y₀ y₁')
      intro hmemB
      apply hbad
      apply hrelB y₀ y₁'
      convert hmemB using 1
      funext i
      have h01 : har ▸ (1 : Fin 2) ≠ har ▸ (0 : Fin 2) := fun h ↦ by
        have h' : (1 : Fin 2) = (0 : Fin 2) :=
          eq_of_heq ((eqRec_heq har.symm (1 : Fin 2)).symm.trans
            ((heq_of_eq h).trans (eqRec_heq har.symm (0 : Fin 2))))
        exact absurd h' (by decide)
      rcases hfin2 i with rfl | rfl
      · dsimp only [c]; simp [pairFn, ht0]
      · dsimp only [c]; simp [pairFn, ht1, h01, hne.symm]
    have hpair_val : ∀ y₀ y₁', proj y₀ = some y₁' → sol.pCon c (pairFn y₀ y₁') = px x₀ y₀ := by
      intro y₀ y₁' hp
      have hU0 : ({x₀} : Finset (StarCarrier A k)) ⊆ constraintVars c :=
        Finset.singleton_subset_iff.2 hx₀c
      have hsa0 := sol.sa3 c {x₀} (by simp) (by simp) hU0 (fun _ ↦ y₀)
      change px x₀ y₀ = _ at hsa0
      rw [hsa0]
      symm
      rw [Finset.sum_eq_single (pairFn y₀ y₁')]
      · intro g hg hne_g
        have hg0 : g ⟨x₀, hx₀c⟩ = y₀ := (Finset.mem_filter.1 hg).2 ⟨x₀, Finset.mem_singleton_self _⟩
        have hgeq : g = pairFn y₀ (g ⟨x₁, hx₁c⟩) := by
          funext v
          rcases hv_or v with h0 | h1
          · have hv : v = ⟨x₀, hx₀c⟩ := Subtype.ext h0
            rw [hv, hg0]; simp [pairFn]
          · have hv : v = ⟨x₁, hx₁c⟩ := Subtype.ext h1
            rw [hv]; simp [pairFn, Ne.symm hne]
        rw [hgeq]
        apply hpair_zero
        intro hp'
        apply hne_g
        rw [hgeq, Option.some.inj (hp'.symm.trans hp)]
      · intro hnot
        exfalso; apply hnot
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨u, hu⟩ ↦ ?_⟩
        simp only [Finset.mem_singleton] at hu; subst hu; simp [pairFn]
    have hU1 : ({x₁} : Finset (StarCarrier A k)) ⊆ constraintVars c :=
      Finset.singleton_subset_iff.2 hx₁c
    have hsa1 := sol.sa3 c {x₁} (by simp) (by simp) hU1 (fun _ ↦ y₁)
    change px x₁ y₁ = _ at hsa1
    rw [hsa1]
    refine Finset.sum_bij (fun g _ ↦ g ⟨x₀, hx₀c⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ hg₁ g₂ hg₂ h0
      have h1₁ := (Finset.mem_filter.1 hg₁).2 ⟨x₁, Finset.mem_singleton_self _⟩
      have h1₂ := (Finset.mem_filter.1 hg₂).2 ⟨x₁, Finset.mem_singleton_self _⟩
      funext v
      rcases hv_or v with hv0 | hv1
      · have hv : v = ⟨x₀, hx₀c⟩ := Subtype.ext hv0; rw [hv, h0]
      · have hv : v = ⟨x₁, hx₁c⟩ := Subtype.ext hv1; rw [hv, h1₁, h1₂]
    · intro y₀ _
      refine ⟨pairFn y₀ y₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨u, hu⟩ ↦ ?_⟩, ?_⟩
      · simp only [Finset.mem_singleton] at hu; subst hu; simp [pairFn, Ne.symm hne]
      · simp [pairFn]
    · intro g hg
      have hg1 : g ⟨x₁, hx₁c⟩ = y₁ := (Finset.mem_filter.1 hg).2 ⟨x₁, Finset.mem_singleton_self _⟩
      have hgeq : g = pairFn (g ⟨x₀, hx₀c⟩) y₁ := by
        funext v
        rcases hv_or v with h0 | h1
        · have hv : v = ⟨x₀, hx₀c⟩ := Subtype.ext h0; rw [hv]; simp [pairFn]
        · have hv : v = ⟨x₁, hx₁c⟩ := Subtype.ext h1; rw [hv, hg1]; simp [pairFn, Ne.symm hne]
      conv_lhs => rw [hgeq]
      split_ifs with hp
      · exact hpair_val _ _ hp
      · exact hpair_zero _ _ hp
  -- Tuple projection marginal
  have hpx_tupleProj : ∀ (j j' : Fin k) (tA : Fin (j.1 + 1) → α)
      (idx : Fin (j'.1 + 1) → Fin (j.1 + 1)) (tB' : Fin (j'.1 + 1) → β),
      px (.tuple j' (tA ∘ idx)) (.tuple j' tB') =
        ∑ tB ∈ (Finset.univ : Finset (Fin (j.1 + 1) → β)).filter (fun tB ↦ tB ∘ idx = tB'),
          px (.tuple j tA) (.tuple j tB) := by
    intro j j' tA idx tB'
    by_cases heq : (StarCarrier.tuple j tA : StarCarrier A k) =
        StarCarrier.tuple j' (tA ∘ idx)
    · have hj : j = j' := (StarCarrier.tuple.inj heq).1
      subst hj
      have htA : tA = tA ∘ idx := eq_of_heq (StarCarrier.tuple.inj heq).2
      rw [← heq]
      symm
      by_cases hfix : tB' ∘ idx = tB'
      · rw [Finset.sum_eq_single tB']
        · intro tB htB hne
          by_contra hnz
          rcases hpx_tup j tA (.tuple j tB) hnz with ⟨tB₂, h2, hker⟩
          have htB₂ : tB₂ = tB := eq_of_heq (StarCarrier.tuple.inj h2).2.symm
          rw [htB₂] at hker
          have hself : tB ∘ idx = tB := funext fun i ↦ hker (idx i) i (congrFun htA.symm i)
          exact hne (hself.symm.trans (Finset.mem_filter.1 htB).2)
        · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfix⟩)).elim
      · refine (Finset.sum_eq_zero fun tB htB ↦ ?_).trans ?_
        · by_contra hnz
          rcases hpx_tup j tA (.tuple j tB) hnz with ⟨tB₂, h2, hker⟩
          have htB₂ : tB₂ = tB := eq_of_heq (StarCarrier.tuple.inj h2).2.symm
          rw [htB₂] at hker
          have hself : tB ∘ idx = tB := funext fun i ↦ hker (idx i) i (congrFun htA.symm i)
          have htb' : tB = tB' := hself.symm.trans (Finset.mem_filter.1 htB).2
          exact hfix (htb' ▸ (Finset.mem_filter.1 htB).2)
        · symm; by_contra hnz
          rcases hpx_tup j tA (.tuple j tB') hnz with ⟨tB₂, h2, hker⟩
          have htB₂ : tB₂ = tB' := eq_of_heq (StarCarrier.tuple.inj h2).2.symm
          rw [htB₂] at hker
          exact hfix (funext fun i ↦ hker (idx i) i (congrFun htA.symm i))
    · have hm : ![StarCarrier.tuple j tA, StarCarrier.tuple j' (tA ∘ idx)] ∈
          (starStructure A k).rel (.tupleProj j j' idx) :=
        (mem_starStructure_tupleProj A k j j' idx _).2 ⟨tA, rfl, rfl⟩
      have hmb := hbin_marg (.tupleProj j j' idx) rfl (.tuple j tA) (.tuple j' (tA ∘ idx))
        ![.tuple j tA, .tuple j' (tA ∘ idx)] rfl rfl hm heq
        (starProjTarget (B := B) (.tupleProj j j' idx))
        (fun y₀ y₁ hmem ↦ by
          rcases (mem_starStructure_tupleProj B k j j' idx _).1 hmem with ⟨tB, h0, h1⟩
          have hy0 : y₀ = StarCarrier.tuple j tB := by simpa using h0
          have hy1 : y₁ = StarCarrier.tuple j' (tB ∘ idx) := by simpa using h1
          rw [hy0, hy1]; simp [starProjTarget]; rfl)
        (.tuple j' tB')
      rw [hmb, sum_starCarrier B k]
      have hcon0 : ∑ c : Constraint B,
          (if starProjTarget (B := B) (.tupleProj j j' idx) (.constraint c) =
              some (.tuple j' tB') then px (.tuple j tA) (.constraint c) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [starProjTarget]
      rw [hcon0, add_zero, Finset.sum_eq_single j]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun tB _ ↦ ?_
        simp only [starProjTarget, dite_true, Option.some.injEq]
        by_cases hcomp : tB ∘ idx = tB'
        · have h1 : (StarCarrier.tuple j' (fun i ↦ tB (idx i)) : StarCarrier B k) =
              StarCarrier.tuple j' tB' := by
            rw [← hcomp]; rfl
          simp [hcomp, h1]
        · have h1 : (StarCarrier.tuple j' (fun i ↦ tB (idx i)) : StarCarrier B k) ≠
              StarCarrier.tuple j' tB' :=
            fun h ↦ hcomp (eq_of_heq (StarCarrier.tuple.inj h).2)
          simp [hcomp, h1]
      · intro j₀ _ hj₀
        exact Finset.sum_eq_zero fun tB _ ↦ by simp [starProjTarget, hj₀]
      · intro hne; exact (hne (Finset.mem_univ j)).elim
  -- Constraint projection marginal
  have hpx_conProj : ∀ (cA : Constraint A) (j' : Fin k)
      (idx : Fin (j'.1 + 1) → Fin (σ.arity cA.rel)) (tB' : Fin (j'.1 + 1) → β),
      px (.tuple j' (cA.tuple ∘ idx)) (.tuple j' tB') =
        ∑ cB ∈ (Finset.univ : Finset (Constraint B)).filter
            (fun cB : Constraint B ↦ ∃ hR : cB.rel = cA.rel,
              (fun i ↦ cB.tuple (hR ▸ idx i)) = tB'),
          px (.constraint cA) (.constraint cB) := by
    intro cA j' idx tB'
    cases cA with | mk R tA mA =>
    have heq : StarCarrier.constraint ⟨R, tA, mA⟩ ≠ StarCarrier.tuple j' (tA ∘ idx) := by
      intro h; cases h
    have hm : ![StarCarrier.constraint ⟨R, tA, mA⟩, StarCarrier.tuple j' (tA ∘ idx)] ∈
        (starStructure A k).rel (.conProj R j' idx) :=
      (mem_starStructure_conProj A k R j' idx _).2 ⟨tA, mA, rfl, rfl⟩
    have hmb := hbin_marg (.conProj R j' idx) rfl (.constraint ⟨R, tA, mA⟩) (.tuple j' (tA ∘ idx))
      ![.constraint ⟨R, tA, mA⟩, .tuple j' (tA ∘ idx)] rfl rfl hm heq
      (starProjTarget (B := B) (.conProj R j' idx))
      (fun y₀ y₁ hmem ↦ by
        rcases (mem_starStructure_conProj B k R j' idx _).1 hmem with ⟨tB, htB, h0, h1⟩
        have hy0 : y₀ = StarCarrier.constraint ⟨R, tB, htB⟩ := by simpa using h0
        have hy1 : y₁ = StarCarrier.tuple j' (tB ∘ idx) := by simpa using h1
        rw [hy0, hy1]; simp [starProjTarget]; rfl)
      (.tuple j' tB')
    rw [hmb, sum_starCarrier B k]
    have htup0 : ∑ j : Fin k, ∑ t : Fin (j.1 + 1) → β,
        (if starProjTarget (B := B) (.conProj R j' idx) (.tuple j t) =
            some (.tuple j' tB') then px (.constraint ⟨R, tA, mA⟩) (.tuple j t) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [starProjTarget]
    rw [htup0, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun cB _ ↦ ?_
    cases cB with | mk RB tB mB =>
    by_cases hR : RB = R
    · subst hR
      by_cases hcomp : (fun i ↦ tB (idx i)) = tB'
      · have h1 : starProjTarget (B := B) (.conProj RB j' idx)
            (.constraint ⟨RB, tB, mB⟩) = some (.tuple j' tB') := by
          simp [starProjTarget, hcomp]
        simp [h1, hcomp]
      · have h1 : starProjTarget (B := B) (.conProj RB j' idx)
            (.constraint ⟨RB, tB, mB⟩) ≠ some (.tuple j' tB') := by
          simp only [starProjTarget, dite_true]
          intro h; exact hcomp (eq_of_heq (StarCarrier.tuple.inj (Option.some.inj h)).2)
        simp [h1, hcomp]
    · simp [starProjTarget, hR]
  -- Choose canonical bijection Fin V.card ≃ ↥V for each 1 ≤ V.card ≤ k
  let eV : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hk' : V.card ≤ k),
      Fin (⟨V.card - 1, by omega⟩ : Fin k).1.succ ≃ ↥V := fun V h1 _ ↦
    (Fintype.equivOfCardEq (by simp [Fintype.card_coe]; omega))
  let pVar : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ k → (↥V → β) → ℝ :=
    fun V h1 hk' f ↦
      let jV : Fin k := ⟨V.card - 1, by omega⟩
      px (.tuple jV (fun i ↦ (eV V h1 hk' i).1)) (.tuple jV (fun i ↦ f (eV V h1 hk' i)))
  let pCon : ∀ (c : Constraint A), (↥(constraintVars c) → β) → ℝ :=
    fun c f ↦
      if htB : (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∈ B.rel c.rel then
        px (.constraint c) (.constraint ⟨c.rel, fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩,
          htB⟩)
      else 0
  refine isSAFeasible_iff.2 ⟨⟨pVar, pCon, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro V h1 hk' f; exact hpx_nonneg _ _
  · intro V h1 hk' f; exact hpx_le_one _ _
  · intro c f; dsimp only [pCon]; split_ifs
    · exact hpx_nonneg _ _
    · exact le_rfl
  · intro c f; dsimp only [pCon]; split_ifs
    · exact hpx_le_one _ _
    · exact zero_le_one
  · intro V h1 hk'
    let jV : Fin k := ⟨V.card - 1, by omega⟩
    let tA : Fin (jV.1 + 1) → α := fun i ↦ (eV V h1 hk' i).1
    rw [← hpx_sum (.tuple jV tA), sum_starCarrier B k]
    have hcon0 : ∑ c : Constraint B, px (.tuple jV tA) (.constraint c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        by_contra hne
        rcases hpx_tup jV tA (.constraint c) hne with ⟨_, h, _⟩; cases h
    rw [hcon0, add_zero, Finset.sum_eq_single jV]
    · refine Finset.sum_bij (fun f _ ↦ fun i ↦ f (eV V h1 hk' i)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ heq
        funext v
        have h := congrFun heq ((eV V h1 hk').symm v)
        simpa using h
      · intro tB _
        exact ⟨fun v ↦ tB ((eV V h1 hk').symm v), Finset.mem_univ _, funext fun i ↦ by simp⟩
      · intro f _; rfl
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun tB _ ↦ by
        by_contra hne
        rcases hpx_tup jV tA (.tuple j' tB) hne with ⟨_, h, _⟩
        exact hj' (StarCarrier.tuple.inj h).1
    · intro hne; exact (hne (Finset.mem_univ jV)).elim
  · intro U V hU1 hVk hUV f
    let hUk := (Finset.card_le_card hUV).trans hVk
    let hV1 := hU1.trans (Finset.card_le_card hUV)
    let jU : Fin k := ⟨U.card - 1, by omega⟩
    let jV : Fin k := ⟨V.card - 1, by omega⟩
    let idx : Fin (jU.1 + 1) → Fin (jV.1 + 1) :=
      fun i ↦ (eV V hV1 hVk).symm ⟨(eV U hU1 hUk i).1, hUV (eV U hU1 hUk i).2⟩
    have hcompA : (fun i ↦ (eV V hV1 hVk i).1) ∘ idx = (fun i ↦ (eV U hU1 hUk i).1) :=
      funext fun i ↦ by simp [idx]
    dsimp only [pVar]
    rw [← hcompA, hpx_tupleProj jV jU (fun i ↦ (eV V hV1 hVk i).1) idx (fun i ↦ f (eV U hU1 hUk i))]
    symm
    refine Finset.sum_bij (fun g _ ↦ fun i ↦ g (eV V hV1 hVk i)) ?_ ?_ ?_ ?_
    · intro g hg
      have hres := (Finset.mem_filter.1 hg).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      change g (eV V hV1 hVk (idx i)) = f (eV U hU1 hUk i)
      simp only [idx, Equiv.apply_symm_apply]
      exact hres (eV U hU1 hUk i)
    · intro g₁ _ g₂ _ heq
      funext v
      simpa using congrFun heq ((eV V hV1 hVk).symm v)
    · intro tB htB
      have hcomp := (Finset.mem_filter.1 htB).2
      refine ⟨fun v ↦ tB ((eV V hV1 hVk).symm v), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        funext fun i ↦ by simp⟩
      intro u
      have h := congrFun hcomp ((eV U hU1 hUk).symm u)
      simpa [idx] using h
    · intro g _; rfl
  · intro cA U hU1 hUk hUc f
    let jU : Fin k := ⟨U.card - 1, by omega⟩
    let idx : Fin (jU.1 + 1) → Fin (σ.arity cA.rel) :=
      fun i ↦ (mem_constraintVars_iff.1 (hUc (eV U hU1 hUk i).2)).choose
    have hcompA : cA.tuple ∘ idx = fun i ↦ (eV U hU1 hUk i).1 :=
      funext fun i ↦ (mem_constraintVars_iff.1 (hUc (eV U hU1 hUk i).2)).choose_spec
    dsimp only [pVar]
    rw [← hcompA, hpx_conProj cA jU idx (fun i ↦ f (eV U hU1 hUk i))]
    rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
        ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
          ∀ hR : cB.rel = cA.rel, cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂))]
    · symm
      rw [← Finset.sum_filter_of_ne (p := fun g : ↥(constraintVars cA) → β ↦
          (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel)]
      · rw [Finset.filter_filter, Finset.filter_filter]
        refine Finset.sum_bij
          (fun g hg ↦
            ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
              (Finset.mem_filter.1 hg).2.2⟩)
          ?_ ?_ ?_ ?_
        · intro g hg
          have hres := (Finset.mem_filter.1 hg).2.1
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨rfl, funext fun i ↦ ?_⟩,
            fun i₁ i₂ h _ ↦ by simp [h]⟩⟩
          change g ⟨cA.tuple (idx i), _⟩ = f (eV U hU1 hUk i)
          have heq : (⟨cA.tuple (idx i), tuple_mem_constraintVars cA (idx i)⟩ :
              ↥(constraintVars cA)) = ⟨(eV U hU1 hUk i).1, hUc (eV U hU1 hUk i).2⟩ :=
            Subtype.ext (congrFun hcompA i)
          rw [heq]; exact hres (eV U hU1 hUk i)
        · intro g₁ _ g₂ _ heq
          exact eq_of_constraint_mk_eq heq
        · intro cB hcB
          rcases (Finset.mem_filter.1 hcB).2 with ⟨⟨hR, hcomp⟩, hker⟩
          cases cB with | mk RB tB mB =>
          dsimp only at hR; subst hR
          dsimp only at hcomp hker
          let g : ↥(constraintVars cA) → β := factorConstraint cA tB
          have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
            funext fun i ↦ factorConstraint_comp cA (fun i₁ i₂ h ↦ hker i₁ i₂ h rfl) i
          refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hgc.symm ▸ mB⟩,
            Constraint.ext rfl (heq_of_eq hgc)⟩
          intro u
          let i := (eV U hU1 hUk).symm u
          have hu : (⟨u.1, hUc u.2⟩ : ↥(constraintVars cA)) =
              ⟨cA.tuple (idx i), tuple_mem_constraintVars cA (idx i)⟩ :=
            Subtype.ext (by
              have := congrFun hcompA i
              simp only [i, Equiv.apply_symm_apply, Function.comp_apply] at this
              exact this.symm)
          rw [hu, congrFun hgc (idx i)]
          simpa [i] using congrFun hcomp i
        · intro g hg
          have hmem := (Finset.mem_filter.1 hg).2.2
          simp [pCon, hmem]
      · intro g _ hne
        simp only [pCon] at hne
        split_ifs at hne with hmem
        · exact hmem
        · exact (hne rfl).elim
    · intro cB _ hne i₁ i₂ heq hR
      rcases hpx_con cA (.constraint cB) hne with ⟨tB, htB, hcB, hker⟩
      cases cB with | mk RB tB' mB' =>
      dsimp only at hR; subst hR
      have htB_eq : tB' = tB :=
        eq_of_heq (Constraint.mk.inj (StarCarrier.constraint.inj hcB)).2
      dsimp only
      rw [htB_eq]; exact hker i₁ i₂ heq
  · intro c f hbad
    simp [pCon, hbad]

/-- **Lemma 1** (Butti–Dalmau, MFCS 2021): for every `k ≥ 1`, `SA^k(A, B)` is feasible if and only
if `SA^1(A_k^*, B_k^*)` is feasible. -/
theorem lemma_1 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) (A : RelStructure σ α) (B : RelStructure σ β) :
    IsSAFeasible k A B ↔ IsSAFeasible 1 (starStructure A k) (starStructure B k) :=
  ⟨isSAFeasible_star_of_isSAFeasible hk, isSAFeasible_of_isSAFeasible_star⟩

/-! ### 4. Equivalence-Relation Properties of `FracIsoK` and `FracIsoK 1 ↔ FracIso` -/

/-- `FracIsoK k` is reflexive. -/
theorem FracIsoK.refl {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (k : ℕ) (A : RelStructure σ α) :
    FracIsoK k A A :=
  fracIsoK_iff.2 (FracIso.refl (starStructure A k))

/-- `FracIsoK k` is symmetric. -/
theorem FracIsoK.symm {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β} (h : FracIsoK k A B) :
    FracIsoK k B A :=
  fracIsoK_iff.2 (FracIso.symm (fracIsoK_iff.1 h))

/-- `FracIsoK k` is transitive. -/
theorem FracIsoK.trans {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} {γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (h1 : FracIsoK k A B) (h2 : FracIsoK k B C) :
    FracIsoK k A C :=
  fracIsoK_iff.2 (FracIso.trans (fracIsoK_iff.1 h1) (fracIsoK_iff.1 h2))

end Papers.lipics_mfcs_2021_27
