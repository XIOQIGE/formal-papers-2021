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
public import Papers.lipics_mfcs_2021_27.FractionalHomBlowUp
public import Papers.lipics_mfcs_2021_27.FractionalIso
public import Papers.lipics_mfcs_2021_27.RationalLP
public import Papers.lipics_mfcs_2021_27.StarTransform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Fractional Homomorphism, Claims 6–8, Theorems 4 & 5, and Corollary 9

Proves the main decomposition theorems of Butti and Dalmau (MFCS 2021):
- **Theorem 5** (`theorem_5`, `theorem_5_loopless`): equivalence between feasibility of `SA¹(A, B)`,
  left-stochastic matrix inequalities on nonempty-position incidence matrices, chains of
  homomorphisms and `≡₁`-steps, and 3-step decompositions `A → X₁ ≡₁ X₂ → B` (proved via
  **Claims 6, 7, 8**), plus exact matrix equality for loopless structures.
- **Theorem 4** (`theorem_4`): higher-order decomposition for `SA^k(A, B)` via `lemma_1` and
  `theorem_5`.
- **Corollary 9** (`corollary_9`): invariance of `SA^k(A, B)` under `A ≡_k A'`.
- Compiling counterexamples documenting the empty-label condition in Theorem 5 (2) and (5)
  (`counterexample_theorem_5_empty_label_part2`, `counterexample_theorem_5_empty_label_part5`)
  and the literal typo `A ≡_k B` in Corollary 9 (`counterexample_corollary_9_literal`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Matrix Helpers for Left-Stochastic Matrices and Incidence Matrices -/

private theorem isLeftStochastic_le_one {ι₁ ι₂ : Type*} [Fintype ι₁]
    {M : Matrix ι₁ ι₂ ℝ} (hM : IsLeftStochastic M) (i : ι₁) (j : ι₂) : M i j ≤ 1 := by
  have ⟨hnn, hsum⟩ := isLeftStochastic_iff.1 hM
  calc M i j ≤ ∑ i' : ι₁, M i' j :=
        Finset.single_le_sum (fun i' _ ↦ hnn i' j) (Finset.mem_univ i)
    _ = 1 := hsum j

private theorem isLeftStochastic_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M : Matrix ι₁ ι₂ ℝ} {N : Matrix ι₂ ι₃ ℝ}
    (hM : IsLeftStochastic M) (hN : IsLeftStochastic N) :
    IsLeftStochastic (M * N) := by
  rcases isLeftStochastic_iff.1 hM with ⟨hM1, hM2⟩
  rcases isLeftStochastic_iff.1 hN with ⟨hN1, hN2⟩
  refine isLeftStochastic_iff.2
    ⟨fun i k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM1 i j) (hN1 j k), fun k ↦ ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ j : ι₂, ∑ i : ι₁, M i j * N j k
      = ∑ j : ι₂, (∑ i : ι₁, M i j) * N j k :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι₂, N j k := Finset.sum_congr rfl fun j _ ↦ by rw [hM2 j, one_mul]
    _ = 1 := hN2 k

private theorem incMatrix_nonneg {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (l : Label σ) (a : α) (c : Constraint A) :
    0 ≤ incMatrix A l a c := by
  by_cases h : HasLabel A a c l
  · rw [incMatrix_apply_of_hasLabel h]; norm_num
  · rw [incMatrix_apply_of_not_hasLabel h]

private theorem cast_symm_cast {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) (i : Fin (σ.arity R₂)) :
    (h ▸ (h.symm ▸ i : Fin (σ.arity R₁)) : Fin (σ.arity R₂)) = i := by
  subst h; rfl

private theorem cast_cast_symm {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) (i : Fin (σ.arity R₁)) :
    (h.symm ▸ (h ▸ i : Fin (σ.arity R₂)) : Fin (σ.arity R₁)) = i := by
  subst h; rfl

private theorem cast_inj {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) {i₁ i₂ : Fin (σ.arity R₂)}
    (heq : (h.symm ▸ i₁ : Fin (σ.arity R₁)) = h.symm ▸ i₂) : i₁ = i₂ := by
  subst h; exact heq

private theorem hasLabel_unique_vertex {σ : RelSignature.{u}} {α : Type v}
    {A : RelStructure σ α} {a₁ a₂ : α} {c : Constraint A} {l : Label σ}
    (hl : l.pos.Nonempty) (h₁ : HasLabel A a₁ c l) (h₂ : HasLabel A a₂ c l) :
    a₁ = a₂ := by
  rcases hl with ⟨i₀, hi₀⟩
  rcases hasLabel_iff.1 h₁ with ⟨hR₁, hiff₁⟩
  rcases hasLabel_iff.1 h₂ with ⟨hR₂, hiff₂⟩
  have h1 : c.tuple (hR₁.symm ▸ i₀) = a₁ :=
    (hiff₁ (hR₁.symm ▸ i₀)).2 (by rw [cast_symm_cast]; exact hi₀)
  have h2 : c.tuple (hR₁.symm ▸ i₀) = a₂ :=
    (hiff₂ (hR₁.symm ▸ i₀)).2 (by rw [cast_symm_cast]; exact hi₀)
  exact h1.symm.trans h2

/-- Position set of element `a` inside constraint `c`. -/
private def posSet {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} (c : Constraint A) (a : α) : Finset (Fin (σ.arity c.rel)) :=
  Finset.univ.filter (fun i ↦ c.tuple i = a)

private theorem posSet_nonempty {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} {c : Constraint A} {a : α} (ha : a ∈ constraintVars c) :
    (posSet c a).Nonempty := by
  rcases mem_constraintVars_iff.1 ha with ⟨i, hi⟩
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

private theorem hasLabel_posSet_iff {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} {c : Constraint A} {a : α} (ha : a ∈ constraintVars c) (a' : α) :
    HasLabel A a' c ⟨c.rel, posSet c a⟩ ↔ a' = a := by
  constructor
  · intro h
    have ha_lab : HasLabel A a c ⟨c.rel, posSet c a⟩ :=
      hasLabel_iff.2 ⟨rfl, fun i ↦ by simp [posSet]⟩
    exact hasLabel_unique_vertex (posSet_nonempty ha) h ha_lab
  · rintro rfl
    exact hasLabel_iff.2 ⟨rfl, fun i ↦ by simp [posSet]⟩

/-- The matrix inequality condition (2) of Theorem 5 (restricted to nonempty position labels). -/
def FracHomMatrixCond {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsLeftStochastic X ∧ IsLeftStochastic Y ∧
    ∀ l : Label σ, l.pos.Nonempty → ∀ (b : β) (cA : Constraint A),
      (X * incMatrix A l) b cA ≤
        ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter (fun S' ↦ l.pos ⊆ S'),
          (incMatrix B ⟨l.rel, S'⟩ * Y) b cA

private theorem sum_superset_incMatrix_mul {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (b : β) (cA : Constraint A) :
    ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity R)))).filter (fun S' ↦ S ⊆ S'),
        (incMatrix B ⟨R, S'⟩ * Y) b cA =
      ∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = R, ∀ i : Fin (σ.arity cB.rel), (hR ▸ i) ∈ S → cB.tuple i = b)
          (Classical.dec _) (Y cB cA) 0 := by
  classical
  have : Fintype β := Fintype.ofFinite β
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cB _ ↦ ?_
  by_cases hR : cB.rel = R
  · let SB : Finset (Fin (σ.arity R)) :=
      Finset.univ.filter (fun j ↦ cB.tuple (hR.symm ▸ j) = b)
    have hlab : ∀ S' : Finset (Fin (σ.arity R)),
        HasLabel B b cB ⟨R, S'⟩ ↔ S' = SB := by
      intro S'
      rw [hasLabel_iff]
      constructor
      · rintro ⟨hR', hiff⟩
        ext j
        simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := (hiff (hR'.symm ▸ j)).symm
        rw [cast_symm_cast] at h1
        exact h1
      · rintro rfl
        refine ⟨hR, fun i ↦ ?_⟩
        simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, cast_cast_symm]
    have hsub_iff : S ⊆ SB ↔
        ∀ i : Fin (σ.arity cB.rel), (hR ▸ i) ∈ S → cB.tuple i = b := by
      constructor
      · intro hsub i hi
        have h1 := (Finset.mem_filter.1 (hsub hi)).2
        rwa [cast_cast_symm] at h1
      · intro h j hj
        refine Finset.mem_filter.2 ⟨Finset.mem_univ j, h (hR.symm ▸ j) ?_⟩
        rw [cast_symm_cast]; exact hj
    by_cases hsub : S ⊆ SB
    · have hex : ∃ hR' : cB.rel = R, ∀ i : Fin (σ.arity cB.rel),
          (hR' ▸ i) ∈ S → cB.tuple i = b := ⟨hR, hsub_iff.1 hsub⟩
      simp only [hex, ite_true]
      rw [Finset.sum_eq_single SB]
      · rw [incMatrix_apply_of_hasLabel ((hlab SB).2 rfl), one_mul]
      · intro S' _ hne
        rw [incMatrix_apply_of_not_hasLabel (fun h ↦ hne ((hlab S').1 h)), zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ SB, hsub⟩)).elim
    · have hnex : ¬∃ hR' : cB.rel = R, ∀ i : Fin (σ.arity cB.rel),
          (hR' ▸ i) ∈ S → cB.tuple i = b := fun ⟨_, h⟩ ↦ hsub (hsub_iff.2 h)
      simp only [hnex, ite_false]
      refine Finset.sum_eq_zero fun S' hS' ↦ ?_
      have hne : S' ≠ SB := fun heq ↦ hsub (heq ▸ (Finset.mem_filter.1 hS').2)
      rw [incMatrix_apply_of_not_hasLabel (fun h ↦ hne ((hlab S').1 h)), zero_mul]
  · have hnex : ¬∃ hR' : cB.rel = R, ∀ i : Fin (σ.arity cB.rel),
        (hR' ▸ i) ∈ S → cB.tuple i = b := fun ⟨hR', _⟩ ↦ hR hR'
    simp only [hnex, ite_false]
    refine Finset.sum_eq_zero fun S' _ ↦ ?_
    rw [incMatrix_apply_of_not_hasLabel (fun h ↦ hR (hasLabel_iff.1 h).1), zero_mul]

private noncomputable def factorCon {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    (tB : Fin (σ.arity c.rel) → β) : ↥(constraintVars c) → β :=
  fun v ↦ tB (mem_constraintVars_iff.1 v.2).choose

private theorem factorCon_comp {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    {tB : Fin (σ.arity c.rel) → β}
    (hker : ∀ i₁ i₂, c.tuple i₁ = c.tuple i₂ → tB i₁ = tB i₂) (i : Fin (σ.arity c.rel)) :
    factorCon c tB ⟨c.tuple i, tuple_mem_constraintVars c i⟩ = tB i :=
  hker _ i (mem_constraintVars_iff.1 (tuple_mem_constraintVars c i)).choose_spec

private theorem factorCon_eq_of_comp {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {A : RelStructure σ α} (c : Constraint A)
    {tB : Fin (σ.arity c.rel) → β} {g : ↥(constraintVars c) → β}
    (hg : ∀ i, g ⟨c.tuple i, tuple_mem_constraintVars c i⟩ = tB i) :
    factorCon c tB = g := by
  funext ⟨a, ha⟩
  unfold factorCon
  have hspec := (mem_constraintVars_iff.1 ha).choose_spec
  rw [← hg (mem_constraintVars_iff.1 ha).choose]
  congr 1
  exact Subtype.ext hspec

/-! ### 2. Equivalence `(1) ↔ (2)` and Loopless Equivalence `(1) ↔ (5)` -/

private theorem sa1_sum_pCon {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (sol : SASolution 1 A B) (c : Constraint A) :
    ∑ g : ↥(constraintVars c) → β, sol.pCon c g = 1 := by
  obtain ⟨a₀, ha₀⟩ := constraintVars_nonempty c
  have hcard : ({a₀} : Finset α).card = 1 := Finset.card_singleton a₀
  have hsub : ({a₀} : Finset α) ⊆ constraintVars c := Finset.singleton_subset_iff.2 ha₀
  have h1 := sol.sa1 {a₀} (by omega) (by omega)
  have hfib : ∑ b : β,
      ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ g ⟨a₀, ha₀⟩ = b), sol.pCon c g =
      ∑ g : ↥(constraintVars c) → β, sol.pCon c g :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hfib]
  have hbij : ∑ f : ↥({a₀} : Finset α) → β, sol.pVar {a₀} (by omega) (by omega) f =
      ∑ b : β, sol.pVar {a₀} (by omega) (by omega) (fun _ ↦ b) := by
    refine Finset.sum_bij (fun f _ ↦ f ⟨a₀, Finset.mem_singleton_self a₀⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ _ f₂ _ heq
      funext ⟨x, hx⟩
      have hx' : x = a₀ := Finset.mem_singleton.1 hx
      subst hx'; exact heq
    · intro b _; exact ⟨fun _ ↦ b, Finset.mem_univ _, rfl⟩
    · intro f _
      congr 1; funext ⟨x, hx⟩
      have hx' : x = a₀ := Finset.mem_singleton.1 hx
      subst hx'; rfl
  rw [hbij] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sol.sa3 c {a₀} (by omega) (by omega) hsub (fun _ ↦ b)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg u
    have hu : u.1 = a₀ := Finset.mem_singleton.1 u.2
    have hu' : (⟨u.1, hsub u.2⟩ : ↥(constraintVars c)) = ⟨a₀, ha₀⟩ := Subtype.ext hu
    rw [hu']; exact hg
  · intro hg
    exact hg ⟨a₀, Finset.mem_singleton_self a₀⟩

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

private theorem fracHomMatrixCond_of_isSAFeasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : IsSAFeasible 1 A B) : FracHomMatrixCond A B := by
  classical
  obtain ⟨sol⟩ := isSAFeasible_iff.1 h
  let X : Matrix β α ℝ :=
    fun b a ↦ sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
  let Y : Matrix (Constraint B) (Constraint A) ℝ := fun cB cA ↦
    if hR : cB.rel = cA.rel then
      if ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂) then
        sol.pCon cA (factorCon cA (fun i ↦ cB.tuple (hR ▸ i)))
      else 0
    else 0
  have hX : IsLeftStochastic X := by
    refine isLeftStochastic_iff.2 ⟨fun b a ↦ sol.pVar_nonneg _ _ _ _, fun a ↦ ?_⟩
    have h1 := sol.sa1 {a} (by simp) (by simp)
    rw [← h1]
    symm
    refine Finset.sum_bij (fun f _ ↦ f ⟨a, Finset.mem_singleton_self a⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ _ f₂ _ heq
      funext ⟨x, hx⟩
      have hx' : x = a := Finset.mem_singleton.1 hx
      subst hx'; exact heq
    · intro b _; exact ⟨fun _ ↦ b, Finset.mem_univ _, rfl⟩
    · intro f _
      dsimp only [X]; congr 1; funext ⟨x, hx⟩
      have hx' : x = a := Finset.mem_singleton.1 hx
      subst hx'; rfl
  have hY_nonneg : ∀ cB cA, 0 ≤ Y cB cA := by
    intro cB cA; dsimp only [Y]
    split_ifs
    · exact sol.pCon_nonneg _ _
    · exact le_rfl
    · exact le_rfl
  have hY_sum_filter : ∀ (cA : Constraint A) (P : (↥(constraintVars cA) → β) → Prop)
      [DecidablePred P],
      ∑ cB : Constraint B,
          (if hR : cB.rel = cA.rel then
            if ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂) then
              if P (factorCon cA (fun i ↦ cB.tuple (hR ▸ i))) then
                sol.pCon cA (factorCon cA (fun i ↦ cB.tuple (hR ▸ i)))
              else 0
            else 0
          else 0) =
        ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter P, sol.pCon cA g := by
    intro cA P _
    have hfilt : ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter P, sol.pCon cA g =
        ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
          (fun g ↦ P g ∧ (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel),
          sol.pCon cA g := by
      rw [← Finset.filter_filter]
      symm
      refine Finset.sum_filter_of_ne fun g _ hne ↦ ?_
      by_contra hnot; exact hne (sol.sa4 cA g hnot)
    rw [hfilt]
    rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
        ∃ hR : cB.rel = cA.rel,
          (∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → cB.tuple (hR ▸ i₁) = cB.tuple (hR ▸ i₂)) ∧
          P (factorCon cA (fun i ↦ cB.tuple (hR ▸ i))))]
    · symm
      refine Finset.sum_bij
        (fun g hg ↦ ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
          (Finset.mem_filter.1 hg).2.2⟩)
        ?_ ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨rfl, fun i₁ i₂ h ↦ by simp [h], ?_⟩⟩
        rw [factorCon_eq_of_comp cA (g := g) (fun _ ↦ rfl)]
        exact (Finset.mem_filter.1 hg).2.1
      · intro g₁ _ g₂ _ heq
        exact eq_of_constraint_mk_eq heq
      · intro cB hcB
        rcases (Finset.mem_filter.1 hcB).2 with ⟨hR, hker, hP⟩
        cases cB with | mk RB tB mB =>
        dsimp only at hR; subst hR
        dsimp only at hker hP
        let g := factorCon cA tB
        have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
          funext fun i ↦ factorCon_comp cA hker i
        refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP, hgc.symm ▸ mB⟩,
          Constraint.ext rfl (heq_of_eq hgc)⟩
      · intro g hg
        simp only [dite_true]
        have hker : ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
            g ⟨cA.tuple i₁, tuple_mem_constraintVars cA i₁⟩ =
            g ⟨cA.tuple i₂, tuple_mem_constraintVars cA i₂⟩ := fun _ _ h ↦ by simp [h]
        have hPg : P g := (Finset.mem_filter.1 hg).2.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hker),
          factorCon_eq_of_comp cA (g := g) (fun _ ↦ rfl),
          ite_eq_left_of_eq_true _ _ (eq_true hPg)]
    · intro cB _ hne
      split_ifs at hne with hR hker hP
      · exact ⟨hR, hker, hP⟩
      · exact (hne rfl).elim
      · exact (hne rfl).elim
      · exact (hne rfl).elim
  have hY : IsLeftStochastic Y := by
    refine isLeftStochastic_iff.2 ⟨hY_nonneg, fun cA ↦ ?_⟩
    have h1 := hY_sum_filter cA (fun _ ↦ True)
    simp only [ite_true, Finset.filter_true] at h1
    rw [sa1_sum_pCon sol cA] at h1
    exact h1
  refine ⟨X, Y, hX, hY, fun l hl b cA ↦ ?_⟩
  rw [sum_superset_incMatrix_mul Y l.rel l.pos b cA]
  by_cases hex : ∃ a : α, HasLabel A a cA l
  · rcases hex with ⟨a, ha_lab⟩
    have hlhs : (X * incMatrix A l) b cA = X b a := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [incMatrix_apply_of_hasLabel ha_lab, mul_one]
      · intro a' _ hne
        rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hne (hasLabel_unique_vertex hl h' ha_lab)),
          mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    rw [hlhs]
    rcases hasLabel_iff.1 ha_lab with ⟨hRc, hiff⟩
    rcases hl with ⟨i₀, hi₀⟩
    have hi₀_eq : cA.tuple (hRc.symm ▸ i₀) = a :=
      (hiff (hRc.symm ▸ i₀)).2 (by rw [cast_symm_cast]; exact hi₀)
    have ha_mem : a ∈ constraintVars cA := hi₀_eq ▸ tuple_mem_constraintVars cA (hRc.symm ▸ i₀)
    have hXba : X b a = ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
        (fun g ↦ g ⟨a, ha_mem⟩ = b), sol.pCon cA g := by
      dsimp only [X]
      rw [sol.sa3 cA {a} (by simp) (by simp) (Finset.singleton_subset_iff.2 ha_mem) (fun _ ↦ b)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hg; exact hg ⟨a, Finset.mem_singleton_self a⟩
      · intro hg u
        have hu : u.1 = a := Finset.mem_singleton.1 u.2
        have hu' : (⟨u.1, (Finset.singleton_subset_iff.2 ha_mem) u.2⟩ : ↥(constraintVars cA)) =
            ⟨a, ha_mem⟩ := Subtype.ext hu
        rw [hu']; exact hg
    rw [hXba, ← hY_sum_filter cA (fun g ↦ g ⟨a, ha_mem⟩ = b)]
    refine le_of_eq (Finset.sum_congr rfl fun cB _ ↦ ?_)
    dsimp only [Y]
    by_cases hRB : cB.rel = cA.rel
    · have hRBl : cB.rel = l.rel := hRB.trans hRc
      by_cases hker : ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
          cB.tuple (hRB ▸ i₁) = cB.tuple (hRB ▸ i₂)
      · have hcond : factorCon cA (fun i ↦ cB.tuple (hRB ▸ i)) ⟨a, ha_mem⟩ = b ↔
            ∃ hR' : cB.rel = l.rel, ∀ i : Fin (σ.arity cB.rel),
              (hR' ▸ i) ∈ l.pos → cB.tuple i = b := by
          have hval : factorCon cA (fun i ↦ cB.tuple (hRB ▸ i)) ⟨a, ha_mem⟩ =
              cB.tuple (hRB ▸ (hRc.symm ▸ i₀)) := by
            have heq : (⟨a, ha_mem⟩ : ↥(constraintVars cA)) =
                ⟨cA.tuple (hRc.symm ▸ i₀), tuple_mem_constraintVars cA _⟩ :=
              Subtype.ext hi₀_eq.symm
            rw [heq, factorCon_comp cA hker]
          rw [hval]
          constructor
          · intro hb
            refine ⟨hRBl, fun i hi ↦ ?_⟩
            have hci : cA.tuple (hRB.symm ▸ i) = a := (hiff (hRB.symm ▸ i)).2 (by
              cases cB; cases cA; cases l; dsimp only at hRB hRc; subst hRB; subst hRc; exact hi)
            have hsame := hker (hRB.symm ▸ i) (hRc.symm ▸ i₀) (hci.trans hi₀_eq.symm)
            rw [← hb]
            rwa [cast_symm_cast] at hsame
          · rintro ⟨hR', hall⟩
            exact hall (hRB ▸ (hRc.symm ▸ i₀)) (by
              cases cB; cases cA; cases l; dsimp only at hRB hRc; subst hRB; subst hRc; exact hi₀)
        rw [dite_eq_left hRB, dite_eq_left hRB, ite_eq_left_of_eq_true _ _ (eq_true hker),
          ite_eq_left_of_eq_true _ _ (eq_true hker)]
        by_cases hp : factorCon cA (fun i ↦ cB.tuple (hRB ▸ i)) ⟨a, ha_mem⟩ = b
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp),
            ite_eq_left_of_eq_true _ _ (eq_true (hcond.1 hp))]
        · have hnp : ¬∃ hR' : cB.rel = l.rel, ∀ i : Fin (σ.arity cB.rel),
              (hR' ▸ i) ∈ l.pos → cB.tuple i = b := fun h ↦ hp (hcond.2 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
            ite_eq_right_of_eq_false _ _ (eq_false hnp)]
      · rw [dite_eq_left hRB, dite_eq_left hRB, ite_eq_right_of_eq_false _ _ (eq_false hker),
          ite_eq_right_of_eq_false _ _ (eq_false hker), ite_self]
    · rw [dite_eq_right hRB, dite_eq_right hRB, ite_self]
  · have hlhs : (X * incMatrix A l) b cA = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hex ⟨a, h'⟩), mul_zero]
    rw [hlhs]
    refine Finset.sum_nonneg fun cB _ ↦ ?_
    by_cases hcond : ∃ hR : cB.rel = l.rel,
        ∀ i : Fin (σ.arity cB.rel), (hR ▸ i) ∈ l.pos → cB.tuple i = b
    · simp only [hcond, ite_true]; exact hY_nonneg cB cA
    · simp only [hcond, ite_false]; exact le_rfl

private theorem isSAFeasible_of_fracHomMatrixCond {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : FracHomMatrixCond A B) : IsSAFeasible 1 A B := by
  classical
  rcases h with ⟨X, Y, hX, hY, hineq⟩
  rcases isLeftStochastic_iff.1 hX with ⟨hX1, hX2⟩
  rcases isLeftStochastic_iff.1 hY with ⟨hY1, hY2⟩
  have hbound : ∀ (cA : Constraint A) (a : α) (ha : a ∈ constraintVars cA) (b : β),
      X b a ≤ ∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA a → cB.tuple i = b) (Classical.dec _) (Y cB cA) 0 := by
    intro cA a ha b
    have h1 := hineq ⟨cA.rel, posSet cA a⟩ (posSet_nonempty ha) b cA
    rw [sum_superset_incMatrix_mul Y cA.rel (posSet cA a) b cA] at h1
    have hlhs : (X * incMatrix A ⟨cA.rel, posSet cA a⟩) b cA = X b a := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [incMatrix_apply_of_hasLabel ((hasLabel_posSet_iff ha a).2 rfl), mul_one]
      · intro a' _ hne
        rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hne ((hasLabel_posSet_iff ha a').1 h')),
          mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    rwa [hlhs] at h1
  have hsum_cB_le : ∀ (cA : Constraint A) (a : α) (ha : a ∈ constraintVars cA)
      (cB : Constraint B),
      ∑ b : β, @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
          (hR ▸ i) ∈ posSet cA a → cB.tuple i = b) (Classical.dec _) (Y cB cA) 0 ≤ Y cB cA := by
    intro cA a ha cB
    rcases posSet_nonempty ha with ⟨i₀, hi₀⟩
    by_cases hR : cB.rel = cA.rel
    · let b₀ : β := cB.tuple (hR.symm ▸ i₀)
      rw [Finset.sum_eq_single b₀]
      · by_cases hc : ∃ hR' : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR' ▸ i) ∈ posSet cA a → cB.tuple i = b₀
        · simp only [hc, ite_true]; exact le_rfl
        · simp only [hc, ite_false]; exact hY1 cB cA
      · intro b _ hb
        refine ite_eq_right_of_eq_false _ _ (eq_false fun ⟨hR', hall⟩ ↦ hb ?_)
        have h1 := hall (hR'.symm ▸ i₀) (by rw [cast_symm_cast]; exact hi₀)
        exact h1.symm
      · intro hnot; exact (hnot (Finset.mem_univ b₀)).elim
    · have h0 : ∀ b : β, ¬∃ hR' : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
          (hR' ▸ i) ∈ posSet cA a → cB.tuple i = b := fun _ ⟨hR', _⟩ ↦ hR hR'
      simp only [h0, ite_false, Finset.sum_const_zero]
      exact hY1 cB cA
  have hsum_le : ∀ (cA : Constraint A) (a : α) (ha : a ∈ constraintVars cA),
      ∑ b : β, (∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA a → cB.tuple i = b) (Classical.dec _) (Y cB cA) 0) ≤ 1 := by
    intro cA a ha
    rw [Finset.sum_comm, ← hY2 cA]
    exact Finset.sum_le_sum fun cB _ ↦ hsum_cB_le cA a ha cB
  have hmarg_eq : ∀ (cA : Constraint A) (a : α) (ha : a ∈ constraintVars cA) (b : β),
      X b a = ∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA a → cB.tuple i = b) (Classical.dec _) (Y cB cA) 0 := by
    intro cA a ha b
    have htot : ∑ b' : β, X b' a = ∑ b' : β, ∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA a → cB.tuple i = b') (Classical.dec _) (Y cB cA) 0 := by
      have hge := Finset.sum_le_sum (s := Finset.univ) fun b' _ ↦ hbound cA a ha b'
      have hle := hsum_le cA a ha
      rw [hX2 a] at hge ⊢
      linarith
    have hdiff : ∑ b' : β, ((∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA a → cB.tuple i = b') (Classical.dec _) (Y cB cA) 0) -
        X b' a) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
      sub_nonneg.2 (hbound cA a ha b')).1 hdiff b (Finset.mem_univ b)
    linarith
  have hY_supp : ∀ (cA : Constraint A) (cB : Constraint B), Y cB cA ≠ 0 →
      ∃ hR : cB.rel = cA.rel,
        ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → cB.tuple (hR.symm ▸ i₁) = cB.tuple (hR.symm ▸ i₂) := by
    intro cA cB hne
    have hpos : 0 < Y cB cA := lt_of_le_of_ne (hY1 cB cA) hne.symm
    have hconst : ∀ (a : α) (ha : a ∈ constraintVars cA),
        ∃ (b : β) (hR : cB.rel = cA.rel),
          ∀ i : Fin (σ.arity cB.rel), (hR ▸ i) ∈ posSet cA a → cB.tuple i = b := by
      intro a ha
      by_contra hnone
      push Not at hnone
      have h0 : ∑ b : β, (@ite ℝ (∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
          (hR ▸ i) ∈ posSet cA a → cB.tuple i = b) (Classical.dec _) (Y cB cA) 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦
          ite_eq_right_of_eq_false _ _ (eq_false fun ⟨hR, hall⟩ ↦ ?_)
        obtain ⟨i, hi, hne'⟩ := hnone b hR
        exact hne' (hall i hi)
      have h1 : ∑ b : β, ∑ cB' : Constraint B,
          (@ite ℝ (∃ hR : cB'.rel = cA.rel, ∀ i : Fin (σ.arity cB'.rel),
              (hR ▸ i) ∈ posSet cA a → cB'.tuple i = b) (Classical.dec _) (Y cB' cA) 0) = 1 := by
        calc _ = ∑ b : β, X b a := Finset.sum_congr rfl fun b _ ↦ (hmarg_eq cA a ha b).symm
          _ = 1 := hX2 a
      rw [Finset.sum_comm] at h1
      have hlt : ∑ cB' : Constraint B, ∑ b : β,
          (@ite ℝ (∃ hR : cB'.rel = cA.rel, ∀ i : Fin (σ.arity cB'.rel),
              (hR ▸ i) ∈ posSet cA a → cB'.tuple i = b) (Classical.dec _) (Y cB' cA) 0) <
          ∑ cB' : Constraint B, Y cB' cA :=
        Finset.sum_lt_sum (fun cB' _ ↦ hsum_cB_le cA a ha cB')
          ⟨cB, Finset.mem_univ cB, by rw [h0]; exact hpos⟩
      rw [h1, hY2 cA] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨a₀, ha₀⟩ := constraintVars_nonempty cA
    obtain ⟨_, hR, _⟩ := hconst a₀ ha₀
    refine ⟨hR, fun i₁ i₂ h12 ↦ ?_⟩
    obtain ⟨b, hR', hall⟩ := hconst (cA.tuple i₁) (tuple_mem_constraintVars cA i₁)
    have h1 := hall (hR'.symm ▸ i₁)
      (by rw [cast_symm_cast]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    have h2 := hall (hR'.symm ▸ i₂)
      (by rw [cast_symm_cast]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h12.symm⟩)
    exact h1.trans h2.symm
  let pick : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ 1 → ↥V := fun V h1 _ ↦
    let hex : V.Nonempty := Finset.card_pos.1 (by omega)
    ⟨hex.choose, hex.choose_spec⟩
  have hpick_eq : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (h2 : V.card ≤ 1),
      ∀ a ∈ V, (pick V h1 h2).1 = a := fun V h1 h2 a ha ↦
    Finset.card_le_one.1 h2 (pick V h1 h2).1 (pick V h1 h2).2 a ha
  refine isSAFeasible_iff.2 ⟨{
    pVar := fun V h1 h2 f ↦ X (f (pick V h1 h2)) (pick V h1 h2).1
    pCon := fun cA g ↦
      if hmem : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel then
        Y ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩, hmem⟩ cA
      else 0
    pVar_nonneg := fun V h1 h2 f ↦ hX1 _ _
    pVar_le_one := fun V h1 h2 f ↦ isLeftStochastic_le_one hX _ _
    pCon_nonneg := fun cA g ↦ by
      split_ifs
      · exact hY1 _ _
      · exact le_rfl
    pCon_le_one := fun cA g ↦ by
      split_ifs
      · exact isLeftStochastic_le_one hY _ _
      · norm_num
    sa1 := fun V h1 h2 ↦ by
      let a := (pick V h1 h2).1
      rw [← hX2 a]
      refine Finset.sum_bij (fun f _ ↦ f (pick V h1 h2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ _ f₂ _ heq
        funext ⟨u, hu⟩
        have hu' : (⟨u, hu⟩ : ↥V) = pick V h1 h2 := Subtype.ext (hpick_eq V h1 h2 u hu).symm
        rw [hu', heq]
      · intro b _; exact ⟨fun _ ↦ b, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    sa2 := fun U V hU hV hUV f ↦ by
      have hUeq : U = V := Finset.eq_of_subset_of_card_le hUV (by omega)
      subst hUeq
      symm
      rw [Finset.sum_eq_single f]
      · intro g hg hne
        exfalso; apply hne
        funext u; exact (Finset.mem_filter.1 hg).2 u
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ f, fun _ ↦ rfl⟩)).elim
    sa3 := fun cA U hU1 hU2 hUc f ↦ by
      let x := pick U hU1 hU2
      have hx_mem : x.1 ∈ constraintVars cA := hUc x.2
      have hU_eq : ∀ u : ↥U, u = x := fun u ↦ Subtype.ext (hpick_eq U hU1 hU2 u.1 u.2).symm
      change X (f x) x.1 = _
      rw [hmarg_eq cA x.1 hx_mem (f x)]
      rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
        ∃ hR : cB.rel = cA.rel,
          (∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ →
            cB.tuple (hR.symm ▸ i₁) = cB.tuple (hR.symm ▸ i₂)) ∧
          ∀ i : Fin (σ.arity cB.rel), (hR ▸ i) ∈ posSet cA x.1 → cB.tuple i = f x)]
      · symm
        rw [← Finset.sum_filter_of_ne (p := fun g : ↥(constraintVars cA) → β ↦
          (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel)]
        · rw [Finset.filter_filter]
          refine Finset.sum_bij
            (fun g hg ↦ ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
              (Finset.mem_filter.1 hg).2.2⟩)
            ?_ ?_ ?_ ?_
          · intro g hg
            have hres := (Finset.mem_filter.1 hg).2.1
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨rfl, fun i₁ i₂ h ↦ by simp [h],
              fun i hi ↦ ?_⟩⟩
            have hci : cA.tuple i = x.1 := (Finset.mem_filter.1 hi).2
            have heq : (⟨cA.tuple i, tuple_mem_constraintVars cA i⟩ : ↥(constraintVars cA)) =
                ⟨x.1, hx_mem⟩ := Subtype.ext hci
            dsimp only
            rw [heq]; exact hres x
          · intro g₁ _ g₂ _ heq
            exact eq_of_constraint_mk_eq heq
          · intro cB hcB
            rcases (Finset.mem_filter.1 hcB).2 with ⟨hR, hker, hall⟩
            cases cB with | mk RB tB mB =>
            dsimp only at hR; subst hR
            dsimp only at hker hall
            let g := factorCon cA tB
            have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
              funext fun i ↦ factorCon_comp cA hker i
            refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u ↦ ?_, hgc.symm ▸ mB⟩,
              Constraint.ext rfl (heq_of_eq hgc)⟩
            rw [hU_eq u]
            rcases posSet_nonempty hx_mem with ⟨i₀, hi₀⟩
            have hci : cA.tuple i₀ = x.1 := (Finset.mem_filter.1 hi₀).2
            have heq : (⟨x.1, hUc x.2⟩ : ↥(constraintVars cA)) =
                ⟨cA.tuple i₀, tuple_mem_constraintVars cA i₀⟩ := Subtype.ext hci.symm
            change g ⟨x.1, hUc x.2⟩ = f x
            dsimp only [g]
            rw [heq, factorCon_comp cA hker i₀]
            exact hall i₀ hi₀
          · intro g hg
            have hmem := (Finset.mem_filter.1 hg).2.2
            have hres := (Finset.mem_filter.1 hg).2.1
            have hex : ∃ hR : cA.rel = cA.rel, ∀ i : Fin (σ.arity cA.rel),
                (hR ▸ i) ∈ posSet cA x.1 →
                g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩ = f x := by
              refine ⟨rfl, fun i hi ↦ ?_⟩
              have hci : cA.tuple i = x.1 := (Finset.mem_filter.1 hi).2
              have heq : (⟨cA.tuple i, tuple_mem_constraintVars cA i⟩ : ↥(constraintVars cA)) =
                  ⟨x.1, hx_mem⟩ := Subtype.ext hci
              rw [heq]; exact hres x
            rw [dite_eq_left hmem]
            exact (ite_eq_left_of_eq_true _ _ (eq_true hex)).symm
        · intro g _ hne
          by_contra hnot
          exact hne (dite_eq_right_iff.2 fun h ↦ (hnot h).elim)
      · intro cB _ hne
        by_cases hex : ∃ hR : cB.rel = cA.rel, ∀ i : Fin (σ.arity cB.rel),
            (hR ▸ i) ∈ posSet cA x.1 → cB.tuple i = f x
        · simp only [hex, ite_true] at hne
          rcases hex with ⟨hR, hall⟩
          rcases hY_supp cA cB hne with ⟨hR', hker⟩
          exact ⟨hR, hker, hall⟩
        · simp only [hex, ite_false] at hne
          exact (hne rfl).elim
    sa4 := fun cA g hbad ↦ dite_eq_right_iff.2 fun h ↦ (hbad h).elim
  }⟩

/-- Exact matrix equality condition (5) of Theorem 5 for loopless structures. -/
def FracHomLooplessMatrixCond {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsLeftStochastic X ∧ IsLeftStochastic Y ∧
    ∀ l : Label σ, l.pos.Nonempty → X * incMatrix A l = incMatrix B l * Y

private theorem fracHomLooplessMatrixCond_iff_isSAFeasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hA : IsLoopless A) (hB : IsLoopless B) :
    IsSAFeasible 1 A B ↔ FracHomLooplessMatrixCond A B := by
  constructor
  · intro hSA
    classical
    obtain ⟨sol⟩ := isSAFeasible_iff.1 hSA
    let X₀ : Matrix β α ℝ :=
      fun b a ↦ sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
    let Y₀ : Matrix (Constraint B) (Constraint A) ℝ := fun cB cA ↦
      if hR : cB.rel = cA.rel then
        sol.pCon cA (factorCon cA (fun i ↦ cB.tuple (hR ▸ i)))
      else 0
    have hX₀ : IsLeftStochastic X₀ := by
      refine isLeftStochastic_iff.2 ⟨fun b a ↦ sol.pVar_nonneg _ _ _ _, fun a ↦ ?_⟩
      have h1 := sol.sa1 {a} (by simp) (by simp)
      rw [← h1]; symm
      refine Finset.sum_bij (fun f _ ↦ f ⟨a, Finset.mem_singleton_self a⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ _ f₂ _ heq; funext ⟨u, hu⟩
        have hu' : u = a := Finset.mem_singleton.1 hu; subst hu'; exact heq
      · intro b _; exact ⟨fun _ ↦ b, Finset.mem_univ _, rfl⟩
      · intro f _; dsimp only [X₀]; congr 1; funext ⟨u, hu⟩
        have hu' : u = a := Finset.mem_singleton.1 hu; subst hu'; rfl
    have hY₀ : IsLeftStochastic Y₀ := by
      refine isLeftStochastic_iff.2 ⟨fun cB cA ↦ by
        dsimp only [Y₀]; split_ifs <;> [exact sol.pCon_nonneg _ _; exact le_rfl],
        fun cA ↦ ?_⟩
      rw [← sa1_sum_pCon sol cA]
      rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦ cB.rel = cA.rel)]
      · symm
        rw [← Finset.sum_filter_of_ne (p := fun g : ↥(constraintVars cA) → β ↦
          (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel)]
        · refine Finset.sum_bij
            (fun g hg ↦ ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
              (Finset.mem_filter.1 hg).2⟩)
            ?_ ?_ ?_ ?_
          · intro g _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          · intro g₁ _ g₂ _ heq
            exact eq_of_constraint_mk_eq heq
          · intro cB hcB
            have hR : cB.rel = cA.rel := (Finset.mem_filter.1 hcB).2
            cases cB with | mk RB tB mB =>
            dsimp only at hR; subst hR
            have hker : ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → tB i₁ = tB i₂ :=
              fun i₁ i₂ h ↦ congrArg tB (isLoopless_iff.1 hA cA.rel cA.tuple cA.mem h)
            let g := factorCon cA tB
            have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
              funext fun i ↦ factorCon_comp cA hker i
            exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgc.symm ▸ mB⟩,
              Constraint.ext rfl (heq_of_eq hgc)⟩
          · intro g _
            dsimp only [Y₀]
            simp only [dite_true, factorCon_eq_of_comp cA (g := g) (fun _ ↦ rfl)]
        · intro g _ hne
          by_contra hnot; exact hne (sol.sa4 cA g hnot)
      · intro cB _ hne; by_contra hR
        exact hne (dite_eq_right_iff.2 fun h ↦ (hR h).elim)
    refine ⟨X₀, Y₀, hX₀, hY₀, fun l hl ↦ ?_⟩
    ext b cA
    by_cases hcard : l.pos.card = 1
    · rcases Finset.card_eq_one.1 hcard with ⟨i₀, hi₀⟩
      by_cases hR : cA.rel = l.rel
      · have hA_inj := isLoopless_iff.1 hA cA.rel cA.tuple cA.mem
        let a₀ : α := cA.tuple (hR.symm ▸ i₀)
        have hA_lab : ∀ a : α, HasLabel A a cA l ↔ a = a₀ := by
          intro a; rw [hasLabel_iff]
          constructor
          · rintro ⟨hR', hiff⟩
            exact ((hiff (hR'.symm ▸ i₀)).2
              (by rw [cast_symm_cast, hi₀]; exact Finset.mem_singleton_self i₀)).symm
          · rintro rfl
            refine ⟨hR, fun i ↦ ?_⟩
            rw [hi₀, Finset.mem_singleton]
            constructor
            · intro h; have hi := hA_inj h; subst hi; exact cast_symm_cast hR i₀
            · intro h
              have hi : i = hR.symm ▸ i₀ := by rw [← h, cast_cast_symm]
              rw [hi]
        have hlhs : (X₀ * incMatrix A l) b cA = X₀ b a₀ := by
          rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
          · rw [incMatrix_apply_of_hasLabel ((hA_lab a₀).2 rfl), mul_one]
          · intro a _ hne
            rw [incMatrix_apply_of_not_hasLabel (fun h ↦ hne ((hA_lab a).1 h)), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ a₀)).elim
        rw [hlhs]
        have ha₀_mem : a₀ ∈ constraintVars cA := tuple_mem_constraintVars cA (hR.symm ▸ i₀)
        have hXba : X₀ b a₀ = ∑ g ∈ (Finset.univ : Finset (↥(constraintVars cA) → β)).filter
            (fun g ↦ g ⟨a₀, ha₀_mem⟩ = b), sol.pCon cA g := by
          dsimp only [X₀]
          rw [sol.sa3 cA {a₀} (by simp) (by simp)
            (Finset.singleton_subset_iff.2 ha₀_mem) (fun _ ↦ b)]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hg; exact hg ⟨a₀, Finset.mem_singleton_self a₀⟩
          · intro hg u
            have hu : u.1 = a₀ := Finset.mem_singleton.1 u.2
            have hu' : (⟨u.1, (Finset.singleton_subset_iff.2 ha₀_mem) u.2⟩ :
                ↥(constraintVars cA)) = ⟨a₀, ha₀_mem⟩ := Subtype.ext hu
            rw [hu']; exact hg
        rw [hXba, Matrix.mul_apply]
        symm
        rw [← Finset.sum_filter_of_ne (p := fun cB : Constraint B ↦
          ∃ hRB : cB.rel = cA.rel, cB.tuple (hRB.symm ▸ (hR.symm ▸ i₀)) = b)]
        · symm
          rw [← Finset.sum_filter_of_ne (p := fun g : ↥(constraintVars cA) → β ↦
            (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) ∈ B.rel cA.rel)]
          · rw [Finset.filter_filter]
            refine Finset.sum_bij
              (fun g hg ↦ ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
                (Finset.mem_filter.1 hg).2.2⟩)
              ?_ ?_ ?_ ?_
            · intro g hg
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨rfl, (Finset.mem_filter.1 hg).2.1⟩⟩
            · intro g₁ _ g₂ _ heq
              exact eq_of_constraint_mk_eq heq
            · intro cB hcB
              rcases (Finset.mem_filter.1 hcB).2 with ⟨hRB, htb⟩
              cases cB with | mk RB tB mB =>
              dsimp only at hRB; subst hRB
              dsimp only at htb
              have hker : ∀ i₁ i₂, cA.tuple i₁ = cA.tuple i₂ → tB i₁ = tB i₂ :=
                fun i₁ i₂ h ↦ congrArg tB (hA_inj h)
              let g := factorCon cA tB
              have hgc : (fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩) = tB :=
                funext fun i ↦ factorCon_comp cA hker i
              refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hgc.symm ▸ mB⟩,
                Constraint.ext rfl (heq_of_eq hgc)⟩
              exact (factorCon_comp cA hker (hR.symm ▸ i₀)).trans htb
            · intro g hg
              have hB_inj := isLoopless_iff.1 hB cA.rel _ (Finset.mem_filter.1 hg).2.2
              have hBlab : HasLabel B b
                  ⟨cA.rel, fun i ↦ g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩,
                    (Finset.mem_filter.1 hg).2.2⟩ l := by
                refine hasLabel_iff.2 ⟨hR, fun i ↦ ?_⟩
                rw [hi₀, Finset.mem_singleton]
                constructor
                · intro hgi
                  have heq_b : g ⟨cA.tuple i, tuple_mem_constraintVars cA i⟩ =
                      g ⟨cA.tuple (hR.symm ▸ i₀), tuple_mem_constraintVars cA _⟩ :=
                    hgi.trans (Finset.mem_filter.1 hg).2.1.symm
                  have hi := hB_inj heq_b
                  subst hi; exact cast_symm_cast hR i₀
                · intro hi
                  have h1 : i = hR.symm ▸ i₀ := by rw [← hi, cast_cast_symm]
                  rw [h1]; exact (Finset.mem_filter.1 hg).2.1
              rw [incMatrix_apply_of_hasLabel hBlab, one_mul]
              dsimp only [Y₀]
              simp only [dite_true, factorCon_eq_of_comp cA (g := g) (fun _ ↦ rfl)]
          · intro g _ hne; by_contra hnot; exact hne (sol.sa4 cA g hnot)
        · intro cB _ hne
          dsimp only [Y₀] at hne
          by_cases hRB : cB.rel = cA.rel
          · by_cases hlab : HasLabel B b cB l
            · rcases hasLabel_iff.1 hlab with ⟨hRBl, hiff⟩
              refine ⟨hRB, ?_⟩
              exact (hiff (hRB.symm ▸ (hR.symm ▸ i₀))).2 (by
                cases cB; cases cA; cases l; dsimp only at hRB hR; subst hRB; subst hR
                rw [hi₀]; exact Finset.mem_singleton_self i₀)
            · rw [incMatrix_apply_of_not_hasLabel hlab, zero_mul] at hne; exact (hne rfl).elim
          · simp only [hRB, dite_false, mul_zero] at hne; exact (hne rfl).elim
      · have hlhs : (X₀ * incMatrix A l) b cA = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [incMatrix_apply_of_not_hasLabel (fun h ↦ hR (hasLabel_iff.1 h).1), mul_zero]
        have hrhs : (incMatrix B l * Y₀) b cA = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun cB _ ↦ ?_
          by_cases hRB : cB.rel = cA.rel
          · rw [incMatrix_apply_of_not_hasLabel
              (fun h ↦ hR (hRB.symm.trans (hasLabel_iff.1 h).1)), zero_mul]
          · dsimp only [Y₀]; simp only [hRB, dite_false, mul_zero]
        rw [hlhs, hrhs]
    · have hpos : 0 < l.pos.card := Finset.card_pos.2 hl
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < l.pos.card)
      have hMA : incMatrix A l = 0 := by
        ext a c; rw [Matrix.zero_apply]
        refine incMatrix_apply_of_not_hasLabel fun hlab ↦ hne ?_
        rcases hasLabel_iff.1 hlab with ⟨hR, hiff⟩
        have h1 : c.tuple (hR.symm ▸ i₁) = a :=
          (hiff (hR.symm ▸ i₁)).2 (by rw [cast_symm_cast]; exact hi₁)
        have h2 : c.tuple (hR.symm ▸ i₂) = a :=
          (hiff (hR.symm ▸ i₂)).2 (by rw [cast_symm_cast]; exact hi₂)
        exact cast_inj hR (isLoopless_iff.1 hA c.rel c.tuple c.mem (h1.trans h2.symm))
      have hMB : incMatrix B l = 0 := by
        ext b' c; rw [Matrix.zero_apply]
        refine incMatrix_apply_of_not_hasLabel fun hlab ↦ hne ?_
        rcases hasLabel_iff.1 hlab with ⟨hR, hiff⟩
        have h1 : c.tuple (hR.symm ▸ i₁) = b' :=
          (hiff (hR.symm ▸ i₁)).2 (by rw [cast_symm_cast]; exact hi₁)
        have h2 : c.tuple (hR.symm ▸ i₂) = b' :=
          (hiff (hR.symm ▸ i₂)).2 (by rw [cast_symm_cast]; exact hi₂)
        exact cast_inj hR (isLoopless_iff.1 hB c.rel c.tuple c.mem (h1.trans h2.symm))
      rw [hMA, hMB, Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨X, Y, hX, hY, heq⟩
    refine isSAFeasible_of_fracHomMatrixCond ⟨X, Y, hX, hY, fun l hl b cA ↦ ?_⟩
    rw [heq l hl]
    exact Finset.single_le_sum
      (f := fun S' ↦ (incMatrix B ⟨l.rel, S'⟩ * Y) b cA)
      (fun S' _ ↦ Finset.sum_nonneg fun cB _ ↦
        mul_nonneg (incMatrix_nonneg B _ _ _) ((isLeftStochastic_iff.1 hY).1 _ _))
      (Finset.mem_filter.2 ⟨Finset.mem_univ l.pos, Finset.Subset.refl l.pos⟩)

/-! ### 3. Chain Closure: `(3) → (2)` -/

/-- Matrix condition `(2)` is preserved under pre-composition with a homomorphism `A → C`. -/
private theorem fracHomMatrixCond_of_hom_left {σ : RelSignature.{u}}
    {α : Type v} {γ : Type*} {β : Type w} [Fintype α] [Fintype γ] [Fintype β]
    {A : RelStructure σ α} {C : RelStructure σ γ} {B : RelStructure σ β}
    (hAC : IsHomomorphic A C) (hCB : FracHomMatrixCond C B) :
    FracHomMatrixCond A B := by
  classical
  obtain ⟨h⟩ := isHomomorphic_iff.1 hAC
  rcases hCB with ⟨X, Y, hX, hY, hineq⟩
  let mapC : Constraint A → Constraint C := fun cA ↦ ⟨cA.rel, h.toFun ∘ cA.tuple, h.map_rel cA.mem⟩
  let X' : Matrix γ α ℝ := fun c a ↦ if c = h.toFun a then 1 else 0
  let Y' : Matrix (Constraint C) (Constraint A) ℝ :=
    fun cC cA ↦ if cC = mapC cA then 1 else 0
  have hX' : IsLeftStochastic X' := by
    refine isLeftStochastic_iff.2 ⟨fun c a ↦ by dsimp only [X']; split_ifs <;> norm_num, fun a ↦ ?_⟩
    dsimp only [X']
    rw [Finset.sum_eq_single (h.toFun a)]
    · simp
    · intro c _ hc; exact ite_eq_right_iff.2 fun h' ↦ (hc h').elim
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hY' : IsLeftStochastic Y' := by
    refine isLeftStochastic_iff.2 ⟨fun cC cA ↦ by dsimp only [Y']; split_ifs <;> norm_num,
      fun cA ↦ ?_⟩
    dsimp only [Y']
    rw [Finset.sum_eq_single (mapC cA)]
    · simp
    · intro cC _ hcC; exact ite_eq_right_iff.2 fun h' ↦ (hcC h').elim
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨X * X', Y * Y', isLeftStochastic_mul hX hX', isLeftStochastic_mul hY hY',
    fun l hl b cA ↦ ?_⟩
  by_cases hex : ∃ a : α, HasLabel A a cA l
  · rcases hex with ⟨a, ha_lab⟩
    rcases hasLabel_iff.1 ha_lab with ⟨hRc, hiff⟩
    have hX'M : ∀ c : γ, (X' * incMatrix A l) c cA = if c = h.toFun a then 1 else 0 := by
      intro c
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [incMatrix_apply_of_hasLabel ha_lab, mul_one]
      · intro a' _ hne
        rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hne (hasLabel_unique_vertex hl h' ha_lab)),
          mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    have hlhs : ((X * X') * incMatrix A l) b cA = X b (h.toFun a) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hX'M]
      rw [Finset.sum_eq_single (h.toFun a)]
      · simp
      · intro c _ hc; simp [hc]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    let cC : Constraint C := mapC cA
    let S₁ : Finset (Fin (σ.arity l.rel)) :=
      Finset.univ.filter (fun j ↦ h.toFun (cA.tuple (hRc.symm ▸ j)) = h.toFun a)
    have hsub : l.pos ⊆ S₁ := by
      intro j hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩
      have haj : cA.tuple (hRc.symm ▸ j) = a :=
        (hiff (hRc.symm ▸ j)).2 (by rw [cast_symm_cast]; exact hj)
      rw [haj]
    have hS₁_ne : S₁.Nonempty := hl.mono hsub
    have hC_lab : HasLabel C (h.toFun a) cC ⟨l.rel, S₁⟩ := by
      refine hasLabel_iff.2 ⟨hRc, fun i ↦ ?_⟩
      simp only [cC, mapC, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, cast_cast_symm]
    have hXMC : (X * incMatrix C ⟨l.rel, S₁⟩) b cC = X b (h.toFun a) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (h.toFun a)]
      · rw [incMatrix_apply_of_hasLabel hC_lab, mul_one]
      · intro c _ hc
        rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hc (hasLabel_unique_vertex hS₁_ne h' hC_lab)),
          mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hMY' : ∀ S' : Finset (Fin (σ.arity l.rel)),
        (incMatrix B ⟨l.rel, S'⟩ * (Y * Y')) b cA = (incMatrix B ⟨l.rel, S'⟩ * Y) b cC := by
      intro S'
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single cC]
      · dsimp only [Y']; simp [cC]
      · intro cC' _ hne; dsimp only [Y']; simp [cC, hne]
      · intro hnot; exact (hnot (Finset.mem_univ cC)).elim
    rw [hlhs, ← hXMC]
    calc (X * incMatrix C ⟨l.rel, S₁⟩) b cC
        ≤ ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter (fun S' ↦ S₁ ⊆ S'),
            (incMatrix B ⟨l.rel, S'⟩ * Y) b cC := hineq ⟨l.rel, S₁⟩ hS₁_ne b cC
      _ ≤ ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter
            (fun S' ↦ l.pos ⊆ S'), (incMatrix B ⟨l.rel, S'⟩ * Y) b cC := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S' hS' ↦ ?_) (fun S' _ _ ↦ ?_)
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ S',
              hsub.trans (Finset.mem_filter.1 hS').2⟩
          · exact Finset.sum_nonneg fun cB _ ↦
              mul_nonneg (incMatrix_nonneg B _ _ _) ((isLeftStochastic_iff.1 hY).1 _ _)
      _ = ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter
            (fun S' ↦ l.pos ⊆ S'), (incMatrix B ⟨l.rel, S'⟩ * (Y * Y')) b cA :=
          Finset.sum_congr rfl fun S' _ ↦ (hMY' S').symm
  · have hlhs : ((X * X') * incMatrix A l) b cA = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [incMatrix_apply_of_not_hasLabel (fun h' ↦ hex ⟨a, h'⟩), mul_zero]
    rw [hlhs]
    refine Finset.sum_nonneg fun S' _ ↦ Finset.sum_nonneg fun cB _ ↦
      mul_nonneg (incMatrix_nonneg B _ _ _)
        ((isLeftStochastic_iff.1 (isLeftStochastic_mul hY hY')).1 _ _)

/-- Matrix condition `(2)` is preserved under pre-composition with `FracIso A C`. -/
private theorem fracHomMatrixCond_of_fracIso_left {σ : RelSignature.{u}}
    {α : Type v} {γ : Type*} {β : Type w} [Fintype α] [Fintype γ] [Fintype β]
    {A : RelStructure σ α} {C : RelStructure σ γ} {B : RelStructure σ β}
    (hAC : FracIso A C) (hCB : FracHomMatrixCond C B) :
    FracHomMatrixCond A B := by
  rcases fracIso_iff.1 hAC with ⟨X', Y', hX', hY', heq⟩
  rcases isDoublyStochastic_iff.1 hX' with ⟨hX'L, _⟩
  rcases isDoublyStochastic_iff.1 hY' with ⟨hY'L, _⟩
  rcases hCB with ⟨X, Y, hX, hY, hineq⟩
  refine ⟨X * X', Y * Y', isLeftStochastic_mul hX hX'L, isLeftStochastic_mul hY hY'L,
    fun l hl b cA ↦ ?_⟩
  calc ((X * X') * incMatrix A l) b cA
      = (X * (X' * incMatrix A l)) b cA := by rw [Matrix.mul_assoc]
    _ = (X * (incMatrix C l * Y')) b cA := by rw [(heq l).1]
    _ = ((X * incMatrix C l) * Y') b cA := by rw [Matrix.mul_assoc]
    _ = ∑ cC : Constraint C, (X * incMatrix C l) b cC * Y' cC cA := rfl
    _ ≤ ∑ cC : Constraint C,
          (∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter
            (fun S' ↦ l.pos ⊆ S'), (incMatrix B ⟨l.rel, S'⟩ * Y) b cC) * Y' cC cA := by
        refine Finset.sum_le_sum fun cC _ ↦
          mul_le_mul_of_nonneg_right (hineq l hl b cC) ((isLeftStochastic_iff.1 hY'L).1 cC cA)
    _ = ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (σ.arity l.rel)))).filter
          (fun S' ↦ l.pos ⊆ S'), (incMatrix B ⟨l.rel, S'⟩ * (Y * Y')) b cA := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ ↦ ?_
        rw [← Matrix.mul_assoc]; rfl

private theorem fracHomMatrixCond_refl {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) : FracHomMatrixCond A A := by
  classical
  refine ⟨(1 : Matrix α α ℝ), (1 : Matrix (Constraint A) (Constraint A) ℝ), ?_, ?_,
    fun l _ a cA ↦ ?_⟩
  · refine isLeftStochastic_iff.2
      ⟨fun a₁ a₂ ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num, fun a ↦ by
        simp [Matrix.one_apply]⟩
  · refine isLeftStochastic_iff.2
      ⟨fun c₁ c₂ ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num, fun c ↦ by
        simp [Matrix.one_apply]⟩
  · rw [Matrix.one_mul]
    have h1 : (incMatrix A l) a cA =
        (incMatrix A l * (1 : Matrix (Constraint A) (Constraint A) ℝ)) a cA := by
      rw [Matrix.mul_one]
    rw [h1]
    exact Finset.single_le_sum
      (f := fun S' ↦ (incMatrix A ⟨l.rel, S'⟩ * (1 : Matrix (Constraint A) (Constraint A) ℝ)) a cA)
      (fun S' _ ↦ by rw [Matrix.mul_one]; exact incMatrix_nonneg A _ _ _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ l.pos, Finset.Subset.refl l.pos⟩)

/-! ### 4. Theorem 5, Theorem 4, and Corollary 9 -/

/-- A finite sequence of structures `X₀, ..., Xₙ` from `A` to `B` (up to isomorphism at the
endpoints) in which each consecutive step is either a homomorphism or a fractional isomorphism. -/
def HasHomFracIsoChain {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (n : ℕ) (sz : Fin (n + 1) → ℕ) (X : ∀ i : Fin (n + 1), RelStructure σ (Fin (sz i))),
    Nonempty (RelIso A (X 0)) ∧
    Nonempty (RelIso (X ⟨n, Nat.lt_succ_self n⟩) B) ∧
    ∀ i : Fin n,
      IsHomomorphic (X i.castSucc) (X i.succ) ∨ FracIso (X i.castSucc) (X i.succ)

/-- A 3-step decomposition `A → X₁ ≡₁ X₂ → B` through finite relational structures. -/
def HasThreeStepFracHom {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (N₁ N₂ : ℕ) (X₁ : RelStructure σ (Fin N₁)) (X₂ : RelStructure σ (Fin N₂)),
    IsHomomorphic A X₁ ∧ FracIso X₁ X₂ ∧ IsHomomorphic X₂ B

/-- Characterization of `HasThreeStepFracHom`. -/
theorem hasThreeStepFracHom_iff {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} :
    HasThreeStepFracHom A B ↔
      ∃ (N₁ N₂ : ℕ) (X₁ : RelStructure σ (Fin N₁)) (X₂ : RelStructure σ (Fin N₂)),
        IsHomomorphic A X₁ ∧ FracIso X₁ X₂ ∧ IsHomomorphic X₂ B :=
  Iff.rfl

private theorem hasHomFracIsoChain_of_threeStep {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : HasThreeStepFracHom A B) : HasHomFracIsoChain A B := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rcases h with ⟨N₁, N₂, X₁, X₂, hAX₁, hX₁X₂, hX₂B⟩
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  let A' := A.reindex eA
  let B' := B.reindex eB
  let sz : Fin 4 → ℕ := ![Fintype.card α, N₁, N₂, Fintype.card β]
  let X : ∀ i : Fin 4, RelStructure σ (Fin (sz i))
    | ⟨0, _⟩ => A'
    | ⟨1, _⟩ => X₁
    | ⟨2, _⟩ => X₂
    | ⟨3, _⟩ => B'
  refine ⟨3, sz, X, ⟨A.reindexIso eA⟩, ⟨(B.reindexIso eB).symm⟩, fun i ↦ ?_⟩
  fin_cases i
  · exact Or.inl ((isHomomorphic_iff.2 ⟨(A.reindexIso eA).symm.toRelHom⟩).trans hAX₁)
  · exact Or.inr hX₁X₂
  · exact Or.inl (hX₂B.trans (isHomomorphic_iff.2 ⟨(B.reindexIso eB).toRelHom⟩))

private theorem fracHomMatrixCond_of_chain {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : HasHomFracIsoChain A B) : FracHomMatrixCond A B := by
  rcases h with ⟨n, sz, X, ⟨e₀⟩, ⟨eₙ⟩, hsteps⟩
  have hright : FracHomMatrixCond (X ⟨n, Nat.lt_succ_self n⟩) B :=
    fracHomMatrixCond_of_hom_left (isHomomorphic_iff.2 ⟨eₙ.toRelHom⟩)
      (fracHomMatrixCond_refl B)
  have hindB : ∀ (m : ℕ) (sz' : Fin (m + 1) → ℕ)
      (Y : ∀ i : Fin (m + 1), RelStructure σ (Fin (sz' i))),
      (∀ i : Fin m,
        IsHomomorphic (Y i.castSucc) (Y i.succ) ∨ FracIso (Y i.castSucc) (Y i.succ)) →
      FracHomMatrixCond (Y ⟨m, Nat.lt_succ_self m⟩) B →
      FracHomMatrixCond (Y 0) B := by
    intro m
    induction m with
    | zero => intro _ _ _ hB; exact hB
    | succ m ih =>
      intro sz' Y hst hB
      have htail := ih (fun i ↦ sz' i.succ) (fun i ↦ Y i.succ) (fun i ↦ hst i.succ) hB
      rcases hst 0 with hhom | hfi
      · exact fracHomMatrixCond_of_hom_left hhom htail
      · exact fracHomMatrixCond_of_fracIso_left hfi htail
  exact fracHomMatrixCond_of_hom_left (isHomomorphic_iff.2 ⟨e₀.toRelHom⟩)
    (hindB n sz X hsteps hright)

/-- **Theorem 5** (Butti–Dalmau, MFCS 2021): for finite relational structures `A` and `B` over a
finite relational signature `σ`, the following four conditions are equivalent:
1. `SA¹(A, B)` is feasible;
2. There exist left stochastic matrices `X, Y` satisfying the incidence matrix inequalities for all
   nonempty-position labels `l`;
3. There is a finite chain of homomorphisms and `≡₁`-steps from `A` to `B`;
4. There exist finite structures `X₁, X₂` with `A → X₁`, `X₁ ≡₁ X₂`, and `X₂ → B`. -/
theorem theorem_5 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : RelStructure σ α) (B : RelStructure σ β) :
    List.TFAE [
      IsSAFeasible 1 A B,
      FracHomMatrixCond A B,
      HasHomFracIsoChain A B,
      HasThreeStepFracHom A B
    ] := by
  classical
  tfae_have 1 → 2 := fracHomMatrixCond_of_isSAFeasible
  tfae_have 2 → 1 := isSAFeasible_of_fracHomMatrixCond
  tfae_have 4 → 3 := hasHomFracIsoChain_of_threeStep
  tfae_have 3 → 2 := fracHomMatrixCond_of_chain
  tfae_have 1 → 4 := by
    intro hSA
    obtain ⟨sol⟩ := exists_sa1IntSolution_of_isSAFeasible hSA
    obtain ⟨X₁, X₂, h1, hEq, h2⟩ := claims_6_7_8 sol
    have hFI : FracIso X₁ X₂ := fracIso_of_hasCommonEquitablePartition hEq
    let e := Fintype.equivFin (BlowUpCarrier α β sol.den)
    let X₁' := X₁.reindex e
    let X₂' := X₂.reindex e
    refine ⟨Fintype.card (BlowUpCarrier α β sol.den), Fintype.card (BlowUpCarrier α β sol.den),
      X₁', X₂',
      h1.trans (isHomomorphic_iff.2 ⟨(X₁.reindexIso e).toRelHom⟩),
      (FracIso.of_iso (X₁.reindexIso e).symm).trans (hFI.trans (FracIso.of_iso (X₂.reindexIso e))),
      (isHomomorphic_iff.2 ⟨(X₂.reindexIso e).symm.toRelHom⟩).trans h2⟩
  tfae_finish

/-- **Theorem 5 (loopless extension)** (Butti–Dalmau, MFCS 2021): when `A` and `B` are loopless,
condition `(5)` (exact matrix equality `X * M_A^l = M_B^l * Y` for all nonempty-position labels
`l`) is equivalent to all four conditions of `theorem_5`. -/
theorem theorem_5_loopless {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hA : IsLoopless A) (hB : IsLoopless B) :
    List.TFAE [
      IsSAFeasible 1 A B,
      FracHomMatrixCond A B,
      HasHomFracIsoChain A B,
      HasThreeStepFracHom A B,
      FracHomLooplessMatrixCond A B
    ] := by
  classical
  have h4 := theorem_5 A B
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := h4.out 3 4
  tfae_have 1 ↔ 5 := fracHomLooplessMatrixCond_iff_isSAFeasible hA hB
  tfae_finish

/-- **Theorem 4** (Butti–Dalmau, MFCS 2021): for every `k ≥ 1` and finite relational structures
`A` and `B`, feasibility of `SA^k(A, B)` is equivalent to the existence of a chain of homomorphisms
and `≡₁`-steps from `A_k^*` to `B_k^*`, and also to a 3-step decomposition
`A_k^* → X₁ ≡₁ X₂ → B_k^*`. -/
theorem theorem_4 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) (A : RelStructure σ α) (B : RelStructure σ β) :
    List.TFAE [
      IsSAFeasible k A B,
      HasHomFracIsoChain (starStructure A k) (starStructure B k),
      HasThreeStepFracHom (starStructure A k) (starStructure B k)
    ] := by
  classical
  have h5 := theorem_5 (starStructure A k) (starStructure B k)
  tfae_have 1 ↔ 2 := (lemma_1 hk A B).trans (h5.out 1 3)
  tfae_have 2 ↔ 3 := h5.out 3 4
  tfae_finish

/-- **Corollary 9** (Butti–Dalmau, MFCS 2021, corrected hypothesis `A ≡_k A'`): for `k ≥ 1`,
feasibility of `SA^k(A, B)` is invariant under `k`-th level fractional isomorphism `A ≡_k A'`. -/
theorem corollary_9 {σ : RelSignature.{u}}
    {α α' : Type v} {β : Type w}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) {A : RelStructure σ α} {A' : RelStructure σ α'}
    (B : RelStructure σ β) (hAA' : FracIsoK k A A') :
    IsSAFeasible k A B ↔ IsSAFeasible k A' B := by
  classical
  rw [lemma_1 hk A B, lemma_1 hk A' B]
  have h5A := (theorem_5 (starStructure A k) (starStructure B k)).out 1 2
  have h5A' := (theorem_5 (starStructure A' k) (starStructure B k)).out 1 2
  rw [h5A, h5A']
  exact ⟨fun h ↦ fracHomMatrixCond_of_fracIso_left (FracIso.symm (fracIsoK_iff.1 hAA')) h,
    fun h ↦ fracHomMatrixCond_of_fracIso_left (fracIsoK_iff.1 hAA') h⟩

/-! ### 5. Counterexamples Documenting Empty-Label Conditions and the Corollary 9 Typo -/

/-- A unary relational signature with a single relation symbol of arity 1. -/
abbrev unarySig : RelSignature.{0} where
  Rel := PUnit
  fintypeRel := inferInstance
  decEqRel := inferInstance
  arity _ := 1
  arity_pos _ := Nat.one_pos

/-- A unary structure on `Fin n` with relation `{0}` when `hasZero = true` and `0 < n`, and
empty relation otherwise. -/
def unaryStruct (n : ℕ) (hasZero : Bool) : RelStructure unarySig (Fin n) where
  rel _ := if h : hasZero ∧ 0 < n then {fun _ ↦ ⟨0, h.2⟩} else ∅

/-- Counterexample showing that the matrix inequality of Theorem 5 (2) fails when applied to the
empty-position label `l = (R, ∅)`: `A` has 3 vertices and constraint `R(0)`, `B` has 1 vertex and
constraint `R(0)`, so `A → B` (hence `SA¹(A, B)` is feasible), yet for all left-stochastic `X, Y`,
`(X * M_A^{(R, ∅)}) 0 cA = 2 > 1 = ∑_{S'} (M_B^{(R, S')} * Y) 0 cA`. -/
theorem counterexample_theorem_5_empty_label_part2 :
    let A := unaryStruct 3 true
    let B := unaryStruct 1 true
    IsSAFeasible 1 A B ∧
    ¬∃ (X : Matrix (Fin 1) (Fin 3) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
      IsLeftStochastic X ∧ IsLeftStochastic Y ∧
      ∀ l : Label unarySig, ∀ (b : Fin 1) (cA : Constraint A),
        (X * incMatrix A l) b cA ≤
          ∑ S' ∈ (Finset.univ : Finset (Finset (Fin (unarySig.arity l.rel)))).filter
            (fun S' ↦ l.pos ⊆ S'), (incMatrix B ⟨l.rel, S'⟩ * Y) b cA := by
  dsimp only
  let A := unaryStruct 3 true
  let B := unaryStruct 1 true
  have hhom : IsHomomorphic A B := isHomomorphic_iff.2 ⟨{
    toFun := fun _ ↦ 0
    map_rel := fun {R} {t} _ ↦ by
      cases R
      dsimp only [B, unaryStruct]
      rw [dite_eq_left (⟨rfl, Nat.zero_lt_one⟩ : (true : Bool) = true ∧ 0 < 1),
        Finset.mem_singleton]
      funext _; rfl
  }⟩
  have hSA : IsSAFeasible 1 A B :=
    ((theorem_5 A B).out 1 2).2 (fracHomMatrixCond_of_hom_left hhom (fracHomMatrixCond_refl B))
  refine ⟨hSA, ?_⟩
  rintro ⟨X, Y, hX, hY, hineq⟩
  let cA : Constraint A := ⟨PUnit.unit, fun _ ↦ 0, by simp [A, unaryStruct]⟩
  let l0 : Label unarySig := ⟨PUnit.unit, ∅⟩
  have h1 := hineq l0 0 cA
  have hX1 : ∀ a : Fin 3, X 0 a = 1 := fun a ↦ by
    have := (isLeftStochastic_iff.1 hX).2 a; simpa [Fin.sum_univ_one] using this
  have hM0 : ∀ a : Fin 3, incMatrix A l0 a cA = if a = 0 then 0 else 1 := by
    intro a
    have hiff : HasLabel A a cA l0 ↔ a ≠ 0 := by
      rw [hasLabel_iff]
      constructor
      · rintro ⟨_, h⟩
        have := (h (0 : Fin 1)).1
        intro ha; exact Finset.notMem_empty _ (this ha.symm)
      · intro hne
        refine ⟨rfl, fun i ↦ ?_⟩
        rw [Fin.eq_zero i]
        exact ⟨fun h ↦ (hne h.symm).elim, fun h ↦ (Finset.notMem_empty _ h).elim⟩
    by_cases ha : a = 0
    · subst ha; simp only [ite_true]
      exact incMatrix_apply_of_not_hasLabel (fun h ↦ hiff.1 h rfl)
    · simp only [ha, ite_false]
      exact incMatrix_apply_of_hasLabel (hiff.2 ha)
  have hlhs : (X * incMatrix A l0) 0 cA = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hX1, hM0, one_mul, ite_true, Fin.isValue]
    norm_num
  have hrhs : ∑ S' ∈ (Finset.univ : Finset (Finset (Fin 1))).filter (fun S' ↦ ∅ ⊆ S'),
      (incMatrix B ⟨PUnit.unit, S'⟩ * Y) 0 cA = 1 := by
    rw [sum_superset_incMatrix_mul Y PUnit.unit ∅ 0 cA]
    have hcongr : ∑ cB : Constraint B,
        @ite ℝ (∃ hR : cB.rel = PUnit.unit, ∀ i : Fin (unarySig.arity cB.rel),
          (hR ▸ i) ∈ (∅ : Finset (Fin (unarySig.arity PUnit.unit))) → cB.tuple i = 0)
          (Classical.dec _) (Y cB cA) 0 = ∑ cB : Constraint B, Y cB cA := by
      refine Finset.sum_congr rfl fun cB _ ↦ ?_
      exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
    rw [hcongr]
    exact (isLeftStochastic_iff.1 hY).2 cA
  rw [hlhs, hrhs] at h1
  linarith

/-- Counterexample showing that the loopless matrix equality of Theorem 5 (5) fails when applied
to the empty-position label `l = (R, ∅)`: `A` has 2 vertices and constraint `R(0)`, `B` has 1 vertex
and constraint `R(0)` (both loopless, `A → B`), yet `(X * M_A^{(R, ∅)}) 0 cA = 1 ≠ 0 =
(M_B^{(R, ∅)} * Y) 0 cA`. -/
theorem counterexample_theorem_5_empty_label_part5 :
    let A := unaryStruct 2 true
    let B := unaryStruct 1 true
    IsLoopless A ∧ IsLoopless B ∧ IsSAFeasible 1 A B ∧
    ¬∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
      IsLeftStochastic X ∧ IsLeftStochastic Y ∧
      ∀ l : Label unarySig, X * incMatrix A l = incMatrix B l * Y := by
  dsimp only
  let A := unaryStruct 2 true
  let B := unaryStruct 1 true
  have hA : IsLoopless A := isLoopless_iff.2 fun _ _ _ i₁ i₂ _ ↦ by
    rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
  have hB : IsLoopless B := isLoopless_iff.2 fun _ _ _ i₁ i₂ _ ↦ by
    rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
  have hhom : IsHomomorphic A B := isHomomorphic_iff.2 ⟨{
    toFun := fun _ ↦ 0
    map_rel := fun {R} {t} _ ↦ by
      cases R
      dsimp only [B, unaryStruct]
      rw [dite_eq_left (⟨rfl, Nat.zero_lt_one⟩ : (true : Bool) = true ∧ 0 < 1),
        Finset.mem_singleton]
      funext _; rfl
  }⟩
  have hSA : IsSAFeasible 1 A B :=
    ((theorem_5 A B).out 1 2).2 (fracHomMatrixCond_of_hom_left hhom (fracHomMatrixCond_refl B))
  refine ⟨hA, hB, hSA, ?_⟩
  rintro ⟨X, Y, hX, _, heq⟩
  let cA : Constraint A := ⟨PUnit.unit, fun _ ↦ 0, by simp [A, unaryStruct]⟩
  let l0 : Label unarySig := ⟨PUnit.unit, ∅⟩
  have h1 := congrFun (congrFun (heq l0) 0) cA
  have hX1 : ∀ a : Fin 2, X 0 a = 1 := fun a ↦ by
    have := (isLeftStochastic_iff.1 hX).2 a; simpa [Fin.sum_univ_one] using this
  have hMA : ∀ a : Fin 2, incMatrix A l0 a cA = if a = 0 then 0 else 1 := by
    intro a
    have hiff : HasLabel A a cA l0 ↔ a ≠ 0 := by
      rw [hasLabel_iff]
      constructor
      · rintro ⟨_, h⟩ ha; exact Finset.notMem_empty _ ((h (0 : Fin 1)).1 ha.symm)
      · intro hne; refine ⟨rfl, fun i ↦ ?_⟩; rw [Fin.eq_zero i]
        exact ⟨fun h ↦ (hne h.symm).elim, fun h ↦ (Finset.notMem_empty _ h).elim⟩
    by_cases ha : a = 0
    · subst ha; simp only [ite_true]
      exact incMatrix_apply_of_not_hasLabel (fun h ↦ hiff.1 h rfl)
    · simp only [ha, ite_false]
      exact incMatrix_apply_of_hasLabel (hiff.2 ha)
  have hlhs : (X * incMatrix A l0) 0 cA = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hX1, hMA, one_mul, ite_true, Fin.isValue]
    norm_num
  have hrhs : (incMatrix B l0 * Y) 0 cA = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun cB _ ↦ ?_
    have hno : ¬HasLabel B 0 cB l0 := by
      intro hlab
      rcases hasLabel_iff.1 hlab with ⟨_, hiff⟩
      have h0 : cB.tuple (0 : Fin 1) = 0 := Fin.eq_zero _
      exact Finset.notMem_empty _ ((hiff (0 : Fin 1)).1 h0)
    rw [incMatrix_apply_of_not_hasLabel hno, zero_mul]
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- Counterexample refuting the literal source wording of Corollary 9 (`A ≡_k B` instead of
`A ≡_k A'`): taking `A = B = ({0}, ∅)` and `A' = ({0}, {R(0)})` at `k = 1`, we have `A ≡₁ B` and
`SA¹(A, B)` is feasible, yet `SA¹(A', B)` is infeasible. -/
theorem counterexample_corollary_9_literal :
    let A := unaryStruct 1 false
    let A' := unaryStruct 1 true
    let B := unaryStruct 1 false
    FracIsoK 1 A B ∧ IsSAFeasible 1 A B ∧ ¬IsSAFeasible 1 A' B := by
  dsimp only
  let A := unaryStruct 1 false
  let A' := unaryStruct 1 true
  let B := unaryStruct 1 false
  refine ⟨FracIsoK.refl 1 A,
    ((theorem_5 A B).out 1 2).2 (fracHomMatrixCond_refl A), ?_⟩
  intro hSA
  obtain ⟨sol⟩ := isSAFeasible_iff.1 hSA
  let cA' : Constraint A' := ⟨PUnit.unit, fun _ ↦ 0, by simp [A', unaryStruct]⟩
  have h1 := sa1_sum_pCon sol cA'
  have h0 : ∑ g : ↥(constraintVars cA') → Fin 1, sol.pCon cA' g = 0 :=
    Finset.sum_eq_zero fun g _ ↦ sol.sa4 cA' g (by simp [unaryStruct])
  rw [h0] at h1
  norm_num at h1

end Papers.lipics_mfcs_2021_27
