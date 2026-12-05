module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı,
   and Peide Liu, "On the algebraic structures of the space of interval-valued intuitionistic
   fuzzy numbers", arXiv:2112.03026 (v1), https://arxiv.org/abs/2112.03026. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FinCases

/-!
# Lattice Completeness Characterizations and Compact Lexicographic Suprema

This module formalizes the lattice-theoretic preliminaries from Section 2.1 of Xinxing Wu,
Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu, *"On the algebraic structures of the space of
interval-valued intuitionistic fuzzy numbers"* (`arXiv:2112.03026v1`), together with a general
completeness principle for compact subsets of finite-dimensional Euclidean space under the
lexicographic order:

1. **Lattices, complete lattices, and complete chains**: connects Mathlib's `Lattice`,
   `BoundedOrder`, `CompleteLattice`, and `CompleteLinearOrder` to pairwise binary
   suprema/infima (`Order.isLUB_pair_sup`, `Order.isGLB_pair_inf`,
   `Order.latticeOfPairwiseBounds`) and defines `Order.IsCompleteLattice` and
   `Order.IsCompleteChain`.
2. **Birkhoff completeness criterion**: establishes the three-way equivalence between
   completeness of a bounded lattice, existence of infima for all nonempty subsets, and existence
   of suprema for all nonempty subsets (`Order.completeLattice_tfae`), together with
   `CompleteLattice` and `CompleteLinearOrder` constructors extending existing `Lattice` /
   `LinearOrder` and `BoundedOrder` instances (`Order.completeLatticeOfExistsIsLUB`,
   `Order.completeLatticeOfExistsIsGLB`, `Order.completeLinearOrderOfExistsIsLUB`).
3. **Compact lexicographic completeness**: proves that every nonempty compact subset of
   `Fin n → ℝ` has a lexicographic minimum (`Order.exists_isLeast_lex_of_isCompact`) and every
   nonempty subset of a compact set has a lexicographic least upper bound inside that compact set
   (`Order.exists_isLUB_lex_of_isCompact`), yielding completeness for continuous maps from
   compact spaces into `Fin n → ℝ` (`Order.exists_isLUB_of_continuous_lex`).

## Main declarations

* `Order.isLUB_pair_sup`, `Order.isGLB_pair_inf`, `Order.latticeOfPairwiseBounds`
* `Order.IsCompleteLattice`, `Order.IsCompleteChain`
* `Order.completeLattice_tfae`
* `Order.completeLatticeOfExistsIsLUB`, `Order.completeLatticeOfExistsIsGLB`,
  `Order.completeLinearOrderOfExistsIsLUB`
* `Order.exists_isLeast_lex_of_isCompact`, `Order.exists_isLUB_lex_of_isCompact`,
  `Order.exists_isLUB_of_continuous_lex`

## Source correspondence

* Section 2.1,  and :
  `Order.isLUB_pair_sup`, `Order.isGLB_pair_inf`, `Order.latticeOfPairwiseBounds`.
* Section 2.1, Definition 2.3: `Order.IsCompleteLattice`, `Order.IsCompleteChain`,
  `Order.isCompleteChain_of_completeLinearOrder`.
* Section 2.1, : `Order.completeLattice_tfae`,
  `Order.completeLatticeOfExistsIsLUB`, `Order.completeLatticeOfExistsIsGLB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Order

section LatticeDefs

/-- In any lattice, `a ⊔ b` is the least upper bound of `{a, b}`. -/
theorem isLUB_pair_sup {L : Type*} [SemilatticeSup L] (a b : L) :
    IsLUB ({a, b} : Set L) (a ⊔ b) := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hx with rfl | hx
    · exact le_sup_left
    · rw [Set.mem_singleton_iff.mp hx]
      exact le_sup_right
  · exact sup_le (hu (Set.mem_insert a {b})) (hu (Set.mem_insert_of_mem a rfl))

/-- In any lattice, `a ⊓ b` is the greatest lower bound of `{a, b}`. -/
theorem isGLB_pair_inf {L : Type*} [SemilatticeInf L] (a b : L) :
    IsGLB ({a, b} : Set L) (a ⊓ b) := by
  refine ⟨fun x hx ↦ ?_, fun l hl ↦ ?_⟩
  · rcases hx with rfl | hx
    · exact inf_le_left
    · rw [Set.mem_singleton_iff.mp hx]
      exact inf_le_right
  · exact le_inf (hl (Set.mem_insert a {b})) (hl (Set.mem_insert_of_mem a rfl))

/-- A partial order in which every pair `{a, b}` admits a least upper bound and a greatest lower
bound forms a `Lattice`. -/
@[instance_reducible]
noncomputable def latticeOfPairwiseBounds {L : Type*} [H : PartialOrder L]
    (hsup : ∀ a b : L, ∃ u : L, IsLUB ({a, b} : Set L) u)
    (hinf : ∀ a b : L, ∃ l : L, IsGLB ({a, b} : Set L) l) : Lattice L where
  __ := H
  sup a b := (hsup a b).choose
  le_sup_left a b := (hsup a b).choose_spec.1 (Set.mem_insert a {b})
  le_sup_right a b := (hsup a b).choose_spec.1 (Set.mem_insert_of_mem a rfl)
  sup_le a b c hac hbc := (hsup a b).choose_spec.2 fun x hx ↦ by
    rcases hx with rfl | hx
    · exact hac
    · exact Set.mem_singleton_iff.mp hx ▸ hbc
  inf a b := (hinf a b).choose
  inf_le_left a b := (hinf a b).choose_spec.1 (Set.mem_insert a {b})
  inf_le_right a b := (hinf a b).choose_spec.1 (Set.mem_insert_of_mem a rfl)
  le_inf a b c hab hac := (hinf b c).choose_spec.2 fun x hx ↦ by
    rcases hx with rfl | hx
    · exact hab
    · exact Set.mem_singleton_iff.mp hx ▸ hac

/-- A partial order is complete when every subset admits both a least upper bound and a greatest
lower bound. -/
def IsCompleteLattice (L : Type*) [PartialOrder L] : Prop :=
  ∀ A : Set L, (∃ u : L, IsLUB A u) ∧ (∃ l : L, IsGLB A l)

theorem isCompleteLattice_def {L : Type*} [PartialOrder L] :
    IsCompleteLattice L ↔ ∀ A : Set L, (∃ u : L, IsLUB A u) ∧ (∃ l : L, IsGLB A l) :=
  Iff.rfl

/-- A partial order is a complete chain when it is totally ordered and complete. -/
def IsCompleteChain (L : Type*) [PartialOrder L] : Prop :=
  Std.Total (· ≤ · : L → L → Prop) ∧ IsCompleteLattice L

theorem isCompleteChain_def {L : Type*} [PartialOrder L] :
    IsCompleteChain L ↔ Std.Total (· ≤ · : L → L → Prop) ∧ IsCompleteLattice L :=
  Iff.rfl

/-- Every `CompleteLinearOrder` satisfies `IsCompleteChain`. -/
theorem isCompleteChain_of_completeLinearOrder (L : Type*) [CompleteLinearOrder L] :
    IsCompleteChain L :=
  ⟨⟨le_total⟩, fun A ↦ ⟨⟨sSup A, isLUB_sSup A⟩, ⟨sInf A, isGLB_sInf A⟩⟩⟩

end LatticeDefs

section CompleteChar

/-- In a bounded lattice, completeness is equivalent to every nonempty subset having a greatest
lower bound, and also equivalent to every nonempty subset having a least upper bound. -/
theorem completeLattice_tfae {L : Type*} [Lattice L] [BoundedOrder L] :
    List.TFAE [
      IsCompleteLattice L,
      ∀ A : Set L, A.Nonempty → ∃ l : L, IsGLB A l,
      ∀ A : Set L, A.Nonempty → ∃ u : L, IsLUB A u
    ] := by
  tfae_have 1 → 2 := fun h A _ ↦ (h A).2
  tfae_have 2 → 3 := by
    intro hinf A _
    have hU : (upperBounds A).Nonempty := ⟨⊤, fun _ _ ↦ le_top⟩
    obtain ⟨u, hu⟩ := hinf (upperBounds A) hU
    exact ⟨u, isGLB_upperBounds.mp hu⟩
  tfae_have 3 → 1 := by
    intro hsup A
    constructor
    · by_cases hA : A.Nonempty
      · exact hsup A hA
      · rw [Set.not_nonempty_iff_eq_empty] at hA
        subst hA
        exact ⟨⊥, isLUB_empty_iff.mpr isBot_bot⟩
    · have hL : (lowerBounds A).Nonempty := ⟨⊥, fun _ _ ↦ bot_le⟩
      obtain ⟨l, hl⟩ := hsup (lowerBounds A) hL
      exact ⟨l, isLUB_lowerBounds.mp hl⟩
  tfae_finish

/-- Construct a `CompleteLattice` extending an existing `[Lattice L] [BoundedOrder L]` from the
existence of least upper bounds for nonempty subsets. -/
@[instance_reducible]
noncomputable def completeLatticeOfExistsIsLUB {L : Type*} [H1 : Lattice L] [H2 : BoundedOrder L]
    (hsup : ∀ A : Set L, A.Nonempty → ∃ u : L, IsLUB A u) : CompleteLattice L where
  __ := H1
  __ := H2
  sSup A := by
    classical
    exact if hA : A.Nonempty then (hsup A hA).choose else ⊥
  isLUB_sSup A := by
    classical
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      exact (hsup A hA).choose_spec
    · simp only [hA, ↓reduceDIte]
      rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact isLUB_empty_iff.mpr isBot_bot
  sInf A := by
    classical
    exact (hsup (lowerBounds A) ⟨⊥, fun _ _ ↦ bot_le⟩).choose
  isGLB_sInf A := by
    classical
    exact isLUB_lowerBounds.mp (hsup (lowerBounds A) ⟨⊥, fun _ _ ↦ bot_le⟩).choose_spec

/-- Construct a `CompleteLattice` extending an existing `[Lattice L] [BoundedOrder L]` from the
existence of greatest lower bounds for nonempty subsets. -/
@[instance_reducible]
noncomputable def completeLatticeOfExistsIsGLB {L : Type*} [H1 : Lattice L] [H2 : BoundedOrder L]
    (hinf : ∀ A : Set L, A.Nonempty → ∃ l : L, IsGLB A l) : CompleteLattice L :=
  completeLatticeOfExistsIsLUB (H1 := H1) (H2 := H2) fun A _ ↦ by
    obtain ⟨u, hu⟩ := hinf (upperBounds A) ⟨⊤, fun _ _ ↦ le_top⟩
    exact ⟨u, isGLB_upperBounds.mp hu⟩

/-- Construct a `CompleteLinearOrder` extending an existing `[LinearOrder L] [BoundedOrder L]`
from the existence of least upper bounds for nonempty subsets. -/
@[instance_reducible]
noncomputable def completeLinearOrderOfExistsIsLUB {L : Type*} [H1 : LinearOrder L]
    [H2 : BoundedOrder L] (hsup : ∀ A : Set L, A.Nonempty → ∃ u : L, IsLUB A u) :
    CompleteLinearOrder L where
  __ := completeLatticeOfExistsIsLUB (H1 := H1.toLattice) (H2 := H2) hsup
  __ := H1
  __ := LinearOrder.toBiheytingAlgebra L

end CompleteChar

section CompactLex

private abbrev consReal {n : ℕ} (x₀ : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) x₀ x

private lemma piLex_fin_cons_lt_iff {n : ℕ} {x₀ y₀ : ℝ} {x y : Fin n → ℝ} :
    toLex (consReal x₀ x) < toLex (consReal y₀ y) ↔
      x₀ < y₀ ∨ x₀ = y₀ ∧ toLex x < toLex y :=
  Fin.pi_lex_lt_cons_cons (α := fun _ ↦ ℝ) (fun {_} ↦ (· < ·))

private lemma piLex_fin_cons_le_iff {n : ℕ} {x₀ y₀ : ℝ} {x y : Fin n → ℝ} :
    toLex (consReal x₀ x) ≤ toLex (consReal y₀ y) ↔
      x₀ < y₀ ∨ x₀ = y₀ ∧ toLex x ≤ toLex y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  constructor
  · rintro (hlt | heq)
    · rcases piLex_fin_cons_lt_iff.mp hlt with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, Or.inl h2⟩
    · have hc : consReal x₀ x = consReal y₀ y := congrArg ofLex heq
      have h0 : x₀ = y₀ := by simpa [consReal] using congrFun hc 0
      have ht : x = y := by
        ext i
        simpa [consReal] using congrFun hc i.succ
      exact Or.inr ⟨h0, Or.inr (congrArg toLex ht)⟩
  · rintro (h | ⟨rfl, h | h⟩)
    · exact Or.inl (piLex_fin_cons_lt_iff.mpr (Or.inl h))
    · exact Or.inl (piLex_fin_cons_lt_iff.mpr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (congrArg (fun z ↦ toLex (consReal x₀ z)) (congrArg ofLex h))

private lemma isCompact_cons_preimage {n : ℕ} {K : Set (Fin (n + 1) → ℝ)}
    (hK : IsCompact K) (c : ℝ) :
    IsCompact {y : Fin n → ℝ | consReal c y ∈ K} := by
  have hclosed : IsClosed {x : Fin (n + 1) → ℝ | x 0 = c} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hKc : IsCompact (K ∩ {x : Fin (n + 1) → ℝ | x 0 = c}) := hK.inter_right hclosed
  have himg : Fin.tail '' (K ∩ {x : Fin (n + 1) → ℝ | x 0 = c}) =
      {y : Fin n → ℝ | consReal c y ∈ K} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩
      have hcons : consReal c (Fin.tail x) = x := by
        dsimp [consReal]
        rw [← hx0]
        exact Fin.cons_self_tail x
      simpa [Set.mem_ofPred_eq, hcons] using hxK
    · intro hy
      refine ⟨consReal c y, ⟨hy, rfl⟩, ?_⟩
      ext i
      simp [consReal]
  rw [← himg]
  exact hKc.image (continuous_pi fun i ↦ continuous_apply i.succ)

/-- Every nonempty compact subset of `Fin n → ℝ` has a minimum element in the lexicographic
order. -/
theorem exists_isLeast_lex_of_isCompact :
    ∀ {n : ℕ} {K : Set (Fin n → ℝ)}, IsCompact K → K.Nonempty →
      ∃ x ∈ K, ∀ y ∈ K, toLex x ≤ toLex y
  | 0, K, _, hKne => by
    obtain ⟨x, hx⟩ := hKne
    refine ⟨x, hx, fun y _ ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    rw [hxy]
  | n + 1, K, hK, hKne => by
    have hcont0 : Continuous (fun x : Fin (n + 1) → ℝ ↦ x 0) := continuous_apply 0
    have hK0 : IsCompact ((fun x : Fin (n + 1) → ℝ ↦ x 0) '' K) := hK.image hcont0
    obtain ⟨m₀, ⟨x₀, hx₀K, rfl⟩, hm₀⟩ := hK0.exists_isLeast (hKne.image _)
    let K' : Set (Fin n → ℝ) := {y : Fin n → ℝ | consReal (x₀ 0) y ∈ K}
    have hK'comp : IsCompact K' := isCompact_cons_preimage hK (x₀ 0)
    have hK'ne : K'.Nonempty := by
      refine ⟨Fin.tail x₀, ?_⟩
      change consReal (x₀ 0) (Fin.tail x₀) ∈ K
      dsimp [consReal]
      rw [Fin.cons_self_tail]
      exact hx₀K
    obtain ⟨y₀, hy₀K', hy₀min⟩ := exists_isLeast_lex_of_isCompact hK'comp hK'ne
    refine ⟨consReal (x₀ 0) y₀, hy₀K', fun z hzK ↦ ?_⟩
    have hzcons : z = consReal (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    rw [hzcons, piLex_fin_cons_le_iff]
    rcases lt_or_eq_of_le (hm₀ ⟨z, hzK, rfl⟩) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, hy₀min (Fin.tail z) ?_⟩
      change consReal (x₀ 0) (Fin.tail z) ∈ K
      dsimp [consReal]
      dsimp only at heq
      rw [heq, Fin.cons_self_tail]
      exact hzK

/-- Every nonempty subset `A` of a compact set `K ⊆ Fin n → ℝ` admits a least upper bound inside
`K` with respect to the lexicographic order. -/
theorem exists_isLUB_lex_of_isCompact :
    ∀ {n : ℕ} {K A : Set (Fin n → ℝ)}, IsCompact K → A ⊆ K → A.Nonempty →
      ∃ u ∈ K, (∀ a ∈ A, toLex a ≤ toLex u) ∧
        (∀ v ∈ K, (∀ a ∈ A, toLex a ≤ toLex v) → toLex u ≤ toLex v)
  | 0, K, _, _, hAK, hAne => by
    obtain ⟨a, ha⟩ := hAne
    refine ⟨a, hAK ha, fun x _ ↦ ?_, fun v _ _ ↦ ?_⟩
    · rw [Subsingleton.elim x a]
    · rw [Subsingleton.elim a v]
  | n + 1, K, A, hK, hAK, hAne => by
    have hcont0 : Continuous (fun x : Fin (n + 1) → ℝ ↦ x 0) := continuous_apply 0
    let pi0A : Set ℝ := (fun x : Fin (n + 1) → ℝ ↦ x 0) '' A
    let pi0K : Set ℝ := (fun x : Fin (n + 1) → ℝ ↦ x 0) '' K
    have hpi0Ane : pi0A.Nonempty := hAne.image _
    have hpi0Kcomp : IsCompact pi0K := hK.image hcont0
    have hpi0Abdd : BddAbove pi0A :=
      hpi0Kcomp.bddAbove.mono (Set.image_mono hAK)
    let s₀ : ℝ := sSup pi0A
    have hs₀lub : IsLUB pi0A s₀ := isLUB_csSup hpi0Ane hpi0Abdd
    have hs₀memK : s₀ ∈ pi0K := by
      have hs₀clos : s₀ ∈ closure pi0A := hs₀lub.mem_closure hpi0Ane
      have hclos_sub : closure pi0A ⊆ pi0K :=
        hpi0Kcomp.isClosed.closure_subset_iff.mpr (Set.image_mono hAK)
      exact hclos_sub hs₀clos
    let K' : Set (Fin n → ℝ) := {y : Fin n → ℝ | consReal s₀ y ∈ K}
    let A' : Set (Fin n → ℝ) := {y : Fin n → ℝ | consReal s₀ y ∈ A}
    have hK'comp : IsCompact K' := isCompact_cons_preimage hK s₀
    have hK'ne : K'.Nonempty := by
      rcases hs₀memK with ⟨x, hxK, hx0⟩
      refine ⟨Fin.tail x, ?_⟩
      change consReal s₀ (Fin.tail x) ∈ K
      dsimp [consReal]
      rw [← hx0, Fin.cons_self_tail]
      exact hxK
    have hA'K' : A' ⊆ K' := fun _ hy ↦ hAK hy
    by_cases hA'ne : A'.Nonempty
    · obtain ⟨y₀, hy₀K', hy₀ub, hy₀lub⟩ :=
        exists_isLUB_lex_of_isCompact hK'comp hA'K' hA'ne
      refine ⟨consReal s₀ y₀, hy₀K', fun a ha ↦ ?_, fun v hvK hvub ↦ ?_⟩
      · have hacons : a = consReal (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
        rw [hacons, piLex_fin_cons_le_iff]
        have ha0le : a 0 ≤ s₀ := hs₀lub.1 ⟨a, ha, rfl⟩
        rcases lt_or_eq_of_le ha0le with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, hy₀ub (Fin.tail a) ?_⟩
          change consReal s₀ (Fin.tail a) ∈ A
          dsimp [consReal]
          rw [← heq, Fin.cons_self_tail]
          exact ha
      · have hvcons : v = consReal (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        rw [hvcons, piLex_fin_cons_le_iff]
        obtain ⟨y₁, hy₁A'⟩ := hA'ne
        have hy₁le : toLex (consReal s₀ y₁) ≤ toLex v := hvub (consReal s₀ y₁) hy₁A'
        rw [hvcons, piLex_fin_cons_le_iff] at hy₁le
        rcases hy₁le with hlt | ⟨heq, _⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, hy₀lub (Fin.tail v) ?_ fun a' ha' ↦ ?_⟩
          · change consReal s₀ (Fin.tail v) ∈ K
            dsimp [consReal]
            rw [heq, Fin.cons_self_tail]
            exact hvK
          · have ha'le : toLex (consReal s₀ a') ≤ toLex v := hvub (consReal s₀ a') ha'
            rw [hvcons, piLex_fin_cons_le_iff] at ha'le
            rcases ha'le with hlt' | ⟨_, htail⟩
            · exact absurd heq hlt'.ne
            · exact htail
    · obtain ⟨y₀, hy₀K', hy₀min⟩ := exists_isLeast_lex_of_isCompact hK'comp hK'ne
      refine ⟨consReal s₀ y₀, hy₀K', fun a ha ↦ ?_, fun v hvK hvub ↦ ?_⟩
      · have hacons : a = consReal (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
        rw [hacons, piLex_fin_cons_le_iff]
        have ha0lt : a 0 < s₀ := by
          refine lt_of_le_of_ne (hs₀lub.1 ⟨a, ha, rfl⟩) fun h0eq ↦ hA'ne ⟨Fin.tail a, ?_⟩
          change consReal s₀ (Fin.tail a) ∈ A
          dsimp [consReal]
          rw [← h0eq, Fin.cons_self_tail]
          exact ha
        exact Or.inl ha0lt
      · have hvcons : v = consReal (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        rw [hvcons, piLex_fin_cons_le_iff]
        have hs₀le : s₀ ≤ v 0 := by
          refine hs₀lub.2 ?_
          rintro _ ⟨a, ha, rfl⟩
          have hale : toLex a ≤ toLex v := hvub a ha
          have hacons : a = consReal (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
          rw [hacons, hvcons, piLex_fin_cons_le_iff] at hale
          rcases hale with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        rcases lt_or_eq_of_le hs₀le with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, hy₀min (Fin.tail v) ?_⟩
          change consReal s₀ (Fin.tail v) ∈ K
          dsimp [consReal]
          rw [heq, Fin.cons_self_tail]
          exact hvK

/-- If `X` is a compact space and `f : X → Fin n → ℝ` is continuous, then every nonempty subset
`Ω ⊆ X` has a least upper bound with respect to the induced lexicographic preorder
`fun x y ↦ toLex (f x) ≤ toLex (f y)`. -/
theorem exists_isLUB_of_continuous_lex {X : Type*} {n : ℕ} [TopologicalSpace X]
    [CompactSpace X] (f : X → Fin n → ℝ) (hfcont : Continuous f)
    {Ω : Set X} (hΩ : Ω.Nonempty) :
    ∃ u : X, (∀ x ∈ Ω, toLex (f x) ≤ toLex (f u)) ∧
      ∀ v : X, (∀ x ∈ Ω, toLex (f x) ≤ toLex (f v)) → toLex (f u) ≤ toLex (f v) := by
  have hK : IsCompact (Set.range f) := isCompact_range hfcont
  have hsub : f '' Ω ⊆ Set.range f := Set.image_subset_range f Ω
  obtain ⟨uvec, ⟨u, rfl⟩, hu_ub, hu_lub⟩ :=
    exists_isLUB_lex_of_isCompact hK hsub (hΩ.image f)
  refine ⟨u, fun x hx ↦ hu_ub (f x) ⟨x, hx, rfl⟩, fun v hv ↦ ?_⟩
  exact hu_lub (f v) ⟨v, rfl⟩ fun y hy ↦ by
    rcases hy with ⟨x, hx, rfl⟩
    exact hv x hx

end CompactLex

end Order
