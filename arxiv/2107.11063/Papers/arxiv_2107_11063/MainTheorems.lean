module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhard Aichinger, Bernardo Rossi, "On the
   number of universal algebraic geometries", arXiv:2107.11063,
   https://arxiv.org/abs/2107.11063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Universal.Clone.AlgebraicGeometry
public import PaperLib.Algebra.Universal.Clone.Basic
public import PaperLib.Algebra.Universal.Clone.FinitelyRelated
public import Papers.arxiv_2107_11063.JanovMucnik
public import Papers.arxiv_2107_11063.MalcevClones
public import Papers.arxiv_2107_11063.ZModExpansions

import Mathlib.Data.Fintype.Card

/-!
# Main Cardinality Theorems for Universal Algebraic Geometries on Finite Sets

This module completes the formalization of Erhard Aichinger and Bernardo Rossi, *On the number of
universal algebraic geometries* (`arXiv:2107.11063`):

1. **One-point clone extension $\Phi(\mathcal{C})$**: given a clone $\mathcal{C}$ on $A$, we
   define `extendClone C : Clone (Option A)` consisting of all positive-arity operations on
   $A^\oplus = \mathrm{Option}\,A$ whose restriction to $A^n$ lies in $\mathcal{C}^{[n]}$, prove
   the algebraic-set characterization
   `B ∈ Alg (extendClone C) ↔ {x | some ∘ x ∈ B} ∈ Alg C` (`isAlgSet_extendClone_iff`), and
   deduce that `extendClone` preserves and reflects algebraic equivalence
   (`extendClone_algEquiv_iff`).
2. **Continuum-many algebraic geometries on finite sets of size $\ge 3$**
   (`card_algEquivQuot_eq_continuum`): combining `extendClone` with the Janov--Mučnik continuum
   family on `Fin 3` (`card_algEquivQuot_fin_three`) yields
   `Cardinal.mk (Clone.AlgEquivQuot A) = Cardinal.continuum` for every finite carrier `A` with
   `3 ≤ Fintype.card A`.
3. **Countably many algebraic geometries of constantive Mal'cev clones on finite sets of size
   $\ge 4$** (`card_constMalcevAlgEquivQuot_eq_aleph0`): combining the $\mathbb{Z}_4$ expanded-group
   family (`card_zModExpansionQuot_eq_aleph0`), Idziak's inductive lifting
   (`exists_seq_constMalcev_fin_add_four`), and Aichinger's finite-relatedness countability bound
   (`Clone.card_constantive_malcev_le_aleph0`) yields
   `Cardinal.mk (Clone.ConstMalcevAlgEquivQuot A) = Cardinal.aleph0` for every finite carrier `A`
   with `4 ≤ Fintype.card A`.

## Main declarations

- `extendClone`, `extendClone_def`, `mem_extendClone_ops_iff`
- `isAlgSet_extendClone_iff`, `extendClone_algEquiv_iff`,
  `card_algEquivQuot_le_card_algEquivQuot_option`
- `card_algEquivQuot_fin_add_three`, `card_algEquivQuot_eq_continuum`
- `exists_seq_constMalcev_fin_four`, `card_constMalcevAlgEquivQuot_eq_aleph0`
- `card_algEquivQuot_fin_five`, `card_constMalcevAlgEquivQuot_fin_six`

## Source correspondence

Formalized from
`On_The_Number_Of_Universal_Algebraic_Geometries.tex`
(`arXiv:2107.11063`):
- Section 5 (``), definition of $\Phi(\mathcal{C})$:
  `extendClone`, `extendClone_def`, `mem_extendClone_ops_iff`.
- Section 5 (``), Equation ``:
  `isAlgSet_extendClone_iff`, `extendClone_algEquiv_iff`,
  `card_algEquivQuot_le_card_algEquivQuot_option`.
- Section 1 & Section 5, Theorem ``:
  `card_algEquivQuot_fin_add_three`, `card_algEquivQuot_eq_continuum`.
- Section 1 & Section 4,
  Theorem ``:
  `exists_seq_constMalcev_fin_four`, `card_constMalcevAlgEquivQuot_eq_aleph0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11063

open PaperLib

universe u

section OnePointExtension

private lemma exists_some_of_forall_isSome {A : Type u} {n : ℕ} {x : Fin n → Option A}
    (hx : ∀ i, (x i).isSome) : ∃ y : Fin n → A, (fun i ↦ some (y i)) = x := by
  refine ⟨fun i ↦ (x i).get (hx i), funext fun i ↦ ?_⟩
  exact Option.some_get (hx i)

private lemma exists_eq_none_of_not_forall_isSome {A : Type u} {n : ℕ} {x : Fin n → Option A}
    (hx : ¬ ∀ i, (x i).isSome) : ∃ i, x i = none := by
  push Not at hx
  rcases hx with ⟨i, hi⟩
  exact ⟨i, Option.not_isSome_iff_eq_none.mp hi⟩

/-- The one-point clone extension $\Phi(\mathcal{C})$ on $A^\oplus = \mathrm{Option}\,A$,
consisting of all positive-arity operations $f : (\mathrm{Option}\,A)^n \to \mathrm{Option}\,A$
whose restriction to $A^n$ (via `some`) agrees with `some ∘ g` for some $g \in \mathcal{C}^{[n]}$.
-/
def extendClone {A : Type u} (C : Clone A) : Clone (Option A) where
  ops n :=
    {f : (Fin n → Option A) → Option A |
      0 < n ∧ ∃ g ∈ C.ops n, ∀ x : Fin n → A, f (fun i ↦ some (x i)) = some (g x)}
  ops_zero := by ext f; simp
  proj_mem {n} i := by
    refine ⟨Fin.pos i, fun x ↦ x i, C.proj_mem i, fun x ↦ rfl⟩
  comp_mem {n k f g} hf hg := by
    rcases hf with ⟨hn, gf, hgf, hfeq⟩
    have hk : 0 < k := (hg ⟨0, hn⟩).1
    choose gg hgg hgeq using fun i : Fin n ↦ (hg i).2
    refine ⟨hk, fun x ↦ gf (fun i ↦ gg i x), C.comp_mem hgf hgg, fun x ↦ ?_⟩
    have hcomp :
        (fun i ↦ g i (fun j ↦ some (x j))) = fun i ↦ some (gg i x) :=
      funext fun i ↦ hgeq i x
    dsimp only
    rw [hcomp, hfeq]

/-- Definitional unfolding of `(extendClone C).ops n`. -/
lemma extendClone_def {A : Type u} (C : Clone A) (n : ℕ) :
    (extendClone C).ops n =
      {f : (Fin n → Option A) → Option A |
        0 < n ∧ ∃ g ∈ C.ops n, ∀ x : Fin n → A, f (fun i ↦ some (x i)) = some (g x)} :=
  rfl

/-- Membership characterization for `(extendClone C).ops n`. -/
@[simp, grind =]
lemma mem_extendClone_ops_iff {A : Type u} {C : Clone A} {n : ℕ}
    {f : (Fin n → Option A) → Option A} :
    f ∈ (extendClone C).ops n ↔
      0 < n ∧ ∃ g ∈ C.ops n, ∀ x : Fin n → A, f (fun i ↦ some (x i)) = some (g x) :=
  Iff.rfl

/-- Algebraic sets of `extendClone C` on `Option A` are characterized by intersecting with `A^n`:
a subset $B \subseteq (\mathrm{Option}\,A)^n$ is algebraic with respect to $\Phi(\mathcal{C})$ if
and only if its trace $\{\vec{x} \in A^n \mid \mathrm{some} \circ \vec{x} \in B\}$ is algebraic
with respect to $\mathcal{C}$. -/
theorem isAlgSet_extendClone_iff {A : Type u} [Nontrivial A] (C : Clone A) (n : ℕ)
    (B : Set (Fin n → Option A)) :
    (extendClone C).IsAlgSet n B ↔ C.IsAlgSet n {x : Fin n → A | (fun i ↦ some (x i)) ∈ B} := by
  classical
  constructor
  · intro hB
    have hn : 0 < n := hB.pos
    rw [Clone.isAlgSet_iff_forall_notMem hn]
    intro b hb
    rcases (Clone.isAlgSet_iff_forall_notMem hn).mp hB (fun i ↦ some (b i)) hb with
      ⟨f₁, hf₁, f₂, hf₂, heqOn, hsep⟩
    rcases hf₁ with ⟨_, g₁, hg₁, hfeq₁⟩
    rcases hf₂ with ⟨_, g₂, hg₂, hfeq₂⟩
    refine ⟨g₁, hg₁, g₂, hg₂, ?_, ?_⟩
    · intro x hx
      have h := heqOn hx
      rw [hfeq₁ x, hfeq₂ x] at h
      exact Option.some.inj h
    · intro hgb
      apply hsep
      rw [hfeq₁ b, hfeq₂ b, hgb]
  · intro hBA
    have hn : 0 < n := hBA.pos
    rw [Clone.isAlgSet_iff_forall_notMem hn]
    intro a ha
    by_cases hsome : ∀ i, (a i).isSome
    · rcases exists_some_of_forall_isSome hsome with ⟨a₀, rfl⟩
      rcases (Clone.isAlgSet_iff_forall_notMem hn).mp hBA a₀ ha with
        ⟨g₁, hg₁, g₂, hg₂, heqOn, hsep⟩
      refine ⟨idziakExtendOp g₁, ⟨hn, g₁, hg₁, idziakExtendOp_some g₁⟩,
        idziakExtendOp g₂, ⟨hn, g₂, hg₂, idziakExtendOp_some g₂⟩, ?_, ?_⟩
      · intro x hx
        by_cases hxs : ∀ i, (x i).isSome
        · rcases exists_some_of_forall_isSome hxs with ⟨y, rfl⟩
          simp [heqOn hx]
        · rcases exists_eq_none_of_not_forall_isSome hxs with ⟨i, hi⟩
          rw [idziakExtendOp_eq_none_of_exists g₁ ⟨i, hi⟩,
            idziakExtendOp_eq_none_of_exists g₂ ⟨i, hi⟩]
      · simp [hsep]
    · rcases exists_pair_ne A with ⟨v₁, v₂, hv12⟩
      let i₀ : Fin n := ⟨0, hn⟩
      let f₁ : (Fin n → Option A) → Option A := fun x ↦
        if x = a then some v₁
        else if hx : ∀ i, (x i).isSome then some ((x i₀).get (hx i₀)) else none
      let f₂ : (Fin n → Option A) → Option A := fun x ↦
        if x = a then some v₂
        else if hx : ∀ i, (x i).isSome then some ((x i₀).get (hx i₀)) else none
      have hne_a : ∀ y : Fin n → A, (fun i ↦ some (y i)) ≠ a := fun y hy ↦
        hsome fun i ↦ by rw [← congrFun hy i]; rfl
      have hf₁_mem : f₁ ∈ (extendClone C).ops n := by
        refine ⟨hn, fun y ↦ y i₀, C.proj_mem i₀, fun y ↦ ?_⟩
        have h1 : (fun i ↦ some (y i)) ≠ a := hne_a y
        have h2 : ∀ i, (some (y i)).isSome := fun _ ↦ rfl
        simp [f₁, h1, h2]
      have hf₂_mem : f₂ ∈ (extendClone C).ops n := by
        refine ⟨hn, fun y ↦ y i₀, C.proj_mem i₀, fun y ↦ ?_⟩
        have h1 : (fun i ↦ some (y i)) ≠ a := hne_a y
        have h2 : ∀ i, (some (y i)).isSome := fun _ ↦ rfl
        simp [f₂, h1, h2]
      refine ⟨f₁, hf₁_mem, f₂, hf₂_mem, ?_, ?_⟩
      · intro x hx
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [f₁, f₂, hxa]
      · simp [f₁, f₂, hv12]

/-- On any nontrivial carrier `A`, the one-point extension `extendClone` preserves and reflects
algebraic equivalence: `(extendClone C).AlgEquiv (extendClone D) ↔ C.AlgEquiv D`. -/
theorem extendClone_algEquiv_iff {A : Type u} [Nontrivial A] (C D : Clone A) :
    (extendClone C).AlgEquiv (extendClone D) ↔ C.AlgEquiv D := by
  constructor
  · intro halg
    rw [Clone.algEquiv_iff] at halg ⊢
    intro n hn
    ext B₀
    let B : Set (Fin n → Option A) := {x | ∀ i, (x i).isSome} ∩
      {x | (fun i ↦ (x i).getD (Classical.arbitrary A)) ∈ B₀}
    have htrace : {y : Fin n → A | (fun i ↦ some (y i)) ∈ B} = B₀ := by
      ext y; simp [B]
    have h1 := isAlgSet_extendClone_iff C n B
    have h2 := isAlgSet_extendClone_iff D n B
    rw [htrace] at h1 h2
    have hsets := Set.ext_iff.mp (halg n hn) B
    simp only [Clone.mem_algSets_iff] at hsets
    exact h1.symm.trans (hsets.trans h2)
  · intro halg
    rw [Clone.algEquiv_iff] at halg ⊢
    intro n hn
    ext B
    simp only [Clone.mem_algSets_iff, isAlgSet_extendClone_iff]
    have hsets := Set.ext_iff.mp (halg n hn) {x : Fin n → A | (fun i ↦ some (x i)) ∈ B}
    simpa [Clone.mem_algSets_iff] using hsets

/-- Adjoining a single point (`Option A`) never decreases the number of algebraically inequivalent
clones on a nontrivial carrier `A`. -/
theorem card_algEquivQuot_le_card_algEquivQuot_option (A : Type u) [Nontrivial A] :
    Cardinal.mk (Clone.AlgEquivQuot A) ≤ Cardinal.mk (Clone.AlgEquivQuot (Option A)) := by
  let lift : Clone.AlgEquivQuot A → Clone.AlgEquivQuot (Option A) :=
    Quotient.lift (fun C ↦ Clone.algEquivQuotMk (extendClone C)) fun _ _ h ↦
      Clone.algEquivQuotMk_eq_iff.mpr ((extendClone_algEquiv_iff _ _).mpr h)
  have hinj : Function.Injective lift := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun C₁ C₂ h ↦ Quotient.sound ?_
    exact (extendClone_algEquiv_iff C₁ C₂).mp (Clone.algEquivQuotMk_eq_iff.mp h)
  exact Cardinal.mk_le_of_injective hinj

end OnePointExtension

section MainCardinalityTheorems

private def optionFinEquiv' (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

/-- For every $n \in \mathbb{N}$, there are continuum-many ($\mathfrak{c} = 2^{\aleph_0}$)
algebraically inequivalent clones on `Fin (n + 3)`. -/
theorem card_algEquivQuot_fin_add_three (n : ℕ) :
    Cardinal.mk (Clone.AlgEquivQuot (Fin (n + 3))) = Cardinal.continuum := by
  induction n with
  | zero => exact card_algEquivQuot_fin_three
  | succ n ih =>
    apply le_antisymm
    · exact (Cardinal.mk_le_of_surjective (Clone.surjective_algEquivQuotMk _)).trans
        (Clone.card_le_continuum _)
    · have hnt : Nontrivial (Fin (n + 3)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
      let e : Option (Fin (n + 3)) ≃ Fin (n + 1 + 3) :=
        (optionFinEquiv' (n + 3)).trans (finCongr (by omega))
      calc
        Cardinal.continuum = Cardinal.mk (Clone.AlgEquivQuot (Fin (n + 3))) := ih.symm
        _ ≤ Cardinal.mk (Clone.AlgEquivQuot (Option (Fin (n + 3)))) :=
          card_algEquivQuot_le_card_algEquivQuot_option (Fin (n + 3))
        _ = Cardinal.mk (Clone.AlgEquivQuot (Fin (n + 1 + 3))) :=
          Cardinal.mk_congr (Clone.algEquivQuotEquiv e)

/-- **Theorem 1.1** (``): on every finite carrier `A` with
$|A| \ge 3$, there are exactly $2^{\aleph_0}$ (`Cardinal.continuum`) algebraically inequivalent
clones. -/
theorem card_algEquivQuot_eq_continuum {A : Type u} [Fintype A] (hA : 3 ≤ Fintype.card A) :
    Cardinal.mk (Clone.AlgEquivQuot A) = Cardinal.continuum := by
  have hcard : Fintype.card A = (Fintype.card A - 3) + 3 := by omega
  let e : A ≃ Fin ((Fintype.card A - 3) + 3) := Fintype.equivFinOfCardEq hcard
  have hcongr := Cardinal.mk_congr
    (Equiv.ulift.{0, u}.trans ((Clone.algEquivQuotEquiv.{u, 0} e).trans Equiv.ulift.{u, 0}.symm))
  simp only [Cardinal.mk_uLift, card_algEquivQuot_fin_add_three,
    Cardinal.lift_continuum, Cardinal.lift_uzero] at hcongr
  exact hcongr

/-- Base sequence of pairwise algebraically inequivalent constantive Mal'cev clones on `Fin 4`,
obtained by transporting the expanded-group clones $\mathrm{Pol}(\mathbb{Z}_4; +, -, 0, f_{k+2})$
along a bijection $\mathbb{Z}_4 \simeq \mathrm{Fin}\,4$. -/
theorem exists_seq_constMalcev_fin_four :
    ∃ base : ℕ → Clone (Fin 4),
      (∀ k, (base k).IsConstantive) ∧ (∀ k, (base k).IsMalcev) ∧
        (∀ i j, i ≠ j → ¬ (base i).AlgEquiv (base j)) := by
  have hcard : Fintype.card (ZMod (1 * 2 ^ 2)) = 4 := by simp [ZMod.card]
  let e : ZMod (1 * 2 ^ 2) ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  refine ⟨fun k ↦ (zmodExpandedClone 1 2 (k + 2)).map e, ?_, ?_, ?_⟩
  · exact fun k ↦
      (Clone.isConstantive_map_iff e _).mpr (zmodExpandedClone_isConstantive 1 2 (k + 2))
  · exact fun k ↦ (Clone.isMalcev_map_iff e _).mpr
      (zmodExpandedClone_isMalcev Nat.one_pos (by decide) (k + 2))
  · intro i j hij halg
    have halg' : (zmodExpandedClone 1 2 (i + 2)).AlgEquiv (zmodExpandedClone 1 2 (j + 2)) :=
      (Clone.algEquiv_map_iff e _ _).mp halg
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact zmodExpandedClone_not_algEquiv Nat.prime_two Nat.one_pos (by omega) (by omega) halg'
    · exact hij rfl
    · exact zmodExpandedClone_not_algEquiv Nat.prime_two Nat.one_pos (by omega) (by omega)
        halg'.symm

/-- **Theorem 1.2** (``): on
every finite carrier `A` with $|A| \ge 4$, there are exactly $\aleph_0$ algebraically inequivalent
constantive Mal'cev clones. -/
theorem card_constMalcevAlgEquivQuot_eq_aleph0 {A : Type u} [Fintype A] (hA : 4 ≤ Fintype.card A) :
    Cardinal.mk (Clone.ConstMalcevAlgEquivQuot A) = Cardinal.aleph0 := by
  have hcard : Fintype.card A = (Fintype.card A - 4) + 4 := by omega
  let e : A ≃ Fin ((Fintype.card A - 4) + 4) := Fintype.equivFinOfCardEq hcard
  have hfin :
      Cardinal.mk (Clone.ConstMalcevAlgEquivQuot (Fin ((Fintype.card A - 4) + 4))) =
        Cardinal.aleph0 := by
    apply le_antisymm
    · exact (Cardinal.mk_le_of_surjective (Clone.surjective_constMalcevAlgEquivQuotMk _)).trans
        (Clone.card_constantive_malcev_le_aleph0 _)
    · rcases exists_seq_constMalcev_fin_four with ⟨base, hb_const, hb_mal, hb_neq⟩
      rcases exists_seq_constMalcev_fin_add_four base hb_const hb_mal hb_neq (Fintype.card A - 4)
        with ⟨seq, hs_const, hs_mal, hs_neq⟩
      let emb : ℕ → Clone.ConstMalcevAlgEquivQuot (Fin ((Fintype.card A - 4) + 4)) :=
        fun k ↦ Clone.constMalcevAlgEquivQuotMk ⟨seq k, hs_const k, hs_mal k⟩
      have hinj : Function.Injective emb := by
        intro i j hij
        by_contra hne
        exact hs_neq i j hne (Clone.constMalcevAlgEquivQuotMk_eq_iff.mp hij)
      calc
        Cardinal.aleph0 = Cardinal.mk ℕ := Cardinal.mk_nat.symm
        _ ≤ Cardinal.mk (Clone.ConstMalcevAlgEquivQuot (Fin ((Fintype.card A - 4) + 4))) :=
          Cardinal.mk_le_of_injective hinj
  have hcongr := Cardinal.mk_congr
    (Equiv.ulift.{0, u}.trans
      ((Clone.constMalcevAlgEquivQuotEquiv.{u, 0} e).trans Equiv.ulift.{u, 0}.symm))
  simp only [Cardinal.mk_uLift, hfin, Cardinal.lift_aleph0, Cardinal.lift_uzero] at hcongr
  exact hcongr

/-- Concrete intended-domain sanity check: on `Fin 5`, there are `𝔠` algebraically inequivalent
clones. -/
theorem card_algEquivQuot_fin_five :
    Cardinal.mk (Clone.AlgEquivQuot (Fin 5)) = Cardinal.continuum :=
  card_algEquivQuot_eq_continuum (by decide)

/-- Concrete intended-domain sanity check: on `Fin 6`, there are `ℵ₀` algebraically inequivalent
constantive Mal'cev clones. -/
theorem card_constMalcevAlgEquivQuot_fin_six :
    Cardinal.mk (Clone.ConstMalcevAlgEquivQuot (Fin 6)) = Cardinal.aleph0 :=
  card_constMalcevAlgEquivQuot_eq_aleph0 (by decide)

end MainCardinalityTheorems

end Papers.arxiv_2107_11063
