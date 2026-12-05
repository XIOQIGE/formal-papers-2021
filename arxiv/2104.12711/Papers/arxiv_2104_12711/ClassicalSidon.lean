module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson,
   "The Bose-Chowla argument for Sidon sets", arXiv:2104.12711,
   https://arxiv.org/abs/2104.12711 (DOI: https://doi.org/10.1016/j.jnt.2021.08.005).
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Classical Sidon Sets and Modular Representation Functions

This module formalizes Section 1 and the opening counting bound of Section 2 of Melvyn B.
Nathanson, *The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`), connecting the
orbit-space action of the symmetric group $S_h$ on $A^h$ to the classical representation functions
$r_{A,h}(w)$, $R_{A,h}(w)$, and $r^{(m)}_{A,h}(w)$, classical $B_h[g]$-sets
(`Set.IsAddSidonOfOrder`), modular Sidon sets of order $h$ modulo $m$, and the extremal function
$F_h(n)$. All declarations live in `namespace Papers.arxiv_2104_12711`.

## Main declarations

* `tuplePermAction`, `tuplePermSetoid`, `tuplePermOrbit`, `tuplePermAction_mul`,
  `tuplePermAction_one`, `tuplePermEquiv_iff`: the coordinate-permutation action of
  `Equiv.Perm (Fin h)` on `Fin h → α` and the orbit equivalence relation on `h`-tuples.
* `ncard_tuplePermOrbit_le_factorial`, `ncard_tuplePermOrbit_eq_factorial_iff`: each `S_h`-orbit
  has cardinality at most `h!`, with equality iff the tuple has pairwise distinct coordinates.
* `sum_tuplePermAction`, `orbitSum`: invariance of `∑ i, a i` under coordinate permutations and
  the induced map on orbits `Quotient (tuplePermSetoid α h)`.
* `hFoldSumset`, `hFoldSumset_eq_image_orbitSum`: the `h`-fold sumset $hA$.
* `unorderedRepCount`, `orderedRepCount`, `modUnorderedRepCount`: the unordered representation
  function $r_{A,h}(w)$, ordered representation function $R_{A,h}(w)$, and modular unordered
  representation function $r^{(m)}_{A,h}(w)$ via `Set.ncard`.
* `orderedRepCount_le_factorial_mul_unorderedRepCount`: $R_{A,h}(w) \le h! \cdot r_{A,h}(w)$ for
  every subset $A$.
* `isAddSidonOfOrder_iff_forall_unorderedRepCount_le`: equivalence of
  `Set.IsAddSidonOfOrder A h g` with $r_{A,h}(w) \le g$ for all $w$ on finite subsets $A$.
* `IsModAddSidonOfOrder`, `IsModAddSidonOfOrder.isAddSidonOfOrder`,
  `exists_isModAddSidonOfOrder_witness`: classical Sidon sets of order $h$ modulo $m$
  ($r^{(m)}_{A,h}(w) \le 1$), implication to `Set.IsAddSidonOfOrder A h 1`, and a non-degenerate
  witness.
* `maxSidonCard`, `maxSidonCard_mono`, `le_maxSidonCard_of_isAddSidonOfOrder`,
  `maxSidonCard_pow_le`, `limsup_maxSidonCard_div_rpow_lt_top`: the extremal size $F_h(n)$ of a
  classical Sidon set of order $h$ in $\{1, \dots, n\}$, its monotonicity, lower-bound criterion,
  counting upper bound, and $\limsup_{n\to\infty} F_h(n)/n^{1/h} < \infty$.

## Source correspondence

Corresponds to Section 1 and the opening of Section 2 of
`main.tex` inside `Papers.arxiv_2104_12711`:
* ``: `tuplePermAction`, `tuplePermSetoid`, `tuplePermOrbit`,
  `ncard_tuplePermOrbit_le_factorial`, `ncard_tuplePermOrbit_eq_factorial_iff`,
  `sum_tuplePermAction`, `orbitSum`, `hFoldSumset`.
* Section 1 representation functions & Sidon sets: `unorderedRepCount`, `orderedRepCount`,
  `orderedRepCount_le_factorial_mul_unorderedRepCount`,
  `isAddSidonOfOrder_iff_forall_unorderedRepCount_le`, `modUnorderedRepCount`,
  `IsModAddSidonOfOrder`, `IsModAddSidonOfOrder.isAddSidonOfOrder`,
  `exists_isModAddSidonOfOrder_witness`.
* Section 2 opening ($F_h(n)$ and $\limsup_{n\to\infty} F_h(n) / n^{1/h} < \infty$):
  `maxSidonCard`, `maxSidonCard_mono`, `le_maxSidonCard_of_isAddSidonOfOrder`,
  `maxSidonCard_pow_le`, `limsup_maxSidonCard_div_rpow_lt_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12711

open Finset Filter
open scoped Pointwise Topology

/-! ### Permutation Action of $S_h$ on $h$-Tuples -/

section TupleAction

variable {α : Type*} {h : ℕ}

/-- Coordinate-permutation action of `σ : Equiv.Perm (Fin h)` on `h`-tuples `a : Fin h → α`,
defined by `(tuplePermAction σ a) i = a (σ i)`. -/
def tuplePermAction (σ : Equiv.Perm (Fin h)) (a : Fin h → α) : Fin h → α :=
  fun i ↦ a (σ i)

/-- Definitional unfolding of `tuplePermAction`. -/
theorem tuplePermAction_def (σ : Equiv.Perm (Fin h)) (a : Fin h → α) :
    tuplePermAction σ a = fun i ↦ a (σ i) := by
  funext i; rw [tuplePermAction]

/-- Evaluation of `tuplePermAction` at coordinate `i`. -/
@[simp, grind =]
theorem tuplePermAction_apply (σ : Equiv.Perm (Fin h)) (a : Fin h → α) (i : Fin h) :
    tuplePermAction σ a i = a (σ i) := by
  rw [tuplePermAction]

/-- The identity permutation acts trivially on `h`-tuples. -/
@[simp]
theorem tuplePermAction_one (a : Fin h → α) :
    tuplePermAction (1 : Equiv.Perm (Fin h)) a = a := by
  ext i; simp

/-- Composition law for coordinate permutations (right action written on the left). -/
@[simp]
theorem tuplePermAction_mul (σ τ : Equiv.Perm (Fin h)) (a : Fin h → α) :
    tuplePermAction σ (tuplePermAction τ a) = tuplePermAction (τ * σ) a := by
  ext i; simp

/-- Two `h`-tuples lie in the same `S_h`-orbit if one is obtained from the other by a coordinate
permutation. -/
def tuplePermEquiv (a b : Fin h → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin h), b = tuplePermAction σ a

/-- Unfolding of `tuplePermEquiv`. -/
@[simp, grind =]
theorem tuplePermEquiv_iff {a b : Fin h → α} :
    tuplePermEquiv a b ↔ ∃ σ : Equiv.Perm (Fin h), b = tuplePermAction σ a :=
  Iff.rfl

/-- `tuplePermEquiv` is an equivalence relation on `Fin h → α`. -/
theorem tuplePermEquiv_equivalence (α : Type*) (h : ℕ) :
    Equivalence (tuplePermEquiv (α := α) (h := h)) where
  refl a := ⟨1, by simp⟩
  symm := by
    rintro a b ⟨σ, rfl⟩
    refine ⟨σ⁻¹, ?_⟩
    ext i
    simp
  trans := by
    rintro a b c ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨σ * τ, by simp⟩

/-- The setoid on `Fin h → α` defined by the `S_h`-orbit equivalence relation. -/
@[expose] def tuplePermSetoid (α : Type*) (h : ℕ) : Setoid (Fin h → α) where
  r := tuplePermEquiv
  iseqv := tuplePermEquiv_equivalence α h

/-- The `S_h`-orbit of an `h`-tuple `a : Fin h → α`. -/
def tuplePermOrbit (a : Fin h → α) : Set (Fin h → α) :=
  {b | tuplePermEquiv a b}

/-- Definitional unfolding of `tuplePermOrbit`. -/
theorem tuplePermOrbit_def (a : Fin h → α) :
    tuplePermOrbit a = {b | tuplePermEquiv a b} := by
  rw [tuplePermOrbit]

/-- Membership in the `S_h`-orbit of `a`. -/
@[simp, grind =]
theorem mem_tuplePermOrbit_iff {a b : Fin h → α} :
    b ∈ tuplePermOrbit a ↔ ∃ σ : Equiv.Perm (Fin h), b = tuplePermAction σ a :=
  Iff.rfl

/-- Every `S_h`-orbit of an `h`-tuple is finite. -/
theorem finite_tuplePermOrbit (a : Fin h → α) : (tuplePermOrbit a).Finite := by
  have hsub : tuplePermOrbit a ⊆ Set.range (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a) := by
    rintro b ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Every `S_h`-orbit of an `h`-tuple has cardinality at most `h!`. -/
theorem ncard_tuplePermOrbit_le_factorial (a : Fin h → α) :
    (tuplePermOrbit a).ncard ≤ h.factorial := by
  classical
  have hrange : tuplePermOrbit a =
      Set.range (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a) := by
    ext b
    simp [Set.mem_range, eq_comm]
  rw [hrange, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  calc
    (Finset.univ.image (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a)).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin h))).card := Finset.card_image_le
    _ = h.factorial := by simp [Fintype.card_perm]

/-- The `S_h`-orbit of an `h`-tuple has cardinality equal to `h!` if and only if its coordinates
are pairwise distinct. -/
theorem ncard_tuplePermOrbit_eq_factorial_iff (a : Fin h → α) :
    (tuplePermOrbit a).ncard = h.factorial ↔ Function.Injective a := by
  classical
  have hrange : tuplePermOrbit a =
      Set.range (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a) := by
    ext b
    simp [Set.mem_range, eq_comm]
  rw [hrange]
  have hcard : Fintype.card (Equiv.Perm (Fin h)) = h.factorial := by simp [Fintype.card_perm]
  have hfin : (Set.range (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a)).ncard =
      (Finset.univ.image (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hfin, ← hcard]
  constructor
  · intro heq i j hij
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a) := by
      have hcard' : (Finset.univ.image (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a)).card =
          (Finset.univ : Finset (Equiv.Perm (Fin h))).card := by simpa using heq
      have hbi : Set.InjOn (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a)
          (Finset.univ : Finset (Equiv.Perm (Fin h))) :=
        Finset.injOn_of_card_image_eq hcard'
      intro σ τ hστ
      exact hbi (Finset.mem_coe.mpr (Finset.mem_univ σ))
        (Finset.mem_coe.mpr (Finset.mem_univ τ)) hστ
    have hswap : tuplePermAction (Equiv.swap i j) a = tuplePermAction 1 a := by
      ext k
      simp only [tuplePermAction_apply, Equiv.Perm.coe_one, id_eq]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have h1 : Equiv.swap i j = (1 : Equiv.Perm (Fin h)) := hinj hswap
    have h2 := Equiv.Perm.congr_fun h1 i
    simpa using h2.symm
  · intro ha
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin h) ↦ tuplePermAction σ a) := by
      intro σ τ hστ
      ext i
      exact congrArg Fin.val (ha (congrFun hστ i))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Conversion of an `h`-tuple `a : Fin h → α` to an unordered `h`-multiset in `Sym α h`. -/
def tupleToSym (a : Fin h → α) : Sym α h :=
  ⟨↑(List.ofFn a), by simp⟩

/-- Definitional unfolding of `tupleToSym`. -/
theorem tupleToSym_def (a : Fin h → α) :
    tupleToSym a = ⟨↑(List.ofFn a), by simp⟩ := by
  rw [tupleToSym]

/-- If two lists of equal length `h` are permutations of each other, there is a permutation of
`Fin h` taking one indexing function to the other. -/
private lemma exists_perm_of_list_perm {a b : Fin h → α}
    (hperm : List.Perm (List.ofFn a) (List.ofFn b)) :
    ∃ σ : Equiv.Perm (Fin h), b = tuplePermAction σ a := by
  classical
  have hcount : ∀ x : α,
      (Finset.univ.filter fun i : Fin h ↦ a i = x).card =
        (Finset.univ.filter fun i : Fin h ↦ b i = x).card := fun x ↦ by
    simpa only [List.count_ofFn, beq_iff_eq] using List.perm_iff_count.mp hperm x
  have hbij : ∀ x : α,
      Nonempty ({i : Fin h // b i = x} ≃ {i : Fin h // a i = x}) := fun x ↦ by
    apply Fintype.card_eq.mp
    simp only [Fintype.card_subtype]
    exact (hcount x).symm
  let e : ∀ x : α, {i : Fin h // b i = x} ≃ {i : Fin h // a i = x} :=
    fun x ↦ Classical.choice (hbij x)
  have hstepL : ∀ (x y : α) (hyx : y = x) (u : {k : Fin h // a k = y}),
      ((e y).symm u).1 = ((e x).symm ⟨u.1, u.2.trans hyx⟩).1 := by
    rintro x _ rfl u; rfl
  have hstepR : ∀ (x y : α) (hyx : y = x) (u : {k : Fin h // b k = y}),
      (e y u).1 = (e x ⟨u.1, u.2.trans hyx⟩).1 := by
    rintro x _ rfl u; rfl
  let σ : Equiv.Perm (Fin h) :=
    { toFun := fun i ↦ (e (b i) ⟨i, rfl⟩).1
      invFun := fun j ↦ ((e (a j)).symm ⟨j, rfl⟩).1
      left_inv := fun i ↦ by
        dsimp only
        rw [hstepL (b i) (a (e (b i) ⟨i, rfl⟩).1) (e (b i) ⟨i, rfl⟩).2
          ⟨(e (b i) ⟨i, rfl⟩).1, rfl⟩]
        exact congrArg Subtype.val ((e (b i)).symm_apply_apply ⟨i, rfl⟩)
      right_inv := fun j ↦ by
        dsimp only
        rw [hstepR (a j) (b ((e (a j)).symm ⟨j, rfl⟩).1) ((e (a j)).symm ⟨j, rfl⟩).2
          ⟨((e (a j)).symm ⟨j, rfl⟩).1, rfl⟩]
        exact congrArg Subtype.val ((e (a j)).apply_symm_apply ⟨j, rfl⟩) }
  exact ⟨σ, funext fun i ↦ (e (b i) ⟨i, rfl⟩).2.symm⟩

/-- Two `h`-tuples lie in the same `S_h`-orbit if and only if they have the same unordered
`h`-multiset in `Sym α h`. -/
theorem tuplePermEquiv_iff_tupleToSym_eq {a b : Fin h → α} :
    tuplePermEquiv a b ↔ tupleToSym a = tupleToSym b := by
  constructor
  · rintro ⟨σ, rfl⟩
    apply Subtype.ext
    change (List.ofFn a : Multiset α) = (List.ofFn (fun i ↦ a (σ i)) : Multiset α)
    exact (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ a)).symm
  · intro heq
    exact exists_perm_of_list_perm (Multiset.coe_eq_coe.mp (congrArg Subtype.val heq))

/-- Canonical equivalence between the orbit quotient `Quotient (tuplePermSetoid α h)` and the
symmetric power `Sym α h`. -/
noncomputable def tuplePermQuotientEquivSym (α : Type*) (h : ℕ) :
    Quotient (tuplePermSetoid α h) ≃ Sym α h :=
  Equiv.ofBijective
    (Quotient.lift (tupleToSym (α := α) (h := h)) fun _ _ hab ↦
      tuplePermEquiv_iff_tupleToSym_eq.mp hab)
    ⟨by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h a =>
        induction q₂ using Quotient.inductionOn with
        | h b =>
          exact Quotient.sound (tuplePermEquiv_iff_tupleToSym_eq.mpr hq),
     by
      intro m
      let l : List α := Quotient.out (m : Multiset α)
      have hl : (l : Multiset α) = (m : Multiset α) := Quotient.out_eq _
      have hlen : l.length = h := by simpa using congrArg Multiset.card hl
      refine ⟨Quotient.mk (tuplePermSetoid α h)
        (fun i : Fin h ↦ l.get ⟨i.1, hlen.symm ▸ i.2⟩), ?_⟩
      apply Subtype.ext
      change (List.ofFn (fun i : Fin h ↦ l.get ⟨i.1, hlen.symm ▸ i.2⟩) : Multiset α) =
        (m : Multiset α)
      rw [← hl]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp⟩

/-- Evaluation of `tuplePermQuotientEquivSym` on a quotient class. -/
@[simp]
theorem tuplePermQuotientEquivSym_mk (a : Fin h → α) :
    tuplePermQuotientEquivSym α h (Quotient.mk (tuplePermSetoid α h) a) = tupleToSym a := by
  rw [tuplePermQuotientEquivSym]
  rfl

end TupleAction

/-! ### Sum Invariance, $h$-Fold Sumset, and Classical Representation Functions -/

section AdditiveCommMonoid

variable {α : Type*} [AddCommMonoid α] {h : ℕ}

/-- Coordinate permutations preserve the sum of coordinates in an additive commutative monoid. -/
theorem sum_tuplePermAction (σ : Equiv.Perm (Fin h)) (a : Fin h → α) :
    ∑ i, tuplePermAction σ a i = ∑ i, a i :=
  Equiv.sum_comp σ a

/-- The sum of coordinates descends to a well-defined function on `S_h`-orbits. -/
def orbitSum : Quotient (tuplePermSetoid α h) → α :=
  Quotient.lift (fun a : Fin h → α ↦ ∑ i, a i) fun a b ⟨σ, hσ⟩ ↦ by
    subst hσ
    exact (sum_tuplePermAction σ a).symm

/-- Evaluation of `orbitSum` on an orbit class. -/
@[simp]
theorem orbitSum_mk (a : Fin h → α) :
    orbitSum (Quotient.mk (tuplePermSetoid α h) a) = ∑ i, a i := by
  rw [orbitSum]
  rfl

/-- Compatibility of `orbitSum` with the multiset sum under `tupleToSym`. -/
@[simp]
theorem tupleToSym_coe_sum (a : Fin h → α) :
    ((tupleToSym a : Sym α h) : Multiset α).sum = ∑ i, a i := by
  change ((List.ofFn a : Multiset α)).sum = ∑ i, a i
  rw [Multiset.sum_coe, List.sum_ofFn]

/-- The `h`-fold sumset $hA = \{a_1 + \cdots + a_h : a_i \in A\}$. -/
def hFoldSumset (A : Set α) (h : ℕ) : Set α :=
  {w | ∃ a : Fin h → α, (∀ i, a i ∈ A) ∧ ∑ i, a i = w}

/-- Definitional unfolding of `hFoldSumset`. -/
theorem hFoldSumset_def (A : Set α) (h : ℕ) :
    hFoldSumset A h = {w | ∃ a : Fin h → α, (∀ i, a i ∈ A) ∧ ∑ i, a i = w} := by
  rw [hFoldSumset]

/-- Membership characterization for `hFoldSumset`. -/
@[simp, grind =]
theorem mem_hFoldSumset_iff {A : Set α} {h : ℕ} {w : α} :
    w ∈ hFoldSumset A h ↔ ∃ a : Fin h → α, (∀ i, a i ∈ A) ∧ ∑ i, a i = w :=
  Iff.rfl

/-- The `h`-fold sumset equals the image of `A`-supported `S_h`-orbits under `orbitSum`. -/
theorem hFoldSumset_eq_image_orbitSum (A : Set α) (h : ℕ) :
    hFoldSumset A h =
      orbitSum '' {q : Quotient (tuplePermSetoid α h) |
        ∀ x ∈ tuplePermQuotientEquivSym α h q, x ∈ A} := by
  ext w
  simp only [mem_hFoldSumset_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Quotient.mk (tuplePermSetoid α h) a, ?_, rfl⟩
    intro x hx
    rw [tuplePermQuotientEquivSym_mk] at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [tupleToSym] using hx)
    exact ha i
  · rintro ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with
    | h a =>
      refine ⟨a, fun i ↦ hq (a i) ?_, rfl⟩
      rw [tuplePermQuotientEquivSym_mk]
      change a i ∈ (List.ofFn a : Multiset α)
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The unordered representation function $r_{A,h}(w)$: the number of unordered `h`-multisets
(equivalently `S_h`-orbits) with entries in `A` whose sum equals `w`. -/
noncomputable def unorderedRepCount (A : Set α) (h : ℕ) (w : α) : ℕ :=
  {m : Sym α h | (∀ x ∈ m, x ∈ A) ∧ (m : Multiset α).sum = w}.ncard

/-- Definitional unfolding of `unorderedRepCount`. -/
theorem unorderedRepCount_def (A : Set α) (h : ℕ) (w : α) :
    unorderedRepCount A h w =
      {m : Sym α h | (∀ x ∈ m, x ∈ A) ∧ (m : Multiset α).sum = w}.ncard := by
  rw [unorderedRepCount]

/-- The ordered representation function $R_{A,h}(w)$: the number of ordered `h`-tuples
$(a_1, \dots, a_h) \in A^h$ whose sum equals `w`. -/
noncomputable def orderedRepCount (A : Set α) (h : ℕ) (w : α) : ℕ :=
  {a : Fin h → α | (∀ i, a i ∈ A) ∧ ∑ i, a i = w}.ncard

/-- Definitional unfolding of `orderedRepCount`. -/
theorem orderedRepCount_def (A : Set α) (h : ℕ) (w : α) :
    orderedRepCount A h w =
      {a : Fin h → α | (∀ i, a i ∈ A) ∧ ∑ i, a i = w}.ncard := by
  rw [orderedRepCount]

/-- On a finite set `A : Finset α`, `orderedRepCount` coincides with `Finset.addRepCount`. -/
theorem orderedRepCount_coe_finset [DecidableEq α] (A : Finset α) (h : ℕ) (w : α) :
    orderedRepCount (A : Set α) h w = Finset.addRepCount h A w := by
  rw [orderedRepCount_def, Finset.addRepCount_def, ← Set.ncard_coe_finset]
  congr 1; ext a; simp [Fintype.mem_piFinset]

/-- For every subset `A` of an additive commutative monoid,
$R_{A,h}(w) \le h! \cdot r_{A,h}(w)$. -/
theorem orderedRepCount_le_factorial_mul_unorderedRepCount (A : Set α) (h : ℕ) (w : α) :
    orderedRepCount A h w ≤ h.factorial * unorderedRepCount A h w := by
  classical
  rw [orderedRepCount_def, unorderedRepCount_def]
  set S : Set (Fin h → α) := {a : Fin h → α | (∀ i, a i ∈ A) ∧ ∑ i, a i = w}
  set U : Set (Sym α h) := {m : Sym α h | (∀ x ∈ m, x ∈ A) ∧ (m : Multiset α).sum = w}
  have hmaps : ∀ a ∈ S, tupleToSym a ∈ U := fun a ha ↦
    ⟨fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [tupleToSym] using hx)
      exact ha.1 i, by rw [tupleToSym_coe_sum, ha.2]⟩
  have hsurj : ∀ m : Sym α h, ∃ a : Fin h → α, tupleToSym a = m := fun m ↦ by
    obtain ⟨q, hq⟩ := (tuplePermQuotientEquivSym α h).surjective m
    induction q using Quotient.inductionOn with
    | h a => exact ⟨a, hq⟩
  by_cases hU : U.Finite
  · have hS : S.Finite := by
      have hsub : S ⊆ ⋃ m ∈ U, {a : Fin h → α | tupleToSym a = m} :=
        fun a ha ↦ Set.mem_biUnion (hmaps a ha) rfl
      refine (hU.biUnion fun m _ ↦ ?_).subset hsub
      obtain ⟨a₀, rfl⟩ := hsurj m
      exact (finite_tuplePermOrbit a₀).subset fun a ha ↦
        tuplePermEquiv_iff_tupleToSym_eq.mpr ha.symm
    rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card U hU, mul_comm]
    set Sf : Finset (Fin h → α) := hS.toFinset
    set Uf : Finset (Sym α h) := hU.toFinset
    have hmaps' : ∀ a ∈ Sf, tupleToSym a ∈ Uf := fun a ha ↦
      hU.mem_toFinset.mpr (hmaps a (hS.mem_toFinset.mp ha))
    calc
      #Sf = ∑ m ∈ Uf, #{a ∈ Sf | tupleToSym a = m} := by
            rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr hmaps']
      _ ≤ ∑ _m ∈ Uf, h.factorial := Finset.sum_le_sum fun m _ ↦ by
        obtain ⟨a₀, rfl⟩ := hsurj m
        have hsub : ((Sf.filter fun a ↦ tupleToSym a = tupleToSym a₀) : Set (Fin h → α)) ⊆
            tuplePermOrbit a₀ := fun a ha ↦
          tuplePermEquiv_iff_tupleToSym_eq.mpr (Finset.mem_filter.mp ha).2.symm
        calc
          #(Sf.filter fun a ↦ tupleToSym a = tupleToSym a₀)
              = ((Sf.filter fun a ↦ tupleToSym a = tupleToSym a₀) : Set (Fin h → α)).ncard :=
                (Set.ncard_coe_finset _).symm
          _ ≤ (tuplePermOrbit a₀).ncard := Set.ncard_le_ncard hsub (finite_tuplePermOrbit a₀)
          _ ≤ h.factorial := ncard_tuplePermOrbit_le_factorial a₀
      _ = Uf.card * h.factorial := by simp
  · have hSinf : S.Infinite := fun hS ↦ hU <| (hS.image tupleToSym).subset fun m hm ↦ by
      obtain ⟨a, rfl⟩ := hsurj m
      refine ⟨a, ⟨fun i ↦ hm.1 (a i) ?_, by rw [← tupleToSym_coe_sum, hm.2]⟩, rfl⟩
      change a i ∈ (List.ofFn a : Multiset α)
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [hSinf.ncard]
    exact Nat.zero_le _

/-- For a finite subset `A`, `Set.IsAddSidonOfOrder A h g` is equivalent to $r_{A,h}(w) \le g$
for all $w$. -/
theorem isAddSidonOfOrder_iff_forall_unorderedRepCount_le {A : Set α} (hA : A.Finite)
    {h g : ℕ} :
    Set.IsAddSidonOfOrder A h g ↔ ∀ w : α, unorderedRepCount A h w ≤ g := by
  classical
  lift A to Finset α using hA
  constructor
  · intro hS w
    rw [unorderedRepCount_def]
    have hfin : {m : Sym α h | (∀ x ∈ m, x ∈ (A : Set α)) ∧ (m : Multiset α).sum = w} =
        (((A.sym h).filter fun m : Sym α h ↦ (m : Multiset α).sum = w) : Set (Sym α h)) := by
      ext m; simp [Finset.mem_sym_iff]
    rw [hfin, Set.ncard_coe_finset]
    exact hS w _ fun m hm ↦ by
      have hm' := Finset.mem_filter.mp hm
      exact ⟨fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hm'.1 x hx), hm'.2⟩
  · intro hrep w F hF
    have hfin : {m : Sym α h | (∀ x ∈ m, x ∈ (A : Set α)) ∧ (m : Multiset α).sum = w}.Finite :=
      (A.sym h).finite_toSet.subset fun m hm ↦
        Finset.mem_coe.mpr (Finset.mem_sym_iff.mpr fun x hx ↦ Finset.mem_coe.mp (hm.1 x hx))
    calc
      F.card = (F : Set (Sym α h)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ {m : Sym α h | (∀ x ∈ m, x ∈ (A : Set α)) ∧ (m : Multiset α).sum = w}.ncard :=
          Set.ncard_le_ncard (fun m hm ↦ hF m hm) hfin
      _ = unorderedRepCount (A : Set α) h w := rfl
      _ ≤ g := hrep w

end AdditiveCommMonoid

/-! ### Modular Representation Functions and Modular Sidon Sets in `ℤ` -/

section ModularSidon

/-- The modular unordered representation function $r^{(m)}_{A,h}(w)$ on `ℤ`: the number of
unordered `h`-multisets `s : Sym ℤ h` with entries in `A` whose sum is congruent to `w`
modulo `m`. -/
noncomputable def modUnorderedRepCount (m : ℕ) (A : Set ℤ) (h : ℕ) (w : ℤ) : ℕ :=
  {s : Sym ℤ h | (∀ x ∈ s, x ∈ A) ∧ (s : Multiset ℤ).sum ≡ w [ZMOD m]}.ncard

/-- Definitional unfolding of `modUnorderedRepCount`. -/
theorem modUnorderedRepCount_def (m : ℕ) (A : Set ℤ) (h : ℕ) (w : ℤ) :
    modUnorderedRepCount m A h w =
      {s : Sym ℤ h | (∀ x ∈ s, x ∈ A) ∧ (s : Multiset ℤ).sum ≡ w [ZMOD m]}.ncard := by
  rw [modUnorderedRepCount]

/-- A subset `A ⊆ ℤ` is a *classical Sidon set of order `h` modulo `m`* if for every `w : ℤ`,
at most one unordered `h`-multiset in `A` has sum congruent to `w` modulo `m`. -/
def IsModAddSidonOfOrder (m : ℕ) (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ w : ℤ, ∀ F : Finset (Sym ℤ h),
    (∀ s ∈ F, (∀ x ∈ s, x ∈ A) ∧ (s : Multiset ℤ).sum ≡ w [ZMOD m]) → F.card ≤ 1

/-- Definitional unfolding of `IsModAddSidonOfOrder`. -/
theorem isModAddSidonOfOrder_def (m : ℕ) (A : Set ℤ) (h : ℕ) :
    IsModAddSidonOfOrder m A h =
      (∀ w : ℤ, ∀ F : Finset (Sym ℤ h),
        (∀ s ∈ F, (∀ x ∈ s, x ∈ A) ∧ (s : Multiset ℤ).sum ≡ w [ZMOD m]) → F.card ≤ 1) := by
  rw [IsModAddSidonOfOrder]

/-- Pairwise uniqueness characterization of `IsModAddSidonOfOrder`. -/
@[grind =]
theorem isModAddSidonOfOrder_iff {m : ℕ} {A : Set ℤ} {h : ℕ} :
    IsModAddSidonOfOrder m A h ↔
      ∀ s₁ s₂ : Sym ℤ h, (∀ x ∈ s₁, x ∈ A) → (∀ x ∈ s₂, x ∈ A) →
        (s₁ : Multiset ℤ).sum ≡ (s₂ : Multiset ℤ).sum [ZMOD m] → s₁ = s₂ := by
  classical
  constructor
  · intro hS s₁ s₂ hs₁ hs₂ hmod
    have hle := hS (s₂ : Multiset ℤ).sum {s₁, s₂} fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ⟨hs₁, hmod⟩
      · rw [Finset.mem_singleton.mp hs']
        exact ⟨hs₂, Int.ModEq.refl _⟩
    by_contra hne
    have h2 : ({s₁, s₂} : Finset (Sym ℤ h)).card = 2 := Finset.card_pair hne
    omega
  · intro huniq w F hF
    refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
    exact huniq s₁ s₂ (hF s₁ hs₁).1 (hF s₂ hs₂).1 ((hF s₁ hs₁).2.trans (hF s₂ hs₂).2.symm)

/-- For a finite subset `A ⊆ ℤ`, `IsModAddSidonOfOrder m A h` is equivalent to
$r^{(m)}_{A,h}(w) \le 1$ for all $w \in \mathbb{Z}$. -/
theorem isModAddSidonOfOrder_iff_forall_modUnorderedRepCount_le_one {m : ℕ} {A : Set ℤ}
    (hA : A.Finite) {h : ℕ} :
    IsModAddSidonOfOrder m A h ↔ ∀ w : ℤ, modUnorderedRepCount m A h w ≤ 1 := by
  classical
  lift A to Finset ℤ using hA
  constructor
  · intro hS w
    rw [modUnorderedRepCount_def]
    have hfin : {s : Sym ℤ h | (∀ x ∈ s, x ∈ (A : Set ℤ)) ∧ (s : Multiset ℤ).sum ≡ w [ZMOD m]} =
        (((A.sym h).filter fun s : Sym ℤ h ↦
          (s : Multiset ℤ).sum ≡ w [ZMOD m]) : Set (Sym ℤ h)) := by
      ext s; simp [Finset.mem_sym_iff]
    rw [hfin, Set.ncard_coe_finset]
    exact hS w _ fun s hs ↦ by
      have hs' := Finset.mem_filter.mp hs
      exact ⟨fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hs'.1 x hx), hs'.2⟩
  · intro hrep w F hF
    have hfin : {s : Sym ℤ h | (∀ x ∈ s, x ∈ (A : Set ℤ)) ∧
        (s : Multiset ℤ).sum ≡ w [ZMOD m]}.Finite :=
      (A.sym h).finite_toSet.subset fun s hs ↦
        Finset.mem_coe.mpr (Finset.mem_sym_iff.mpr fun x hx ↦ Finset.mem_coe.mp (hs.1 x hx))
    calc
      F.card = (F : Set (Sym ℤ h)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ {s : Sym ℤ h | (∀ x ∈ s, x ∈ (A : Set ℤ)) ∧
            (s : Multiset ℤ).sum ≡ w [ZMOD m]}.ncard :=
          Set.ncard_le_ncard (fun s hs ↦ hF s hs) hfin
      _ = modUnorderedRepCount m (A : Set ℤ) h w := rfl
      _ ≤ 1 := hrep w

/-- Every classical Sidon set of order `h` modulo `m` is a classical Sidon set of order `h`
(`Set.IsAddSidonOfOrder A h 1`). -/
theorem IsModAddSidonOfOrder.isAddSidonOfOrder {m : ℕ} {A : Set ℤ} {h : ℕ}
    (hS : IsModAddSidonOfOrder m A h) : Set.IsAddSidonOfOrder A h 1 := by
  intro w F hF
  exact hS w F fun s hs ↦ ⟨(hF s hs).1, (hF s hs).2 ▸ Int.ModEq.refl _⟩

/-- Concrete non-degenerate witness of a modular Sidon set of order `2` modulo `5`:
`A = {1, 2} ⊆ ℤ` has cardinality `2`, satisfies `IsModAddSidonOfOrder 5 (A : Set ℤ) 2`, and is
therefore also a classical Sidon set of order `2` (`Set.IsAddSidonOfOrder (A : Set ℤ) 2 1`). -/
theorem exists_isModAddSidonOfOrder_witness :
    ∃ A : Finset ℤ, A.card = 2 ∧ IsModAddSidonOfOrder 5 (A : Set ℤ) 2 ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) 2 1 := by
  have hmod : IsModAddSidonOfOrder 5 (({1, 2} : Finset ℤ) : Set ℤ) 2 := by
    rw [isModAddSidonOfOrder_iff]
    intro s₁ s₂ hs₁ hs₂ hsum
    obtain ⟨a₁, b₁, h₁⟩ := Multiset.card_eq_two.mp (show (s₁ : Multiset ℤ).card = 2 from s₁.prop)
    obtain ⟨a₂, b₂, h₂⟩ := Multiset.card_eq_two.mp (show (s₂ : Multiset ℤ).card = 2 from s₂.prop)
    have hmem : ∀ {s : Sym ℤ 2} {a b : ℤ}, (∀ x ∈ s, x ∈ (({1, 2} : Finset ℤ) : Set ℤ)) →
        (s : Multiset ℤ) = {a, b} → (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2) := fun {s a b} hs heq ↦
      ⟨by simpa using hs a (by change a ∈ (s : Multiset ℤ); simp [heq]),
       by simpa using hs b (by change b ∈ (s : Multiset ℤ); simp [heq])⟩
    obtain ⟨ha₁, hb₁⟩ := hmem hs₁ h₁
    obtain ⟨ha₂, hb₂⟩ := hmem hs₂ h₂
    rw [h₁, h₂, Multiset.sum_pair, Multiset.sum_pair] at hsum
    apply Subtype.ext
    change (s₁ : Multiset ℤ) = (s₂ : Multiset ℤ)
    rw [h₁, h₂]
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
      rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
      first | rfl | exact Multiset.pair_comm _ _ | (exfalso; revert hsum; decide)
  exact ⟨{1, 2}, by decide, hmod, hmod.isAddSidonOfOrder⟩

end ModularSidon

/-! ### Extremal Sidon Function $F_h(n)$ -/

/-- The maximal cardinality $F_h(n)$ of a classical Sidon set of order `h` contained in the integer
interval $\{1, 2, \dots, n\}$. -/
noncomputable def maxSidonCard (h n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
    Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧ A.card = k}

/-- Definitional unfolding of `maxSidonCard`. -/
theorem maxSidonCard_def (h n : ℕ) :
    maxSidonCard h n =
      sSup {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
        Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧ A.card = k} := by
  rw [maxSidonCard]

/-- The set of achievable Sidon cardinalities in $\{1, \dots, n\}$ is bounded above by `n`. -/
theorem bddAbove_sidonCardSet (h n : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧ A.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  have hsub : A ⊆ Finset.Icc (1 : ℤ) n := fun a ha ↦ Finset.mem_Icc.mpr (hA a ha)
  calc
    A.card ≤ (Finset.Icc (1 : ℤ) n).card := Finset.card_le_card hsub
    _ = n := by simp

/-- Any classical Sidon set of order `h` in $\{1, \dots, n\}$ gives a lower bound on $F_h(n)$. -/
theorem le_maxSidonCard_of_isAddSidonOfOrder {h n : ℕ} {A : Finset ℤ}
    (hA_sub : ∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n)
    (hA_sid : Set.IsAddSidonOfOrder (A : Set ℤ) h 1) :
    A.card ≤ maxSidonCard h n :=
  le_csSup (bddAbove_sidonCardSet h n) ⟨A, hA_sub, hA_sid, rfl⟩

/-- The extremal function $F_h(n)$ is monotone in `n`. -/
theorem maxSidonCard_mono {h : ℕ} (hh : 1 ≤ h) : Monotone (maxSidonCard h) := by
  intro m n hmn
  refine csSup_le_csSup (bddAbove_sidonCardSet h n)
    ⟨0, ∅, by simp, by simpa using Set.isAddSidonOfOrder_empty (α := ℤ) (g := 1) hh, rfl⟩ ?_
  rintro k ⟨A, hA, hS, rfl⟩
  exact ⟨A, fun a ha ↦ ⟨(hA a ha).1, (hA a ha).2.trans (Int.ofNat_le.mpr hmn)⟩, hS, rfl⟩

/-- Every classical Sidon set `A ⊆ {1, ..., n}` of order `h` satisfies
`A.card ^ h ≤ h! * (h * n + 1)`. -/
theorem card_pow_le_factorial_mul_of_isAddSidonOfOrder {h n : ℕ} {A : Finset ℤ}
    (hA_sub : ∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n)
    (hA_sid : Set.IsAddSidonOfOrder (A : Set ℤ) h 1) :
    A.card ^ h ≤ h.factorial * (h * n + 1) := by
  classical
  have hsum_card : ∑ w ∈ (Fintype.piFinset fun _ : Fin h ↦ A).image (fun a ↦ ∑ i, a i),
      Finset.addRepCount h A w = A.card ^ h :=
    Finset.sum_addRepCount h A
  have himg_sub : ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i) ⊆
      Finset.Icc (0 : ℤ) (h * n) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_Icc.mpr ⟨Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
    · linarith [(hA_sub (a i) (Fintype.mem_piFinset.mp ha i)).1]
    · calc
        ∑ i : Fin h, a i ≤ ∑ _i : Fin h, (n : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ (hA_sub (a i) (Fintype.mem_piFinset.mp ha i)).2
        _ = (h : ℤ) * (n : ℤ) := by simp
  have himg_card : ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i).card ≤
      h * n + 1 := by
    calc
      ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i).card
          ≤ (Finset.Icc (0 : ℤ) (h * n)).card := Finset.card_le_card himg_sub
      _ = h * n + 1 := by
        rw [Int.card_Icc]
        have hcast : ((h : ℤ) * (n : ℤ) + 1 - 0) = ((h * n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, Int.toNat_natCast]
  calc
    A.card ^ h = ∑ w ∈ (Fintype.piFinset fun _ : Fin h ↦ A).image (fun a ↦ ∑ i, a i),
        Finset.addRepCount h A w := hsum_card.symm
    _ ≤ ∑ _w ∈ (Fintype.piFinset fun _ : Fin h ↦ A).image (fun a ↦ ∑ i, a i),
        1 * h.factorial :=
      Finset.sum_le_sum fun w _ ↦ Finset.addRepCount_le_mul_factorial_of_isAddSidonOfOrder hA_sid w
    _ = ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i).card * h.factorial := by
      simp
    _ ≤ (h * n + 1) * h.factorial := Nat.mul_le_mul_right _ himg_card
    _ = h.factorial * (h * n + 1) := mul_comm _ _

/-- Elementary counting upper bound on $F_h(n)$: for `h ≥ 1`,
`F_h(n) ^ h ≤ h! * (h * n + 1)`. -/
theorem maxSidonCard_pow_le {h n : ℕ} (hh : 1 ≤ h) :
    maxSidonCard h n ^ h ≤ h.factorial * (h * n + 1) := by
  have hne : {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, by simp, by simpa using Set.isAddSidonOfOrder_empty (α := ℤ) (g := 1) hh, rfl⟩
  have hmem : maxSidonCard h n ∈
      {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
        Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧ A.card = k} :=
    Nat.sSup_mem hne (bddAbove_sidonCardSet h n)
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := hmem
  rw [← hA_card]
  exact card_pow_le_factorial_mul_of_isAddSidonOfOrder hA_sub hA_sid

/-- Asymptotic counting upper bound for the extremal classical Sidon function: for every `h ≥ 1`,
$\limsup_{n \to \infty} \frac{F_h(n)}{n^{1/h}} \le (h! \cdot h)^{1/h} < \infty$ in `EReal`. -/
theorem limsup_maxSidonCard_div_rpow_le {h : ℕ} (hh : 1 ≤ h) :
    Filter.limsup
        (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop ≤
      ((((h.factorial : ℝ) * (h : ℝ)) ^ ((1 : ℝ) / h) : ℝ) : EReal) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
  set L : ℝ := ((h.factorial : ℝ) * (h : ℝ)) ^ ((1 : ℝ) / h)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) ≤
        ((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : (maxSidonCard h n : ℝ) ^ h ≤
        (h.factorial : ℝ) * ((h : ℝ) * (n : ℝ) + 1) := by
      exact_mod_cast maxSidonCard_pow_le (n := n) hh
    have hdiv_pow : ((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)) ^ h ≤
        (h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ) := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / h)) h,
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hh_pos.ne', Real.rpow_one,
        div_le_iff₀ hn_pos]
      calc
        (maxSidonCard h n : ℝ) ^ h ≤ (h.factorial : ℝ) * ((h : ℝ) * (n : ℝ) + 1) := hpow
        _ = ((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) * (n : ℝ) := by
          field_simp [hn_pos.ne']
    have hnn : 0 ≤ (maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) := by positivity
    calc
      (maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)
          = (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)) ^ h) ^ ((1 : ℝ) / h) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel hh_pos.ne',
              Real.rpow_one]
      _ ≤ ((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) :=
        Real.rpow_le_rpow (by positivity) hdiv_pow (by positivity)
  have htend : Tendsto
      (fun n : ℕ ↦ ((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h))
      atTop (𝓝 L) := by
    have h0 : Tendsto (fun n : ℕ ↦ (h.factorial : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ ↦ (h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ))
        atTop (𝓝 ((h.factorial : ℝ) * (h : ℝ))) := by
      simpa using tendsto_const_nhds.add h0
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / h)) ((h.factorial : ℝ) * (h : ℝ)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
    exact hcont.tendsto.comp hadd
  have htend_ereal : Tendsto
      (fun n : ℕ ↦
        ((((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) : ℝ) :
          EReal))
      atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp htend
  calc
    Filter.limsup
        (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop
        ≤ Filter.limsup
          (fun n : ℕ ↦
            ((((h.factorial : ℝ) * (h : ℝ) + (h.factorial : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) : ℝ) :
              EReal))
          atTop :=
      Filter.limsup_le_limsup (hbound.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    _ = (L : EReal) := htend_ereal.limsup_eq

/-- Strict finiteness: $\limsup_{n \to \infty} \frac{F_h(n)}{n^{1/h}} < \infty$. -/
theorem limsup_maxSidonCard_div_rpow_lt_top {h : ℕ} (hh : 1 ≤ h) :
    Filter.limsup
        (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop < ⊤ :=
  (limsup_maxSidonCard_div_rpow_le hh).trans_lt (EReal.coe_lt_top _)

end Papers.arxiv_2104_12711
