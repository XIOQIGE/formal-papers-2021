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

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Promise Constraint Satisfaction Problems, Polymorphisms, and Minors

Core definitions for Promise Constraint Satisfaction Problems (PCSPs), Boolean Ordered PCSPs,
polymorphisms, function minors, 2-to-1 functions, and threshold functions, building directly on
`Cslib.Logic.PL.CSP`, `Cslib.Complexity.PromiseProblem`, and `Cslib.threshold`.
-/

namespace Papers.lipics_icalp_2021_37

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

/-- A general Promise Constraint Satisfaction Problem (PCSP) template over domains `D₁, D₂` with
relation alphabet `Rel` (Definition 3). Each symbol `r : Rel` has arity `arity r`, strong relation
`strong r ⊆ D₁^{arity r}`, weak relation `weak r ⊆ D₂^{arity r}`, and there exists a template
homomorphism `h : D₁ → D₂` mapping every tuple of `strong r` into `weak r`. -/
structure GeneralPCSPTemplate (Rel D₁ D₂ : Type*) where
  /-- Arity of each relation symbol. -/
  arity : Rel → ℕ
  /-- Strong (promise) relation for each symbol. -/
  strong : ∀ r : Rel, Set (Fin (arity r) → D₁)
  /-- Weak (target) relation for each symbol. -/
  weak : ∀ r : Rel, Set (Fin (arity r) → D₂)
  /-- Existence of a homomorphism from the strong template to the weak template. -/
  exists_hom : ∃ h : D₁ → D₂, ∀ (r : Rel) (x : Fin (arity r) → D₁),
    x ∈ strong r → (h ∘ x) ∈ weak r

/-- A Boolean PCSP template over relation alphabet `Rel` (Definition 3 specialized to
`D₁ = D₂ = Bool`) with executable semantics `semA, semB : Rel → List Bool → Bool` compatible with
`Cslib.Logic.PL.CSP`. -/
structure BooleanPCSPTemplate (Rel : Type) where
  /-- Arity of each relation symbol. -/
  arity : Rel → ℕ
  /-- Strong Boolean relation semantics. -/
  semA : Rel → List Bool → Bool
  /-- Weak Boolean relation semantics. -/
  semB : Rel → List Bool → Bool
  /-- Existence of a template homomorphism `h : Bool → Bool`. -/
  exists_hom : ∃ h : Bool → Bool, ∀ (r : Rel) (x : Fin (arity r) → Bool),
    semA r (List.ofFn x) = true → semB r (List.ofFn (h ∘ x)) = true

namespace BooleanPCSPTemplate

variable {Rel : Type} (Γ : BooleanPCSPTemplate Rel)

/-- View a Boolean PCSP template as a `GeneralPCSPTemplate`. -/
@[expose] def toGeneral : GeneralPCSPTemplate Rel Bool Bool where
  arity := Γ.arity
  strong := CSP.booleanRelation Γ.arity Γ.semA
  weak := CSP.booleanRelation Γ.arity Γ.semB
  exists_hom := Γ.exists_hom

/-- A Boolean PCSP template is *Ordered* (Definition 4) if it contains the binary ordering
relation `x ≤ y`, i.e., `{(false, false), (false, true), (true, true)}`, in both strong and weak
forms. -/
@[expose] def IsOrdered : Prop :=
  ∃ r : Rel, Γ.arity r = 2 ∧
    (∀ a b : Bool, Γ.semA r [a, b] = true ↔ a ≤ b) ∧
    (∀ a b : Bool, Γ.semB r [a, b] = true ↔ a ≤ b)

/-- Every strong-satisfiable well-formed instance is also weak-satisfiable. -/
theorem satisfiable_semB_of_semA {F : CSP Rel ℕ} (hWF : F.WellFormed Γ.arity)
    (hSat : F.Satisfiable Γ.semA) : F.Satisfiable Γ.semB := by
  obtain ⟨h, hh⟩ := Γ.exists_hom
  obtain ⟨σ, hσ⟩ := hSat
  refine ⟨h ∘ σ, ?_⟩
  simp only [CSP.eval, List.all_eq_true] at hσ ⊢
  intro c hc
  have hlen : c.scope.length = Γ.arity c.rel := hWF c hc
  have hcA := hσ c hc
  simp only [Constraint.eval] at hcA ⊢
  let x : Fin (Γ.arity c.rel) → Bool := fun i => σ (c.scope[i.1]'(by omega))
  have hxA : c.scope.map σ = List.ofFn x := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp [x]
  have hxB : c.scope.map (h ∘ σ) = List.ofFn (h ∘ x) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp [x]
  rw [hxA] at hcA
  rw [hxB]
  exact hh c.rel x hcA

/-- The promise problem `PCSP(Γ)` (Definition 3) on `CSP Rel ℕ`: yes-instances are well-formed
strong-satisfiable CSP instances; no-instances are well-formed weak-unsatisfiable CSP instances. -/
@[expose] def problem : PromiseProblem (CSP Rel ℕ) where
  yes := {F | F.WellFormed Γ.arity ∧ F.Satisfiable Γ.semA}
  no := {F | F.WellFormed Γ.arity ∧ ¬ F.Satisfiable Γ.semB}
  disjoint := Set.disjoint_left.2 fun _ hYes hNo =>
    hNo.2 (Γ.satisfiable_semB_of_semA hYes.1 hYes.2)

/-- For every finite relation alphabet, `PCSP(Γ)` belongs to `PromiseNP`. -/
theorem problem_mem_PromiseNP [Finite Rel] (encRel : Rel ↪ List Bool) :
    Γ.problem ∈ PromiseNP (encCSP encRel encNat) :=
  ⟨CSPSAT Γ.arity Γ.semA, CSPSAT.mem_NP encRel Γ.arity Γ.semA, subset_rfl, Γ.problem.disjoint⟩

/-- A polymorphism of arity `n` of a Boolean PCSP template `Γ` (Definition 5): a Boolean function
`f : (Fin n → Bool) → Bool` mapping any `n` tuples from `A_r` coordinatewise to a tuple in `B_r`. -/
@[expose] def IsPolymorphism {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (r : Rel) (v : Fin (Γ.arity r) → Fin n → Bool),
    (∀ j : Fin n, Γ.semA r (List.ofFn fun i => v i j) = true) →
    Γ.semB r (List.ofFn fun i => f (v i)) = true

/-- Every polymorphism of a Boolean Ordered PCSP is a monotone Boolean function. -/
theorem monotone_of_isPolymorphism {n : ℕ} (hOrd : Γ.IsOrdered)
    {f : (Fin n → Bool) → Bool} (hf : Γ.IsPolymorphism f) : Monotone f := by
  obtain ⟨r, har, hA, hB⟩ := hOrd
  intro x y hxy
  let v : Fin (Γ.arity r) → Fin n → Bool := fun i =>
    if i.1 = 0 then x else y
  have hvA : ∀ j : Fin n, Γ.semA r (List.ofFn fun i => v i j) = true := by
    intro j
    have hlist : (List.ofFn fun i : Fin (Γ.arity r) => v i j) = [x j, y j] := by
      apply List.ext_getElem (by simp [har])
      intro k hk₁ hk₂
      match k with
      | 0 => simp [v]
      | 1 => simp [v]
      | k + 2 => simp at hk₂
    rw [hlist, hA]
    exact hxy j
  have hvB := hf r v hvA
  have hlistB : (List.ofFn fun i : Fin (Γ.arity r) => f (v i)) = [f x, f y] := by
    apply List.ext_getElem (by simp [har])
    intro k hk₁ hk₂
    match k with
    | 0 => simp [v]
    | 1 => simp [v]
    | k + 2 => simp at hk₂
  rw [hlistB, hB] at hvB
  exact hvB

end BooleanPCSPTemplate

/-- The minor of a Boolean function `f : (Fin n → Bool) → Bool` with respect to `π : Fin n → Fin m`
(Definition 6): `(minorOf f π) x = f (x ∘ π)`. -/
@[expose] def minorOf {n m : ℕ} (f : (Fin n → Bool) → Bool) (π : Fin n → Fin m) :
    (Fin m → Bool) → Bool :=
  fun x => f (x ∘ π)

/-- `g` is a minor of `f` if there exists `π : Fin n → Fin m` with `g = minorOf f π`. -/
@[expose] def IsMinor {n m : ℕ} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) : Prop :=
  ∃ π : Fin n → Fin m, g = minorOf f π

/-- Minors of monotone functions are monotone. -/
theorem monotone_minorOf {n m : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (π : Fin n → Fin m) : Monotone (minorOf f π) :=
  fun _ _ hxy => hf fun i => hxy (π i)

/-- Taking minors is transitive (composition of coordinate maps). -/
theorem minorOf_minorOf {n m k : ℕ} (f : (Fin n → Bool) → Bool)
    (π₁ : Fin n → Fin m) (π₂ : Fin m → Fin k) :
    minorOf (minorOf f π₁) π₂ = minorOf f (π₂ ∘ π₁) :=
  rfl

/-- Pointwise evaluation of a minor `minorOf f π`. -/
theorem minorOf_apply {n m : ℕ} (f : (Fin n → Bool) → Bool) (π : Fin n → Fin m)
    (x : Fin m → Bool) : minorOf f π x = f (x ∘ π) :=
  rfl

/-- The family of polymorphisms of any Boolean PCSP template is closed under taking minors
(it forms a minion). -/
theorem BooleanPCSPTemplate.isPolymorphism_minorOf {Rel : Type} {Γ : BooleanPCSPTemplate Rel}
    {n m : ℕ} {f : (Fin n → Bool) → Bool} (hf : Γ.IsPolymorphism f) (π : Fin n → Fin m) :
    Γ.IsPolymorphism (minorOf f π) := by
  intro r v hv
  exact hf r (fun i j => v i (π j)) (fun j => hv (π j))

/-- A function `π : Fin (2 * n) → Fin n` is 2-to-1 (Definition 7) if every element of `Fin n` has
a preimage of cardinality exactly 2. -/
@[expose] def IsTwoToOne {n : ℕ} (π : Fin (2 * n) → Fin n) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun j : Fin (2 * n) => π j = i).card = 2

/-- Decidability of `IsTwoToOne`. -/
instance {n : ℕ} (π : Fin (2 * n) → Fin n) : Decidable (IsTwoToOne π) :=
  Fintype.decidableForallFintype

/-- The finite set `ℱ_{2 → 1}(n)` of all 2-to-1 functions `Fin (2 * n) → Fin n` (Definition 7). -/
@[expose] def twoToOneFinset (n : ℕ) : Finset (Fin (2 * n) → Fin n) :=
  Finset.univ.filter IsTwoToOne

/-- The canonical 2-to-1 function `j ↦ ⌊j / 2⌋` on `Fin (2 * n) → Fin n` (0-indexed form of
`i ↦ ⌈i / 2⌉`). -/
@[expose] def canonicalTwoToOne (n : ℕ) (j : Fin (2 * n)) : Fin n :=
  ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Coordinate value of `canonicalTwoToOne n`. -/
theorem canonicalTwoToOne_val (n : ℕ) (j : Fin (2 * n)) :
    (canonicalTwoToOne n j).1 = j.1 / 2 :=
  rfl

/-- `canonicalTwoToOne n` is 2-to-1. -/
theorem isTwoToOne_canonicalTwoToOne (n : ℕ) : IsTwoToOne (canonicalTwoToOne n) := by
  intro i
  have hEq : (Finset.univ.filter fun j : Fin (2 * n) => canonicalTwoToOne n j = i) =
      {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, canonicalTwoToOne]
    omega
  rw [hEq, Finset.card_pair]
  intro h
  have hval : 2 * i.1 = 2 * i.1 + 1 := congrArg Fin.val h
  omega

/-- `twoToOneFinset n` is nonempty for all `n`. -/
theorem twoToOneFinset_nonempty (n : ℕ) : (twoToOneFinset n).Nonempty :=
  ⟨canonicalTwoToOne n, Finset.mem_filter.2 ⟨Finset.mem_univ _, isTwoToOne_canonicalTwoToOne n⟩⟩

/-- Symmetric Boolean functions: invariant under every coordinate permutation. -/
@[expose] def IsSymmetric {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ σ) = f x

/-- Threshold function `THR_{L, τ}` (Section 3), defined directly via `Cslib.threshold`. -/
abbrev thresholdFn (L τ : ℕ) : (Fin L → Bool) → Bool :=
  Cslib.threshold L τ

/-- Pointwise evaluation of `thresholdFn L τ`. -/
theorem thresholdFn_apply (L τ : ℕ) (x : Fin L → Bool) :
    thresholdFn L τ x = decide (τ ≤ (Finset.univ.filter fun i : Fin L => x i = true).card) :=
  rfl

/-- Every threshold function is monotone. -/
theorem monotone_thresholdFn (L τ : ℕ) : Monotone (thresholdFn L τ) :=
  Cslib.monotone_threshold τ

/-- Every threshold function is symmetric. -/
theorem isSymmetric_thresholdFn (L τ : ℕ) : IsSymmetric (thresholdFn L τ) := by
  intro σ x
  simp only [thresholdFn, Cslib.threshold_apply, Cslib.BitString.weight]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin L => (x ∘ σ) i = true).card =
      (Finset.univ.filter fun i : Fin L => x i = true).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] at hj ⊢
      exact hj
  rw [hcard]

end

end Papers.lipics_icalp_2021_37
