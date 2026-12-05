module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Category of Pairs, Local Rings, Filtrations, and Perfect Pairs

This module formalizes Subsections 2.1, 2.5, 2.7, 2.8, and 3.1 of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`):

1. **Category of pairs $\mathcal{P}$** (Subsection 2.1): morphisms of pairs `IsPairHom I J ϕ`
   characterized by `J.comap ϕ = I`, induced injective residual ring homomorphisms
   `A ⧸ I →+* B ⧸ J`, and the cancellation property (`isPairHom_of_comp_eq`, Lemma 2.1).
2. **Noncommutative local rings and local pairs** (Subsection 2.5): two-sided ideal structure
   `nonunitsTwoSidedIdeal A` on the nonunits of an arbitrary (not necessarily commutative) local
   ring `IsLocalRing A`, characterization of local pairs `IsLocalPair A I`, preimage reflection
   of locality along local homomorphisms (`isLocalHom_of_comp_hom`, Lemma 2.4), and pullback of
   local pairs along local homomorphisms (`isLocalPair_comap_of_isLocalHom`, Lemma 2.5).
3. **Filtrations and commutator filtrations** (Subsections 2.7–2.8): descending filtrations
   `PairFiltration A I`, $\mathcal{F}$-commutativity `[A, I_n] ⊆ I_{n+1}`, the commutator
   filtration `commutatorIdeal A I` ($I^{(1)} = I$, $I^{(n+1)} = \langle [A, I^{(n)}] \rangle$),
   minimality among $\mathcal{F}$-commutative filtrations, and functorial preservation
   $\phi(I^{(n)}) \subseteq J^{(n)}$ under morphisms of pairs.
4. **Perfect pairs and the reflector $\digamma : \mathcal{P} \to \mathcal{P}_0$** (Subsection
   3.1): `IsPerfectPair A I` ($\bigcap_{n \ge 1} I^{(n)} = \{0\}$), quotient construction
   `PerfectQuotRing A I` / `perfectQuotIdeal A I`, preservation of Jacobson and local pair
   properties, and the left-adjoint universal property of $\digamma$.

## Main declarations

* `Papers.«arxiv-2101.08098».IsPairHom`: morphism of pairs `(A, I) → (B, J)` (`J.comap ϕ = I`).
* `Papers.«arxiv-2101.08098».isPairHom_of_comp_eq`: cancellation lemma for morphisms of pairs.
* `Papers.«arxiv-2101.08098».nonunitsTwoSidedIdeal`, `Papers.«arxiv-2101.08098».IsLocalPair`:
  maximal two-sided ideal and local-pair predicate over a general local ring.
* `Papers.«arxiv-2101.08098».isLocalHom_of_comp_hom`,
  `Papers.«arxiv-2101.08098».isLocalPair_comap_of_isLocalHom`: local homomorphism cancellation and
  pullback of local pairs.
* `Papers.«arxiv-2101.08098».PairFiltration`,
  `Papers.«arxiv-2101.08098».PairFiltration.IsCommutative`,
  `Papers.«arxiv-2101.08098».commutatorIdeal`, `Papers.«arxiv-2101.08098».commutatorFiltration`:
  filtrations, $\mathcal{F}$-commutativity, and the commutator filtration.
* `Papers.«arxiv-2101.08098».IsPerfectPair`, `Papers.«arxiv-2101.08098».PerfectQuotRing`,
  `Papers.«arxiv-2101.08098».perfectQuotIdeal`, `Papers.«arxiv-2101.08098».perfectQuotLift`,
  `Papers.«arxiv-2101.08098».existsUnique_perfectQuotLift`: perfect pairs and the left adjoint
  reflector $\digamma : \mathcal{P} \to \mathcal{P}_0$.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 2.1 (`\label{morphism}`): `IsPairHom`, `IsPairHom.quotientMap`,
    `IsPairHom.quotientMap_injective`, `isPairHom_of_comp_eq`.
  - Subsection 2.5 (`\label{localmaps}`, `\label{localmapsLocalrings}`):
    `nonunitsTwoSidedIdeal`, `IsLocalPair`, `isLocalHom_of_comp_hom`,
    `isLocalPair_comap_of_isLocalHom`.
  - Subsections 2.7–2.8: `PairFiltration`, `PairFiltration.IsCommutative`,
    `commutatorStep`, `commutatorIdeal`, `commutatorFiltration`,
    `isCommutative_commutatorFiltration`, `map_commutatorIdeal_le`.
  - Subsection 3.1: `IsPerfectPair`, `PerfectQuotRing`, `perfectQuotIdeal`,
    `isPerfectPair_perfectQuot`, `perfectQuotLift`, `existsUnique_perfectQuotLift`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08098

/-! ### 1. Category of pairs (Subsection 2.1) -/

section Pairs

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- A ring homomorphism `ϕ : A →+* B` is a *morphism of pairs* `(A, I) → (B, J)` if
`ϕ⁻¹(J) = I`, i.e., `J.comap ϕ = I`. -/
def IsPairHom (I : Ideal A) (J : Ideal B) (ϕ : A →+* B) : Prop :=
  J.comap ϕ = I

/-- Unfolding equation for `IsPairHom`. -/
theorem isPairHom_def (I : Ideal A) (J : Ideal B) (ϕ : A →+* B) :
    IsPairHom I J ϕ = (J.comap ϕ = I) :=
  rfl

/-- Elementwise characterization of `IsPairHom`: `ϕ a ∈ J ↔ a ∈ I` for every `a : A`. -/
@[simp, grind =]
theorem isPairHom_iff {I : Ideal A} {J : Ideal B} {ϕ : A →+* B} :
    IsPairHom I J ϕ ↔ ∀ a : A, ϕ a ∈ J ↔ a ∈ I :=
  Ideal.ext_iff

/-- Identity morphism on a pair `(A, I)`. -/
theorem IsPairHom.id (I : Ideal A) : IsPairHom I I (RingHom.id A) :=
  Ideal.comap_id I

/-- Composition of morphisms of pairs is a morphism of pairs. -/
theorem IsPairHom.comp {I : Ideal A} {J : Ideal B} {K : Ideal C}
    {ψ : B →+* C} {ϕ : A →+* B} (hψ : IsPairHom J K ψ) (hϕ : IsPairHom I J ϕ) :
    IsPairHom I K (ψ.comp ϕ) := by
  rw [isPairHom_def, ← Ideal.comap_comap, hψ, hϕ]

/-- The quotient projection `A →+* A ⧸ I` is a morphism of pairs `(A, I) → (A ⧸ I, ⊥)`. -/
theorem IsPairHom.quotientMk (I : Ideal A) [I.IsTwoSided] :
    IsPairHom I (⊥ : Ideal (A ⧸ I)) (Ideal.Quotient.mk I) := by
  ext a
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- A morphism of pairs `ϕ : (A, I) → (B, J)` induces a residual ring homomorphism
`A ⧸ I →+* B ⧸ J`. -/
def IsPairHom.quotientMap {I : Ideal A} {J : Ideal B} [I.IsTwoSided] [J.IsTwoSided]
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    A ⧸ I →+* B ⧸ J :=
  Ideal.quotientMap J ϕ (le_of_eq hϕ.symm)

@[simp, grind =]
theorem IsPairHom.quotientMap_mk {I : Ideal A} {J : Ideal B} [I.IsTwoSided] [J.IsTwoSided]
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) (a : A) :
    hϕ.quotientMap (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (ϕ a) :=
  rfl

/-- The induced residual ring homomorphism `A ⧸ I →+* B ⧸ J` of a morphism of pairs is
injective. -/
theorem IsPairHom.quotientMap_injective {I : Ideal A} {J : Ideal B} [I.IsTwoSided] [J.IsTwoSided]
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    Function.Injective hϕ.quotientMap := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [IsPairHom.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((isPairHom_iff.mp hϕ a).mp hx)

/-- **Lemma 2.1 (`\label{morphism}`)**: if `ϕ : (A, I) → (C, K)` and `ψ : (B, J) → (C, K)` are
morphisms of pairs and `α : A →+* B` satisfies `ψ.comp α = ϕ`, then `α : (A, I) → (B, J)` is a
morphism of pairs. -/
theorem isPairHom_of_comp_eq {I : Ideal A} {J : Ideal B} {K : Ideal C}
    {ϕ : A →+* C} {ψ : B →+* C} {α : A →+* B}
    (hϕ : IsPairHom I K ϕ) (hψ : IsPairHom J K ψ) (hcomp : ψ.comp α = ϕ) :
    IsPairHom I J α := by
  rw [isPairHom_iff] at hϕ hψ ⊢
  intro a
  rw [← hψ (α a), ← RingHom.comp_apply, hcomp, hϕ a]

/-- Factorization through a quotient by a two-sided ideal contained in `I`. -/
theorem isPairHom_quotientLift {I K : Ideal A} [K.IsTwoSided] (hKI : K ≤ I) :
    IsPairHom I (I.map (Ideal.Quotient.mk K)) (Ideal.Quotient.mk K) := by
  rw [isPairHom_iff]
  intro a
  constructor
  · intro ha
    obtain ⟨b, hbI, hba⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    have hsub : b - a ∈ K := (Ideal.Quotient.eq).mp hba
    have ha' : a = b - (b - a) := (sub_sub_cancel b a).symm
    rw [ha']
    exact I.sub_mem hbI (hKI hsub)
  · intro ha
    exact Ideal.mem_map_of_mem _ ha

end Pairs

/-! ### 2. Local homomorphisms and noncommutative local pairs (Subsection 2.5) -/

section LocalRings

/-- **Lemma 2.4 (`\label{localmaps}`)**: if `ψ.comp ϕ` is a local ring homomorphism, then `ϕ` is a
local ring homomorphism. -/
theorem isLocalHom_of_comp_hom {A B C : Type*} [Ring A] [Ring B] [Ring C]
    (ϕ : A →+* B) (ψ : B →+* C) [IsLocalHom (ψ.comp ϕ)] :
    IsLocalHom ϕ :=
  isLocalHom_of_comp ϕ ψ

/-- In a (not necessarily commutative) local ring `A`, every left-invertible element is a
two-sided unit. -/
theorem isUnit_of_mul_eq_one_of_isLocalRing {A : Type*} [Ring A] [IsLocalRing A]
    {a x : A} (hxa : x * a = 1) : IsUnit a := by
  have h1 : (1 - a * x) + a * x = 1 := sub_add_cancel 1 (a * x)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
  · obtain ⟨v, hv⟩ := hu
    have hzero : (1 - a * x) * a = 0 := by
      calc
        (1 - a * x) * a = a - a * (x * a) := by rw [sub_mul, one_mul, mul_assoc]
        _ = 0 := by rw [hxa, mul_one, sub_self]
    have ha0 : a = 0 := by
      calc
        a = (↑v⁻¹ * v) * a := by rw [v.inv_mul, one_mul]
        _ = ↑v⁻¹ * ((1 - a * x) * a) := by rw [hv, mul_assoc]
        _ = 0 := by rw [hzero, mul_zero]
    rw [ha0, mul_zero] at hxa
    exact False.elim (zero_ne_one hxa)
  · obtain ⟨w, hw⟩ := hu
    have hright : a * (x * ↑w⁻¹) = 1 := by
      calc
        a * (x * ↑w⁻¹) = (a * x) * ↑w⁻¹ := (mul_assoc a x _).symm
        _ = (w : A) * ↑w⁻¹ := by rw [hw]
        _ = 1 := w.mul_inv
    have hxy : x = x * ↑w⁻¹ := by
      calc
        x = x * (a * (x * ↑w⁻¹)) := by rw [hright, mul_one]
        _ = (x * a) * (x * ↑w⁻¹) := (mul_assoc x a _).symm
        _ = x * ↑w⁻¹ := by rw [hxa, one_mul]
    exact ⟨⟨a, x, hxy ▸ hright, hxa⟩, rfl⟩

/-- In a (not necessarily commutative) local ring `A`, every right-invertible element is a
two-sided unit. -/
theorem isUnit_of_mul_eq_one_right_of_isLocalRing {A : Type*} [Ring A] [IsLocalRing A]
    {a y : A} (hay : a * y = 1) : IsUnit a := by
  have hy : IsUnit y := isUnit_of_mul_eq_one_of_isLocalRing hay
  obtain ⟨u, rfl⟩ := hy
  have ha : a = ↑u⁻¹ := by
    calc
      a = a * ((u : A) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
      _ = (a * u) * ↑u⁻¹ := (mul_assoc a u _).symm
      _ = ↑u⁻¹ := by rw [hay, one_mul]
  rw [ha]
  exact u⁻¹.isUnit

/-- In a (not necessarily commutative) local ring `A`, the set of nonunits is closed under left
multiplication by arbitrary elements of `A`. -/
theorem mul_mem_nonunits_left_of_isLocalRing {A : Type*} [Ring A] [IsLocalRing A]
    (r : A) {x : A} (hx : x ∈ nonunits A) : r * x ∈ nonunits A := by
  rw [mem_nonunits_iff] at hx ⊢
  intro hrx
  obtain ⟨u, hu⟩ := hrx
  apply hx
  apply isUnit_of_mul_eq_one_of_isLocalRing (x := ↑u⁻¹ * r)
  calc
    (↑u⁻¹ * r) * x = ↑u⁻¹ * (r * x) := mul_assoc _ r x
    _ = ↑u⁻¹ * u := by rw [hu]
    _ = 1 := u.inv_mul

/-- In a (not necessarily commutative) local ring `A`, the set of nonunits is closed under right
multiplication by arbitrary elements of `A`. -/
theorem mul_mem_nonunits_right_of_isLocalRing {A : Type*} [Ring A] [IsLocalRing A]
    {x : A} (hx : x ∈ nonunits A) (r : A) : x * r ∈ nonunits A := by
  rw [mem_nonunits_iff] at hx ⊢
  intro hxr
  obtain ⟨u, hu⟩ := hxr
  apply hx
  apply isUnit_of_mul_eq_one_right_of_isLocalRing (y := r * ↑u⁻¹)
  calc
    x * (r * ↑u⁻¹) = (x * r) * ↑u⁻¹ := (mul_assoc x r _).symm
    _ = (u : A) * ↑u⁻¹ := by rw [hu]
    _ = 1 := u.mul_inv

/-- The unique maximal two-sided ideal of a (not necessarily commutative) local ring `A`,
consisting of all nonunits of `A`. -/
def nonunitsTwoSidedIdeal (A : Type*) [Ring A] [IsLocalRing A] : Ideal A where
  __ := IsLocalRing.nonunitsAddSubmonoid A
  smul_mem' r _ hx := mul_mem_nonunits_left_of_isLocalRing r hx

instance instIsTwoSidedNonunitsTwoSidedIdeal (A : Type*) [Ring A] [IsLocalRing A] :
    (nonunitsTwoSidedIdeal A).IsTwoSided where
  mul_mem_of_left {_ b} ha := mul_mem_nonunits_right_of_isLocalRing ha b

@[simp, grind =]
theorem mem_nonunitsTwoSidedIdeal_iff {A : Type*} [Ring A] [IsLocalRing A] {a : A} :
    a ∈ nonunitsTwoSidedIdeal A ↔ ¬ IsUnit a :=
  Iff.rfl

/-- Every proper left ideal of a local ring `A` is contained in `nonunitsTwoSidedIdeal A`. -/
theorem le_nonunitsTwoSidedIdeal_of_ne_top {A : Type*} [Ring A] [IsLocalRing A]
    {I : Ideal A} (hI : I ≠ ⊤) :
    I ≤ nonunitsTwoSidedIdeal A := by
  intro x hx hux
  exact hI (I.eq_top_of_isUnit_mem hx hux)

/-- In a local ring `A`, `nonunitsTwoSidedIdeal A` equals the Jacobson radical `Ring.jacobson A`. -/
theorem nonunitsTwoSidedIdeal_eq_jacobson (A : Type*) [Ring A] [IsLocalRing A] :
    nonunitsTwoSidedIdeal A = Ring.jacobson A := by
  apply le_antisymm
  · intro x hx
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hyx : y * x ∈ nonunits A := mul_mem_nonunits_left_of_isLocalRing y hx
    have h1 : 1 - (-(y * x)) = 1 + y * x := sub_neg_eq_add 1 (y * x)
    rw [← h1]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(y * x))
      ((nonunitsTwoSidedIdeal A).neg_mem hyx)
  · exact le_nonunitsTwoSidedIdeal_of_ne_top (Ring.jacobson_lt_top A).ne

/-- A pair `(A, I)` is a *local pair* if `A` is a local ring and `I` is its unique maximal ideal
of nonunits. -/
def IsLocalPair (A : Type*) [Ring A] (I : Ideal A) : Prop :=
  ∃ _ : IsLocalRing A, I = nonunitsTwoSidedIdeal A

theorem isLocalPair_def (A : Type*) [Ring A] (I : Ideal A) :
    IsLocalPair A I = (∃ _ : IsLocalRing A, I = nonunitsTwoSidedIdeal A) :=
  rfl

/-- Every local pair is a Jacobson pair (`I ≤ Ring.jacobson A`). -/
theorem IsLocalPair.isJacobsonPair {A : Type*} [Ring A] {I : Ideal A} (h : IsLocalPair A I) :
    I ≤ Ring.jacobson A := by
  obtain ⟨_, rfl⟩ := h
  exact (nonunitsTwoSidedIdeal_eq_jacobson A).le

/-- **Lemma 2.5 (`\label{localmapsLocalrings}`)**: if `ϕ : A →+* B` is a local ring homomorphism
and `(B, J)` is a local pair, then `(A, J.comap ϕ)` is a local pair (`A` is a local ring with
maximal ideal `ϕ⁻¹(J)`). -/
theorem isLocalPair_comap_of_isLocalHom {A B : Type*} [Ring A] [Ring B]
    (ϕ : A →+* B) [IsLocalHom ϕ] {J : Ideal B} (hB : IsLocalPair B J) :
    IsLocalPair A (J.comap ϕ) := by
  obtain ⟨hlocB, rfl⟩ := hB
  have hlocA : IsLocalRing A := ϕ.domain_isLocalRing
  refine ⟨hlocA, ?_⟩
  ext a
  simp only [Ideal.mem_comap, mem_nonunitsTwoSidedIdeal_iff, isUnit_map_iff ϕ a]

end LocalRings

/-! ### 3. Filtrations and commutator filtrations (Subsections 2.7–2.8) -/

section Filtrations

/-- A *filtration* on a pair `(A, I)` is a descending sequence `F : ℕ → Ideal A` of two-sided
ideals with `F 0 = I` (corresponding to $I_1 = I$ in 1-indexed notation). -/
structure PairFiltration (A : Type*) [Ring A] (I : Ideal A) where
  /-- The `n`-th ideal of the filtration (`n = 0` corresponds to `I₁ = I`). -/
  ideal : ℕ → Ideal A
  /-- Each ideal in the filtration is two-sided. -/
  isTwoSided : ∀ n : ℕ, (ideal n).IsTwoSided
  /-- The initial ideal equals `I`. -/
  zero_eq : ideal 0 = I
  /-- The filtration is descending (`F (n + 1) ≤ F n`). -/
  antitone : Antitone ideal

instance {A : Type*} [Ring A] {I : Ideal A} (F : PairFiltration A I) (n : ℕ) :
    (F.ideal n).IsTwoSided :=
  F.isTwoSided n

instance {A : Type*} [Ring A] {I : Ideal A} : CoeFun (PairFiltration A I) (fun _ ↦ ℕ → Ideal A) :=
  ⟨PairFiltration.ideal⟩

/-- A pair `(A, I)` is *commutative with respect to* a filtration `F` (`F`-commutative) if
`[A, F n] ⊆ F (n + 1)` for all `n : ℕ`. -/
def PairFiltration.IsCommutative {A : Type*} [Ring A] {I : Ideal A}
    (F : PairFiltration A I) : Prop :=
  ∀ (n : ℕ) (a : A), ∀ x ∈ F n, a * x - x * a ∈ F (n + 1)

/-- The two-sided ideal generated by commutators `[A, K] = {a * x - x * a | a ∈ A, x ∈ K}`. -/
def commutatorStep (A : Type*) [Ring A] (K : Ideal A) : Ideal A :=
  (TwoSidedIdeal.span {z : A | ∃ (a : A) (x : A), x ∈ K ∧ z = a * x - x * a}).asIdeal

instance instIsTwoSidedCommutatorStep (A : Type*) [Ring A] (K : Ideal A) :
    (commutatorStep A K).IsTwoSided :=
  inferInstanceAs
    (TwoSidedIdeal.span {z : A | ∃ (a : A) (x : A), x ∈ K ∧ z = a * x - x * a}).asIdeal.IsTwoSided

/-- Membership of every commutator `a * x - x * a` (`x ∈ K`) in `commutatorStep A K`. -/
theorem commutator_mem_commutatorStep {A : Type*} [Ring A] {K : Ideal A}
    (a : A) {x : A} (hx : x ∈ K) :
    a * x - x * a ∈ commutatorStep A K :=
  TwoSidedIdeal.subset_span ⟨a, x, hx, rfl⟩

/-- Helper: `commutatorStep A K ≤ L` whenever `L` is two-sided and contains `[A, K]`. -/
theorem commutatorStep_le_of_forall_comm {A : Type*} [Ring A] {K L : Ideal A} [L.IsTwoSided]
    (h : ∀ (a : A), ∀ x ∈ K, a * x - x * a ∈ L) :
    commutatorStep A K ≤ L := by
  have hle : TwoSidedIdeal.span {z : A | ∃ (a : A) (x : A), x ∈ K ∧ z = a * x - x * a} ≤
      L.toTwoSided := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨a, x, hx, rfl⟩
    simpa using h a x hx
  intro z hz
  simpa using hle hz

/-- If `K` is a two-sided ideal, then `commutatorStep A K ≤ K`. -/
theorem commutatorStep_le {A : Type*} [Ring A] (K : Ideal A) [K.IsTwoSided] :
    commutatorStep A K ≤ K :=
  commutatorStep_le_of_forall_comm fun a _ hx ↦
    K.sub_mem (K.mul_mem_left a hx) (K.mul_mem_right a hx)

/-- Monotonicity of `commutatorStep A`. -/
theorem commutatorStep_mono {A : Type*} [Ring A] {K₁ K₂ : Ideal A} (h : K₁ ≤ K₂) :
    commutatorStep A K₁ ≤ commutatorStep A K₂ := by
  have hle : TwoSidedIdeal.span {z : A | ∃ (a : A) (x : A), x ∈ K₁ ∧ z = a * x - x * a} ≤
      TwoSidedIdeal.span {z : A | ∃ (a : A) (x : A), x ∈ K₂ ∧ z = a * x - x * a} := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨a, x, hx, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨a, x, h hx, rfl⟩
  intro z hz
  exact hle hz

/-- Recursive sequence of ideals `I⁽¹⁾, I⁽²⁾, ...` of the commutator filtration
(`commutatorIdeal A I 0 = I` and `commutatorIdeal A I (n + 1) = commutatorStep A ...`). -/
def commutatorIdeal (A : Type*) [Ring A] (I : Ideal A) : ℕ → Ideal A
  | 0 => I
  | n + 1 => commutatorStep A (commutatorIdeal A I n)

@[simp]
theorem commutatorIdeal_zero (A : Type*) [Ring A] (I : Ideal A) :
    commutatorIdeal A I 0 = I :=
  rfl

@[simp]
theorem commutatorIdeal_succ (A : Type*) [Ring A] (I : Ideal A) (n : ℕ) :
    commutatorIdeal A I (n + 1) = commutatorStep A (commutatorIdeal A I n) :=
  rfl

instance instIsTwoSidedCommutatorIdeal (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    ∀ n : ℕ, (commutatorIdeal A I n).IsTwoSided
  | 0 => ‹I.IsTwoSided›
  | n + 1 => by
    have := instIsTwoSidedCommutatorIdeal A I n
    exact instIsTwoSidedCommutatorStep A (commutatorIdeal A I n)

/-- The *commutator filtration* on a pair `(A, I)`. -/
def commutatorFiltration (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    PairFiltration A I where
  ideal := commutatorIdeal A I
  isTwoSided := instIsTwoSidedCommutatorIdeal A I
  zero_eq := rfl
  antitone := antitone_nat_of_succ_le fun n ↦ commutatorStep_le (commutatorIdeal A I n)

/-- Every pair `(A, I)` is commutative with respect to its commutator filtration. -/
theorem isCommutative_commutatorFiltration (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    (commutatorFiltration A I).IsCommutative :=
  fun _ a _ hx ↦ commutator_mem_commutatorStep a hx

/-- If `(A, I)` is `F`-commutative, then `I⁽ⁿ⁾ ≤ F n` for every `n : ℕ`. -/
theorem commutatorIdeal_le_of_isCommutative {A : Type*} [Ring A] {I : Ideal A}
    {F : PairFiltration A I} (hF : F.IsCommutative) :
    ∀ n : ℕ, commutatorIdeal A I n ≤ F n
  | 0 => (F.zero_eq).ge
  | n + 1 =>
    commutatorStep_le_of_forall_comm fun a x hx ↦
      hF n a x (commutatorIdeal_le_of_isCommutative hF n hx)

/-- Functoriality of the commutator filtration: for any morphism of pairs `ϕ : (A, I) → (B, J)`,
`ϕ(I⁽ⁿ⁾) ≤ J⁽ⁿ⁾` for every `n : ℕ`. -/
theorem map_commutatorIdeal_le {A B : Type*} [Ring A] [Ring B] {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    ∀ n : ℕ, (commutatorIdeal A I n).map ϕ ≤ commutatorIdeal B J n
  | 0 => Ideal.map_le_iff_le_comap.mpr (le_of_eq hϕ.symm)
  | n + 1 => by
    rw [Ideal.map_le_iff_le_comap]
    have ih : commutatorIdeal A I n ≤ (commutatorIdeal B J n).comap ϕ :=
      Ideal.map_le_iff_le_comap.mp (map_commutatorIdeal_le hϕ n)
    refine commutatorStep_le_of_forall_comm fun a x hx ↦ ?_
    change ϕ (a * x - x * a) ∈ commutatorIdeal B J (n + 1)
    rw [map_sub, map_mul, map_mul]
    exact commutator_mem_commutatorStep (ϕ a) (ih hx)

end Filtrations

/-! ### 4. Perfect pairs and the reflector $\digamma : \mathcal{P} \to \mathcal{P}_0$
(Subsection 3.1) -/

section PerfectPairs

/-- A pair `(A, I)` is *perfect* if it is separated with respect to its commutator filtration,
i.e., `⋂_{n ≥ 1} I⁽ⁿ⁾ = {0}`. -/
def IsPerfectPair (A : Type*) [Ring A] (I : Ideal A) : Prop :=
  (⨅ n : ℕ, commutatorIdeal A I n) = ⊥

theorem isPerfectPair_def (A : Type*) [Ring A] (I : Ideal A) :
    IsPerfectPair A I = ((⨅ n : ℕ, commutatorIdeal A I n) = ⊥) :=
  rfl

/-- Every commutative pair is automatically perfect (`I⁽²⁾ = ⊥`). -/
theorem isPerfectPair_of_commRing (A : Type*) [CommRing A] (I : Ideal A) :
    IsPerfectPair A I := by
  rw [isPerfectPair_def, eq_bot_iff]
  refine (iInf_le (commutatorIdeal A I) 1).trans ?_
  exact commutatorStep_le_of_forall_comm fun a x _ ↦ by simp [mul_comm]

/-- The two-sided ideal `⋂_{n ≥ 1} I⁽ⁿ⁾` of a pair `(A, I)`. -/
def perfectCore (A : Type*) [Ring A] (I : Ideal A) : Ideal A :=
  ⨅ n : ℕ, commutatorIdeal A I n

instance instIsTwoSidedPerfectCore (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    (perfectCore A I).IsTwoSided :=
  inferInstanceAs (⨅ n : ℕ, commutatorIdeal A I n).IsTwoSided

theorem perfectCore_le (A : Type*) [Ring A] (I : Ideal A) :
    perfectCore A I ≤ I :=
  iInf_le (commutatorIdeal A I) 0

/-- The underlying ring `A ⧸ ⋂_{n ≥ 1} I⁽ⁿ⁾` of the reflector $\digamma(A, I)$. -/
abbrev PerfectQuotRing (A : Type*) [Ring A] (I : Ideal A) : Type _ :=
  A ⧸ perfectCore A I

/-- The ideal `I ⧸ ⋂_{n ≥ 1} I⁽ⁿ⁾` of the reflector $\digamma(A, I)$. -/
def perfectQuotIdeal (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    Ideal (PerfectQuotRing A I) :=
  I.map (Ideal.Quotient.mk (perfectCore A I))

instance instIsTwoSidedPerfectQuotIdeal (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    (perfectQuotIdeal A I).IsTwoSided where
  mul_mem_of_left {z y} hz := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (I.mul_mem_right r ha)

/-- The canonical quotient homomorphism `A →+* PerfectQuotRing A I` is a morphism of pairs
`(A, I) → (PerfectQuotRing A I, perfectQuotIdeal A I)`. -/
theorem isPairHom_perfectQuotMk (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsPairHom I (perfectQuotIdeal A I) (Ideal.Quotient.mk (perfectCore A I)) :=
  isPairHom_quotientLift (perfectCore_le A I)

/-- Pushing `commutatorIdeal A I n` forward along `Ideal.Quotient.mk (perfectCore A I)` yields
`commutatorIdeal (PerfectQuotRing A I) (perfectQuotIdeal A I) n`. -/
theorem map_commutatorIdeal_perfectQuotMk (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    ∀ n : ℕ,
      (commutatorIdeal A I n).map (Ideal.Quotient.mk (perfectCore A I)) =
        commutatorIdeal (PerfectQuotRing A I) (perfectQuotIdeal A I) n
  | 0 => rfl
  | n + 1 => by
    apply le_antisymm
    · exact map_commutatorIdeal_le (isPairHom_perfectQuotMk A I) (n + 1)
    · have : ((commutatorIdeal A I (n + 1)).map
          (Ideal.Quotient.mk (perfectCore A I))).IsTwoSided :=
        { mul_mem_of_left := fun {z y} hz ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            obtain ⟨a, ha, rfl⟩ :=
              (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
            rw [← map_mul]
            exact Ideal.mem_map_of_mem _ ((commutatorIdeal A I (n + 1)).mul_mem_right r ha) }
      refine commutatorStep_le_of_forall_comm fun a x hx ↦ ?_
      rw [← map_commutatorIdeal_perfectQuotMk A I n] at hx
      obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨x₀, hx₀, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Ideal.mem_map_of_mem _ (commutator_mem_commutatorStep a₀ hx₀)

/-- The reflector $\digamma(A, I)$ is always a perfect pair. -/
theorem isPerfectPair_perfectQuot (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsPerfectPair (PerfectQuotRing A I) (perfectQuotIdeal A I) := by
  rw [isPerfectPair_def, eq_bot_iff]
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_iInf.mpr fun n ↦ ?_
  have hmem : Ideal.Quotient.mk (perfectCore A I) a ∈
      (commutatorIdeal A I n).map (Ideal.Quotient.mk (perfectCore A I)) := by
    rw [map_commutatorIdeal_perfectQuotMk]
    exact Ideal.mem_iInf.mp hz n
  obtain ⟨b, hb, hba⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
  have hsub : b - a ∈ perfectCore A I := (Ideal.Quotient.eq).mp hba
  have ha' : a = b - (b - a) := (sub_sub_cancel b a).symm
  rw [ha']
  exact (commutatorIdeal A I n).sub_mem hb (Ideal.mem_iInf.mp hsub n)

/-- If `(A, I)` is a Jacobson pair (`I ≤ Ring.jacobson A`), then $\digamma(A, I)$ is also a
Jacobson pair. -/
theorem isJacobsonPair_perfectQuot {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson A) :
    perfectQuotIdeal A I ≤ Ring.jacobson (PerfectQuotRing A I) := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hu : IsUnit (1 + r * a) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hI ha) r
  simpa using hu.map (Ideal.Quotient.mk (perfectCore A I))

/-- If `(A, I)` is a local pair, then $\digamma(A, I)$ is also a local pair. -/
theorem isLocalPair_perfectQuot {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hI : IsLocalPair A I) :
    IsLocalPair (PerfectQuotRing A I) (perfectQuotIdeal A I) := by
  obtain ⟨hlocA, rfl⟩ := hI
  let K := perfectCore A (nonunitsTwoSidedIdeal A)
  have hne : K ≠ ⊤ := by
    intro htop
    have h1K : (1 : A) ∈ K := by
      rw [htop]
      exact Submodule.mem_top
    have h1 : (1 : A) ∈ nonunitsTwoSidedIdeal A :=
      perfectCore_le A (nonunitsTwoSidedIdeal A) h1K
    exact h1 isUnit_one
  have : Nontrivial (A ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hlocQ : IsLocalRing (A ⧸ K) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  refine ⟨hlocQ, ?_⟩
  ext z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [perfectQuotIdeal, K, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
    mem_nonunitsTwoSidedIdeal_iff]
  constructor
  · rintro ⟨b, hb, hba⟩ hu
    have hsub : b - a ∈ nonunitsTwoSidedIdeal A :=
      perfectCore_le A (nonunitsTwoSidedIdeal A) ((Ideal.Quotient.eq).mp hba)
    have ha_nu : a ∈ nonunitsTwoSidedIdeal A := by
      have ha' : a = b - (b - a) := (sub_sub_cancel b a).symm
      rw [ha']
      exact (nonunitsTwoSidedIdeal A).sub_mem hb hsub
    obtain ⟨u, huq⟩ := hu
    obtain ⟨c, hc⟩ :=
      Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ perfectCore A (nonunitsTwoSidedIdeal A))
    have hmulq : Ideal.Quotient.mk (perfectCore A (nonunitsTwoSidedIdeal A)) (a * c) = 1 := by
      rw [map_mul, ← huq, hc, u.mul_inv]
    have hsub1 : a * c - 1 ∈ nonunitsTwoSidedIdeal A :=
      perfectCore_le A (nonunitsTwoSidedIdeal A)
        ((Ideal.Quotient.eq).mp (hmulq.trans (map_one _).symm))
    have hsub1' : 1 - a * c ∈ nonunitsTwoSidedIdeal A := by
      have hneg := (nonunitsTwoSidedIdeal A).neg_mem hsub1
      convert hneg using 1
      abel
    have hac_unit : IsUnit (a * c) := by
      have heq : 1 - (1 - a * c) = a * c := sub_sub_cancel 1 (a * c)
      rw [← heq]
      exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (1 - a * c) hsub1'
    exact ha_nu (isUnit_of_mul_eq_one_right_of_isLocalRing (y := c * ↑hac_unit.unit⁻¹) (by
      calc
        a * (c * ↑hac_unit.unit⁻¹) = (a * c) * ↑hac_unit.unit⁻¹ := (mul_assoc a c _).symm
        _ = (hac_unit.unit : A) * ↑hac_unit.unit⁻¹ := by rw [hac_unit.unit_spec]
        _ = 1 := hac_unit.unit.mul_inv))
  · intro hnu
    refine ⟨a, ?_, rfl⟩
    intro hu
    exact hnu (hu.map _)

/-- Universal property of $\digamma : \mathcal{P} \to \mathcal{P}_0$ (left adjoint to inclusion
$\mathcal{P}_0 \hookrightarrow \mathcal{P}$): any morphism of pairs `ϕ : (A, I) → (B, J)` into a
perfect pair `(B, J)` factors through `Ideal.Quotient.mk (perfectCore A I)`. -/
def perfectQuotLift {A B : Type*} [Ring A] [Ring B] {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (hB : IsPerfectPair B J)
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    PerfectQuotRing A I →+* B :=
  Ideal.Quotient.lift (perfectCore A I) ϕ fun a ha ↦ by
    have hmem : ϕ a ∈ ⨅ n : ℕ, commutatorIdeal B J n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      exact map_commutatorIdeal_le hϕ n (Ideal.mem_map_of_mem ϕ (Ideal.mem_iInf.mp ha n))
    rw [isPerfectPair_def] at hB
    rw [hB, Ideal.mem_bot] at hmem
    exact hmem

@[simp, grind =]
theorem perfectQuotLift_mk {A B : Type*} [Ring A] [Ring B] {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (hB : IsPerfectPair B J)
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) (a : A) :
    perfectQuotLift hB hϕ (Ideal.Quotient.mk (perfectCore A I) a) = ϕ a :=
  rfl

/-- `perfectQuotLift hB hϕ` is a morphism of pairs
`(PerfectQuotRing A I, perfectQuotIdeal A I) → (B, J)`. -/
theorem isPairHom_perfectQuotLift {A B : Type*} [Ring A] [Ring B] {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (hB : IsPerfectPair B J)
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    IsPairHom (perfectQuotIdeal A I) J (perfectQuotLift hB hϕ) := by
  rw [isPairHom_iff]
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [perfectQuotLift_mk, isPairHom_iff.mp hϕ a,
    ← isPairHom_iff.mp (isPairHom_perfectQuotMk A I) a]

/-- Uniqueness of the universal factorization through $\digamma(A, I)$. -/
theorem existsUnique_perfectQuotLift {A B : Type*} [Ring A] [Ring B] {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (hB : IsPerfectPair B J)
    {ϕ : A →+* B} (hϕ : IsPairHom I J ϕ) :
    ∃! ψ : PerfectQuotRing A I →+* B,
      IsPairHom (perfectQuotIdeal A I) J ψ ∧
        ψ.comp (Ideal.Quotient.mk (perfectCore A I)) = ϕ := by
  refine ⟨perfectQuotLift hB hϕ, ⟨isPairHom_perfectQuotLift hB hϕ, rfl⟩, ?_⟩
  rintro ψ ⟨_, hcomp⟩
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun hcomp a

end PerfectPairs

end Papers.arxiv_2101_08098
