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

public import Papers.arxiv_2101_08098.SimpleExtension

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Left Factorization Extensions (`LFext(A, I)`) and Directedness

This module formalizes Subsection 3.4 (Lemma 3.3, `\label{directedN}`) of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`):

1. **LF-extensions (`LFExtensionChain`, `LFExtension`)**: a finite composition of simple
   LF-extensions starting from a pair `(A, I)`. Every LF-extension `(B, J)` of a perfect pair
   `(A, I)` is a morphism of pairs `(A, I) → (B, J)` preserving perfectness, inducing an
   isomorphism on residue rings `A ⧸ I ≃+* B ⧸ J`, and preserving local pairs.
2. **Preorder and uniqueness of morphisms (Lemma 3.3(i), `\label{directedN}`)**: `E₁ ≤ E₂` holds
   when there exists a morphism of pairs `ψ : (E₁.Carrier, E₁.ideal) → (E₂.Carrier, E₂.ideal)`
   with `ψ.comp E₁.hom = E₂.hom`. For any two LF-extensions `E₁, E₂` of a perfect pair `(A, I)`,
   there is at most one such morphism `ψ` (`LFExtension.hom_unique`), so mutually dominating
   LF-extensions are uniquely isomorphic (`LFExtension.ringEquivOfAntisymm`).
3. **Directedness of `LFext(A, I)` (Lemma 3.3(ii), `\label{directedN}`)**: any two LF-extensions
   `E₁, E₂` of a perfect pair `(A, I)` admit a common upper bound `E₃` (`LFExtension.directed`),
   equipping `LFExtension A I` with `IsDirected (LFExtension A I) (· ≤ ·)`.
4. **Universal lifting to left Henselian perfect pairs**: any morphism of pairs `(A, I) → (B, K)`
   into a left Henselian perfect pair `(B, K)` extends uniquely along every `E : LFExtension A I`
   (`LFExtension.existsUnique_liftToLeftHenselian`).

## Main declarations

* `Papers.«arxiv-2101.08098».LFExtensionChain`, `Papers.«arxiv-2101.08098».LFExtension`:
  finite compositions of simple LF-extensions forming `LFext(A, I)`.
* `Papers.«arxiv-2101.08098».LFExtension.isPairHom`,
  `Papers.«arxiv-2101.08098».LFExtension.isPerfectPair`,
  `Papers.«arxiv-2101.08098».LFExtension.quotientMap_bijective`,
  `Papers.«arxiv-2101.08098».LFExtension.isLocalPair`: structural invariants of LF-extensions.
* `Papers.«arxiv-2101.08098».LFExtension.hom_unique`,
  `Papers.«arxiv-2101.08098».LFExtension.existsUnique_hom_of_le`: Lemma 3.3(i)
  (`\label{directedN}`).
* `Papers.«arxiv-2101.08098».LFExtension.directed`,
  `Papers.«arxiv-2101.08098».instIsDirectedLFExtension`: Lemma 3.3(ii) (`\label{directedN}`).
* `Papers.«arxiv-2101.08098».LFExtension.liftToLeftHenselian`,
  `Papers.«arxiv-2101.08098».LFExtension.existsUnique_liftToLeftHenselian`: unique extension of
  morphisms into left Henselian perfect pairs across finite LF-extension chains.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 3.4 (*LF-extensions*, `\label{directedN}`): `LFExtensionChain`, `LFExtension`,
    `instPreorderLFExtension`, `LFExtension.hom_unique`, `LFExtension.existsUnique_hom_of_le`,
    `LFExtension.ringEquivOfAntisymm`, `LFExtension.directed`, `instIsDirectedLFExtension`.
  - Subsection 3.5 (`\label{NHenselCom}`, universal property preparation):
    `LFExtension.liftToLeftHenselian`, `LFExtension.existsUnique_liftToLeftHenselian`.
  - Subsection 3.7 (`\label{NHensellocal}`, finite-chain preservation):
    `LFExtension.isLocalPair`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2101_08098

open Polynomial

/-! ### 1. Finite chains of simple LF-extensions (`LFext(A, I)`) -/

section LFExtensions

/-- Inductive witness that a ring homomorphism `ϕ : A →+* B` with `IsPairHom I J ϕ` is obtained
by a finite sequence of simple LF-extensions starting from `(A, I)`. -/
inductive LFExtensionChain {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided] :
    ∀ {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided], (A →+* B) → Type (u + 1)
  | nil : LFExtensionChain (I := I) (J := I) (RingHom.id A)
  | cons {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided] {ϕ : A →+* B}
      (c : LFExtensionChain (I := I) (J := J) ϕ)
      {F : B[X]} (hF : F.Monic)
      {f₁ f₂ : (B ⧸ J)[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
      (hcop : IsLeftCoprime f₁ f₂)
      (hFbar : F.map (Ideal.Quotient.mk J) = f₁ * f₂) :
      LFExtensionChain (I := I) (J := simpleLFExtensionIdeal hf₁ hf₂ hFbar)
        ((simpleLFExtensionHom hf₁ hf₂ hFbar).comp ϕ)

/-- An element of `LFext(A, I)`: a pair `(Carrier, ideal)` in `Type u` equipped with a morphism of
pairs `hom : (A, I) → (Carrier, ideal)` decomposed into finitely many simple LF-extensions. -/
structure LFExtension (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] : Type (u + 1) where
  /-- Underlying ring of the LF-extension. -/
  Carrier : Type u
  /-- Unital associative ring structure on `Carrier`. -/
  [instRing : Ring Carrier]
  /-- Two-sided ideal of the extended pair. -/
  ideal : Ideal Carrier
  /-- Two-sided ideal instance on `ideal`. -/
  [instIsTwoSided : ideal.IsTwoSided]
  /-- Canonical morphism of pairs from `(A, I)` to `(Carrier, ideal)`. -/
  hom : A →+* Carrier
  /-- Finite decomposition into simple LF-extensions. -/
  chain : LFExtensionChain (I := I) (J := ideal) hom

instance {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided] (E : LFExtension A I) :
    Ring E.Carrier :=
  E.instRing

instance {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided] (E : LFExtension A I) :
    E.ideal.IsTwoSided :=
  E.instIsTwoSided

/-- The trivial (zero-step) LF-extension `id : (A, I) → (A, I)`. -/
def LFExtension.nil (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] : LFExtension A I where
  Carrier := A
  ideal := I
  hom := RingHom.id A
  chain := .nil

instance instNonemptyLFExtension (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    Nonempty (LFExtension A I) :=
  ⟨LFExtension.nil A I⟩

/-- Appending a single simple LF-extension step to an existing `E : LFExtension A I`. -/
noncomputable def LFExtension.extend {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (E : LFExtension A I) {F : E.Carrier[X]} (hF : F.Monic)
    {f₁ f₂ : (E.Carrier ⧸ E.ideal)[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hcop : IsLeftCoprime f₁ f₂)
    (hFbar : F.map (Ideal.Quotient.mk E.ideal) = f₁ * f₂) :
    LFExtension A I where
  Carrier := SimpleLFExtensionRing hf₁ hf₂ hFbar
  ideal := simpleLFExtensionIdeal hf₁ hf₂ hFbar
  hom := (simpleLFExtensionHom hf₁ hf₂ hFbar).comp E.hom
  chain := .cons E.chain hF hf₁ hf₂ hcop hFbar

/-- Every `LFExtensionChain` morphism is a morphism of pairs. -/
theorem LFExtensionChain.isPairHom {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided] {ϕ : A →+* B}
    (c : LFExtensionChain (I := I) (J := J) ϕ) : IsPairHom I J ϕ := by
  induction c with
  | nil => exact IsPairHom.id I
  | cons _ _ hf₁ hf₂ _ hFbar ih =>
    exact (isPairHom_simpleLFExtensionHom hf₁ hf₂ hFbar).comp ih

/-- Every `E : LFExtension A I` carries a morphism of pairs
`E.hom : (A, I) → (E.Carrier, E.ideal)`. -/
theorem LFExtension.isPairHom {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (E : LFExtension A I) :
    IsPairHom I E.ideal E.hom :=
  E.chain.isPairHom

/-- Every `LFExtensionChain` starting from a perfect pair `(A, I)` ends at a perfect pair. -/
theorem LFExtensionChain.isPerfectPair {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsPerfectPair A I)
    {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided] {ϕ : A →+* B}
    (c : LFExtensionChain (I := I) (J := J) ϕ) : IsPerfectPair B J := by
  induction c with
  | nil => exact hA
  | cons _ _ hf₁ hf₂ _ hFbar _ => exact isPerfectPair_simpleLFExtension hf₁ hf₂ hFbar

/-- Every LF-extension of a perfect pair is a perfect pair. -/
theorem LFExtension.isPerfectPair {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsPerfectPair A I) (E : LFExtension A I) :
    IsPerfectPair E.Carrier E.ideal :=
  E.chain.isPerfectPair hA

/-- Every `LFExtensionChain` induces a surjective residual ring homomorphism `A ⧸ I →+* B ⧸ J`. -/
theorem LFExtensionChain.quotientMap_surjective {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided] {ϕ : A →+* B}
    (c : LFExtensionChain (I := I) (J := J) ϕ) :
    Function.Surjective c.isPairHom.quotientMap := by
  induction c with
  | nil =>
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I a, IsPairHom.quotientMap_mk _ a⟩
  | cons c _ hf₁ hf₂ _ hFbar ih =>
    intro w
    obtain ⟨z, hz⟩ := quotientMap_simpleLFExtensionHom_surjective hf₁ hf₂ hFbar w
    obtain ⟨x, hx⟩ := ih z
    refine ⟨x, ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : c.isPairHom.quotientMap (Ideal.Quotient.mk I a) = z := hx
    rw [IsPairHom.quotientMap_mk] at h1 ⊢
    rw [← hz, ← h1, IsPairHom.quotientMap_mk]
    rfl

/-- For any `E : LFExtension A I`, the induced residual map `A ⧸ I →+* E.Carrier ⧸ E.ideal` is
bijective (a ring isomorphism). -/
theorem LFExtension.quotientMap_bijective {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (E : LFExtension A I) :
    Function.Bijective E.isPairHom.quotientMap :=
  ⟨E.isPairHom.quotientMap_injective, E.chain.quotientMap_surjective⟩

/-- Every `LFExtensionChain` starting from a local pair `(A, I)` ends at a local pair. -/
theorem LFExtensionChain.isLocalPair {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsLocalPair A I)
    {B : Type u} [Ring B] {J : Ideal B} [J.IsTwoSided] {ϕ : A →+* B}
    (c : LFExtensionChain (I := I) (J := J) ϕ) : IsLocalPair B J := by
  induction c with
  | nil => exact hA
  | cons _ _ hf₁ hf₂ _ hFbar ih =>
    exact isLocalPair_simpleLFExtension ih hf₁ hf₂ hFbar

/-- Every LF-extension of a local pair is a local pair. -/
theorem LFExtension.isLocalPair {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsLocalPair A I) (E : LFExtension A I) :
    IsLocalPair E.Carrier E.ideal :=
  E.chain.isLocalPair hA

/-! ### 2. Preorder and uniqueness of morphisms (Lemma 3.3(i), `\label{directedN}`) -/

/-- `E₁ ≤ E₂` on `LFExtension A I` means there exists a morphism of pairs
`ψ : (E₁.Carrier, E₁.ideal) → (E₂.Carrier, E₂.ideal)` satisfying `ψ.comp E₁.hom = E₂.hom`. -/
instance instLELFExtension (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    LE (LFExtension A I) where
  le E₁ E₂ := ∃ ψ : E₁.Carrier →+* E₂.Carrier,
    IsPairHom E₁.ideal E₂.ideal ψ ∧ ψ.comp E₁.hom = E₂.hom

instance instPreorderLFExtension (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    Preorder (LFExtension A I) where
  le_refl E := ⟨RingHom.id E.Carrier, IsPairHom.id E.ideal, RingHom.id_comp E.hom⟩
  le_trans E₁ E₂ E₃ h₁₂ h₂₃ := by
    obtain ⟨ψ₁₂, hp₁₂, hc₁₂⟩ := h₁₂
    obtain ⟨ψ₂₃, hp₂₃, hc₂₃⟩ := h₂₃
    exact ⟨ψ₂₃.comp ψ₁₂, hp₂₃.comp hp₁₂, by rw [RingHom.comp_assoc, hc₁₂, hc₂₃]⟩

private lemma isJacobsonPair_of_cons_chain_hom {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {B₁ B₂ : Type u} [Ring B₁] [Ring B₂] {J₁ : Ideal B₁} {J₂ : Ideal B₂}
    [J₁.IsTwoSided] [J₂.IsTwoSided] {ϕ₁ : A →+* B₁} {ϕ₂ : A →+* B₂}
    (c₁ : LFExtensionChain (I := I) (J := J₁) ϕ₁)
    (c₂ : LFExtensionChain (I := I) (J := J₂) ϕ₂)
    (hJ₁ : IsJacobsonPair B₁ J₁)
    {ψ : B₁ →+* B₂} (hcomp : ψ.comp ϕ₁ = ϕ₂) :
    IsJacobsonPair B₂ J₂ := by
  cases c₂ with
  | nil =>
    intro x hx
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    have hx₁ : ϕ₁ x ∈ J₁ := (isPairHom_iff.mp c₁.isPairHom x).mpr hx
    have hu₁ : IsUnit (1 + ϕ₁ r * ϕ₁ x) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hJ₁ hx₁) (ϕ₁ r)
    have himg : ψ (1 + ϕ₁ r * ϕ₁ x) = 1 + r * x := by
      rw [map_add, map_one, map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hcomp]
      rfl
    rw [← himg]
    exact hu₁.map ψ
  | cons _ _ _ _ _ _ =>
    exact isJacobsonPair_simpleLFExtension _ _ _

private lemma LFExtensionChain.hom_unique {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsPerfectPair A I)
    {B₁ B₂ : Type u} [Ring B₁] [Ring B₂] {J₁ : Ideal B₁} {J₂ : Ideal B₂}
    [J₁.IsTwoSided] [J₂.IsTwoSided] {ϕ₁ : A →+* B₁} {ϕ₂ : A →+* B₂}
    (c₁ : LFExtensionChain (I := I) (J := J₁) ϕ₁)
    (c₂ : LFExtensionChain (I := I) (J := J₂) ϕ₂)
    {ψ₁ ψ₂ : B₁ →+* B₂}
    (hψ₁ : IsPairHom J₁ J₂ ψ₁) (hc₁ : ψ₁.comp ϕ₁ = ϕ₂)
    (hψ₂ : IsPairHom J₁ J₂ ψ₂) (hc₂ : ψ₂.comp ϕ₁ = ϕ₂) :
    ψ₁ = ψ₂ := by
  induction c₁ with
  | nil =>
    rw [← RingHom.comp_id ψ₁, hc₁, ← RingHom.comp_id ψ₂, hc₂]
  | @cons B' _ J' _ ϕ' c' F hF f₁ f₂ hf₁ hf₂ hcop hFbar ih =>
    let Φ := simpleLFExtensionHom hf₁ hf₂ hFbar
    let hΦ := isPairHom_simpleLFExtensionHom hf₁ hf₂ hFbar
    have hprev : ψ₁.comp Φ = ψ₂.comp Φ :=
      ih (hψ₁.comp hΦ) (by rw [RingHom.comp_assoc]; exact hc₁)
        (hψ₂.comp hΦ) (by rw [RingHom.comp_assoc]; exact hc₂)
    have hJ₂_jac : IsJacobsonPair B₂ J₂ :=
      isJacobsonPair_of_cons_chain_hom (.cons c' hF hf₁ hf₂ hcop hFbar) c₂
        (isJacobsonPair_simpleLFExtension hf₁ hf₂ hFbar) hc₁
    have hB₂_perf : IsPerfectPair B₂ J₂ := c₂.isPerfectPair hA
    let χ := ψ₁.comp Φ
    have hχ : IsPairHom _ J₂ χ := hψ₁.comp hΦ
    let G₁ := (simpleLFFactor₁ hf₁ hf₂ hFbar).map ψ₁
    let G₂ := (simpleLFFactor₂ hf₁ hf₂ hFbar).map ψ₁
    have hG₁ : G₁.Monic := (simpleLFFactor₁_monic hf₁ hf₂ hFbar).map ψ₁
    have hG₂ : G₂.Monic := (simpleLFFactor₂_monic hf₁ hf₂ hFbar).map ψ₁
    have hFG : F.map χ = G₁ * G₂ := by
      dsimp [G₁, G₂, χ]
      rw [← Polynomial.map_mul, ← map_simpleLFExtensionHom_eq_mul hf₁ hf₂ hFbar,
        Polynomial.map_map]
    have hquot : hψ₁.quotientMap.comp hΦ.quotientMap = hχ.quotientMap := by
      ext z
      rfl
    have hG₁b : G₁.map (Ideal.Quotient.mk J₂) = f₁.map hχ.quotientMap := by
      have hq : (Ideal.Quotient.mk J₂).comp ψ₁ = hψ₁.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [G₁]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map,
        simpleLFFactor₁_map_quotient hf₁ hf₂ hFbar, Polynomial.map_map, hquot]
    have hG₂b : G₂.map (Ideal.Quotient.mk J₂) = f₂.map hχ.quotientMap := by
      have hq : (Ideal.Quotient.mk J₂).comp ψ₁ = hψ₁.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [G₂]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map,
        simpleLFFactor₂_map_quotient hf₁ hf₂ hFbar, Polynomial.map_map, hquot]
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_simpleLFExtensionLift hF hf₁ hf₂ hcop hFbar hB₂_perf hJ₂_jac hχ
        hG₁ hG₂ hFG hG₁b hG₂b
    exact (huniq ψ₁ ⟨hψ₁, rfl⟩).trans (huniq ψ₂ ⟨hψ₂, hprev.symm⟩).symm

/-- **Lemma 3.3(i) (`\label{directedN}`)**: for any two LF-extensions `E₁, E₂` of a perfect pair
`(A, I)`, there exists at most one morphism of pairs
`ψ : (E₁.Carrier, E₁.ideal) → (E₂.Carrier, E₂.ideal)` satisfying `ψ.comp E₁.hom = E₂.hom`. -/
theorem LFExtension.hom_unique {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    {ψ₁ ψ₂ : E₁.Carrier →+* E₂.Carrier}
    (hψ₁ : IsPairHom E₁.ideal E₂.ideal ψ₁) (hc₁ : ψ₁.comp E₁.hom = E₂.hom)
    (hψ₂ : IsPairHom E₁.ideal E₂.ideal ψ₂) (hc₂ : ψ₂.comp E₁.hom = E₂.hom) :
    ψ₁ = ψ₂ :=
  E₁.chain.hom_unique hA E₂.chain hψ₁ hc₁ hψ₂ hc₂

/-- When `E₁ ≤ E₂` in `LFext(A, I)` over a perfect pair `(A, I)`, there exists a unique morphism
of pairs `ψ : (E₁.Carrier, E₁.ideal) → (E₂.Carrier, E₂.ideal)` with `ψ.comp E₁.hom = E₂.hom`. -/
theorem LFExtension.existsUnique_hom_of_le {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I} (h : E₁ ≤ E₂) :
    ∃! ψ : E₁.Carrier →+* E₂.Carrier,
      IsPairHom E₁.ideal E₂.ideal ψ ∧ ψ.comp E₁.hom = E₂.hom := by
  obtain ⟨ψ, hψ, hc⟩ := h
  exact ⟨ψ, ⟨hψ, hc⟩, fun ψ' ⟨hψ', hc'⟩ ↦ E₁.hom_unique hA hψ' hc' hψ hc⟩

/-- Antisymmetry up to unique isomorphism on `LFext(A, I)`: if `E₁ ≤ E₂` and `E₂ ≤ E₁`, then
`E₁.Carrier` and `E₂.Carrier` are uniquely isomorphic as pairs over `(A, I)`. -/
theorem LFExtension.existsUnique_ringEquiv_of_le_of_le {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    (h₁₂ : E₁ ≤ E₂) (h₂₁ : E₂ ≤ E₁) :
    ∃! e : E₁.Carrier ≃+* E₂.Carrier,
      IsPairHom E₁.ideal E₂.ideal (e : E₁.Carrier →+* E₂.Carrier) ∧
        (e : E₁.Carrier →+* E₂.Carrier).comp E₁.hom = E₂.hom := by
  obtain ⟨ψ₁₂, hp₁₂, hc₁₂⟩ := h₁₂
  obtain ⟨ψ₂₁, hp₂₁, hc₂₁⟩ := h₂₁
  have h212 : ψ₂₁.comp ψ₁₂ = RingHom.id E₁.Carrier :=
    E₁.hom_unique hA (hp₂₁.comp hp₁₂) (by rw [RingHom.comp_assoc, hc₁₂, hc₂₁])
      (IsPairHom.id E₁.ideal) (RingHom.id_comp E₁.hom)
  have h121 : ψ₁₂.comp ψ₂₁ = RingHom.id E₂.Carrier :=
    E₂.hom_unique hA (hp₁₂.comp hp₂₁) (by rw [RingHom.comp_assoc, hc₂₁, hc₁₂])
      (IsPairHom.id E₂.ideal) (RingHom.id_comp E₂.hom)
  let e : E₁.Carrier ≃+* E₂.Carrier :=
    { toFun := ψ₁₂
      invFun := ψ₂₁
      left_inv := DFunLike.congr_fun h212
      right_inv := DFunLike.congr_fun h121
      map_mul' := ψ₁₂.map_mul
      map_add' := ψ₁₂.map_add }
  refine ⟨e, ⟨hp₁₂, hc₁₂⟩, fun e' ⟨hp', hc'⟩ ↦ ?_⟩
  ext x
  exact DFunLike.congr_fun (E₁.hom_unique hA hp' hc' hp₁₂ hc₁₂) x

/-! ### 3. Directedness of `LFext(A, I)` (Lemma 3.3(ii), `\label{directedN}`) -/

private lemma LFExtensionChain.exists_common_extension {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (E₂ : LFExtension A I)
    {B₁ : Type u} [Ring B₁] {J₁ : Ideal B₁} [J₁.IsTwoSided] {ϕ₁ : A →+* B₁}
    (c₁ : LFExtensionChain (I := I) (J := J₁) ϕ₁) :
    ∃ (E₃ : LFExtension A I) (ψ₁ : B₁ →+* E₃.Carrier),
      IsPairHom J₁ E₃.ideal ψ₁ ∧ ψ₁.comp ϕ₁ = E₃.hom ∧ E₂ ≤ E₃ := by
  induction c₁ with
  | nil =>
    exact ⟨E₂, E₂.hom, E₂.isPairHom, RingHom.comp_id E₂.hom, le_rfl⟩
  | @cons B' _ J' _ ϕ' _ F hF f₁ f₂ hf₁ hf₂ hcop hFbar ih =>
    obtain ⟨E', ψ', hψ', hc', hE₂'⟩ := ih
    let G : E'.Carrier[X] := F.map ψ'
    let g₁ : (E'.Carrier ⧸ E'.ideal)[X] := f₁.map hψ'.quotientMap
    let g₂ : (E'.Carrier ⧸ E'.ideal)[X] := f₂.map hψ'.quotientMap
    have hG : G.Monic := hF.map ψ'
    have hg₁ : g₁.Monic := hf₁.map hψ'.quotientMap
    have hg₂ : g₂.Monic := hf₂.map hψ'.quotientMap
    have hcop_g : IsLeftCoprime g₁ g₂ := hcop.map hψ'.quotientMap
    have hGbar : G.map (Ideal.Quotient.mk E'.ideal) = g₁ * g₂ := by
      have hq : (Ideal.Quotient.mk E'.ideal).comp ψ' =
          hψ'.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [G, g₁, g₂]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map, hFbar, Polynomial.map_mul]
    let Φ_F := simpleLFExtensionHom hf₁ hf₂ hFbar
    let Φ_G := simpleLFExtensionHom hg₁ hg₂ hGbar
    let hΦ_G := isPairHom_simpleLFExtensionHom hg₁ hg₂ hGbar
    let χ : B' →+* SimpleLFExtensionRing hg₁ hg₂ hGbar := Φ_G.comp ψ'
    have hχ : IsPairHom J' (simpleLFExtensionIdeal hg₁ hg₂ hGbar) χ := hΦ_G.comp hψ'
    have hFG : F.map χ = simpleLFFactor₁ hg₁ hg₂ hGbar * simpleLFFactor₂ hg₁ hg₂ hGbar := by
      dsimp [χ]
      rw [← Polynomial.map_map]
      exact map_simpleLFExtensionHom_eq_mul hg₁ hg₂ hGbar
    have hquot : hΦ_G.quotientMap.comp hψ'.quotientMap = hχ.quotientMap := by
      ext z
      rfl
    have hG₁b : (simpleLFFactor₁ hg₁ hg₂ hGbar).map
        (Ideal.Quotient.mk (simpleLFExtensionIdeal hg₁ hg₂ hGbar)) =
        f₁.map hχ.quotientMap := by
      rw [simpleLFFactor₁_map_quotient hg₁ hg₂ hGbar]
      dsimp [g₁]
      rw [Polynomial.map_map, hquot]
    have hG₂b : (simpleLFFactor₂ hg₁ hg₂ hGbar).map
        (Ideal.Quotient.mk (simpleLFExtensionIdeal hg₁ hg₂ hGbar)) =
        f₂.map hχ.quotientMap := by
      rw [simpleLFFactor₂_map_quotient hg₁ hg₂ hGbar]
      dsimp [g₂]
      rw [Polynomial.map_map, hquot]
    have hperf₃ : IsPerfectPair (SimpleLFExtensionRing hg₁ hg₂ hGbar)
        (simpleLFExtensionIdeal hg₁ hg₂ hGbar) :=
      isPerfectPair_simpleLFExtension hg₁ hg₂ hGbar
    have hjac₃ : IsJacobsonPair (SimpleLFExtensionRing hg₁ hg₂ hGbar)
        (simpleLFExtensionIdeal hg₁ hg₂ hGbar) :=
      isJacobsonPair_simpleLFExtension hg₁ hg₂ hGbar
    let ψ := simpleLFExtensionLift hf₁ hf₂ hFbar hperf₃ hjac₃ hχ
      (simpleLFFactor₁_monic hg₁ hg₂ hGbar) (simpleLFFactor₂_monic hg₁ hg₂ hGbar)
      hFG hG₁b hG₂b
    have hψ : IsPairHom (simpleLFExtensionIdeal hf₁ hf₂ hFbar)
        (simpleLFExtensionIdeal hg₁ hg₂ hGbar) ψ :=
      isPairHom_simpleLFExtensionLift hf₁ hf₂ hFbar hperf₃ hjac₃ hχ
        (simpleLFFactor₁_monic hg₁ hg₂ hGbar) (simpleLFFactor₂_monic hg₁ hg₂ hGbar)
        hFG hG₁b hG₂b
    have hψ_comp : ψ.comp Φ_F = χ :=
      simpleLFExtensionLift_comp_hom hf₁ hf₂ hFbar hperf₃ hjac₃ hχ
        (simpleLFFactor₁_monic hg₁ hg₂ hGbar) (simpleLFFactor₂_monic hg₁ hg₂ hGbar)
        hFG hG₁b hG₂b
    let E₃ := E'.extend hG hg₁ hg₂ hcop_g hGbar
    have hE'E₃ : E' ≤ E₃ := ⟨Φ_G, hΦ_G, rfl⟩
    have hcomp_eq : ψ.comp (Φ_F.comp ϕ') = Φ_G.comp E'.hom := by
      calc
        ψ.comp (Φ_F.comp ϕ') = (ψ.comp Φ_F).comp ϕ' := (RingHom.comp_assoc _ _ _).symm
        _ = Φ_G.comp (ψ'.comp ϕ') := by rw [hψ_comp]; exact RingHom.comp_assoc _ _ _
        _ = Φ_G.comp E'.hom := by rw [hc']
    refine ⟨E₃, ψ, hψ, hcomp_eq, hE₂'.trans hE'E₃⟩

/-- **Lemma 3.3(ii) (`\label{directedN}`)**: for any two LF-extensions `E₁, E₂` of a perfect pair
`(A, I)`, there exists a common upper bound `E₃` in `LFext(A, I)` (`E₁ ≤ E₃ ∧ E₂ ≤ E₃`). -/
theorem LFExtension.directed {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (_hA : IsPerfectPair A I) (E₁ E₂ : LFExtension A I) :
    ∃ E₃ : LFExtension A I, E₁ ≤ E₃ ∧ E₂ ≤ E₃ := by
  obtain ⟨E₃, ψ₁, hψ₁, hc₁, h₂₃⟩ := E₁.chain.exists_common_extension E₂
  exact ⟨E₃, ⟨ψ₁, hψ₁, hc₁⟩, h₂₃⟩

/-- `LFExtension A I` is a directed preorder for every pair `(A, I)`. -/
instance instIsDirectedOrderLFExtension (A : Type u) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsDirectedOrder (LFExtension A I) where
  directed E₁ E₂ :=
    let ⟨E₃, ψ₁, hψ₁, hc₁, h₂₃⟩ := E₁.chain.exists_common_extension E₂
    ⟨E₃, ⟨ψ₁, hψ₁, hc₁⟩, h₂₃⟩

/-! ### 4. Lifting morphisms into left Henselian perfect pairs across LF-extensions -/

/-- Canonical extension of a morphism of pairs `χ : (A, I) → (B, K)` into a left Henselian perfect
pair `(B, K)` along an `LFExtensionChain`. -/
noncomputable def LFExtensionChain.liftToLeftHenselian {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {R : Type u} [Ring R] {J : Ideal R} [J.IsTwoSided] {ϕ : A →+* R}
    (c : LFExtensionChain (I := I) (J := J) ϕ)
    {χ : A →+* B} (hχ : IsPairHom I K χ) :
    { ψ : R →+* B // IsPairHom J K ψ ∧ ψ.comp ϕ = χ } := by
  induction c with
  | nil => exact ⟨χ, hχ, RingHom.comp_id χ⟩
  | @cons B' _ J' _ ϕ' _ F hF f₁ f₂ hf₁ hf₂ hcop hFbar ih =>
    obtain ⟨ψ₀, hψ₀, hc₀⟩ := ih
    let g₁ : (B ⧸ K)[X] := f₁.map hψ₀.quotientMap
    let g₂ : (B ⧸ K)[X] := f₂.map hψ₀.quotientMap
    have hg₁ : g₁.Monic := hf₁.map hψ₀.quotientMap
    have hg₂ : g₂.Monic := hf₂.map hψ₀.quotientMap
    have hcop_g : IsLeftCoprime g₁ g₂ := hcop.map hψ₀.quotientMap
    have hgbar : (F.map ψ₀).map (Ideal.Quotient.mk K) = g₁ * g₂ := by
      have hq : (Ideal.Quotient.mk K).comp ψ₀ = hψ₀.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [g₁, g₂]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map, hFbar, Polynomial.map_mul]
    let hex := hB_lh.2 (F.map ψ₀) (hF.map ψ₀) g₁ g₂ hg₁ hg₂ hcop_g hgbar
    let G₁ := (Classical.choose hex).1
    let G₂ := (Classical.choose hex).2
    have hG := Classical.choose_spec hex
    refine ⟨simpleLFExtensionLift hf₁ hf₂ hFbar hB_perf hB_lh.1 hψ₀ hG.1.1 hG.1.2.1 hG.1.2.2.1
        hG.1.2.2.2.1 hG.1.2.2.2.2,
      isPairHom_simpleLFExtensionLift hf₁ hf₂ hFbar hB_perf hB_lh.1 hψ₀ hG.1.1 hG.1.2.1 hG.1.2.2.1
        hG.1.2.2.2.1 hG.1.2.2.2.2, ?_⟩
    rw [← RingHom.comp_assoc,
      simpleLFExtensionLift_comp_hom hf₁ hf₂ hFbar hB_perf hB_lh.1 hψ₀ hG.1.1 hG.1.2.1 hG.1.2.2.1
        hG.1.2.2.2.1 hG.1.2.2.2.2,
      hc₀]

private lemma LFExtensionChain.liftToLeftHenselian_unique {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {R : Type u} [Ring R] {J : Ideal R} [J.IsTwoSided] {ϕ : A →+* R}
    (c : LFExtensionChain (I := I) (J := J) ϕ)
    {ψ₁ ψ₂ : R →+* B}
    (hψ₁ : IsPairHom J K ψ₁) (hψ₂ : IsPairHom J K ψ₂) (hc : ψ₁.comp ϕ = ψ₂.comp ϕ) :
    ψ₁ = ψ₂ := by
  induction c with
  | nil =>
    rw [← RingHom.comp_id ψ₁, hc, RingHom.comp_id ψ₂]
  | @cons B' _ J' _ ϕ' _ F hF f₁ f₂ hf₁ hf₂ hcop hFbar ih =>
    let Φ := simpleLFExtensionHom hf₁ hf₂ hFbar
    let hΦ := isPairHom_simpleLFExtensionHom hf₁ hf₂ hFbar
    have hprev : ψ₁.comp Φ = ψ₂.comp Φ :=
      ih (hψ₁.comp hΦ) (hψ₂.comp hΦ)
        (by rw [RingHom.comp_assoc, hc, RingHom.comp_assoc])
    let χ := ψ₁.comp Φ
    have hχ : IsPairHom _ K χ := hψ₁.comp hΦ
    let G₁ := (simpleLFFactor₁ hf₁ hf₂ hFbar).map ψ₁
    let G₂ := (simpleLFFactor₂ hf₁ hf₂ hFbar).map ψ₁
    have hG₁ : G₁.Monic := (simpleLFFactor₁_monic hf₁ hf₂ hFbar).map ψ₁
    have hG₂ : G₂.Monic := (simpleLFFactor₂_monic hf₁ hf₂ hFbar).map ψ₁
    have hFG : F.map χ = G₁ * G₂ := by
      dsimp [G₁, G₂, χ]
      rw [← Polynomial.map_map, map_simpleLFExtensionHom_eq_mul hf₁ hf₂ hFbar,
        Polynomial.map_mul]
    have hquot : hψ₁.quotientMap.comp hΦ.quotientMap = hχ.quotientMap := by
      ext z
      rfl
    have hG₁b : G₁.map (Ideal.Quotient.mk K) = f₁.map hχ.quotientMap := by
      have hq : (Ideal.Quotient.mk K).comp ψ₁ = hψ₁.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [G₁]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map,
        simpleLFFactor₁_map_quotient hf₁ hf₂ hFbar, Polynomial.map_map, hquot]
    have hG₂b : G₂.map (Ideal.Quotient.mk K) = f₂.map hχ.quotientMap := by
      have hq : (Ideal.Quotient.mk K).comp ψ₁ = hψ₁.quotientMap.comp (Ideal.Quotient.mk _) := rfl
      dsimp [G₂]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map,
        simpleLFFactor₂_map_quotient hf₁ hf₂ hFbar, Polynomial.map_map, hquot]
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_simpleLFExtensionLift hF hf₁ hf₂ hcop hFbar hB_perf hB_lh.1 hχ
        hG₁ hG₂ hFG hG₁b hG₂b
    exact (huniq ψ₁ ⟨hψ₁, rfl⟩).trans (huniq ψ₂ ⟨hψ₂, hprev.symm⟩).symm

/-- Canonical extension of a morphism of pairs `χ : (A, I) → (B, K)` into a left Henselian perfect
pair `(B, K)` along any `E : LFExtension A I`. -/
noncomputable def LFExtension.liftToLeftHenselian {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    (E : LFExtension A I) {χ : A →+* B} (hχ : IsPairHom I K χ) :
    E.Carrier →+* B :=
  (E.chain.liftToLeftHenselian hB_perf hB_lh hχ).1

theorem LFExtension.isPairHom_liftToLeftHenselian {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    (E : LFExtension A I) {χ : A →+* B} (hχ : IsPairHom I K χ) :
    IsPairHom E.ideal K (E.liftToLeftHenselian hB_perf hB_lh hχ) :=
  (E.chain.liftToLeftHenselian hB_perf hB_lh hχ).2.1

@[simp]
theorem LFExtension.liftToLeftHenselian_comp_hom {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    (E : LFExtension A I) {χ : A →+* B} (hχ : IsPairHom I K χ) :
    (E.liftToLeftHenselian hB_perf hB_lh hχ).comp E.hom = χ :=
  (E.chain.liftToLeftHenselian hB_perf hB_lh hχ).2.2

/-- Any morphism of pairs `χ : (A, I) → (B, K)` into a left Henselian perfect pair `(B, K)` extends
uniquely to `(E.Carrier, E.ideal) → (B, K)` for every `E : LFExtension A I`. -/
theorem LFExtension.existsUnique_liftToLeftHenselian {A : Type u} [Ring A] {I : Ideal A}
    [I.IsTwoSided] {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    (E : LFExtension A I) {χ : A →+* B} (hχ : IsPairHom I K χ) :
    ∃! ψ : E.Carrier →+* B, IsPairHom E.ideal K ψ ∧ ψ.comp E.hom = χ := by
  refine ⟨E.liftToLeftHenselian hB_perf hB_lh hχ,
    ⟨E.isPairHom_liftToLeftHenselian hB_perf hB_lh hχ,
     E.liftToLeftHenselian_comp_hom hB_perf hB_lh hχ⟩, ?_⟩
  rintro ψ ⟨hψ, hc⟩
  exact E.chain.liftToLeftHenselian_unique hB_perf hB_lh hψ
    (E.isPairHom_liftToLeftHenselian hB_perf hB_lh hχ)
    (hc.trans (E.liftToLeftHenselian_comp_hom hB_perf hB_lh hχ).symm)

end LFExtensions

end Papers.arxiv_2101_08098
