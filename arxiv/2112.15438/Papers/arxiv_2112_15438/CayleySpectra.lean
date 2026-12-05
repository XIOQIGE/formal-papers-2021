module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups",
   arXiv:2112.15438, https://arxiv.org/abs/2112.15438, DOI:
   https://doi.org/10.1016/j.laa.2022.03.008. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HermitianSpectrum
public import PaperLib.Combinatorics.SpectralGraph.IntegralCayley
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.GroupTheory.FiniteAbelian.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Independence
import TauCeti.RepresentationTheory.Irreducible

/-!
# Abelian Irreducible Representations, Mixed Cayley Spectra, and Boolean Atoms

Formalizes Section 1 and the first half of Section 2 (`main.tex` L72–195) of Monu Kadyan and
Bikash Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
(`arXiv:2112.15438`), under standard Lean axioms.

## Main declarations

- **Irreducible representations and character pairing (`\label{lemma1}`–`\label{Basic}`)**:
  `instIsIrreducibleToCharRepresentation`, `existsUnique_equiv_toCharRepresentation`,
  `zmodAddEquiv_apply_eq_exp`, `prodEquiv`, `piEquiv`, `directSumEquiv`, `compAddEquiv`,
  `directSumSymmIsoAddChar`, `symmIsoAddChar`, `symmIsoAddChar_directSum`,
  `symmIsoAddChar_apply_comm`, `symmIsoAddChar_pow_addOrderOf_right`,
  `symmIsoAddChar_pow_addOrderOf_left`.
- **Mixed, simple, and oriented Cayley spectra (`\label{EigNorColCayMix}`–`\label{OriEig}`)**:
  `skewPart`, `roots_charpoly_cayleyColorMatrix_symmIso`, `spectrum_cayleyColorMatrix_symmIso`,
  `hsMixedCharEig_eq_skewPart`, `hsSpectrum_addCayley_symmIso`, `addCayley_charpoly_symmIso`,
  `spectrum_addCayley_symmIso`, `oriented_addCayley_hsSpectrum_symmIso`.
- **Subgroup Boolean algebra atoms and simple HS-integrality (`\label{atomsboolean}`,
  `\label{Cayint}`)**: `isAtom_subgroupBooleanAlgebra_iff_cyclicClass`,
  `isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): Section 1 (L72–100),
  `\label{lemma1}` (L120), `\label{lemma2}` (L125), Eq. `\eqref{character}` (L132),
  `\label{Basic}` (L137), `\label{EigNorColCayMix}` (L148), `\label{imcgoa3}` (L154),
  `\label{simpleAbelianEigBabai}` (L169), `\label{OriEig}` (L174), unlabelled atom lemma
  (L183), `\label{atomsboolean}` (L188), and `\label{Cayint}` (L193).
-/

public section

namespace Papers.arxiv_2112_15438

open scoped BigOperators DirectSum Matrix Polynomial Pointwise

/-! ### 1. Irreducible Representations of Cyclic, Product, and Finite Abelian Groups -/

section OpenAddChar_1
open AddChar

section Irreps

private lemma map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

/-- Every `ψ : AddChar G ℂ` induces an irreducible representation `ψ.toCharRepresentation`. -/
scoped instance instIsIrreducibleToCharRepresentation {G : Type*} [AddCommGroup G]
    (ψ : AddChar G ℂ) :
    Representation.IsIrreducible ψ.toCharRepresentation :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- `ψ₁.toCharRepresentation` is equivalent to `ψ₂.toCharRepresentation` iff `ψ₁ = ψ₂`. -/
@[grind =] theorem nonempty_equiv_toCharRepresentation_iff {G : Type*} [AddCommGroup G]
    (ψ₁ ψ₂ : AddChar G ℂ) :
    Nonempty (ψ₁.toCharRepresentation.Equiv ψ₂.toCharRepresentation) ↔ ψ₁ = ψ₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Representation.Equiv.refl _⟩⟩
  ext g; simpa only [AddChar.character_toCharRepresentation, toAdd_ofAdd] using
    congrFun (Representation.char_iso e) (Multiplicative.ofAdd g)

/-- Distinct additive characters `ψ₁ ≠ ψ₂` induce inequivalent representations. -/
theorem isEmpty_equiv_toCharRepresentation_of_ne {G : Type*} [AddCommGroup G]
    {ψ₁ ψ₂ : AddChar G ℂ} (h : ψ₁ ≠ ψ₂) :
    IsEmpty (ψ₁.toCharRepresentation.Equiv ψ₂.toCharRepresentation) :=
  ⟨fun e ↦ h ((nonempty_equiv_toCharRepresentation_iff ψ₁ ψ₂).mp ⟨e⟩)⟩

/-- Every irreducible complex representation of a finite abelian group `Multiplicative G` is
equivalent to `ψ.toCharRepresentation` for a unique `ψ : AddChar G ℂ`. -/
theorem existsUnique_equiv_toCharRepresentation {G : Type*} [AddCommGroup G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Multiplicative G) V)
    [hρ : ρ.IsIrreducible] :
    ∃! ψ : AddChar G ℂ, Nonempty (ρ.Equiv ψ.toCharRepresentation) := by
  have hnt : Nontrivial V := hρ.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ (Set.range fun g : Multiplicative G ↦ ρ g v)
      apply_mem_toSubmodule := fun g _ hw ↦ Submodule.span_induction (fun _ ⟨h, hh⟩ ↦ by
        subst hh; rw [← mul_apply_eq_comp, ← map_mul]
        exact Submodule.subset_span ⟨g * h, rfl⟩) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun a _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hx) hw }
  have hStop : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left fun hbot ↦ hv (by
    have hvS : v ∈ S.toSubmodule := Submodule.subset_span ⟨1, by simp⟩; rw [hbot] at hvS; exact hvS)
  have : Finite (Multiplicative G) := Finite.of_equiv G Multiplicative.ofAdd
  have : FiniteDimensional ℂ V :=
    have _ : Module.Finite ℂ S.toSubmodule := Module.Finite.span_of_finite ℂ (Set.finite_range _)
    Module.Finite.equiv (LinearEquiv.ofTop S.toSubmodule (congrArg _ hStop))
  have hfin : Module.finrank ℂ V = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  choose c hc using fun g : Multiplicative G ↦ hρ.exists_forall_apply_eq_smul (ρ g) fun h w ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm g h, map_mul, mul_apply_eq_comp]
  let ψ : AddChar G ℂ :=
    { toFun := fun x ↦ c (Multiplicative.ofAdd x)
      map_zero_eq_one' := smul_left_injective ℂ hv (by simpa [map_one] using (hc 1 v).symm)
      map_add_eq_mul' := fun x y ↦ smul_left_injective ℂ hv <| by
        calc c (Multiplicative.ofAdd (x + y)) • v = ρ (Multiplicative.ofAdd x *
              Multiplicative.ofAdd y) v := (hc _ v).symm
          _ = (c (Multiplicative.ofAdd x) * c (Multiplicative.ofAdd y)) • v := by
            rw [map_mul, mul_apply_eq_comp, hc _ v, map_smul, hc _ v, smul_smul, mul_comm (c _)] }
  have hchar : ρ.character = ψ.toCharRepresentation.character := by
    ext g; have hρg : ρ g = ψ (Multiplicative.toAdd g) • LinearMap.id :=
      LinearMap.ext fun w ↦ by simpa [ψ] using hc g w
    rw [Representation.character, hρg, map_smul (LinearMap.trace ℂ V), LinearMap.trace_id,
      smul_eq_mul, hfin, Nat.cast_one, mul_one, AddChar.character_toCharRepresentation]
  have : Invertible (Nat.card (Multiplicative G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨ψ, Representation.nonempty_equiv_of_character_eq_of_isIrreducible ψ.toCharRepresentation
    ρ hchar.symm, fun ψ' ⟨e⟩ ↦ ?_⟩
  ext x; simpa only [AddChar.character_toCharRepresentation, toAdd_ofAdd] using
    congrFun ((Representation.char_iso e).symm.trans hchar) (Multiplicative.ofAdd x)

/-- `(AddChar.zmodAddEquiv k) j = exp (2 * π * i / n) ^ (k.val * j.val)`. -/
theorem zmodAddEquiv_apply_eq_exp {n : ℕ} [NeZero n] (k j : ZMod n) :
    (AddChar.zmodAddEquiv k) j =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.val * j.val) := by
  rw [AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod n k j : Circle) : ℂ) = _
  have hk : k = ((k.val : ℤ) : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hj : j = ((j.val : ℤ) : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hk, hj, AddChar.zmod_intCast, Circle.coe_exp]
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Distinct indices `k₁, k₂ : ZMod n` give equivalent representations iff `k₁ = k₂`. -/
@[grind =] theorem nonempty_equiv_toCharRepresentation_zmod_iff {n : ℕ} [NeZero n]
    (k₁ k₂ : ZMod n) : Nonempty ((AddChar.zmodAddEquiv k₁).toCharRepresentation.Equiv
      (AddChar.zmodAddEquiv k₂).toCharRepresentation) ↔ k₁ = k₂ := by
  rw [nonempty_equiv_toCharRepresentation_iff, AddEquiv.apply_eq_iff_eq]

/-- Completeness and uniqueness of irreducible representations of `Multiplicative (ZMod n)`. -/
theorem existsUnique_equiv_toCharRepresentation_zmod {n : ℕ} [NeZero n] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Multiplicative (ZMod n)) V)
    [ρ.IsIrreducible] :
    ∃! k : ZMod n, Nonempty (ρ.Equiv (AddChar.zmodAddEquiv k).toCharRepresentation) := by
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_equiv_toCharRepresentation ρ
  exact ⟨AddChar.zmodAddEquiv.symm ψ, by simpa using hψ,
    fun k hk ↦ AddChar.zmodAddEquiv.injective (by simpa using huniq _ hk)⟩

/-- The canonical isomorphism `AddChar Γ₁ ℂ × AddChar Γ₂ ℂ ≃+ AddChar (Γ₁ × Γ₂) ℂ`. -/
def prodEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂] :
    AddChar Γ₁ ℂ × AddChar Γ₂ ℂ ≃+ AddChar (Γ₁ × Γ₂) ℂ where
  toFun p :=
    { toFun := fun g ↦ p.1 g.1 * p.2 g.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add_eq_mul]; ring }
  invFun χ := (χ.compAddMonoidHom (AddMonoidHom.inl Γ₁ Γ₂),
    χ.compAddMonoidHom (AddMonoidHom.inr Γ₁ Γ₂))
  left_inv p := by ext <;> simp
  right_inv χ := by ext ⟨g₁, g₂⟩; simp [← map_add_eq_mul]
  map_add' p q := by
    ext ⟨g₁, g₂⟩; simp only [AddChar.add_apply, coe_mk, Prod.fst_add, Prod.snd_add]; ring

/-- Evaluation of `prodEquiv` on `(g₁, g₂)`. -/
@[simp, grind =] theorem prodEquiv_apply {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (p : AddChar Γ₁ ℂ × AddChar Γ₂ ℂ) (g : Γ₁ × Γ₂) : prodEquiv p g = p.1 g.1 * p.2 g.2 := by rfl

/-- First component of `prodEquiv.symm χ`. -/
@[simp, grind =] theorem prodEquiv_symm_fst {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (χ : AddChar (Γ₁ × Γ₂) ℂ) (g₁ : Γ₁) : (prodEquiv.symm χ).1 g₁ = χ (g₁, 0) := by rfl

/-- Second component of `prodEquiv.symm χ`. -/
@[simp, grind =] theorem prodEquiv_symm_snd {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (χ : AddChar (Γ₁ × Γ₂) ℂ) (g₂ : Γ₂) : (prodEquiv.symm χ).2 g₂ = χ (0, g₂) := by rfl

/-- Product characters induce equivalent representations iff their pairs are equal. -/
@[grind =] theorem nonempty_equiv_toCharRepresentation_prod_iff {Γ₁ Γ₂ : Type*}
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] (p₁ p₂ : AddChar Γ₁ ℂ × AddChar Γ₂ ℂ) :
    Nonempty ((prodEquiv p₁).toCharRepresentation.Equiv
      (prodEquiv p₂).toCharRepresentation) ↔ p₁ = p₂ := by
  rw [nonempty_equiv_toCharRepresentation_iff, AddEquiv.apply_eq_iff_eq]

/-- Completeness and uniqueness of irreducible representations of `Multiplicative (Γ₁ × Γ₂)`. -/
theorem existsUnique_equiv_toCharRepresentation_prod {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁]
    [Finite Γ₁] [AddCommGroup Γ₂] [Finite Γ₂] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (Γ₁ × Γ₂)) V) [ρ.IsIrreducible] :
    ∃! p : AddChar Γ₁ ℂ × AddChar Γ₂ ℂ,
      Nonempty (ρ.Equiv (prodEquiv p).toCharRepresentation) := by
  obtain ⟨χ, hχ, huniq⟩ := existsUnique_equiv_toCharRepresentation ρ
  exact ⟨prodEquiv.symm χ, by simpa using hχ,
    fun _ hp ↦ prodEquiv.injective (by simpa using huniq _ hp)⟩

/-- The canonical isomorphism `(∀ i, AddChar (Γ i) ℂ) ≃+ AddChar (∀ i, Γ i) ℂ`. -/
noncomputable def piEquiv {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, AddCommGroup (Γ i)] :
    (∀ i, AddChar (Γ i) ℂ) ≃+ AddChar (∀ i, Γ i) ℂ where
  toFun ψ :=
    { toFun := fun g ↦ ∏ i : ι, ψ i (g i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun _ _ ↦ by simp only [Pi.add_apply, map_add_eq_mul,
        Finset.prod_mul_distrib] }
  invFun χ i := by classical exact χ.compAddMonoidHom (AddMonoidHom.single Γ i)
  left_inv ψ := by
    classical
    ext i x; simp only [compAddMonoidHom_apply, AddMonoidHom.single_apply, coe_mk]
    exact (Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
  right_inv χ := by
    classical
    ext g; conv_rhs => rw [← Finset.univ_sum_single g, map_sum_eq_prod]
    simp [AddMonoidHom.single_apply]
  map_add' ψ₁ ψ₂ := by ext g; simp [Finset.prod_mul_distrib]

/-- Evaluation of `piEquiv`. -/
@[simp, grind =] theorem piEquiv_apply {ι : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] (ψ : ∀ i, AddChar (Γ i) ℂ) (g : ∀ i, Γ i) :
    piEquiv ψ g = ∏ i : ι, ψ i (g i) := by rfl

/-- Evaluation of `piEquiv.symm`. -/
@[simp, grind =] theorem piEquiv_symm_apply {ι : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] [DecidableEq ι] (χ : AddChar (∀ i, Γ i) ℂ) (i : ι) (x : Γ i) :
    piEquiv.symm χ i x = χ (Pi.single i x) := by
  change χ _ = χ (Pi.single i x)
  congr 1; ext j; simp only [AddMonoidHom.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne hji x]; convert Pi.single_eq_of_ne hji x

/-- Completeness and uniqueness of irreducible representations of `Multiplicative (∀ i, Γ i)`. -/
theorem existsUnique_equiv_toCharRepresentation_pi {ι : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] [∀ i, Finite (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (∀ i, Γ i)) V) [ρ.IsIrreducible] :
    ∃! ψ : ∀ i, AddChar (Γ i) ℂ, Nonempty (ρ.Equiv (piEquiv ψ).toCharRepresentation) := by
  obtain ⟨χ, hχ, huniq⟩ := existsUnique_equiv_toCharRepresentation ρ
  exact ⟨piEquiv.symm χ, by simpa using hχ,
    fun ψ hψ ↦ piEquiv.injective (by simpa using huniq _ hψ)⟩

private lemma directSum_of_apply {ι R : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [CommMonoid R] (ψ : ∀ i, AddChar (G i) R) (i : ι) (x : G i) :
    AddChar.directSum ψ (DirectSum.of G i x) = ψ i x := by
  change (DirectSum.toAddMonoid (fun j ↦ toAddMonoidHomEquiv (ψ j)) (DirectSum.of G i x)).toMul = _
  rw [DirectSum.toAddMonoid_of]; rfl

/-- The canonical isomorphism `(∀ i, AddChar (Γ i) ℂ) ≃+ AddChar (⨁ i, Γ i) ℂ`. -/
def directSumEquiv {ι : Type*} [DecidableEq ι] {Γ : ι → Type*} [∀ i, AddCommGroup (Γ i)] :
    (∀ i, AddChar (Γ i) ℂ) ≃+ AddChar (⨁ i, Γ i) ℂ where
  toFun ψ := AddChar.directSum ψ
  invFun χ i := χ.compAddMonoidHom (DirectSum.of Γ i)
  left_inv ψ := by ext i x; exact directSum_of_apply ψ i x
  right_inv χ := by
    ext x; induction x using DirectSum.induction_on with
    | zero => simp
    | of i a => exact directSum_of_apply _ i a
    | add x y hx hy => simp [AddChar.map_add_eq_mul, hx, hy]
  map_add' ψ₁ ψ₂ := by
    ext x; induction x using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [AddChar.add_apply, directSum_of_apply, directSum_of_apply, directSum_of_apply,
        Pi.add_apply, AddChar.add_apply]
    | add x y hx hy =>
      simp only [AddChar.add_apply, AddChar.map_add_eq_mul] at hx hy ⊢; rw [hx, hy]

/-- Evaluation of `directSumEquiv`. -/
@[simp, grind =] theorem directSumEquiv_apply {ι : Type*} [DecidableEq ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] (ψ : ∀ i, AddChar (Γ i) ℂ) (x : ⨁ i, Γ i) :
    directSumEquiv ψ x = AddChar.directSum ψ x := by rfl

/-- Evaluation of `directSumEquiv.symm`. -/
@[simp, grind =] theorem directSumEquiv_symm_apply {ι : Type*} [DecidableEq ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] (χ : AddChar (⨁ i, Γ i) ℂ) (i : ι) (x : Γ i) :
    directSumEquiv.symm χ i x = χ (DirectSum.of Γ i x) := by rfl

/-- For finite `ι`, `directSumEquiv ψ x = ∏ i, ψ i (x i)`. -/
theorem directSumEquiv_apply_eq_prod {ι : Type*} [DecidableEq ι] [Fintype ι] {Γ : ι → Type*}
    [∀ i, AddCommGroup (Γ i)] (ψ : ∀ i, AddChar (Γ i) ℂ) (x : ⨁ i, Γ i) :
    directSumEquiv ψ x = ∏ i : ι, ψ i (x i) := by
  have hx : x = ∑ i : ι, DirectSum.of Γ i (x i) := by
    ext j; rw [DirectSum.sum_apply]; symm
    calc (∑ i : ι, (DirectSum.of Γ i (x i)) j)
        = (DirectSum.of Γ j (x j)) j := Finset.sum_eq_single j
          (fun i _ hij ↦ by rw [DirectSum.of_apply]; simp [hij])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)
      _ = x j := by rw [DirectSum.of_apply]; simp
  conv_lhs => rw [hx, directSumEquiv_apply, map_sum_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ directSum_of_apply ψ i (x i)

/-- Completeness and uniqueness of irreducible representations of `Multiplicative (⨁ i, Γ i)`. -/
theorem existsUnique_equiv_toCharRepresentation_directSum {ι : Type*} [DecidableEq ι] [Finite ι]
    {Γ : ι → Type*} [∀ i, AddCommGroup (Γ i)] [∀ i, Finite (Γ i)] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (Multiplicative (⨁ i, Γ i)) V) [ρ.IsIrreducible] :
    ∃! ψ : ∀ i, AddChar (Γ i) ℂ, Nonempty (ρ.Equiv (directSumEquiv ψ).toCharRepresentation) := by
  have _ := Fintype.ofFinite ι
  have : Finite (⨁ i, Γ i) := Finite.of_equiv (∀ i, Γ i) (DirectSum.addEquivProd Γ).symm.toEquiv
  obtain ⟨χ, hχ, huniq⟩ := existsUnique_equiv_toCharRepresentation ρ
  exact ⟨directSumEquiv.symm χ, by simpa using hχ,
    fun ψ hψ ↦ directSumEquiv.injective (by simpa using huniq _ hψ)⟩

/-- Transporting `AddChar` along an `AddEquiv`. -/
def compAddEquiv {Γ₁ Γ₂ M : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂] [CommMonoid M]
    (e : Γ₁ ≃+ Γ₂) : AddChar Γ₂ M ≃+ AddChar Γ₁ M where
  toFun χ := χ.compAddMonoidHom e.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv χ := by ext x; simp
  right_inv ψ := by ext x; simp
  map_add' χ₁ χ₂ := by ext x; simp

/-- Evaluation of `compAddEquiv`. -/
@[simp, grind =] theorem compAddEquiv_apply {Γ₁ Γ₂ M : Type*} [AddCommGroup Γ₁]
    [AddCommGroup Γ₂] [CommMonoid M] (e : Γ₁ ≃+ Γ₂) (χ : AddChar Γ₂ M) (x : Γ₁) :
    compAddEquiv e χ x = χ (e x) := by rfl

/-- Evaluation of `compAddEquiv.symm`. -/
@[simp, grind =] theorem compAddEquiv_symm_apply {Γ₁ Γ₂ M : Type*} [AddCommGroup Γ₁]
    [AddCommGroup Γ₂] [CommMonoid M] (e : Γ₁ ≃+ Γ₂) (ψ : AddChar Γ₁ M) (y : Γ₂) :
    (compAddEquiv e).symm ψ y = ψ (e.symm y) := by rfl

end Irreps

end OpenAddChar_1

/-! ### 2. Symmetric Character Pairing `ψ_α(x)` and Basic Identities -/

section OpenAddCommGroup_2
open AddCommGroup

section SymmetricPairing

/-- Canonical symmetric isomorphism `(⨁ i, ZMod (n i)) ≃+ AddChar (⨁ i, ZMod (n i)) ℂ`. -/
noncomputable def directSumSymmIsoAddChar {ι : Type*} [DecidableEq ι] [Fintype ι] (n : ι → ℕ)
    [∀ i, NeZero (n i)] : (⨁ i, ZMod (n i)) ≃+ AddChar (⨁ i, ZMod (n i)) ℂ :=
  (DirectSum.addEquivProd (fun i ↦ ZMod (n i))).trans
    ((AddEquiv.piCongrRight (fun i ↦ AddChar.zmodAddEquiv (n := n i))).trans directSumEquiv)

/-- Definitional expansion of `directSumSymmIsoAddChar`. -/
theorem directSumSymmIsoAddChar_def {ι : Type*} [DecidableEq ι] [Fintype ι] (n : ι → ℕ)
    [∀ i, NeZero (n i)] : directSumSymmIsoAddChar n =
      (DirectSum.addEquivProd (fun i ↦ ZMod (n i))).trans ((AddEquiv.piCongrRight
        (fun i ↦ AddChar.zmodAddEquiv (n := n i))).trans directSumEquiv) := by rfl

/-- Explicit product formula `ψ_α(x) = ∏ i, exp (2 * π * i / n i) ^ ((α i).val * (x i).val)`
for `directSumSymmIsoAddChar`. -/
@[simp, grind =] theorem symmIsoAddChar_directSum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)] (α x : ⨁ i, ZMod (n i)) :
    directSumSymmIsoAddChar n α x =
      ∏ i : ι, Complex.exp (2 * Real.pi * Complex.I / n i) ^ ((α i).val * (x i).val) := by
  rw [directSumSymmIsoAddChar_def, AddEquiv.trans_apply, AddEquiv.trans_apply,
    directSumEquiv_apply_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (AddChar.zmodAddEquiv ((DirectSum.addEquivProd _ α) i)) (x i) = _
  rw [zmodAddEquiv_apply_eq_exp]; rfl

/-- A symmetric additive isomorphism `Γ ≃+ AddChar Γ ℂ` for every finite abelian group `Γ`. -/
noncomputable def symmIsoAddChar (Γ : Type*) [AddCommGroup Γ] [Finite Γ] : Γ ≃+ AddChar Γ ℂ :=
  let h := AddCommGroup.equiv_directSum_zmod_of_finite' Γ
  let _ := h.choose_spec.choose; let _ := Classical.decEq h.choose
  let n := h.choose_spec.choose_spec.choose
  have hn : ∀ i, 1 < n i := h.choose_spec.choose_spec.choose_spec.1
  have _ : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let e : Γ ≃+ ⨁ i, ZMod (n i) := Classical.choice h.choose_spec.choose_spec.choose_spec.2
  e.trans ((directSumSymmIsoAddChar n).trans (compAddEquiv e))

/-- Direct-sum coordinate presentation of `symmIsoAddChar Γ`. -/
theorem exists_directSum_eq_symmIsoAddChar (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (_ : ∀ i, 1 < n i) (e : Γ ≃+ ⨁ i, ZMod (n i)),
      ∀ α x : Γ, symmIsoAddChar Γ α x = ∏ i : ι,
        Complex.exp (2 * Real.pi * Complex.I / n i) ^ (((e α) i).val * ((e x) i).val) := by
  let h := AddCommGroup.equiv_directSum_zmod_of_finite' Γ
  let _ := h.choose_spec.choose; let _ := Classical.decEq h.choose
  let n := h.choose_spec.choose_spec.choose
  have hn : ∀ i, 1 < n i := h.choose_spec.choose_spec.choose_spec.1
  have _ : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let e : Γ ≃+ ⨁ i, ZMod (n i) := Classical.choice h.choose_spec.choose_spec.choose_spec.2
  refine ⟨h.choose, h.choose_spec.choose, n, hn, e, fun α x ↦ ?_⟩
  change compAddEquiv e (directSumSymmIsoAddChar n (e α)) x = _
  rw [compAddEquiv_apply, symmIsoAddChar_directSum]

/-- Symmetry of the character pairing: `ψ_α(x) = ψ_x(α)` for all `α, x : Γ`. -/
theorem symmIsoAddChar_apply_comm {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (α x : Γ) :
    symmIsoAddChar Γ α x = symmIsoAddChar Γ x α := by
  obtain ⟨ι, hι, n, _, e, he⟩ := exists_directSum_eq_symmIsoAddChar Γ; rw [he α x, he x α]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm ((e α i).val) ((e x i).val)]

/-- `ψ_α(x) ^ addOrderOf x = 1`. -/
theorem symmIsoAddChar_pow_addOrderOf_right {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (α x : Γ) :
    (symmIsoAddChar Γ α x) ^ addOrderOf x = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- `ψ_α(x) ^ addOrderOf α = 1`. -/
theorem symmIsoAddChar_pow_addOrderOf_left {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (α x : Γ) :
    (symmIsoAddChar Γ α x) ^ addOrderOf α = 1 := by
  rw [symmIsoAddChar_apply_comm, symmIsoAddChar_pow_addOrderOf_right]

/-- `ψ_α(-x) = star (ψ_α(x))`. -/
@[simp] theorem symmIsoAddChar_neg_right {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (α x : Γ) :
    symmIsoAddChar Γ α (-x) = star (symmIsoAddChar Γ α x) :=
  (symmIsoAddChar Γ α).map_neg_eq_conj x

/-- `ψ_{-α}(x) = star (ψ_α(x))`. -/
theorem symmIsoAddChar_neg_left {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (α x : Γ) :
    symmIsoAddChar Γ (-α) x = star (symmIsoAddChar Γ α x) := by
  rw [symmIsoAddChar_apply_comm, symmIsoAddChar_neg_right, symmIsoAddChar_apply_comm]

end SymmetricPairing

/-! ### 3. Skew-Symmetric Part and Abelian Cayley Spectra -/

section SkewPart

variable {G : Type*} [AddGroup G]

/-- The skew-symmetric part `S \ (-S) = {u ∈ S | -u ∉ S}` of `S : Set G`. -/
def skewPart (S : Set G) : Set G := {u ∈ S | -u ∉ S}

/-- Definitional expansion of `skewPart`. -/
lemma skewPart_def (S : Set G) : skewPart S = {u ∈ S | -u ∉ S} := by rfl

/-- Membership characterization for `skewPart`. -/
@[simp, grind =] theorem mem_skewPart {S : Set G} {u : G} :
    u ∈ skewPart S ↔ u ∈ S ∧ -u ∉ S := by rfl

/-- `Disjoint (skewPart S) (-skewPart S)`. -/
theorem disjoint_skewPart_neg (S : Set G) : Disjoint (skewPart S) (-skewPart S) :=
  Set.disjoint_left.mpr fun _ hu hneg ↦ (mem_skewPart.mp hu).2 (mem_skewPart.mp hneg).1

/-- `(0 : G) ∉ skewPart S`. -/
theorem notMem_zero_skewPart (S : Set G) : (0 : G) ∉ skewPart S := fun h0 ↦
  (mem_skewPart.mp h0).2 (by simpa using (mem_skewPart.mp h0).1)

/-- When `Disjoint S (-S)`, `skewPart S = S`. -/
theorem skewPart_eq_self_of_disjoint {S : Set G} (hS : Disjoint S (-S)) : skewPart S = S := by
  ext u; exact ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, fun hn ↦ Set.disjoint_left.mp hS hu (by simpa)⟩⟩

/-- When `-S = S`, `skewPart S = ∅`. -/
theorem skewPart_eq_empty_of_symm {S : Set G} (hS : -S = S) : skewPart S = ∅ := by
  ext u; simp only [mem_skewPart, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hu; rw [← hS]; simpa using hu

end SkewPart

section CayleyColorSpectrum

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Multiset of eigenvalues of `cayleyColorMatrix Γ f` indexed by `α : Γ`. -/
theorem roots_charpoly_cayleyColorMatrix_symmIso [DecidableEq Γ] (f : Γ → ℂ) :
    (cayleyColorMatrix Γ f).charpoly.roots =
      Multiset.map (fun α : Γ ↦ ∑ y : Γ, f y * symmIsoAddChar Γ α y) Finset.univ.val := by
  rw [roots_charpoly_cayleyColorMatrix]
  have huniv : Finset.univ.val.map (symmIsoAddChar Γ) = (Finset.univ : Finset (AddChar Γ ℂ)).val :=
    congrArg Finset.val (Finset.map_univ_equiv (symmIsoAddChar Γ).toEquiv)
  conv_lhs => rw [← huniv, Multiset.map_map]
  rfl

/-- Complex spectrum of `cayleyColorMatrix Γ f` indexed by `α : Γ`. -/
theorem spectrum_cayleyColorMatrix_symmIso [DecidableEq Γ] (f : Γ → ℂ) :
    spectrum ℂ (cayleyColorMatrix Γ f) =
      Set.range (fun α : Γ ↦ ∑ y : Γ, f y * symmIsoAddChar Γ α y) := by
  rw [spectrum_cayleyColorMatrix]; exact ((symmIsoAddChar Γ).surjective.range_comp _).symm

/-- Splitting of `hsMixedCharEig Γ S ψ` into `S \ skewPart S` and `skewPart S`. -/
theorem hsMixedCharEig_eq_skewPart (S : Set Γ) [Fintype ↑(S \ skewPart S)]
    [Fintype (skewPart S)] (ψ : AddChar Γ ℂ) :
    hsMixedCharEig Γ S ψ =
      (∑ s ∈ (S \ skewPart S).toFinset, ψ s) +
        ∑ s ∈ (skewPart S).toFinset, (Complex.omegaSix * ψ s + Complex.omegaSix ^ 5 * ψ (-s)) := by
  classical
  rw [hsMixedCharEig_def]
  have h1 : Finset.univ.filter (fun x : Γ ↦ x ∈ S ∧ -x ∈ S) = (S \ skewPart S).toFinset := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_sdiff, mem_skewPart]; tauto
  have h2 : Finset.univ.filter (fun x : Γ ↦ x ∈ S ∧ -x ∉ S) = (skewPart S).toFinset := by
    ext x; simp [mem_skewPart]
  rw [h1, h2]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [Complex.omegaSix_pow_five]

end CayleyColorSpectrum

end OpenAddCommGroup_2

section OpenDigraph_3
open Digraph

section MixedSpectra

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Characteristic polynomial of `(addCayley Γ S).hermitianAdjMatrix` via `symmIsoAddChar`. -/
theorem charpoly_hermitianAdjMatrix_addCayley_symmIso [DecidableEq Γ] (S : Set Γ) :
    (addCayley Γ S).hermitianAdjMatrix.charpoly =
      ∏ α : Γ, (Polynomial.X -
        Polynomial.C (AddCommGroup.hsMixedCharEig Γ S (symmIsoAddChar Γ α))) := by
  rw [charpoly_hermitianAdjMatrix_addCayley]
  exact (Fintype.prod_equiv (symmIsoAddChar Γ).toEquiv _ _ fun _ ↦ rfl).symm

/-- HS-spectrum (multiset of roots of `charpoly`) of `Digraph.addCayley Γ S` indexed by `α : Γ`.
-/
theorem hsSpectrum_addCayley_symmIso [DecidableEq Γ] (S : Set Γ) :
    (addCayley Γ S).hermitianAdjMatrix.charpoly.roots =
      Multiset.map (fun α : Γ ↦ AddCommGroup.hsMixedCharEig Γ S (symmIsoAddChar Γ α))
        Finset.univ.val := by
  rw [charpoly_hermitianAdjMatrix_addCayley_symmIso]
  have hne : ∏ α : Γ, (Polynomial.X -
      Polynomial.C (AddCommGroup.hsMixedCharEig Γ S (symmIsoAddChar Γ α))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]; simp

/-- HS-spectrum of an oriented Cayley digraph (`Disjoint S (-S)`) indexed by `α : Γ`. -/
theorem oriented_addCayley_hsSpectrum_symmIso [DecidableEq Γ] {S : Set Γ} [Fintype S]
    (hS : Disjoint S (-S)) :
    (addCayley Γ S).hermitianAdjMatrix.charpoly.roots =
      Multiset.map (fun α : Γ ↦ ∑ s ∈ S.toFinset,
        (Complex.omegaSix * symmIsoAddChar Γ α s +
          Complex.omegaSix ^ 5 * symmIsoAddChar Γ α (-s))) Finset.univ.val := by
  classical
  rw [hsSpectrum_addCayley_symmIso]
  congr 1; ext α
  have hskew : skewPart S = S := skewPart_eq_self_of_disjoint hS
  have hsdiff : (S \ skewPart S).toFinset = ∅ := by simp [hskew]
  rw [hsMixedCharEig_eq_skewPart, hsdiff, Finset.sum_empty, zero_add]
  exact Finset.sum_congr (by ext s; simp [hskew]) fun _ _ ↦ rfl

end MixedSpectra

end OpenDigraph_3

section OpenSimpleGraph_4
open SimpleGraph

section SimpleSpectra

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Symmetry of character eigenvalues under inversion: `λ(-α) = λ(α)`. -/
theorem addCayleyAdjCharEig_neg_symmIso (S : Set Γ) (α : Γ) :
    addCayleyAdjCharEig S (symmIsoAddChar Γ (-α)) =
      addCayleyAdjCharEig S (symmIsoAddChar Γ α) := by
  classical
  rw [addCayleyAdjCharEig_def, addCayleyAdjCharEig_def]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [symmIsoAddChar_neg_left, Complex.star_def, Complex.conj_re]

/-- Characteristic polynomial of `(SimpleGraph.addCayley S).adjMatrix ℝ` indexed by `α : Γ`. -/
theorem addCayley_charpoly_symmIso [DecidableEq Γ] {S : Set Γ} (hS : -S = S)
    [DecidableRel (addCayley S).Adj] :
    ((addCayley S).adjMatrix ℝ).charpoly =
      ∏ α : Γ, (Polynomial.X -
        Polynomial.C (addCayleyAdjCharEig S (symmIsoAddChar Γ α))) := by
  classical
  have hS' : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by rw [← hS]; simpa using hs
  have hmapM : ((addCayley S).adjMatrix ℝ).map (algebraMap ℝ ℂ) = (addCayley S).adjMatrix ℂ := by
    ext u v; by_cases huv : (addCayley S).Adj u v <;> simp [adjMatrix_apply, huv]
  have hdig : (addCayley S).adjMatrix ℂ = (Digraph.addCayley Γ (S \ {0})).adjMatrix ℂ := by
    ext u v; simp only [adjMatrix_apply, Digraph.adjMatrix_apply]
    have heqv : (addCayley S).Adj u v ↔ (Digraph.addCayley Γ (S \ {0})).Adj u v := by
      rw [addCayley_adj, Digraph.addCayley_adj]; constructor
      · rintro ⟨hne, hm | hm⟩
        · exact ⟨by simpa [sub_eq_add_neg, add_comm] using hm,
            by simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hne.symm⟩
        · exact ⟨by simpa [neg_add_rev] using hS' (-v + u) (by simpa [sub_eq_add_neg, add_comm]
            using hm), by simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hne.symm⟩
      · rintro ⟨hm, hne⟩; exact ⟨fun h ↦ hne (by subst h; simp),
          Or.inl (by simpa [sub_eq_add_neg, add_comm] using hm)⟩
    by_cases huv : (addCayley S).Adj u v
    · simp only [huv, ↓reduceIte, heqv.mp huv]
    · simp only [huv, ↓reduceIte, mt heqv.mpr huv]
  have hcpC : ((addCayley S).adjMatrix ℂ).charpoly = ∏ α : Γ, (Polynomial.X -
      Polynomial.C ((addCayleyAdjCharEig S (symmIsoAddChar Γ α) : ℝ) : ℂ)) := by
    rw [hdig, AddCommGroup.adjMatrix_addCayley, AddCommGroup.charpoly_cayleyColorMatrix,
      ← Fintype.prod_equiv (symmIsoAddChar Γ).toEquiv _ _ fun _ ↦ rfl]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [AddCommGroup.sum_adjWeight_mul_addChar, AddCommGroup.adjMixedCharEig_def,
      ofReal_addCayleyAdjCharEig hS']
    exact congrArg (Polynomial.X - Polynomial.C ·)
      (Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl).symm
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← Matrix.charpoly_map, hmapM, hcpC, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun α _ ↦ by simp

/-- Real adjacency spectrum (multiset of roots of `charpoly`) of `SimpleGraph.addCayley S`. -/
theorem spectrum_addCayley_symmIso [DecidableEq Γ] {S : Set Γ} (hS : -S = S)
    [DecidableRel (addCayley S).Adj] :
    ((addCayley S).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun α : Γ ↦ addCayleyAdjCharEig S (symmIsoAddChar Γ α))
        Finset.univ.val := by
  rw [addCayley_charpoly_symmIso hS]
  exact (Polynomial.roots_prod _ _ (Polynomial.monic_prod_of_monic Finset.univ _
    fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero).trans (by simp)

end SimpleSpectra

end OpenSimpleGraph_4

/-! ### 4. Boolean Algebra Atoms and Integral Simple Cayley Graphs -/

section OpenAddCommGroup_5
open AddCommGroup

section Atoms

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- For nonzero `x : G`, `sameCyclicSubgroup y x` iff `y = k • x` for
`k ∈ Nat.gcdResidues (addOrderOf x) 1`. -/
theorem sameCyclicSubgroup_iff_exists_mem_gcdResidues {x : G} (hx : x ≠ 0) (y : G) :
    sameCyclicSubgroup y x ↔ ∃ k ∈ Nat.gcdResidues (addOrderOf x) 1, y = k • x := by
  rw [sameCyclicSubgroup_def, ← mem_cyclicClass_iff, mem_cyclicClass_iff_exists_mem_gcdResidues hx]

/-- For nonzero `x : G`, `cyclicClass x = {k • x | k ∈ gcdResidues (addOrderOf x) 1}`. -/
theorem cyclicClass_eq_setOf_gcdResidues {x : G} (hx : x ≠ 0) :
    cyclicClass x = {y : G | ∃ k ∈ Nat.gcdResidues (addOrderOf x) 1, y = k • x} := by
  ext y; exact mem_cyclicClass_iff_exists_mem_gcdResidues hx

/-- The atoms of `subgroupBooleanAlgebra G` are `{y : G | sameCyclicSubgroup y x}`. -/
theorem isAtom_subgroupBooleanAlgebra_iff_cyclicClass (A : subgroupBooleanAlgebra G) :
    IsAtom A ↔ ∃ x : G, (A : Set G) = {y : G | sameCyclicSubgroup y x} := by
  rw [isAtom_subgroupBooleanAlgebra_iff]
  refine exists_congr fun x ↦ ?_
  have heq : cyclicClass x = {y : G | sameCyclicSubgroup y x} := by
    ext y; simp only [mem_cyclicClass_iff, Set.mem_ofPred_eq, sameCyclicSubgroup_def]
  rw [heq]

end Atoms

end OpenAddCommGroup_5

section OpenDigraph_6
open Digraph

/-- For symmetric `S` (`-S = S`), `Digraph.addCayley G S` is HS-integral iff
`S ∈ AddCommGroup.subgroupBooleanAlgebra G`. -/
theorem isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Set G} (hS : -S = S) :
    (addCayley G S).IsHSIntegral ↔ S ∈ AddCommGroup.subgroupBooleanAlgebra G := by
  classical
  have hS_symm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by rw [← hS]; simpa using hs
  let T : Set G := S \ {0}
  have hT_symm : ∀ s ∈ T, -s ∈ T := fun s ⟨hs, hs0⟩ ↦
    ⟨hS_symm s hs, fun h ↦ hs0 (neg_eq_zero.mp h)⟩
  have hT0 : (0 : G) ∉ T := fun h ↦ h.2 rfl
  have h0_mem : ({0} : Set G) ∈ AddCommGroup.subgroupBooleanAlgebra G :=
    (by ext x; simp : ((⊥ : AddSubgroup G) : Set G) = {0}) ▸
      AddCommGroup.addSubgroup_mem_subgroupBooleanAlgebra (⊥ : AddSubgroup G)
  have hT_mem_iff : T ∈ AddCommGroup.subgroupBooleanAlgebra G ↔
      S ∈ AddCommGroup.subgroupBooleanAlgebra G := by
    refine ⟨fun hT ↦ ?_, fun hSmem ↦ BooleanSubalgebra.sdiff_mem hSmem h0_mem⟩
    by_cases h0S : (0 : G) ∈ S
    · have hSU : S = T ∪ {0} := by
        ext x; simp only [T, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ by by_cases hx0 : x = 0 <;> tauto, fun h ↦ h.elim And.left (· ▸ h0S)⟩
      exact hSU ▸ BooleanSubalgebra.sup_mem hT h0_mem
    · have hST : S = T := by
        ext x; simp only [T, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ ⟨hx, fun hx0 ↦ h0S (hx0 ▸ hx)⟩, And.left⟩
      rwa [hST]
  rw [← hT_mem_iff, ← SimpleGraph.isIntegral_addCayley_iff_mem_subgroupBooleanAlgebra hT_symm,
    SimpleGraph.isIntegral_addCayley_iff_forall_addChar hT_symm hT0, isHSIntegral_addCayley_iff]
  refine forall_congr' fun ψ ↦ ?_
  have hhs : AddCommGroup.hsMixedCharEig G S ψ = ∑ s ∈ S.toFinset, ψ s := by
    rw [hsMixedCharEig_eq_skewPart, skewPart_eq_empty_of_symm hS]; simp
  rw [hhs]; by_cases h0S : (0 : G) ∈ S
  · have hsplit : S.toFinset = insert 0 T.toFinset := by
      ext x; simp only [T, Set.mem_toFinset, Finset.mem_insert, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by by_cases hx0 : x = 0 <;> tauto, fun h ↦ h.elim (· ▸ h0S) And.left⟩
    rw [hsplit, Finset.sum_insert (by simp [hT0]), ψ.map_zero_eq_one]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by push_cast; linear_combination hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + 1, by push_cast; linear_combination hk⟩⟩
  · exact (show S.toFinset = T.toFinset by
      ext x; simp only [T, Set.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ ⟨hx, fun hx0 ↦ h0S (hx0 ▸ hx)⟩, And.left⟩) ▸ Iff.rfl

end OpenDigraph_6

end Papers.arxiv_2112_15438
