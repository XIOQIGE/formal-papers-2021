module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramanujan Srihari,
"Non-Induced Representations of Finite Cyclic Groups", arXiv:2110.07987 (v1),
https://arxiv.org/abs/2110.07987. Original paper copyright (c) 2021 Ramanujan Srihari,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic

import PaperLib.RepresentationTheory.RepresentationRing.CharacterPairing
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Representation Ring of Finite Cyclic Groups (`arXiv:2110.07987v1`)

Formalization of Sections 1 and 2 of Ramanujan Srihari, *Non-Induced Representations of Finite
Cyclic Groups* (`arXiv:2110.07987v1`, `main.tex`), establishing
Schur's scalar lemma for commutative groups over algebraically closed fields, the infinite-group
dimensionality counterexample and finite-dimensional / finite-group repairs, the primitive linear
character `TauCeti.primitiveChar` and classification of irreducible representations of a finite
cyclic group as tensor powers of `FDRep.primitiveCharRep`, and the presentation
$R_K(G) \cong \mathbb{Z}[\chi_G] \cong \mathbb{Z}[X]/\langle X^n - 1 \rangle$.

## Main declarations

- `Representation.exists_units_smul_of_isIrreducible`, `FDRep.exists_units_smul_of_simple`:
  every group element acts by a unit scalar on a finite-dimensional irreducible representation of a
  commutative group over an algebraically closed field.
- `Representation.ratFuncMul`, `Representation.ratFuncMul_def`, `Representation.ratFuncMul_apply`,
  `Representation.isIrreducible_and_not_finiteDimensional_ratFuncMul`: left multiplication of
  `(RatFunc K)ˣ` on `RatFunc K`, giving an infinite-dimensional irreducible representation of a
  commutative group over any field `K`.
- `FDRep.finrank_eq_one_of_simple_commGroup`,
  `Representation.finiteDimensional_and_finrank_eq_one_of_isIrreducible`: finite-dimensionality and
  one-dimensionality for simple `FDRep` objects of commutative groups and irreducible
  representations of finite commutative groups.
- `TauCeti.existsUnique_monoidHom_apply_gen_eq`, `TauCeti.primitiveChar`,
  `TauCeti.coe_primitiveChar_gen`, `TauCeti.coe_primitiveChar_pow`,
  `TauCeti.coe_primitiveChar_zpow`, `TauCeti.primitiveChar_eq_iff`,
  `TauCeti.primitiveChar_pow_natCard`, `TauCeti.primitiveChar_pow_injOn`: the primitive linear
  character of a finite cyclic group sending a chosen generator to a primitive `|G|`-th root of
  unity.
- `FDRep.primitiveCharRep`, `FDRep.tensorPow`, `FDRep.tensorPowOfLinearCharacterIso`,
  `TauCeti.of_ofLinearCharacter_mul`, `TauCeti.of_ofLinearCharacter_one`,
  `TauCeti.of_ofLinearCharacter_pow`: the bundled primitive representation and compatibility of
  tensor powers with powers of linear characters.
- `Representation.existsUnique_lt_equiv_primitiveChar_pow`,
  `FDRep.existsUnique_lt_iso_primitiveChar_pow`,
  `FDRep.existsUnique_lt_iso_tensorPow_primitiveCharRep`: unique classification of irreducible
  representations of a finite cyclic group as tensor powers `0 ≤ k < |G|` of `χ_G`.
- `TauCeti.adjoin_int_primitiveCharRep_eq_top`, `TauCeti.repRingEquivAdjoinPrimitiveChar`,
  `TauCeti.cyclicRepRingEquivQuot`: the presentation
  $R_K(G) \cong \mathbb{Z}[\chi_G] \cong \mathbb{Z}[X]/\langle X^{|G|} - 1 \rangle$.

## Source correspondence

- `main.tex` (Sections 1–2, lines 42–144):
  - Section 1 (`R_K(G)`): `TauCeti.repRing`, `TauCeti.SplitK0.of`.
  - Section 2, Lemma 2.1: `Representation.exists_units_smul_of_isIrreducible`,
    `FDRep.exists_units_smul_of_simple`.
  - Section 2, Lemma 2.2: `Representation.ratFuncMul`,
    `Representation.isIrreducible_and_not_finiteDimensional_ratFuncMul`, Mathlib's
    `Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`,
    `FDRep.finrank_eq_one_of_simple_commGroup`,
    `Representation.finiteDimensional_and_finrank_eq_one_of_isIrreducible`.
  - Section 2, primitive character: `TauCeti.existsUnique_monoidHom_apply_gen_eq`,
    `TauCeti.primitiveChar`, `FDRep.primitiveCharRep`, `FDRep.tensorPow`,
    `FDRep.tensorPowOfLinearCharacterIso`, `TauCeti.of_tensor_ofLinearCharacter`,
    `TauCeti.of_ofLinearCharacter_mul`, `TauCeti.of_ofLinearCharacter_one`,
    `TauCeti.of_ofLinearCharacter_pow`.
  - Section 2, Proposition 2.1: `Representation.existsUnique_lt_equiv_primitiveChar_pow`,
    `FDRep.existsUnique_lt_iso_primitiveChar_pow`,
    `FDRep.existsUnique_lt_iso_tensorPow_primitiveCharRep`.
  - Section 2, Eq. (2): `TauCeti.adjoin_int_primitiveCharRep_eq_top`,
    `TauCeti.repRingEquivAdjoinPrimitiveChar`, `TauCeti.cyclicRepRingEquivQuot`.

## Formalization notes

- In Lemma 2.2 (`main.tex:125-127`), the source omits the finite-dimensionality assumption
  that was stated explicitly in Lemma 2.1 and the preceding paragraph. Without that hypothesis,
  an irreducible representation of an arbitrary commutative group over an algebraically closed field
  need not be one-dimensional: `Representation.ratFuncMul` gives an explicit counterexample over
  every field `K` (including algebraically closed fields of characteristic zero). Adding either
  finite-dimensionality (`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`,
  `FDRep.finrank_eq_one_of_simple_commGroup`) or finiteness of `G`
  (`Representation.finiteDimensional_and_finrank_eq_one_of_isIrreducible`) restores the conclusion.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

namespace Papers.arxiv_2110_07987

/-! ### Scalar action on finite-dimensional irreducible representations of commutative groups -/

namespace Representation

open _root_.Representation

/-- Over an algebraically closed field, every element of a commutative group acts by a unit scalar
on any finite-dimensional irreducible representation. -/
theorem exists_units_smul_of_isIrreducible {K G V : Type*} [Field K] [IsAlgClosed K]
    [CommGroup G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) [ρ.IsIrreducible] (g : G) :
    ∃ c : Kˣ, ρ g = (c : K) • LinearMap.id := by
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) (ρ g) fun h v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm g h, map_mul, mul_apply_eq_comp]
  have hne : c ≠ 0 := by
    rintro rfl
    have : Nontrivial V := ‹ρ.IsIrreducible›.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    calc
      v = ρ (g⁻¹ * g) v := by rw [inv_mul_cancel, map_one, one_apply_eq_self]
      _ = ρ g⁻¹ (ρ g v) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ g⁻¹ (0 : V) := by rw [hc v, zero_smul]
      _ = 0 := map_zero _
  exact ⟨Units.mk0 c hne, LinearMap.ext fun v ↦ by simp [hc v]⟩

end Representation

namespace FDRep

open _root_.FDRep

/-- Bundled form of scalar action: over an algebraically closed field, every element of a
commutative group acts by a unit scalar on any simple finite-dimensional representation. -/
theorem exists_units_smul_of_simple {K : Type u} {G : Type v} [Field K] [IsAlgClosed K]
    [CommGroup G] (W : FDRep K G) [Simple W] (g : G) :
    ∃ c : Kˣ, W.ρ g = (c : K) • LinearMap.id := by
  have := FDRep.isIrreducible_of_simple W
  exact Representation.exists_units_smul_of_isIrreducible W.ρ g

end FDRep

/-! ### Infinite-dimensional counterexample and dimensionality repairs -/

namespace Representation

open _root_.Representation

/-- The regular multiplication representation of `(RatFunc K)ˣ` on `RatFunc K` over a field `K`,
acting by left multiplication. -/
@[expose] noncomputable def ratFuncMul (K : Type*) [Field K] :
    Representation K (RatFunc K)ˣ (RatFunc K) :=
  (Algebra.lsmul K K (RatFunc K)).toMonoidHom.comp (Units.coeHom (RatFunc K))

/-- Unfolding `Representation.ratFuncMul`. -/
theorem ratFuncMul_def (K : Type*) [Field K] :
    ratFuncMul K =
      (Algebra.lsmul K K (RatFunc K)).toMonoidHom.comp (Units.coeHom (RatFunc K)) :=
  rfl

/-- `Representation.ratFuncMul` acts by left multiplication on `RatFunc K`. -/
@[simp]
theorem ratFuncMul_apply (K : Type*) [Field K] (u : (RatFunc K)ˣ) (f : RatFunc K) :
    ratFuncMul K u f = (u : RatFunc K) * f := by
  simp [ratFuncMul_def]

/-- Over any field `K`, `Representation.ratFuncMul K` is an irreducible representation of a
commutative group whose carrier is infinite-dimensional over `K` (and in particular does not have
rank `1`). -/
theorem isIrreducible_and_not_finiteDimensional_ratFuncMul (K : Type*) [Field K] :
    (ratFuncMul K).IsIrreducible ∧ ¬ FiniteDimensional K (RatFunc K) ∧
      Module.rank K (RatFunc K) ≠ 1 := by
  have hIrr : (ratFuncMul K).IsIrreducible := by
    have hNontriv : Nontrivial (Subrepresentation (ratFuncMul K)) := by
      refine ⟨⟨⊥, ⊤, fun hbot ↦ ?_⟩⟩
      have hmem : (1 : RatFunc K) ∈ (⊥ : Subrepresentation (ratFuncMul K)).toSubmodule := by
        rw [hbot]
        exact Submodule.mem_top
      exact one_ne_zero ((Submodule.mem_bot K).mp hmem)
    refine ⟨fun σ ↦ ?_⟩
    by_cases hbot : σ = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
      rw [Subrepresentation.toSubmodule_top, eq_top_iff]
      have hne : σ.toSubmodule ≠ ⊥ := fun h ↦
        hbot (Subrepresentation.toSubmodule_injective
          (h.trans Subrepresentation.toSubmodule_bot.symm))
      obtain ⟨x, hxσ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have h1 : (1 : RatFunc K) ∈ σ.toSubmodule := by
        have hmem := σ.apply_mem_toSubmodule (Units.mk0 x hx0)⁻¹ hxσ
        simpa [ratFuncMul_apply, inv_mul_cancel₀ hx0] using hmem
      intro y _
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hmem := σ.apply_mem_toSubmodule (Units.mk0 y hy0) h1
        simpa [ratFuncMul_apply] using hmem
  have hNotFin : ¬ FiniteDimensional K (RatFunc K) := fun _ ↦
    Algebra.transcendental_iff_not_isAlgebraic.mp RatFunc.transcendental
      (Algebra.IsAlgebraic.of_finite K (RatFunc K))
  have hRank : Module.rank K (RatFunc K) ≠ 1 := fun h1 ↦
    hNotFin (Module.rank_lt_aleph0_iff.mp (h1 ▸ Cardinal.one_lt_aleph0))
  exact ⟨hIrr, hNotFin, hRank⟩

/-- Every irreducible representation of a finite commutative group over an algebraically closed
field is finite-dimensional of dimension `1`. -/
theorem finiteDimensional_and_finrank_eq_one_of_isIrreducible {K G V : Type*}
    [Field K] [IsAlgClosed K] [CommGroup G] [Finite G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) [ρ.IsIrreducible] :
    FiniteDimensional K V ∧ Module.finrank K V = 1 := by
  have hfin : FiniteDimensional K V := Module.Finite.equiv ρ.asModuleEquiv
  exact ⟨hfin, IsIrreducible.finrank_eq_one_of_isMulCommutative ρ⟩

end Representation

namespace FDRep

open _root_.FDRep

/-- Every simple finite-dimensional representation of a commutative group over an algebraically
closed field is one-dimensional. -/
theorem finrank_eq_one_of_simple_commGroup {K : Type u} {G : Type v} [Field K] [IsAlgClosed K]
    [CommGroup G] (W : FDRep K G) [Simple W] :
    Module.finrank K W = 1 := by
  have hIrr := FDRep.isIrreducible_of_simple W
  exact hIrr.finrank_eq_one_of_isMulCommutative W.ρ

end FDRep

/-! ### Primitive character of a finite cyclic group -/

namespace TauCeti

open _root_.TauCeti

section PrimitiveChar

/-- Given a generator `σ` of a finite group `G` and a primitive `|G|`-th root of unity `ζ` in a
field `K`, there exists a unique linear character `χ : G →* Kˣ` sending `σ` to `ζ`. -/
theorem existsUnique_monoidHom_apply_gen_eq {K G : Type*} [Field K] [Group G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    ∃! χ : G →* Kˣ, (χ σ : K) = ζ := by
  let u : Kˣ := (hζ.isUnit Nat.card_pos.ne').unit
  have hu_pow : u ^ Nat.card G = 1 := Units.ext (by simp [u, hζ.pow_eq_one])
  have hdvd : orderOf u ∣ orderOf σ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    exact orderOf_dvd_of_pow_eq_one hu_pow
  refine ⟨monoidHomOfForallMemZpowers hσ hdvd, ?_, fun ψ hψ ↦ ?_⟩
  · simp [u]
  · rw [MonoidHom.eq_iff_eq_on_generator hσ]
    apply Units.ext
    simpa [u] using hψ

/-- The primitive linear character `χ_G : G →* Kˣ` of a finite cyclic group `G` generated by `σ`,
sending `σ` to the chosen primitive `|G|`-th root of unity `ζ`. -/
noncomputable def primitiveChar {K G : Type*} [Field K] [Group G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    G →* Kˣ :=
  (existsUnique_monoidHom_apply_gen_eq hσ hζ).choose

section PrimitiveCharAPI

variable {K G : Type*} [Field K] [Group G] [Finite G]
  {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
  {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))

/-- Evaluation of `TauCeti.primitiveChar` at the chosen generator `σ` equals `ζ`. -/
@[simp, grind =]
theorem coe_primitiveChar_gen : (primitiveChar hσ hζ σ : K) = ζ :=
  (existsUnique_monoidHom_apply_gen_eq hσ hζ).choose_spec.1

/-- Evaluation of `TauCeti.primitiveChar` at `σ ^ m` for `m : ℕ` equals `ζ ^ m`. -/
@[grind =]
theorem coe_primitiveChar_pow (m : ℕ) : (primitiveChar hσ hζ (σ ^ m) : K) = ζ ^ m := by
  rw [map_pow, Units.val_pow_eq_pow_val, coe_primitiveChar_gen]

/-- Evaluation of `TauCeti.primitiveChar` at `σ ^ m` for `m : ℤ` equals `ζ ^ m`. -/
@[grind =]
theorem coe_primitiveChar_zpow (m : ℤ) : (primitiveChar hσ hζ (σ ^ m) : K) = ζ ^ m := by
  have : NeZero (ζ : K) := ⟨hζ.ne_zero Nat.card_pos.ne'⟩
  rw [map_zpow, Units.val_zpow_eq_zpow_val, coe_primitiveChar_gen]

/-- A linear character `χ : G →* Kˣ` equals `TauCeti.primitiveChar hσ hζ` if and only if
`(χ σ : K) = ζ`. -/
theorem primitiveChar_eq_iff {χ : G →* Kˣ} :
    χ = primitiveChar hσ hζ ↔ (χ σ : K) = ζ :=
  ⟨fun h ↦ h ▸ coe_primitiveChar_gen hσ hζ,
    fun h ↦ (existsUnique_monoidHom_apply_gen_eq hσ hζ).choose_spec.2 χ h⟩

/-- The `|G|`-th power of `TauCeti.primitiveChar hσ hζ` is the trivial character. -/
theorem primitiveChar_pow_natCard : primitiveChar hσ hζ ^ Nat.card G = 1 := by
  rw [MonoidHom.eq_iff_eq_on_generator hσ]
  apply Units.ext
  simp [hζ.pow_eq_one]

/-- The powers `k ↦ (TauCeti.primitiveChar hσ hζ) ^ k` for `0 ≤ k < |G|` are pairwise distinct. -/
theorem primitiveChar_pow_injOn :
    Set.InjOn (fun k : ℕ ↦ primitiveChar hσ hζ ^ k) (Set.Iio (Nat.card G)) := by
  intro i hi j hj hij
  have hij_val : (ζ ^ i : K) = ζ ^ j := by
    have h := congrArg (fun χ : G →* Kˣ ↦ (χ σ : K)) hij
    simpa using h
  exact hζ.pow_inj hi hj hij_val

end PrimitiveCharAPI

end PrimitiveChar

end TauCeti

/-! ### Bundled primitive representation, tensor powers, and representation-ring products -/

namespace FDRep

open _root_.FDRep

section PrimitiveCharRep

variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]
  {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
  {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))

/-- The bundled one-dimensional representation associated to `TauCeti.primitiveChar hσ hζ`. -/
@[expose] noncomputable def primitiveCharRep : FDRep K G :=
  FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ)

/-- Unfolding `FDRep.primitiveCharRep`. -/
theorem primitiveCharRep_def :
    primitiveCharRep hσ hζ = FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ) :=
  rfl

/-- The trace character of `FDRep.primitiveCharRep` at `g` equals
`(TauCeti.primitiveChar hσ hζ g : K)`. -/
@[simp, grind =]
theorem char_primitiveCharRep (g : G) :
    (primitiveCharRep hσ hζ).character g = (TauCeti.primitiveChar hσ hζ g : K) :=
  FDRep.char_ofLinearCharacter _ g

/-- `FDRep.primitiveCharRep` has dimension `1`. -/
@[simp]
theorem finrank_primitiveCharRep :
    Module.finrank K (primitiveCharRep hσ hζ) = 1 :=
  FDRep.finrank_ofLinearCharacter _

/-- `FDRep.primitiveCharRep` is a simple object of `FDRep K G`. -/
instance simple_primitiveCharRep : Simple (primitiveCharRep hσ hζ) :=
  FDRep.simple_ofLinearCharacter _

end PrimitiveCharRep

section TensorPow

variable {K : Type u} {G : Type v} [CommRing K] [Monoid G]

/-- The recursive `k`-fold tensor power of an object `V : FDRep K G`, sending `0 ↦ 𝟙_ (FDRep K G)`
and `k + 1 ↦ FDRep.tensorPow V k ⊗ V`. -/
@[expose] noncomputable def tensorPow (V : FDRep K G) : ℕ → FDRep K G
  | 0 => 𝟙_ (FDRep K G)
  | k + 1 => tensorPow V k ⊗ V

/-- The zero-fold tensor power is the tensor unit. -/
@[simp]
theorem tensorPow_zero (V : FDRep K G) : tensorPow V 0 = 𝟙_ (FDRep K G) :=
  rfl

/-- The `(k + 1)`-st tensor power is `FDRep.tensorPow V k ⊗ V`. -/
@[simp]
theorem tensorPow_succ (V : FDRep K G) (k : ℕ) :
    tensorPow V (k + 1) = tensorPow V k ⊗ V :=
  rfl

/-- Canonical isomorphism between the tensor unit `𝟙_ (FDRep K G)` and
`FDRep.ofLinearCharacter 1`. -/
noncomputable def tensorUnitIsoOfLinearCharacterOne :
    𝟙_ (FDRep K G) ≅ FDRep.ofLinearCharacter (1 : G →* Kˣ) :=
  (LinearEquiv.toFDRepIso (X := 𝟙_ (FDRep K G))
      (Y := FDRep.of (Representation.ofLinearCharacter (1 : G →* Kˣ)))
      (LinearEquiv.refl K K) fun g x ↦ by
    rw [FDRep.tensorUnit_ρ, LinearMap.id_apply, FDRep.of_ρ',
      Representation.ofLinearCharacter_apply, MonoidHom.one_apply, Units.val_one, one_mul]) ≪≫
    eqToIso (FDRep.ofLinearCharacter_def 1).symm

private theorem lid_tensor_ofLinearCharacter_apply (χ ψ : G →* Kˣ) (g : G) (z : K ⊗[K] K) :
    _root_.TensorProduct.lid K K
        (TensorProduct.map (Representation.ofLinearCharacter χ g)
          (Representation.ofLinearCharacter ψ g) z) =
      Representation.ofLinearCharacter (χ * ψ) g (_root_.TensorProduct.lid K K z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Representation.ofLinearCharacter_apply,
      _root_.TensorProduct.lid_tmul, smul_eq_mul, MonoidHom.mul_apply, Units.val_mul]
    ring
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Canonical isomorphism `FDRep.ofLinearCharacter χ ⊗ FDRep.ofLinearCharacter ψ ≅
FDRep.ofLinearCharacter (χ * ψ)` in `FDRep K G`. -/
noncomputable def tensorOfLinearCharacterIso (χ ψ : G →* Kˣ) :
    FDRep.ofLinearCharacter χ ⊗ FDRep.ofLinearCharacter ψ ≅
      FDRep.ofLinearCharacter (χ * ψ) :=
  (eqToIso (by rw [FDRep.ofLinearCharacter_def χ, FDRep.ofLinearCharacter_def ψ])) ≪≫
    (LinearEquiv.toFDRepIso
        (X := FDRep.of (Representation.ofLinearCharacter χ) ⊗
          FDRep.of (Representation.ofLinearCharacter ψ))
        (Y := FDRep.of (Representation.ofLinearCharacter (χ * ψ)))
        (_root_.TensorProduct.lid K K) fun g z ↦ by
      rw [FDRep.tensor_ρ, FDRep.of_ρ', FDRep.of_ρ', FDRep.of_ρ']
      exact lid_tensor_ofLinearCharacter_apply χ ψ g z) ≪≫
    (eqToIso (FDRep.ofLinearCharacter_def (χ * ψ)).symm)

/-- Canonical isomorphism between the recursive `k`-fold tensor power of
`FDRep.ofLinearCharacter χ` and `FDRep.ofLinearCharacter (χ ^ k)`. -/
noncomputable def tensorPowOfLinearCharacterIso (χ : G →* Kˣ) :
    ∀ k : ℕ, FDRep.tensorPow (FDRep.ofLinearCharacter χ) k ≅ FDRep.ofLinearCharacter (χ ^ k)
  | 0 => by
    simpa [pow_zero] using tensorUnitIsoOfLinearCharacterOne
  | k + 1 =>
    (tensorIso (tensorPowOfLinearCharacterIso χ k) (Iso.refl _)) ≪≫
      (tensorOfLinearCharacterIso (χ ^ k) χ) ≪≫
      (by rw [pow_succ])

end TensorPow

end FDRep

namespace TauCeti

open _root_.TauCeti

section LinearCharacterRepRing

variable {K : Type u} {G : Type v} [Field K] [Monoid G]

/-- The class of a tensor product of two linear-character representations in `TauCeti.repRing K G`
equals the class of the pointwise product character. -/
@[simp]
theorem of_tensor_ofLinearCharacter (χ ψ : G →* Kˣ) :
    (SplitK0.of (FDRep.ofLinearCharacter χ ⊗ FDRep.ofLinearCharacter ψ) : repRing K G) =
      SplitK0.of (FDRep.ofLinearCharacter (χ * ψ)) :=
  SplitK0.of_congr (FDRep.tensorOfLinearCharacterIso χ ψ)

/-- Multiplication of linear-character classes in `TauCeti.repRing K G` corresponds to pointwise
multiplication of characters. -/
@[grind =]
theorem of_ofLinearCharacter_mul (χ ψ : G →* Kˣ) :
    (SplitK0.of (FDRep.ofLinearCharacter χ) : repRing K G) *
        SplitK0.of (FDRep.ofLinearCharacter ψ) =
      SplitK0.of (FDRep.ofLinearCharacter (χ * ψ)) := by
  rw [SplitK0.of_mul_of, of_tensor_ofLinearCharacter]

/-- The trivial linear character represents the multiplicative identity `1` in
`TauCeti.repRing K G`. -/
@[simp]
theorem of_ofLinearCharacter_one :
    (SplitK0.of (FDRep.ofLinearCharacter (1 : G →* Kˣ)) : repRing K G) = 1 := by
  rw [SplitK0.one_def]
  exact SplitK0.of_congr (FDRep.tensorUnitIsoOfLinearCharacterOne).symm

/-- Powers of a linear-character class in `TauCeti.repRing K G` correspond to powers of the
character. -/
@[simp]
theorem of_ofLinearCharacter_pow (χ : G →* Kˣ) (k : ℕ) :
    (SplitK0.of (FDRep.ofLinearCharacter χ) : repRing K G) ^ k =
      SplitK0.of (FDRep.ofLinearCharacter (χ ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, of_ofLinearCharacter_mul, pow_succ]

end LinearCharacterRepRing

end TauCeti

/-! ### Classification of irreducible representations of finite cyclic groups -/

namespace Representation

open _root_.Representation

/-- Over an algebraically closed field, every irreducible representation of a finite cyclic group
generated by `σ` is equivalent to `Representation.ofLinearCharacter (χ_G ^ k)` for a unique
`0 ≤ k < |G|`. -/
theorem existsUnique_lt_equiv_primitiveChar_pow {K G V : Type*}
    [Field K] [IsAlgClosed K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) [ρ.IsIrreducible] :
    ∃! k : ℕ, k < Nat.card G ∧
      Nonempty (ρ.Equiv (Representation.ofLinearCharacter (TauCeti.primitiveChar hσ hζ ^ k))) := by
  have hfin : FiniteDimensional K V := (finiteDimensional_and_finrank_eq_one_of_isIrreducible ρ).1
  obtain ⟨c, hc⟩ := exists_units_smul_of_isIrreducible ρ σ
  have : Nontrivial V := ‹ρ.IsIrreducible›.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpow_ρ (m : ℕ) : ρ (σ ^ m) = ((c : K) ^ m) • LinearMap.id := by
    induction m with
    | zero =>
      rw [pow_zero, map_one, pow_zero, one_smul]
      rfl
    | succ m ih =>
      rw [pow_succ, map_mul, Module.End.mul_eq_comp, ih, hc, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, smul_smul, pow_succ]
  have hσ_ord : σ ^ Nat.card G = 1 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hσ, pow_orderOf_eq_one]
  have hc_pow : (c : K) ^ Nat.card G = 1 := by
    have h1 : ρ (σ ^ Nat.card G) v = v := by rw [hσ_ord, map_one, one_apply_eq_self]
    rw [hpow_ρ, LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact smul_left_injective K hv (h1.trans (one_smul K v).symm)
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hc_pow
  have hact : ∀ g : G, ρ g =
      (((TauCeti.primitiveChar hσ hζ ^ k) g : K) • (1 : Module.End K V)) := by
    intro g
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
    let r : ℕ := (m % (Nat.card G : ℤ)).toNat
    have hr_cast : (r : ℤ) = m % (Nat.card G : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr Nat.card_pos).ne')
    have hpow_eq : σ ^ m = σ ^ r := by
      have hdiv : σ ^ ((Nat.card G : ℤ) * (m / (Nat.card G : ℤ))) = 1 := by
        rw [zpow_mul, zpow_natCast, hσ_ord, one_zpow]
      calc
        σ ^ m = σ ^ (m % (Nat.card G : ℤ) + (Nat.card G : ℤ) * (m / (Nat.card G : ℤ))) := by
          rw [Int.emod_add_mul_ediv]
        _ = σ ^ (m % (Nat.card G : ℤ)) * σ ^ ((Nat.card G : ℤ) * (m / (Nat.card G : ℤ))) :=
          zpow_add σ _ _
        _ = σ ^ r := by rw [hdiv, mul_one, ← hr_cast, zpow_natCast]
    rw [hpow_eq, hpow_ρ r]
    have hχr : ((TauCeti.primitiveChar hσ hζ ^ k) (σ ^ r) : K) = (c : K) ^ r := by
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, TauCeti.coe_primitiveChar_pow,
        ← pow_mul, mul_comm r k, pow_mul, hk_eq]
    rw [hχr]
    rfl
  refine ⟨k, ⟨hk_lt, (‹ρ.IsIrreducible›.nonempty_equiv_ofLinearCharacter_iff _).mpr hact⟩, ?_⟩
  rintro l ⟨hl_lt, hl_eq⟩
  have h1 := hact σ
  have h2 := (‹ρ.IsIrreducible›.nonempty_equiv_ofLinearCharacter_iff
    (TauCeti.primitiveChar hσ hζ ^ l)).mp hl_eq σ
  have hkl : ((TauCeti.primitiveChar hσ hζ ^ k) σ : K) =
      ((TauCeti.primitiveChar hσ hζ ^ l) σ : K) := by
    have hv1 := congrArg (fun T : Module.End K V ↦ T v) (h1.symm.trans h2)
    simp only [LinearMap.smul_apply, one_apply_eq_self] at hv1
    exact smul_left_injective K hv hv1
  have hζkl : ζ ^ k = ζ ^ l := by
    simpa [MonoidHom.pow_apply, Units.val_pow_eq_pow_val] using hkl
  exact (hζ.pow_inj hk_lt hl_lt hζkl).symm

end Representation

namespace FDRep

open _root_.FDRep

/-- Bundled classification: over an algebraically closed field, every simple object of `FDRep K G`
for a finite cyclic group generated by `σ` is isomorphic to
`FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ ^ k)` for a unique `0 ≤ k < |G|`. -/
theorem existsUnique_lt_iso_primitiveChar_pow {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (W : FDRep K G) [Simple W] :
    ∃! k : ℕ, k < Nat.card G ∧
      Nonempty (W ≅ FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ ^ k)) := by
  have := FDRep.isIrreducible_of_simple W
  simpa only [TauCeti.nonempty_fdRepIso_iff, FDRep.ofLinearCharacter_def, FDRep.of_ρ'] using
    Representation.existsUnique_lt_equiv_primitiveChar_pow hσ hζ W.ρ

/-- Bundled tensor-power classification: over an algebraically closed field, every simple object of
`FDRep K G` for a finite cyclic group generated by `σ` is isomorphic to the `k`-fold tensor power
`FDRep.tensorPow (FDRep.primitiveCharRep hσ hζ) k` for a unique `0 ≤ k < |G|`. -/
theorem existsUnique_lt_iso_tensorPow_primitiveCharRep {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (W : FDRep K G) [Simple W] :
    ∃! k : ℕ, k < Nat.card G ∧
      Nonempty (W ≅ FDRep.tensorPow (FDRep.primitiveCharRep hσ hζ) k) := by
  have hiff (k : ℕ) :
      Nonempty (W ≅ FDRep.tensorPow (FDRep.primitiveCharRep hσ hζ) k) ↔
        Nonempty (W ≅ FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ ^ k)) := by
    have hiso : FDRep.tensorPow (FDRep.primitiveCharRep hσ hζ) k ≅
        FDRep.ofLinearCharacter (TauCeti.primitiveChar hσ hζ ^ k) := by
      rw [FDRep.primitiveCharRep_def]
      exact FDRep.tensorPowOfLinearCharacterIso _ k
    exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ hiso⟩, fun ⟨e⟩ ↦ ⟨e ≪≫ hiso.symm⟩⟩
  simpa only [hiff] using existsUnique_lt_iso_primitiveChar_pow hσ hζ W

end FDRep

/-! ### Structure of the representation ring of a finite cyclic group -/

namespace TauCeti

open _root_.TauCeti

section RepRingPresentation

/-- The class `[χ_G]` of the primitive linear character generates `TauCeti.repRing K G` as a
`ℤ`-algebra. -/
theorem adjoin_int_primitiveCharRep_eq_top {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    Algebra.adjoin ℤ ({SplitK0.of (FDRep.primitiveCharRep hσ hζ)} : Set (repRing K G)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  set S : Subalgebra ℤ (repRing K G) :=
    Algebra.adjoin ℤ ({SplitK0.of (FDRep.primitiveCharRep hσ hζ)} : Set (repRing K G))
  induction x using SplitK0.induction_on with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | neg a ha => exact S.neg_mem ha
  | of W =>
    have : Invertible (Nat.card G : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hchoose (i : Fin (Nat.card (ConjClasses G))) :
        ∃ k : ℕ, k < Nat.card G ∧
          Nonempty ((irreducibleRepresentation K i).Equiv
            (Representation.ofLinearCharacter (primitiveChar hσ hζ ^ k))) :=
      (Representation.existsUnique_lt_equiv_primitiveChar_pow hσ hζ
        (irreducibleRepresentation K i)).exists
    choose k hk_lt hk_eq using hchoose
    let y : repRing K G :=
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (Module.finrank K
          (Representation.IntertwiningMap W.ρ (irreducibleRepresentation K i))) •
            (SplitK0.of (FDRep.primitiveCharRep hσ hζ) ^ k i)
    have hyS : y ∈ S := by
      refine S.sum_mem fun i _ ↦ ?_
      rw [nsmul_eq_mul]
      exact S.mul_mem (natCast_mem S _) (S.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
    have hchar : repRingCharacter K G (SplitK0.of W) = repRingCharacter K G y := by
      rw [repRingCharacter_of, character_eq_sum_nsmul_irreducibleCharacter W]
      have hy_char : repRingCharacter K G y =
          ∑ i : Fin (Nat.card (ConjClasses G)),
            (Module.finrank K
              (Representation.IntertwiningMap W.ρ (irreducibleRepresentation K i))) •
                (irreducibleCharacter K i) := by
        simp only [y, map_sum, map_nsmul, map_pow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [FDRep.primitiveCharRep_def, ← map_pow, of_ofLinearCharacter_pow, repRingCharacter_of]
        ext g
        have hci := congrFun (Representation.char_iso (hk_eq i).some) g
        rw [character_irreducibleRepresentation] at hci
        simpa [FDRep.char_ofLinearCharacter] using hci.symm
      exact hy_char.symm
    have hW : SplitK0.of W = y := repRingCharacter_injective hchar
    exact hW ▸ hyS

/-- The ring isomorphism $R_K(G) \simeq+* \mathbb{Z}[\chi_G]$ identifying the representation ring of
a finite cyclic group with the `ℤ`-subalgebra generated by `[χ_G]`. -/
@[expose] noncomputable def repRingEquivAdjoinPrimitiveChar {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    repRing K G ≃+*
      Algebra.adjoin ℤ ({SplitK0.of (FDRep.primitiveCharRep hσ hζ)} : Set (repRing K G)) :=
  (Subalgebra.topEquiv.symm.trans
    (Subalgebra.equivOfEq ⊤ _ (adjoin_int_primitiveCharRep_eq_top hσ hζ).symm)).toRingEquiv

@[simp]
theorem coe_repRingEquivAdjoinPrimitiveChar_apply {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) (x : repRing K G) :
    (repRingEquivAdjoinPrimitiveChar hσ hζ x : repRing K G) = x :=
  rfl

@[simp]
theorem repRingEquivAdjoinPrimitiveChar_symm_apply {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (x : Algebra.adjoin ℤ ({SplitK0.of (FDRep.primitiveCharRep hσ hζ)} : Set (repRing K G))) :
    (repRingEquivAdjoinPrimitiveChar hσ hζ).symm x = (x : repRing K G) :=
  rfl

/-- Explicit ring isomorphism $R_K(G) \xrightarrow{\sim} \mathbb{Z}[X] / \langle X^{|G|} - 1
\rangle$ mapping the class `[χ_G]` of the primitive linear character to $\overline{X}$. -/
@[expose] noncomputable def cyclicRepRingEquivQuot {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    repRing K G ≃+*
      (Polynomial ℤ ⧸ Ideal.span ({Polynomial.X ^ Nat.card G - 1} : Set (Polynomial ℤ))) :=
  let xG : repRing K G := SplitK0.of (FDRep.primitiveCharRep hσ hζ)
  let I : Ideal (Polynomial ℤ) := Ideal.span ({Polynomial.X ^ Nat.card G - 1} : Set (Polynomial ℤ))
  let quotLift : (Polynomial ℤ ⧸ I) →+* repRing K G :=
    Ideal.Quotient.lift I (Polynomial.aeval xG).toRingHom fun P hP ↦ by
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨Q, rfl⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        map_sub, map_pow, Polynomial.aeval_X, map_one]
      have hpow : xG ^ Nat.card G = 1 := by
        dsimp only [xG]
        rw [FDRep.primitiveCharRep_def, of_ofLinearCharacter_pow, primitiveChar_pow_natCard hσ hζ,
          of_ofLinearCharacter_one]
      rw [hpow, sub_self, zero_mul]
  have hbij : Function.Bijective quotLift := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmonic : (Polynomial.X ^ Nat.card G - 1 : Polynomial ℤ).Monic :=
        Polynomial.monic_X_pow_sub_C 1 Nat.card_pos.ne'
      let R : Polynomial ℤ := P %ₘ (Polynomial.X ^ Nat.card G - 1)
      have hPR : Ideal.Quotient.mk I P = Ideal.Quotient.mk I R := by
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨P /ₘ (Polynomial.X ^ Nat.card G - 1), ?_⟩
        have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X ^ Nat.card G - 1)
        linear_combination -hdiv
      have hR_zero : Polynomial.aeval xG R = 0 := by
        have hq' := hq
        rw [hPR] at hq'
        exact hq'
      have hnatDeg_eq : (Polynomial.X ^ Nat.card G - 1 : Polynomial ℤ).natDegree = Nat.card G := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      have hne_one : (Polynomial.X ^ Nat.card G - 1 : Polynomial ℤ) ≠ 1 := by
        intro h1
        have hdeg := congrArg Polynomial.natDegree h1
        rw [hnatDeg_eq, Polynomial.natDegree_one] at hdeg
        exact Nat.card_pos.ne' hdeg
      have hR_deg : R.natDegree < Nat.card G := by
        have hlt := Polynomial.natDegree_modByMonic_lt P hmonic hne_one
        rwa [hnatDeg_eq] at hlt
      have hR_sum : R = ∑ k : Fin (Nat.card G),
          Polynomial.C (R.coeff k) * Polynomial.X ^ (k : ℕ) := by
        ext m
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < Nat.card G
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro b _ hb
            have hne : m ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
            simp [hne]
          · simp
        · have hcoeff : R.coeff m = 0 := by
            by_cases hR0 : R = 0
            · simp [hR0]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_lt_of_le hR_deg (le_of_not_gt hm))
          rw [hcoeff, Finset.sum_eq_zero]
          intro b _
          have hne : m ≠ (b : ℕ) := fun h ↦ hm (h ▸ b.isLt)
          simp [hne]
      have hsum_rep : ∑ k : Fin (Nat.card G),
          (R.coeff k) •
            (SplitK0.of (FDRep.ofLinearCharacter (primitiveChar hσ hζ ^ (k : ℕ))) :
              repRing K G) = 0 := by
        have h1 : Polynomial.aeval xG R =
            ∑ k : Fin (Nat.card G),
              (R.coeff k) •
                (SplitK0.of (FDRep.ofLinearCharacter (primitiveChar hσ hζ ^ (k : ℕ))) :
                  repRing K G) := by
          conv_lhs => rw [hR_sum]
          simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
            Algebra.algebraMap_eq_smul_one, zsmul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [xG]
          rw [← of_ofLinearCharacter_pow, FDRep.primitiveCharRep_def]
          simp
        exact h1.symm.trans hR_zero
      let V : Fin (Nat.card G) → FDRep K G := fun k ↦
        FDRep.ofLinearCharacter (primitiveChar hσ hζ ^ (k : ℕ))
      have : ∀ k, Simple (V k) := fun k ↦ FDRep.simple_ofLinearCharacter _
      have hV : Pairwise fun i j : Fin (Nat.card G) ↦ IsEmpty (V i ≅ V j) := by
        intro i j hij
        refine ⟨fun e ↦ hij ?_⟩
        have hchar_eq : primitiveChar hσ hζ ^ (i : ℕ) = primitiveChar hσ hζ ^ (j : ℕ) :=
          (FDRep.nonempty_iso_ofLinearCharacter_iff _ _).mp ⟨e⟩
        exact Fin.ext (primitiveChar_pow_injOn hσ hζ i.isLt j.isLt hchar_eq)
      have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_int_of_simple V hV)
        (fun k ↦ R.coeff k) hsum_rep
      have hR0 : R = 0 := by
        rw [hR_sum]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hlin k, map_zero, zero_mul]
      rw [hPR, hR0, map_zero]
    · intro y
      have hy : y ∈ Algebra.adjoin ℤ ({xG} : Set (repRing K G)) := by
        rw [adjoin_int_primitiveCharRep_eq_top hσ hζ]
        trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨P, hP⟩ := hy
      exact ⟨Ideal.Quotient.mk I P, hP⟩
  (RingEquiv.ofBijective quotLift hbij).symm

/-- `TauCeti.cyclicRepRingEquivQuot` sends the inverse image of `Ideal.Quotient.mk _ P` back to
`Polynomial.aeval (SplitK0.of (FDRep.primitiveCharRep hσ hζ)) P`. -/
@[simp, grind =]
theorem cyclicRepRingEquivQuot_symm_mk {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) (P : Polynomial ℤ) :
    (cyclicRepRingEquivQuot hσ hζ).symm (Ideal.Quotient.mk _ P) =
      Polynomial.aeval (SplitK0.of (FDRep.primitiveCharRep hσ hζ)) P :=
  rfl

/-- `TauCeti.cyclicRepRingEquivQuot` maps `[χ_G]` to the class of `Polynomial.X`. -/
@[simp, grind =]
theorem cyclicRepRingEquivQuot_primitiveCharRep {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    cyclicRepRingEquivQuot hσ hζ (SplitK0.of (FDRep.primitiveCharRep hσ hζ)) =
      Ideal.Quotient.mk _ Polynomial.X := by
  apply (cyclicRepRingEquivQuot hσ hζ).symm.injective
  rw [RingEquiv.symm_apply_apply, cyclicRepRingEquivQuot_symm_mk, Polynomial.aeval_X]

/-- `TauCeti.cyclicRepRingEquivQuot` maps `[χ_G ^ k]` to the class of `Polynomial.X ^ k`. -/
@[simp, grind =]
theorem cyclicRepRingEquivQuot_ofLinearCharacter_pow {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [CommGroup G] [Finite G]
    {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (Nat.card G)) (k : ℕ) :
    cyclicRepRingEquivQuot hσ hζ
        (SplitK0.of (FDRep.ofLinearCharacter (primitiveChar hσ hζ ^ k))) =
      Ideal.Quotient.mk _ (Polynomial.X ^ k) := by
  rw [← of_ofLinearCharacter_pow, ← FDRep.primitiveCharRep_def, map_pow,
    cyclicRepRingEquivQuot_primitiveCharRep, map_pow]

end RepRingPresentation

end TauCeti

end Papers.arxiv_2110_07987
