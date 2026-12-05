module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dokchitser and Vladimir Dokchitser,
   "Character formula for conjugacy classes in a coset", arXiv:2105.07247v2,
   https://arxiv.org/abs/2105.07247 (also published in Arithmetic of L-Functions, Proceedings
   of an International Conference held at ICMAT, Madrid, May 2023, EMS Congress Reports, 2024,
   doi:10.4171/ECR/20). Original paper copyright (c) 2021-2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2105_07247.Defs
public import TauCeti.RepresentationTheory.FrobeniusGroup.Affine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Concrete Frobenius-group example (`F₅ = C₅ ⋊ C₄`)

This module formalizes Example 2 from Tim Dokchitser and Vladimir Dokchitser, *Character formula
for conjugacy classes in a coset* (`arXiv:2105.07247v2`): for the Frobenius group
`F₅ = TauCeti.AffineGroup (ZMod 5)` of order `20` and its normal translation subgroup `N = C₅`
of order `5`, we construct all five irreducible characters `ρ₁, …, ρ₅`, verify the character
table on `1, h, q, q², q³`, determine `J_N = {[1], [h]}` and `R_N = {[ρ₄], [ρ₅]}`, compute
`M_N = (1 / √5) • [[1, 2], [2, -1]]`, and compute `J_{q^j N} = {[q^j]}`,
`R_{q^j N} = {[ρ₁]}`, and `M_{q^j N} = (1)` for `j = 1, 2, 3`.

## Source correspondence

* Example 2 (`clifford.tex`, lines 228–275) in `clifford.tex` (`arXiv:2105.07247v2`).
-/

public section

namespace Papers.arxiv_2105_07247

open scoped Pointwise Matrix

/-! ### Example 2: `G = F₅ = C₅ ⋊ C₄` and `N = C₅` -/

section ExampleOne

/-- The affine Frobenius group `F₅ = C₅ ⋊ C₄` of order `20`. -/
abbrev F5 : Type := TauCeti.AffineGroup (ZMod 5)

/-- The normal translation subgroup `C₅ ⊴ F₅` of order `5`. -/
abbrev N5 : Subgroup F5 := TauCeti.affineTranslationSubgroup (ZMod 5)

private local instance instFactFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Finite type instance for `F₅ = TauCeti.AffineGroup (ZMod 5)`. -/
noncomputable local instance instFintypeF5 : Fintype F5 :=
  Fintype.ofEquiv (Multiplicative (ZMod 5) × (ZMod 5)ˣ) SemidirectProduct.equivProd.symm

/-- The translation generator `h ∈ N₅` of order `5`. -/
def h5 : F5 :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 5))

/-- A generator `q ∈ F₅` of order `4` mapping to `2 ∈ (ZMod 5)ˣ`. -/
def q5 : F5 :=
  SemidirectProduct.inr (ZMod.unitOfCoprime 2 (by decide))

/-- The order of the affine Frobenius group `F₅` is `20`. -/
theorem card_F5 : Nat.card F5 = 20 :=
  TauCeti.card_affineGroup_zmod_five

/-- The normal translation subgroup `N₅` has order `5`. -/
theorem card_N5 : Nat.card N5 = 5 := by
  rw [TauCeti.card_affineTranslationSubgroup, Nat.card_zmod]

/-- The translation generator `h₅` belongs to `N₅`. -/
theorem h5_mem_N5 : h5 ∈ N5 :=
  (TauCeti.mem_affineTranslationSubgroup_iff h5).mpr rfl

/-- The translation generator `h₅ ∈ N₅` has order `5`. -/
theorem orderOf_h5 : orderOf h5 = 5 := by
  refine orderOf_eq_prime ?_ ?_
  · have hpow : h5 ^ 5 = SemidirectProduct.inl ((Multiplicative.ofAdd (1 : ZMod 5)) ^ 5) :=
      (map_pow SemidirectProduct.inl _ 5).symm
    rw [hpow]
    have hzero : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 5 = 1 := by
      apply Multiplicative.toAdd.injective
      change (5 : ℕ) • (1 : ZMod 5) = 0
      decide
    rw [hzero, map_one]
  · intro h
    have h1 := congrArg (fun g : F5 ↦ g.left.toAdd) h
    simp [h5] at h1

/-- The generator `q₅ ∈ F₅` has order `4`. -/
theorem orderOf_q5 : orderOf q5 = 4 := by
  have hu : orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) = 4 := by
    refine orderOf_eq_iff (by norm_num) |>.mpr ⟨?_, fun m hm hm0 ↦ ?_⟩
    · decide
    · interval_cases m <;> decide
  rw [q5, orderOf_injective (SemidirectProduct.inr : (ZMod 5)ˣ →* F5)
    SemidirectProduct.inr_injective, hu]

private theorem isIrreducible_of_hermitianPairing_eq_one {G : Type*} [Group G] [Fintype G]
    (V : FDRep ℂ G)
    (h : hermitianPairing (TauCeti.ClassFunction.ofFDRep V) (TauCeti.ClassFunction.ofFDRep V) = 1) :
    Representation.IsIrreducible V.ρ := by
  have hG : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsem : Representation.IsSemisimpleRepresentation V.ρ := inferInstance
  have hfin : (Module.finrank ℂ (V ⟶ V) : ℂ) = 1 := by
    rw [← hermitianPairing_ofFDRep_eq_finrank, h]
  have hpair :
      (Module.finrank ℂ (V ⟶ V) : ℂ) =
        (Module.finrank ℂ (Representation.IntertwiningMap V.ρ V.ρ) : ℂ) := by
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      TauCeti.ClassFunction.ofFDRep_eq_ofCharacter,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]
  have hfin_int : Module.finrank ℂ (Representation.IntertwiningMap V.ρ V.ρ) = 1 :=
    (Nat.cast_injective hpair).symm.trans (by exact_mod_cast hfin)
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin_int

/-- Explicit group isomorphism `(ZMod 5)ˣ → ZMod 4` sending the generator `2` to `1`. -/
def zmod5UnitsToZMod4 (u : (ZMod 5)ˣ) : ZMod 4 :=
  if u.val = 1 then 0 else if u.val = 2 then 1 else if u.val = 4 then 2 else 3

private theorem zmod5UnitsToZMod4_mul (u v : (ZMod 5)ˣ) :
    zmod5UnitsToZMod4 (u * v) = zmod5UnitsToZMod4 u + zmod5UnitsToZMod4 v := by
  revert u v
  decide

private theorem zmod5UnitsToZMod4_one : zmod5UnitsToZMod4 1 = 0 := by decide

private def linChar5 (ζ : ℂˣ) (hζ : ζ ^ 4 = 1) : F5 →* ℂˣ where
  toFun g := ζ ^ (zmod5UnitsToZMod4 g.right).val
  map_one' := by simp [zmod5UnitsToZMod4_one]
  map_mul' g₁ g₂ := by
    have hpow : ∀ a b : ZMod 4, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
      intro a b
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ((a + b).val : ℤ) - (a.val + b.val : ℤ) = 4 * k := by
        have h0 : ((a + b).val : ZMod 4) = ((a.val + b.val : ℕ) : ZMod 4) := by simp
        rw [ZMod.natCast_eq_natCast_iff] at h0
        rcases Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h0) with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        calc
          ((a + b).val : ℤ) - (a.val + b.val : ℤ) =
              -(((a.val + b.val : ℕ) : ℤ) - (a + b).val) := by
            push_cast; ring
          _ = -((4 : ℤ) * k) := by rw [hk]; norm_cast
          _ = 4 * -k := by ring
      have hzpow : (ζ : ℂˣ) ^ ((a + b).val : ℤ) = ζ ^ (a.val : ℤ) * ζ ^ (b.val : ℤ) := by
        calc
          ζ ^ ((a + b).val : ℤ) = ζ ^ ((a.val + b.val : ℤ) + 4 * k) := by
            congr 1; linarith
          _ = ζ ^ (a.val + b.val : ℤ) * (ζ ^ (4 : ℤ)) ^ k := by
            rw [zpow_add, zpow_mul]
          _ = ζ ^ (a.val : ℤ) * ζ ^ (b.val : ℤ) := by
            have h4 : (ζ : ℂˣ) ^ (4 : ℤ) = 1 := by exact_mod_cast hζ
            rw [h4, one_zpow, mul_one, zpow_add]
      exact_mod_cast hzpow
    simp only [SemidirectProduct.mul_right, zmod5UnitsToZMod4_mul]
    exact hpow _ _

private def quotChar5 (ζ : ℂˣ) (hζ : ζ ^ 4 = 1) : QuotientDual N5 :=
  QuotientGroup.lift N5 (linChar5 ζ hζ) fun g hg ↦ by
    rw [TauCeti.mem_affineTranslationSubgroup_iff] at hg
    simp [linChar5, hg, zmod5UnitsToZMod4_one]

@[simp]
private theorem quotChar5_apply (ζ : ℂˣ) (hζ : ζ ^ 4 = 1) (g : F5) :
    quotChar5 ζ hζ (QuotientGroup.mk g) = linChar5 ζ hζ g :=
  rfl

private theorem linChar5_mem_irreducibleCharacters (ζ : ℂˣ) (hζ : ζ ^ 4 = 1) :
    (fun g : F5 ↦ (linChar5 ζ hζ g : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ F5 := by
  have hchar : (FDRep.ofLinearCharacter (k := ℂ) (linChar5 ζ hζ)).character =
      fun g : F5 ↦ (linChar5 ζ hζ g : ℂ) :=
    funext fun g ↦ FDRep.char_ofLinearCharacter _ g
  rw [← hchar]
  exact FDRep.character_mem_irreducibleCharacters _

private theorem neg_one_unit_pow_four : (-1 : ℂˣ) ^ 4 = 1 := by
  apply Units.ext
  norm_num

/-- Irreducible character `ρ₁ = 1` of `F₅`. -/
def rho1 : TauCeti.irreducibleCharacters ℂ F5 :=
  ⟨fun g ↦ (linChar5 1 (by simp) g : ℂ), linChar5_mem_irreducibleCharacters 1 (by simp)⟩

/-- Irreducible character `ρ₂` of `F₅` with `ρ₂(q) = -1`. -/
def rho2 : TauCeti.irreducibleCharacters ℂ F5 :=
  ⟨fun g ↦ (linChar5 (-1) neg_one_unit_pow_four g : ℂ),
    linChar5_mem_irreducibleCharacters (-1) neg_one_unit_pow_four⟩

private noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem iUnit_pow_four : iUnit ^ 4 = 1 := by
  apply Units.ext
  push_cast [iUnit]
  exact Complex.I_pow_four

private theorem neg_iUnit_pow_four : (-iUnit) ^ 4 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_neg]
  change (-(Complex.I : ℂ)) ^ 4 = 1
  calc
    (-(Complex.I : ℂ)) ^ 4 = Complex.I ^ 4 := by ring
    _ = 1 := Complex.I_pow_four

/-- Irreducible character `ρ₃` of `F₅` with `ρ₃(q) = -i`. -/
noncomputable def rho3 : TauCeti.irreducibleCharacters ℂ F5 :=
  ⟨fun g ↦ (linChar5 (-iUnit) neg_iUnit_pow_four g : ℂ),
    linChar5_mem_irreducibleCharacters (-iUnit) neg_iUnit_pow_four⟩

/-- Irreducible character `ρ₄` of `F₅` with `ρ₄(q) = i`. -/
noncomputable def rho4 : TauCeti.irreducibleCharacters ℂ F5 :=
  ⟨fun g ↦ (linChar5 iUnit iUnit_pow_four g : ℂ),
    linChar5_mem_irreducibleCharacters iUnit iUnit_pow_four⟩

private def permRep5 : Representation ℂ F5 (ZMod 5 → ℂ) where
  toFun g :=
    { toFun := fun f x ↦ f (g⁻¹ • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_inv_rev, mul_smul]

private def zeroSumSubmodule5 : Submodule ℂ (ZMod 5 → ℂ) where
  carrier := {f : ZMod 5 → ℂ | ∑ x : ZMod 5, f x = 0}
  add_mem' {f₁ f₂} h₁ h₂ := by
    change ∑ x : ZMod 5, (f₁ x + f₂ x) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ x : ZMod 5, c * f x = 0
    rw [← Finset.mul_sum, hf, mul_zero]

private def zeroSumRep5 : Representation ℂ F5 zeroSumSubmodule5 :=
  { toFun := fun g ↦
      { toFun := fun f ↦ ⟨fun x ↦ f.1 (g⁻¹ • x), by
          change ∑ x : ZMod 5, f.1 (g⁻¹ • x) = 0
          exact (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x ↦ f.1 x)).trans f.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    map_one' := by
      ext f x
      simp
    map_mul' g₁ g₂ := by
      ext f x
      simp [mul_inv_rev, mul_smul] }

private noncomputable def V5 : FDRep ℂ F5 :=
  FDRep.of zeroSumRep5

private theorem V5_character_eq (g : F5) :
    V5.character g = (∑ x : ZMod 5, if g • x = x then (1 : ℂ) else 0) - 1 := by
  let e : (ZMod 5 → ℂ) ≃ₗ[ℂ] ℂ × zeroSumSubmodule5 :=
    { toFun := fun f ↦
        ((5 : ℂ)⁻¹ * ∑ x : ZMod 5, f x,
          ⟨fun x ↦ f x - (5 : ℂ)⁻¹ * ∑ y : ZMod 5, f y, by
            change ∑ x : ZMod 5, (f x - (5 : ℂ)⁻¹ * ∑ y : ZMod 5, f y) = 0
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            ring⟩)
      invFun := fun p x ↦ p.1 + p.2.1 x
      map_add' := fun f₁ f₂ ↦ by
        ext x
        · simp [Finset.sum_add_distrib, mul_add]
        · simp only [Prod.mk_add_mk, AddMemClass.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          ring
      map_smul' := fun c f ↦ by
        ext x
        · simp only [Prod.smul_fst, smul_eq_mul, Pi.smul_apply, RingHom.id_apply, ← Finset.mul_sum]
          ring
        · simp only [RingHom.id_apply, Prod.smul_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum]
          ring
      left_inv := fun f ↦ by
        ext x
        simp
      right_inv := fun ⟨c, w⟩ ↦ by
        have hw : ∑ x : ZMod 5, w.1 x = 0 := w.2
        ext x
        · simp [Finset.sum_add_distrib, ZMod.card, hw]
        · simp [Finset.sum_add_distrib, ZMod.card, hw] }
  have hconj : e.conj (permRep5 g) = LinearMap.prodMap LinearMap.id (zeroSumRep5 g) := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ (Subtype.ext (funext fun x ↦ ?_))
    · simp only [LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
        LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, e, LinearEquiv.coe_symm_mk]
      change (5 : ℂ)⁻¹ * ∑ y : ZMod 5, (p.1 + p.2.1 (g⁻¹ • y)) = p.1
      have hperm : (∑ y : ZMod 5, p.2.1 (g⁻¹ • y)) = 0 := by
        simpa [MulAction.toPerm_apply] using
          (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun y ↦ p.2.1 y)).trans p.2.2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        hperm, add_zero]
      ring
    · simp only [LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
        LinearMap.prodMap_apply, e, LinearEquiv.coe_symm_mk]
      change (p.1 + p.2.1 (g⁻¹ • x)) - (5 : ℂ)⁻¹ * ∑ y : ZMod 5, (p.1 + p.2.1 (g⁻¹ • y)) =
        p.2.1 (g⁻¹ • x)
      have hperm : (∑ y : ZMod 5, p.2.1 (g⁻¹ • y)) = 0 := by
        simpa [MulAction.toPerm_apply] using
          (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun y ↦ p.2.1 y)).trans p.2.2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        hperm, add_zero]
      ring
  have htr_prod :
      LinearMap.trace ℂ (ZMod 5 → ℂ) (permRep5 g) = 1 + V5.character g := by
    rw [← LinearMap.trace_conj' (permRep5 g) e, hconj, LinearMap.trace_prodMap',
      LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    rfl
  have htr_perm :
      LinearMap.trace ℂ (ZMod 5 → ℂ) (permRep5 g) =
        ∑ x : ZMod 5, if g • x = x then (1 : ℂ) else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ZMod 5))]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    have hval : (permRep5 g) (Pi.single (M := fun _ : ZMod 5 ↦ ℂ) x 1) x =
        if g⁻¹ • x = x then (1 : ℂ) else 0 := by
      change Pi.single (M := fun _ : ZMod 5 ↦ ℂ) x (1 : ℂ) (g⁻¹ • x) = _
      simp [Pi.single_apply, eq_comm]
    have hiff : g⁻¹ • x = x ↔ g • x = x := by
      constructor <;> intro h
      · conv_lhs => rw [← h]
        simp
      · conv_lhs => rw [← h]
        simp
    rw [hval]
    by_cases hgx : g⁻¹ • x = x
    · rw [ite_eq_left hgx, ite_eq_left (hiff.mp hgx)]
    · rw [ite_eq_right hgx, ite_eq_right (mt hiff.mpr hgx)]
  rw [htr_perm] at htr_prod
  rw [eq_sub_iff_add_eq, add_comm, ← htr_prod]

private theorem V5_character_eval (g : F5) :
    V5.character g =
      if g.right = 1 then
        if g.left.toAdd = 0 then (4 : ℂ) else -1
      else 0 := by
  rw [V5_character_eq]
  rcases eq_or_ne g.right 1 with hr | hr
  · rw [ite_eq_left hr]
    rcases eq_or_ne g.left.toAdd 0 with hl | hl
    · rw [ite_eq_left hl]
      have hfix : ∀ x : ZMod 5, g • x = x := fun x ↦ by
        simp [TauCeti.AffineGroup.smul_def, hr, hl]
      simp [hfix, ZMod.card]
      norm_num
    · rw [ite_eq_right hl]
      have hnofix : ∀ x : ZMod 5, g • x ≠ x := fun x hx ↦ by
        rw [TauCeti.AffineGroup.smul_def, hr, Units.val_one, one_mul, add_eq_right] at hx
        exact hl hx
      simp [hnofix]
  · rw [ite_eq_right hr]
    have hsub : (g.right : ZMod 5) - 1 ≠ 0 := by
      intro h0
      exact hr (Units.ext (sub_eq_zero.mp h0))
    let x0 : ZMod 5 := -((g.right : ZMod 5) - 1)⁻¹ * g.left.toAdd
    have huniq : ∀ x : ZMod 5, g • x = x ↔ x = x0 := fun x ↦ by
      rw [TauCeti.AffineGroup.smul_def]
      constructor <;> intro hx
      · have h1 : ((g.right : ZMod 5) - 1) * x = -g.left.toAdd := by
          calc
            ((g.right : ZMod 5) - 1) * x = (g.left.toAdd + (g.right : ZMod 5) * x) -
                x - g.left.toAdd := by ring
            _ = x - x - g.left.toAdd := by rw [hx]
            _ = -g.left.toAdd := by ring
        calc
          x = ((g.right : ZMod 5) - 1)⁻¹ * (((g.right : ZMod 5) - 1) * x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsub, one_mul]
          _ = x0 := by rw [h1]; simp [x0]
      · subst hx
        simp only [x0]
        calc
          g.left.toAdd + (g.right : ZMod 5) * (-((g.right : ZMod 5) - 1)⁻¹ * g.left.toAdd) =
              g.left.toAdd - ((g.right : ZMod 5) - 1 + 1) *
                ((g.right : ZMod 5) - 1)⁻¹ * g.left.toAdd := by ring
          _ = g.left.toAdd - (1 + ((g.right : ZMod 5) - 1)⁻¹) * g.left.toAdd := by
            rw [add_mul, mul_inv_cancel₀ hsub, one_mul]
          _ = -((g.right : ZMod 5) - 1)⁻¹ * g.left.toAdd := by ring
    simp [huniq]

private theorem V5_isIrreducible : Representation.IsIrreducible V5.ρ := by
  refine isIrreducible_of_hermitianPairing_eq_one V5 ?_
  rw [hermitianPairing_def, card_F5]
  have hsum :
      (∑ g : F5,
          (TauCeti.ClassFunction.ofFDRep V5).1 g *
            star ((TauCeti.ClassFunction.ofFDRep V5).1 g)) = 20 := by
    have hconv :
        (∑ g : F5,
            (TauCeti.ClassFunction.ofFDRep V5).1 g *
              star ((TauCeti.ClassFunction.ofFDRep V5).1 g)) =
          ∑ g : F5, V5.character g * star (V5.character g) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [TauCeti.ClassFunction.ofFDRep_apply]
    rw [hconv, Fintype.sum_equiv SemidirectProduct.equivProd _
      (fun p : Multiplicative (ZMod 5) × (ZMod 5)ˣ ↦
        V5.character (SemidirectProduct.equivProd.symm p) *
          star (V5.character (SemidirectProduct.equivProd.symm p)))
      (fun g ↦ by rw [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hinner (x : Multiplicative (ZMod 5)) :
        (∑ u : (ZMod 5)ˣ,
            V5.character (SemidirectProduct.equivProd.symm (x, u)) *
              star (V5.character (SemidirectProduct.equivProd.symm (x, u)))) =
          if x.toAdd = 0 then (16 : ℂ) else 1 := by
      rw [Finset.sum_eq_single (1 : (ZMod 5)ˣ)]
      · have hright : (SemidirectProduct.equivProd.symm (x, (1 : (ZMod 5)ˣ)) : F5).right = 1 :=
          rfl
        have hleft :
            (SemidirectProduct.equivProd.symm (x, (1 : (ZMod 5)ˣ)) : F5).left.toAdd = x.toAdd :=
          rfl
        rw [V5_character_eval, hright, hleft, ite_eq_left rfl]
        by_cases hx : x.toAdd = 0
        · rw [ite_eq_left hx, ite_eq_left hx]
          norm_num
        · rw [ite_eq_right hx, ite_eq_right hx]
          norm_num
      · intro u _ hu
        have hright : (SemidirectProduct.equivProd.symm (x, u) : F5).right = u := rfl
        rw [V5_character_eval, hright, ite_eq_right hu]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hinner]
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun a : ZMod 5 ↦ if a = 0 then (16 : ℂ) else 1) (fun _ ↦ rfl)]
    have hz : (∑ a : ZMod 5, if a = 0 then 16 else 1) = 20 := by decide
    have hcast : (∑ a : ZMod 5, if a = 0 then (16 : ℂ) else 1) =
        ((∑ a : ZMod 5, if a = 0 then (16 : ℕ) else 1 : ℕ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    rw [hcast, hz]
    norm_num
  rw [hsum]
  norm_num

/-- The 4-dimensional irreducible character `ρ₅` of `F₅`. -/
noncomputable def rho5 : TauCeti.irreducibleCharacters ℂ F5 :=
  ⟨V5.character, by
    have : Representation.IsIrreducible V5.ρ := V5_isIrreducible
    exact FDRep.character_mem_irreducibleCharacters V5⟩

@[simp]
theorem rho1_apply (g : F5) : rho1.1 g = 1 := by
  simp [rho1, linChar5]

@[simp]
theorem rho2_apply (g : F5) : rho2.1 g = (-1 : ℂ) ^ (zmod5UnitsToZMod4 g.right).val := by
  simp [rho2, linChar5]

@[simp]
theorem rho3_apply (g : F5) : rho3.1 g = (-Complex.I) ^ (zmod5UnitsToZMod4 g.right).val := by
  simp [rho3, linChar5, iUnit]

@[simp]
theorem rho4_apply (g : F5) : rho4.1 g = Complex.I ^ (zmod5UnitsToZMod4 g.right).val := by
  simp [rho4, linChar5, iUnit]

@[simp]
theorem rho5_apply (g : F5) :
    rho5.1 g = if g.right = 1 then if g.left.toAdd = 0 then (4 : ℂ) else -1 else 0 :=
  V5_character_eval g

/-- Values of the five irreducible characters `ρ₁, …, ρ₅` of `F₅` at the identity `1`. -/
theorem rho_table_one :
    rho1.1 1 = 1 ∧ rho2.1 1 = 1 ∧ rho3.1 1 = 1 ∧ rho4.1 1 = 1 ∧ rho5.1 1 = 4 := by
  have hz : (zmod5UnitsToZMod4 (1 : F5).right).val = 0 := by
    change (zmod5UnitsToZMod4 1).val = 0
    rw [zmod5UnitsToZMod4_one]
    rfl
  simp only [rho1_apply, rho2_apply, rho3_apply, rho4_apply, rho5_apply]
  rw [hz]
  norm_num

/-- Values of the five irreducible characters `ρ₁, …, ρ₅` of `F₅` at the generator `h₅ ∈ N₅`. -/
theorem rho_table_h5 :
    rho1.1 h5 = 1 ∧ rho2.1 h5 = 1 ∧ rho3.1 h5 = 1 ∧ rho4.1 h5 = 1 ∧ rho5.1 h5 = -1 := by
  have h1 : h5.right = 1 := rfl
  have h2 : h5.left.toAdd = (1 : ZMod 5) := rfl
  have hz : (zmod5UnitsToZMod4 h5.right).val = 0 := by rw [h1, zmod5UnitsToZMod4_one]; rfl
  simp only [rho1_apply, rho2_apply, rho3_apply, rho4_apply, rho5_apply]
  rw [hz, h1, h2]
  norm_num

/-- Values of the five irreducible characters `ρ₁, …, ρ₅` of `F₅` at `q₅`. -/
theorem rho_table_q5 :
    rho1.1 q5 = 1 ∧ rho2.1 q5 = -1 ∧ rho3.1 q5 = -Complex.I ∧
      rho4.1 q5 = Complex.I ∧ rho5.1 q5 = 0 := by
  have hz : (zmod5UnitsToZMod4 q5.right).val = 1 := by
    have h : zmod5UnitsToZMod4 q5.right = 1 := by decide
    rw [h]; rfl
  have hne : q5.right ≠ 1 := by decide
  simp [hz, hne]

/-- Values of the five irreducible characters `ρ₁, …, ρ₅` of `F₅` at `q₅^2`. -/
theorem rho_table_q5_sq :
    rho1.1 (q5 ^ 2) = 1 ∧ rho2.1 (q5 ^ 2) = 1 ∧ rho3.1 (q5 ^ 2) = -1 ∧
      rho4.1 (q5 ^ 2) = -1 ∧ rho5.1 (q5 ^ 2) = 0 := by
  have hz : (zmod5UnitsToZMod4 (q5 ^ 2).right).val = 2 := by
    have h : zmod5UnitsToZMod4 (q5 ^ 2).right = 2 := by decide
    rw [h]; rfl
  have hne : (q5 ^ 2).right ≠ 1 := by decide
  simp [hz, hne, Complex.I_sq]

/-- Values of the five irreducible characters `ρ₁, …, ρ₅` of `F₅` at `q₅^3`. -/
theorem rho_table_q5_cube :
    rho1.1 (q5 ^ 3) = 1 ∧ rho2.1 (q5 ^ 3) = -1 ∧ rho3.1 (q5 ^ 3) = Complex.I ∧
      rho4.1 (q5 ^ 3) = -Complex.I ∧ rho5.1 (q5 ^ 3) = 0 := by
  have hz : (zmod5UnitsToZMod4 (q5 ^ 3).right).val = 3 := by
    have h : zmod5UnitsToZMod4 (q5 ^ 3).right = 3 := by decide
    rw [h]; rfl
  have hne : (q5 ^ 3).right ≠ 1 := by decide
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hni3 : (-Complex.I) ^ 3 = Complex.I := by
    calc
      (-Complex.I) ^ 3 = -(Complex.I ^ 3) := by ring
      _ = Complex.I := by rw [hi3, neg_neg]
  simp only [rho1_apply, rho2_apply, rho3_apply, rho4_apply, rho5_apply]
  rw [hz, hi3, hni3, ite_eq_right hne]
  norm_num

private theorem q5_pow_right (j : ℕ) :
    (q5 ^ j).right = (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ j := by
  have h : (q5 ^ j : F5) =
      SemidirectProduct.inr ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ j) :=
    (map_pow (SemidirectProduct.inr : (ZMod 5)ˣ →* F5) (ZMod.unitOfCoprime 2 (by decide)) j).symm
  rw [h]
  rfl

private theorem isConj_h5_of_mem_N5 {g : F5} (hg : g ∈ N5) (hne : g ≠ 1) :
    IsConj h5 g := by
  rw [TauCeti.mem_affineTranslationSubgroup_iff] at hg
  have ha : g.left.toAdd ≠ 0 := by
    intro h0
    exact hne (SemidirectProduct.ext (Multiplicative.ext h0) hg)
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = g.left.toAdd :=
    ⟨Units.mk0 g.left.toAdd ha, rfl⟩
  refine isConj_iff.mpr ⟨SemidirectProduct.inr u, ?_⟩
  ext
  · have hleft :
        (SemidirectProduct.inr u * h5 * (SemidirectProduct.inr u)⁻¹).left =
          TauCeti.affineAction (ZMod 5) u (Multiplicative.ofAdd (1 : ZMod 5)) := by
      simp [h5, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    rw [hleft, TauCeti.affineAction_apply_toAdd, hu]
    change (g.left.toAdd : ZMod 5) * 1 = g.left.toAdd
    rw [mul_one]
  · simp [h5, hg]

private theorem isConj_q5_pow_of_mk_eq {j : ℕ} {g : F5}
    (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (hmk : (QuotientGroup.mk g : F5 ⧸ N5) = QuotientGroup.mk (q5 ^ j)) :
    IsConj (q5 ^ j) g := by
  have hright : g.right = (q5 ^ j).right := by
    have hmem : (q5 ^ j)⁻¹ * g ∈ N5 := QuotientGroup.eq.mp hmk.symm
    rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right] at hmem
    exact (inv_mul_eq_one.mp hmem).symm
  have hsub : 1 - ((q5 ^ j).right : ZMod 5) ≠ 0 := by
    rcases hj with rfl | rfl | rfl <;> decide
  let a : ZMod 5 := g.left.toAdd * (1 - ((q5 ^ j).right : ZMod 5))⁻¹
  have hq_left : (q5 ^ j).left.toAdd = 0 := by
    have hq_mem : q5 ∈ TauCeti.affineLinearSubgroup (ZMod 5) :=
      (TauCeti.mem_affineLinearSubgroup_iff q5).mpr rfl
    exact (TauCeti.mem_affineLinearSubgroup_iff _).mp
      ((TauCeti.affineLinearSubgroup (ZMod 5)).pow_mem hq_mem j)
  refine isConj_iff.mpr ⟨SemidirectProduct.inl (Multiplicative.ofAdd a), ?_⟩
  ext
  · have hinv : (SemidirectProduct.inl (Multiplicative.ofAdd a) : F5)⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (-a)) := by
      rw [← map_inv]
      rfl
    have hl :
        (SemidirectProduct.inl (Multiplicative.ofAdd a) * q5 ^ j *
            (SemidirectProduct.inl (Multiplicative.ofAdd a))⁻¹).left.toAdd =
          a + ((q5 ^ j).right : ZMod 5) * (-a) := by
      rw [hinv, SemidirectProduct.mul_left, SemidirectProduct.mul_left]
      change Multiplicative.toAdd
          (Multiplicative.ofAdd a *
            TauCeti.affineAction (ZMod 5) 1
              (q5 ^ j).left *
            TauCeti.affineAction (ZMod 5) (1 * (q5 ^ j).right)
              (Multiplicative.ofAdd (-a))) =
        a + ((q5 ^ j).right : ZMod 5) * (-a)
      rw [one_mul, map_one, MulAut.one_apply]
      have hq_left_m : (q5 ^ j).left = 1 := Multiplicative.toAdd.injective hq_left
      rw [hq_left_m, mul_one, toAdd_mul, toAdd_ofAdd, TauCeti.affineAction_apply_toAdd,
        toAdd_ofAdd]
    rw [hl]
    calc
      a + ((q5 ^ j).right : ZMod 5) * (-a) =
          g.left.toAdd * ((1 - ((q5 ^ j).right : ZMod 5)) *
            (1 - ((q5 ^ j).right : ZMod 5))⁻¹) := by
        simp only [a]; ring
      _ = g.left.toAdd := by rw [mul_inv_cancel₀ hsub, mul_one]
  · simp [hright]

private theorem isMulCommutative_quotient_N5 : IsMulCommutative (F5 ⧸ N5) := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  apply QuotientGroup.eq.mpr
  rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
    mul_comm g₁.right g₂.right, inv_mul_cancel]

private theorem smul_rho4_eq :
    quotChar5 (-iUnit) neg_iUnit_pow_four • rho4 = rho1 ∧
      quotChar5 iUnit iUnit_pow_four • rho4 = rho2 ∧
      quotChar5 (-1) neg_one_unit_pow_four • rho4 = rho3 := by
  have hi_val : (iUnit : ℂ) = Complex.I := rfl
  refine ⟨Subtype.ext (funext fun g ↦ ?_), Subtype.ext (funext fun g ↦ ?_),
      Subtype.ext (funext fun g ↦ ?_)⟩
  · simp only [smul_irreducibleCharacters_apply, quotChar5_apply, rho1_apply, rho4_apply,
      linChar5, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_neg, hi_val]
    rw [← mul_pow]
    have h1 : (-Complex.I) * Complex.I = 1 := by
      calc
        (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [← sq, Complex.I_sq, neg_neg]
    rw [h1, one_pow]
  · simp only [smul_irreducibleCharacters_apply, quotChar5_apply, rho2_apply, rho4_apply,
      linChar5, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, hi_val]
    rw [← mul_pow, ← sq, Complex.I_sq]
  · simp only [smul_irreducibleCharacters_apply, quotChar5_apply, rho3_apply, rho4_apply,
      linChar5, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
    rw [← mul_pow (-1 : ℂ) Complex.I, neg_one_mul]

private theorem card_conjClasses_F5 : Nat.card (ConjClasses F5) = 5 := by
  let S : Finset (ConjClasses F5) :=
    {ConjClasses.mk 1, ConjClasses.mk h5, ConjClasses.mk q5,
      ConjClasses.mk (q5 ^ 2), ConjClasses.mk (q5 ^ 3)}
  have h12 : ConjClasses.mk (1 : F5) ≠ ConjClasses.mk h5 := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right]
    intro h
    have hadd := congrArg (fun g : F5 ↦ g.left.toAdd) h
    simp [h5] at hadd
  have hcoset_ne {a b : F5} (h : (QuotientGroup.mk a : F5 ⧸ N5) ≠ QuotientGroup.mk b) :
      ConjClasses.mk a ≠ ConjClasses.mk b := by
    have : IsMulCommutative (F5 ⧸ N5) := isMulCommutative_quotient_N5
    intro heq
    apply h
    rw [← conjClassQuotientMap_mk N5 a, ← conjClassQuotientMap_mk N5 b, heq]
  have hN1 : (QuotientGroup.mk (1 : F5) : F5 ⧸ N5) = 1 := by simp
  have hNh : (QuotientGroup.mk h5 : F5 ⧸ N5) = 1 :=
    (QuotientGroup.eq_one_iff h5).mpr h5_mem_N5
  have hq1_ne : (QuotientGroup.mk q5 : F5 ⧸ N5) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, TauCeti.mem_affineTranslationSubgroup_iff]
    decide
  have hq2_ne : (QuotientGroup.mk (q5 ^ 2) : F5 ⧸ N5) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, TauCeti.mem_affineTranslationSubgroup_iff, q5_pow_right 2]
    decide
  have hq3_ne : (QuotientGroup.mk (q5 ^ 3) : F5 ⧸ N5) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, TauCeti.mem_affineTranslationSubgroup_iff, q5_pow_right 3]
    decide
  have hq_pow_ne {a b : ℕ} (hab : (2 : ZMod 5) ^ a ≠ (2 : ZMod 5) ^ b) :
      (q5 ^ a).right⁻¹ * (q5 ^ b).right ≠ 1 := by
    rw [q5_pow_right a, q5_pow_right b, ne_eq, inv_mul_eq_one]
    intro heq
    apply hab
    have hval := congrArg (Units.val : (ZMod 5)ˣ → ZMod 5) heq
    have hcoe : ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) : ZMod 5) = 2 := rfl
    simpa [Units.val_pow_eq_pow_val, hcoe] using hval
  have hq12 : (QuotientGroup.mk q5 : F5 ⧸ N5) ≠ QuotientGroup.mk (q5 ^ 2) := by
    rw [ne_eq, QuotientGroup.eq, TauCeti.mem_affineTranslationSubgroup_iff,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    simpa [pow_one] using hq_pow_ne (a := 1) (b := 2) (by decide)
  have hq13 : (QuotientGroup.mk q5 : F5 ⧸ N5) ≠ QuotientGroup.mk (q5 ^ 3) := by
    rw [ne_eq, QuotientGroup.eq, TauCeti.mem_affineTranslationSubgroup_iff,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    simpa [pow_one] using hq_pow_ne (a := 1) (b := 3) (by decide)
  have hq23 : (QuotientGroup.mk (q5 ^ 2) : F5 ⧸ N5) ≠ QuotientGroup.mk (q5 ^ 3) := by
    rw [ne_eq, QuotientGroup.eq, TauCeti.mem_affineTranslationSubgroup_iff,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    exact hq_pow_ne (a := 2) (b := 3) (by decide)
  have h1q1 : ConjClasses.mk (1 : F5) ≠ ConjClasses.mk q5 :=
    hcoset_ne (by rw [hN1]; exact hq1_ne.symm)
  have h1q2 : ConjClasses.mk (1 : F5) ≠ ConjClasses.mk (q5 ^ 2) :=
    hcoset_ne (by rw [hN1]; exact hq2_ne.symm)
  have h1q3 : ConjClasses.mk (1 : F5) ≠ ConjClasses.mk (q5 ^ 3) :=
    hcoset_ne (by rw [hN1]; exact hq3_ne.symm)
  have hhq1 : ConjClasses.mk h5 ≠ ConjClasses.mk q5 :=
    hcoset_ne (by rw [hNh]; exact hq1_ne.symm)
  have hhq2 : ConjClasses.mk h5 ≠ ConjClasses.mk (q5 ^ 2) :=
    hcoset_ne (by rw [hNh]; exact hq2_ne.symm)
  have hhq3 : ConjClasses.mk h5 ≠ ConjClasses.mk (q5 ^ 3) :=
    hcoset_ne (by rw [hNh]; exact hq3_ne.symm)
  have hcardS : S.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcoset_ne hq23]
    · simp [hcoset_ne hq12, hcoset_ne hq13]
    · simp [hhq1, hhq2, hhq3]
    · simp [h12, h1q1, h1q2, h1q3]
  have huniv : S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro C
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    by_cases hg : g ∈ N5
    · by_cases hg1 : g = 1
      · subst hg1; simp [S]
      · simp [S, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_h5_of_mem_N5 hg hg1)]
    · rw [TauCeti.mem_affineTranslationSubgroup_iff] at hg
      have hcases :
          g.right = (q5 ^ 1).right ∨ g.right = (q5 ^ 2).right ∨ g.right = (q5 ^ 3).right := by
        have h' : ∀ u : (ZMod 5)ˣ, u ≠ 1 →
            u = (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ 1 ∨
            u = (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ 2 ∨
            u = (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ 3 := by
          decide
        simpa only [q5_pow_right] using h' g.right hg
      have hmk_eq (j : ℕ) (hright : g.right = (q5 ^ j).right) :
          (QuotientGroup.mk g : F5 ⧸ N5) = QuotientGroup.mk (q5 ^ j) := by
        apply QuotientGroup.eq.mpr
        rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.mul_right,
          SemidirectProduct.inv_right, ← hright, inv_mul_cancel]
      rcases hcases with hr | hr | hr
      · have hconj : IsConj (q5 ^ 1) g := isConj_q5_pow_of_mk_eq (Or.inl rfl) (hmk_eq 1 hr)
        rw [pow_one] at hconj
        simp [S, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj]
      · simp [S, ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_q5_pow_of_mk_eq (Or.inr (Or.inl rfl)) (hmk_eq 2 hr))]
      · simp [S, ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_q5_pow_of_mk_eq (Or.inr (Or.inr rfl)) (hmk_eq 3 hr))]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv, hcardS]

private theorem irrep_mem_five_F5 (ρ : TauCeti.irreducibleCharacters ℂ F5) :
    ρ = rho1 ∨ ρ = rho2 ∨ ρ = rho3 ∨ ρ = rho4 ∨ ρ = rho5 := by
  classical
  let T : Finset (TauCeti.irreducibleCharacters ℂ F5) := {rho1, rho2, rho3, rho4, rho5}
  have h12 : rho1 ≠ rho2 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.1] at this
    norm_num at this
  have h13 : rho1 ≠ rho3 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.2.1] at this
    have := congrArg Complex.im this
    norm_num at this
  have h14 : rho1 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this
    norm_num at this
  have h15 : rho1 ≠ rho5 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 1) h
    rw [rho_table_one.1, rho_table_one.2.2.2.2] at this
    norm_num at this
  have h23 : rho2 ≠ rho3 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.1, rho_table_q5.2.2.1] at this
    have := congrArg Complex.im this
    norm_num at this
  have h24 : rho2 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this
    norm_num at this
  have h25 : rho2 ≠ rho5 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 1) h
    rw [rho_table_one.2.1, rho_table_one.2.2.2.2] at this
    norm_num at this
  have h34 : rho3 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.2.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this
    norm_num at this
  have h35 : rho3 ≠ rho5 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 1) h
    rw [rho_table_one.2.2.1, rho_table_one.2.2.2.2] at this
    norm_num at this
  have h45 : rho4 ≠ rho5 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 1) h
    rw [rho_table_one.2.2.2.1, rho_table_one.2.2.2.2] at this
    norm_num at this
  have hcardT : T.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  let _ : Fintype (TauCeti.irreducibleCharacters ℂ F5) := Fintype.ofFinite _
  have hG : Invertible (Nat.card F5 : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcard_univ : (Finset.univ : Finset (TauCeti.irreducibleCharacters ℂ F5)).card = 5 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, TauCeti.card_irreducibleCharacters ℂ F5,
      card_conjClasses_F5]
  have hTun : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by omega)
  have hmem : ρ ∈ T := hTun ▸ Finset.mem_univ ρ
  simpa [T] using hmem

private theorem irrep_orbit_F5 (ρ : TauCeti.irreducibleCharacters ℂ F5) :
    (Quotient.mk'' ρ : IrrepOrbit F5 N5) = Quotient.mk'' rho4 ∨
      (Quotient.mk'' ρ : IrrepOrbit F5 N5) = Quotient.mk'' rho5 := by
  rcases irrep_mem_five_F5 ρ with rfl | rfl | rfl | rfl | rfl
  · left
    exact Quotient.sound' ⟨quotChar5 (-iUnit) neg_iUnit_pow_four,
      by dsimp; exact smul_rho4_eq.1⟩
  · left
    exact Quotient.sound' ⟨quotChar5 iUnit iUnit_pow_four,
      by dsimp; exact smul_rho4_eq.2.1⟩
  · left
    exact Quotient.sound' ⟨quotChar5 (-1) neg_one_unit_pow_four,
      by dsimp; exact smul_rho4_eq.2.2⟩
  · left; rfl
  · right; rfl

/-- The conjugacy classes of `F₅` inside `N₅` are `{[1], [h₅]}`. -/
theorem cosetConjClasses_one_F5 :
    cosetConjClasses N5 (1 : F5) = {ConjClasses.mk 1, ConjClasses.mk h5} := by
  ext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have : IsMulCommutative (F5 ⧸ N5) := isMulCommutative_quotient_N5
  rw [mk_mem_cosetConjClasses_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff]
  constructor
  · intro hg
    by_cases hg1 : g = 1
    · subst hg1; simp
    · simp [ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_h5_of_mem_N5 hg hg1)]
  · intro h
    rcases h with h | h
    · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h
      subst h
      exact N5.one_mem
    · rw [Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj] at h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      have hgc : g = c⁻¹ * h5 * c := by
        calc
          g = c⁻¹ * (c * g * c⁻¹) * c := by simp [mul_assoc]
          _ = c⁻¹ * h5 * c := by rw [hc]
      rw [hgc]
      exact (inferInstance : N5.Normal).conj_mem' _ h5_mem_N5 c

/-- The `QuotientDual N₅`-orbits of irreducible characters of `F₅` not vanishing on `N₅` are
`{[ρ₄], [ρ₅]}`. -/
theorem cosetNonzeroOrbits_one_F5 :
    cosetNonzeroOrbits N5 (1 : F5) = {Quotient.mk'' rho4, Quotient.mk'' rho5} := by
  ext o
  induction o using Quotient.inductionOn' with | _ ρ =>
  constructor
  · intro _
    rcases irrep_orbit_F5 ρ with h | h <;> simp [h]
  · rintro (h | h) <;> rw [mk_mem_cosetNonzeroOrbits_iff]
    · refine ⟨1, ⟨1, N5.one_mem, by simp⟩, ?_⟩
      obtain ⟨χ, hχ⟩ := Quotient.exact' h
      dsimp only at hχ
      rw [← hχ, smul_irreducibleCharacters_apply, rho_table_one.2.2.2.1, mul_one]
      exact Units.ne_zero _
    · refine ⟨1, ⟨1, N5.one_mem, by simp⟩, ?_⟩
      obtain ⟨χ, hχ⟩ := Quotient.exact' h
      dsimp only at hχ
      rw [← hχ, smul_irreducibleCharacters_apply, rho_table_one.2.2.2.2]
      exact mul_ne_zero (Units.ne_zero _) (by norm_num)

private theorem card_carrier_one_F5 :
    Nat.card (ConjClasses.mk (1 : F5)).carrier = 1 := by
  have hset : (ConjClasses.mk (1 : F5)).carrier = {(1 : F5)} := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
      Set.mem_singleton_iff, eq_comm]
  rw [hset, Nat.card_unique]

private theorem card_carrier_h5_F5 :
    Nat.card (ConjClasses.mk h5).carrier = 4 := by
  have hset : (ConjClasses.mk h5).carrier = (N5 : Set F5) \ {(1 : F5)} := by
    ext g
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      refine ⟨?_, ?_⟩
      · have hgc : g = c⁻¹ * h5 * c := by
          calc
            g = c⁻¹ * (c * g * c⁻¹) * c := by simp [mul_assoc]
            _ = c⁻¹ * h5 * c := by rw [hc]
        rw [hgc]
        exact (inferInstance : N5.Normal).conj_mem' _ h5_mem_N5 c
      · intro hg1
        rw [hg1] at hc
        have hc' : (1 : F5) = h5 := by simpa using hc
        have hadd := congrArg (fun x : F5 ↦ x.left.toAdd) hc'
        simp [h5] at hadd
    · rintro ⟨hgN, hg1⟩
      exact (isConj_h5_of_mem_N5 hgN hg1).symm
  rw [hset]
  have hcard_compl :
      Nat.card ↑((N5 : Set F5) \ {(1 : F5)}) + 1 = Nat.card N5 := by
    have h1 : (1 : F5) ∈ (N5 : Set F5) := N5.one_mem
    have hN5_ncard : (N5 : Set F5).ncard = 5 := by
      rw [← Nat.card_coe_set_eq]
      exact card_N5
    have hdiff : ((N5 : Set F5) \ {(1 : F5)}).ncard + 1 = (N5 : Set F5).ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h1), Set.ncard_singleton, hN5_ncard]
    change Nat.card ↑((N5 : Set F5) \ {(1 : F5)}) + 1 = Nat.card ↑(N5 : Set F5)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hdiff
  rw [card_N5] at hcard_compl
  omega

private theorem mem_quotientDual_N5_zmod5 (χ : QuotientDual N5) :
    ∃ j : Fin 4,
      χ (QuotientGroup.mk q5) =
        if j = 0 then 1 else if j = 1 then -1 else if j = 2 then -iUnit else iUnit := by
  have hq4 : (QuotientGroup.mk q5 : F5 ⧸ N5) ^ 4 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      TauCeti.mem_affineTranslationSubgroup_iff, q5_pow_right 4]
    decide
  have hχ4 : (χ (QuotientGroup.mk q5) : ℂ) ^ 4 = 1 := by
    have hunit : χ (QuotientGroup.mk q5) ^ 4 = 1 := by
      rw [← map_pow, hq4, map_one]
    have hval := congrArg Units.val hunit
    simpa [Units.val_pow_eq_pow_val] using hval
  have hfac' :
      ((χ (QuotientGroup.mk q5) : ℂ) - 1) * ((χ (QuotientGroup.mk q5) : ℂ) + 1) *
        ((χ (QuotientGroup.mk q5) : ℂ) ^ 2 + 1) = 0 := by
    calc
      ((χ (QuotientGroup.mk q5) : ℂ) - 1) * ((χ (QuotientGroup.mk q5) : ℂ) + 1) *
          ((χ (QuotientGroup.mk q5) : ℂ) ^ 2 + 1) =
          (χ (QuotientGroup.mk q5) : ℂ) ^ 4 - 1 := by ring
      _ = 0 := by rw [hχ4, sub_self]
  rcases mul_eq_zero.mp hfac' with h12 | h34
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · refine ⟨0, ?_⟩
      have hpos : (χ (QuotientGroup.mk q5) : ℂ) = (1 : ℂˣ) := by
        simpa using sub_eq_zero.mp h1
      simp [Units.ext hpos]
    · refine ⟨1, ?_⟩
      have hneg : (χ (QuotientGroup.mk q5) : ℂ) = ((-1 : ℂˣ) : ℂ) := by
        simpa using eq_neg_of_add_eq_zero_left h2
      simp [Units.ext hneg]
  · have h34' :
        ((χ (QuotientGroup.mk q5) : ℂ) + Complex.I) *
          ((χ (QuotientGroup.mk q5) : ℂ) - Complex.I) = 0 := by
      calc
        ((χ (QuotientGroup.mk q5) : ℂ) + Complex.I) *
            ((χ (QuotientGroup.mk q5) : ℂ) - Complex.I) =
            (χ (QuotientGroup.mk q5) : ℂ) ^ 2 - Complex.I ^ 2 := by ring
        _ = (χ (QuotientGroup.mk q5) : ℂ) ^ 2 + 1 := by rw [Complex.I_sq]; ring
        _ = 0 := h34
    rcases mul_eq_zero.mp h34' with h3 | h4
    · refine ⟨2, ?_⟩
      have hneg : (χ (QuotientGroup.mk q5) : ℂ) = ((-iUnit : ℂˣ) : ℂ) := by
        simpa [iUnit] using eq_neg_of_add_eq_zero_left h3
      simp [Units.ext hneg]
    · refine ⟨3, ?_⟩
      have hpos : (χ (QuotientGroup.mk q5) : ℂ) = (iUnit : ℂ) := by
        simpa [iUnit] using sub_eq_zero.mp h4
      simp [Units.ext hpos]

private theorem q5_generates_quotient_N5 :
    Subgroup.zpowers (QuotientGroup.mk q5 : F5 ⧸ N5) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hgen : ∃ k : ℕ, (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ k = g.right := by
    have : ∀ u : (ZMod 5)ˣ,
        ∃ k : Fin 4, (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ^ k.val = u := by
      decide
    obtain ⟨k, hk⟩ := this g.right
    exact ⟨k.val, hk⟩
  obtain ⟨k, hk⟩ := hgen
  refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, ← QuotientGroup.mk_pow]
  apply QuotientGroup.eq.mpr
  rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, q5_pow_right k, hk, inv_mul_cancel]

private theorem orbitCard_rho4_F5 :
    orbitCard (Quotient.mk'' rho4 : IrrepOrbit F5 N5) = 4 := by
  have : IsMulCommutative (F5 ⧸ N5) := isMulCommutative_quotient_N5
  rw [orbitCard_mk]
  have hset : MulAction.orbit (QuotientDual N5) rho4 = {rho1, rho2, rho3, rho4} := by
    ext ρ
    constructor
    · rintro ⟨χ, rfl⟩
      have hχ := mem_quotientDual_N5_zmod5 χ
      have hval : ∃ qchar : QuotientDual N5,
          qchar = χ ∧ (qchar = quotChar5 1 (by simp) ∨
            qchar = quotChar5 (-1) neg_one_unit_pow_four ∨
            qchar = quotChar5 (-iUnit) neg_iUnit_pow_four ∨
            qchar = quotChar5 iUnit iUnit_pow_four) := by
        obtain ⟨j, hj⟩ := hχ
        have heq_gen (ψ : QuotientDual N5)
            (hψ : ψ (QuotientGroup.mk q5) = χ (QuotientGroup.mk q5)) :
            χ = ψ := by
          have hgen : ∀ x : F5 ⧸ N5, x ∈ Subgroup.zpowers (QuotientGroup.mk q5 : F5 ⧸ N5) :=
            fun x ↦ q5_generates_quotient_N5 ▸ Subgroup.mem_top x
          exact (MonoidHom.eq_iff_eq_on_generator hgen χ ψ).mpr hψ.symm
        have hz : zmod5UnitsToZMod4 q5.right = 1 := by decide
        have hz_val : (zmod5UnitsToZMod4 q5.right).val = 1 := by rw [hz]; rfl
        fin_cases j
        · refine ⟨quotChar5 1 (by simp), (heq_gen _ ?_).symm, Or.inl rfl⟩
          simp [hj, linChar5]
        · refine ⟨quotChar5 (-1) neg_one_unit_pow_four, (heq_gen _ ?_).symm, Or.inr (Or.inl rfl)⟩
          simp [hj, linChar5, hz_val]
        · refine ⟨quotChar5 (-iUnit) neg_iUnit_pow_four, (heq_gen _ ?_).symm,
            Or.inr (Or.inr (Or.inl rfl))⟩
          simp [hj, linChar5, hz_val]
        · refine ⟨quotChar5 iUnit iUnit_pow_four, (heq_gen _ ?_).symm,
            Or.inr (Or.inr (Or.inr rfl))⟩
          simp [hj, linChar5, hz_val]
      obtain ⟨qchar, rfl, hqchar⟩ := hval
      rcases hqchar with rfl | rfl | rfl | rfl
      · have h1 : quotChar5 1 (by simp) • rho4 = rho4 := Subtype.ext (funext fun g ↦ by
          simp [linChar5])
        simp [h1]
      · have h2 : quotChar5 (-1) neg_one_unit_pow_four • rho4 = rho3 := smul_rho4_eq.2.2
        simp [h2]
      · have h3 : quotChar5 (-iUnit) neg_iUnit_pow_four • rho4 = rho1 := smul_rho4_eq.1
        simp [h3]
      · have h4 : quotChar5 iUnit iUnit_pow_four • rho4 = rho2 := smul_rho4_eq.2.1
        simp [h4]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, smul_rho4_eq.1⟩
      · exact ⟨_, smul_rho4_eq.2.1⟩
      · exact ⟨_, smul_rho4_eq.2.2⟩
      · exact ⟨1, by dsimp; exact one_smul (QuotientDual N5) rho4⟩
  rw [hset]
  have h12 : rho1 ≠ rho2 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.1] at this; norm_num at this
  have h13 : rho1 ≠ rho3 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.2.1] at this
    have := congrArg Complex.im this; norm_num at this
  have h14 : rho1 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this; norm_num at this
  have h23 : rho2 ≠ rho3 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.1, rho_table_q5.2.2.1] at this
    have := congrArg Complex.im this; norm_num at this
  have h24 : rho2 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this; norm_num at this
  have h34 : rho3 ≠ rho4 := fun h ↦ by
    have := congrArg (fun τ : TauCeti.irreducibleCharacters ℂ F5 ↦ τ.1 q5) h
    rw [rho_table_q5.2.2.1, rho_table_q5.2.2.2.1] at this
    have := congrArg Complex.im this; norm_num at this
  classical
  let S : Finset (TauCeti.irreducibleCharacters ℂ F5) := {rho1, rho2, rho3, rho4}
  have hS : (S : Set (TauCeti.irreducibleCharacters ℂ F5)) = {rho1, rho2, rho3, rho4} := by
    ext x; simp [S]
  have hS_card : Nat.card (S : Set (TauCeti.irreducibleCharacters ℂ F5)) = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h12, h13, h14, h23, h24, h34]
  rw [← hS, hS_card]

private theorem orbitCard_rho5_F5 :
    orbitCard (Quotient.mk'' rho5 : IrrepOrbit F5 N5) = 1 := by
  rw [orbitCard_mk]
  have hset : MulAction.orbit (QuotientDual N5) rho5 = {rho5} := by
    ext ρ
    constructor
    · rintro ⟨χ, rfl⟩
      refine Subtype.ext (funext fun g ↦ ?_)
      change χ (QuotientGroup.mk g) * rho5.1 g = rho5.1 g
      rw [rho5_apply]
      by_cases hg : g.right = 1
      · have hmk : (QuotientGroup.mk g : F5 ⧸ N5) = 1 :=
          (QuotientGroup.eq_one_iff g).mpr ((TauCeti.mem_affineTranslationSubgroup_iff g).mpr hg)
        rw [hmk, map_one, Units.val_one, one_mul]
      · rw [ite_eq_right hg, mul_zero]
    · rintro rfl
      exact ⟨1, by dsimp; exact one_smul (QuotientDual N5) rho5⟩
  rw [hset, Nat.card_unique]

/-- For the orbit representatives `[ρ₄], [ρ₅]` and conjugacy classes `[1], [h₅]`, the modified
coset character matrix `M_{N₅}` equals `(1 / √5) • [[1, 2], [2, -1]]`. -/
theorem cosetCharacterMatrix_one_F5_eq
    (rep : cosetNonzeroOrbits N5 (1 : F5) → TauCeti.irreducibleCharacters ℂ F5)
    (hrep4 : rep ⟨Quotient.mk'' rho4, by simp [cosetNonzeroOrbits_one_F5]⟩ = rho4)
    (hrep5 : rep ⟨Quotient.mk'' rho5, by simp [cosetNonzeroOrbits_one_F5]⟩ = rho5) :
    let rIdx : Fin 2 → cosetNonzeroOrbits N5 (1 : F5) := fun i ↦
      if i = 0 then ⟨Quotient.mk'' rho4, by simp [cosetNonzeroOrbits_one_F5]⟩
      else ⟨Quotient.mk'' rho5, by simp [cosetNonzeroOrbits_one_F5]⟩
    let cIdx : Fin 2 → cosetConjClasses N5 (1 : F5) := fun j ↦
      if j = 0 then ⟨ConjClasses.mk 1, by simp [cosetConjClasses_one_F5]⟩
      else ⟨ConjClasses.mk h5, by simp [cosetConjClasses_one_F5]⟩
    (Matrix.of fun i j : Fin 2 ↦ cosetCharacterMatrix (1 : F5) rep (rIdx i) (cIdx j)) =
      ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ •
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then if j = 0 then (1 : ℂ) else 2
          else if j = 0 then 2 else -1 := by
  intro rIdx cIdx
  ext i j
  fin_cases i <;> fin_cases j
  · change cosetCharacterMatrix (1 : F5) rep
        ⟨Quotient.mk'' rho4, by simp [cosetNonzeroOrbits_one_F5]⟩
        ⟨ConjClasses.mk 1, by simp [cosetConjClasses_one_F5]⟩ =
      ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * 1
    rw [cosetCharacterMatrix_apply_mk, hrep4, card_carrier_one_F5, orbitCard_rho4_F5, card_F5,
      rho_table_one.2.2.2.1, mul_one]
    have h : ((1 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = (5 : ℝ)⁻¹ := by norm_num
    rw [h, Real.sqrt_inv]
    push_cast
    ring
  · change cosetCharacterMatrix (1 : F5) rep
        ⟨Quotient.mk'' rho4, by simp [cosetNonzeroOrbits_one_F5]⟩
        ⟨ConjClasses.mk h5, by simp [cosetConjClasses_one_F5]⟩ =
      ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * 2
    rw [cosetCharacterMatrix_apply_mk, hrep4, card_carrier_h5_F5, orbitCard_rho4_F5, card_F5,
      rho_table_h5.2.2.2.1, mul_one]
    have h : ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 4 * (5 : ℝ)⁻¹ := by norm_num
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_inv]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    push_cast
    ring
  · change cosetCharacterMatrix (1 : F5) rep
        ⟨Quotient.mk'' rho5, by simp [cosetNonzeroOrbits_one_F5]⟩
        ⟨ConjClasses.mk 1, by simp [cosetConjClasses_one_F5]⟩ =
      ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * 2
    rw [cosetCharacterMatrix_apply_mk, hrep5, card_carrier_one_F5, orbitCard_rho5_F5, card_F5,
      rho_table_one.2.2.2.2]
    have h : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = (4 : ℝ)⁻¹ * (5 : ℝ)⁻¹ := by norm_num
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_inv]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    push_cast
    ring
  · change cosetCharacterMatrix (1 : F5) rep
        ⟨Quotient.mk'' rho5, by simp [cosetNonzeroOrbits_one_F5]⟩
        ⟨ConjClasses.mk h5, by simp [cosetConjClasses_one_F5]⟩ =
      ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * -1
    rw [cosetCharacterMatrix_apply_mk, hrep5, card_carrier_h5_F5, orbitCard_rho5_F5, card_F5,
      rho_table_h5.2.2.2.2]
    have h : ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = (5 : ℝ)⁻¹ := by norm_num
    rw [h, Real.sqrt_inv]
    push_cast
    ring

/-- For `j = 1, 2, 3`, the nontrivial coset `q₅^j N₅` has a unique conjugacy class `[q₅^j]`, a
unique nonvanishing orbit `[ρ₁]`, and `1 × 1` modified coset character matrix `(1)`. -/
theorem coset_nontrivial_F5 {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    cosetConjClasses N5 (q5 ^ j) = {ConjClasses.mk (q5 ^ j)} ∧
      cosetNonzeroOrbits N5 (q5 ^ j) = {Quotient.mk'' rho1} ∧
      ∀ rep : cosetNonzeroOrbits N5 (q5 ^ j) → TauCeti.irreducibleCharacters ℂ F5,
        rep ⟨Quotient.mk'' rho1, by
          rw [mk_mem_cosetNonzeroOrbits_iff]
          exact ⟨q5 ^ j, ⟨1, N5.one_mem, by simp⟩, by simp⟩⟩ = rho1 →
        cosetCharacterMatrix (q5 ^ j) rep
          ⟨Quotient.mk'' rho1, by
            rw [mk_mem_cosetNonzeroOrbits_iff]
            exact ⟨q5 ^ j, ⟨1, N5.one_mem, by simp⟩, by simp⟩⟩
          ⟨ConjClasses.mk (q5 ^ j), by
            have : IsMulCommutative (F5 ⧸ N5) := isMulCommutative_quotient_N5
            simp⟩ = 1 := by
  have : IsMulCommutative (F5 ⧸ N5) := isMulCommutative_quotient_N5
  refine ⟨?_, ?_, ?_⟩
  · ext C
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [mk_mem_cosetConjClasses_iff]
    constructor
    · intro hmk
      simp [ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_q5_pow_of_mk_eq hj hmk)]
    · intro h
      rw [Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj] at h
      rw [← conjClassQuotientMap_mk N5 g, ← conjClassQuotientMap_mk N5 (q5 ^ j),
        ConjClasses.mk_eq_mk_iff_isConj.mpr h]
  · ext o
    induction o using Quotient.inductionOn' with | _ ρ =>
    rw [mk_mem_cosetNonzeroOrbits_iff]
    constructor
    · rintro ⟨g, hg, hne⟩
      rcases Set.mem_smul_set.mp hg with ⟨n, hn, rfl⟩
      rcases irrep_orbit_F5 ρ with h4 | h5o
      · have h14 : (Quotient.mk'' rho1 : IrrepOrbit F5 N5) = Quotient.mk'' rho4 :=
          Quotient.sound' ⟨quotChar5 (-iUnit) neg_iUnit_pow_four, by dsimp; exact smul_rho4_eq.1⟩
        exact Set.mem_singleton_iff.mpr (h4.trans h14.symm)
      · obtain ⟨χ, hχ⟩ := Quotient.exact' h5o
        dsimp only at hχ
        have hg_right : (q5 ^ j * n).right ≠ 1 := by
          rw [SemidirectProduct.mul_right,
            (TauCeti.mem_affineTranslationSubgroup_iff n).mp hn, mul_one, q5_pow_right j]
          rcases hj with rfl | rfl | rfl <;> decide
        exfalso
        apply hne
        change ρ.1 (q5 ^ j * n) = 0
        rw [← hχ, smul_irreducibleCharacters_apply, rho5_apply, ite_eq_right hg_right, mul_zero]
    · intro h
      rw [Set.mem_singleton_iff] at h
      refine ⟨q5 ^ j, ⟨1, N5.one_mem, by simp⟩, ?_⟩
      obtain ⟨χ, hχ⟩ := Quotient.exact' h
      dsimp only at hχ
      rw [← hχ, smul_irreducibleCharacters_apply, rho1_apply, mul_one]
      exact Units.ne_zero _
  · intro rep hrep
    rw [cosetCharacterMatrix_apply_mk, hrep, rho1_apply, mul_one]
    have hcard_class : Nat.card (ConjClasses.mk (q5 ^ j)).carrier = 5 := by
      have hset : (ConjClasses.mk (q5 ^ j)).carrier = (q5 ^ j) • (N5 : Set F5) := by
        ext g
        rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_smul_set]
        constructor
        · intro hconj
          rw [ConjClasses.mk_eq_mk_iff_isConj] at hconj
          have hmk : (QuotientGroup.mk g : F5 ⧸ N5) = QuotientGroup.mk (q5 ^ j) := by
            rw [← conjClassQuotientMap_mk N5 g, ← conjClassQuotientMap_mk N5 (q5 ^ j),
              ConjClasses.mk_eq_mk_iff_isConj.mpr hconj]
          refine ⟨(q5 ^ j)⁻¹ * g, QuotientGroup.eq.mp hmk.symm, ?_⟩
          simp [smul_eq_mul]
        · rintro ⟨n, hn, rfl⟩
          rw [ConjClasses.mk_eq_mk_iff_isConj]
          refine (isConj_q5_pow_of_mk_eq hj ?_).symm
          apply QuotientGroup.eq.mpr
          simpa [smul_eq_mul] using N5.inv_mem hn
      have him : ((q5 ^ j * ·) '' (N5 : Set F5)) = (q5 ^ j) • (N5 : Set F5) := rfl
      rw [hset, ← him, Nat.card_congr (Equiv.Set.imageOfInjOn (q5 ^ j * ·) (N5 : Set F5)
        (mul_right_injective (q5 ^ j)).injOn).symm]
      change Nat.card N5 = 5
      exact card_N5
    have h14 : (Quotient.mk'' rho1 : IrrepOrbit F5 N5) = Quotient.mk'' rho4 :=
      Quotient.sound' ⟨quotChar5 (-iUnit) neg_iUnit_pow_four, by dsimp; exact smul_rho4_eq.1⟩
    have horb : orbitCard (Quotient.mk'' rho1 : IrrepOrbit F5 N5) = 4 := by
      rw [h14, orbitCard_rho4_F5]
    rw [hcard_class, card_F5]
    change ((Real.sqrt ((5 : ℝ) * (orbitCard (Quotient.mk'' rho1 : IrrepOrbit F5 N5) : ℝ) /
      20) : ℝ) : ℂ) = 1
    rw [horb]
    norm_num

end ExampleOne

end Papers.arxiv_2105_07247
