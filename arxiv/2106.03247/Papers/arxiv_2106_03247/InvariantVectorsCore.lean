module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Anisotropic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2106_03247.CyclicPrelim

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Invariant Vectors in Weil Representations: Vanishing Criteria and `SL_2(ℤ/nℤ)` Orbits

Section 5 (`\label{InvVect}`) foundational results of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations* (`arXiv:2106.03247`):
- `weilInvariantSubspace`: the `ℂ`-subspace `ℂ[D]^{inv}` of `Mp2Z`-invariant vectors.
- Lemma 5.1 (`\label{invtriv}`): vanishing of `ℂ[D]^{inv}` when `sgn(D)` is odd or when
  `D \ D_{iso}` surjects onto `D / D_{iso}⊥`.
- Remark 5.2 (`\label{condinv}`): vanishing for strict isotropic `D_{iso} < D_{iso}⊥`, nontrivial
  anisotropic modules, and cyclic modules of non-square order, plus `SL(2, ℤ)` descent whenever
  `ℂ[D]^{inv} ≠ {0}`.
- Lemma 5.3 (`\label{SLnongen}`): `SL_2(ℤ/nℤ)` acts on generating pairs of `ℤ/nℤ ⊕ ℤ/mℤ` with
  `φ(m)` orbits for positive integers `m ∣ n`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-! ## The `Mp2Z`-invariant subspace `ℂ[D]^{inv}` -/

section InvariantSubspace

/-- The subspace `ℂ[D]^{inv}` of `Mp2Z`-invariant vectors in the Weil representation `weilRep hA`.
-/
noncomputable def weilInvariantSubspace (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    Submodule ℂ (A → ℂ) :=
  (weilRep hA).invariants

/-- Definitional equality relating `weilInvariantSubspace` to `(weilRep hA).invariants`. -/
theorem weilInvariantSubspace_def (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    weilInvariantSubspace A hA = (weilRep hA).invariants := rfl
/-- Membership in `weilInvariantSubspace A hA` means invariance under all `ξ : Mp2Z`. -/
@[simp] theorem mem_weilInvariantSubspace_iff {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (f : A → ℂ) :
    f ∈ weilInvariantSubspace A hA ↔ ∀ ξ : Mp2Z, weilRep hA ξ f = f :=
  Representation.mem_invariants (weilRep hA) f
/-- A vector `f : A → ℂ` lies in `ℂ[D]^{inv}` iff it is fixed by both generators `mpS` and `mpT`.
-/
theorem mem_weilInvariantSubspace_iff_mpS_mpT {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (f : A → ℂ) :
    f ∈ weilInvariantSubspace A hA ↔ weilRep hA mpS f = f ∧ weilRep hA mpT f = f := by
  rw [mem_weilInvariantSubspace_iff]
  refine ⟨fun h ↦ ⟨h mpS, h mpT⟩, fun ⟨hS, hT⟩ ξ ↦ ?_⟩
  have hmem : ξ ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z) :=
    closure_mpS_mpT ▸ Subgroup.mem_top ξ
  induction hmem using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => simp
  | mul x y _ _ ihx ihy => rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ihy, ihx]
  | inv x _ ihx =>
    have h := congrArg (weilRep hA x⁻¹) ihx
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_eq_id, LinearMap.id_apply] at h
    exact h.symm
/-- When `4 • A.gaussSign = 0`, `weilInvariantSubspace A hA` equals
`(weilRepSL2Z hA heven).invariants`. -/
theorem weilInvariantSubspace_eq_invariants_weilRepSL2Z {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) :
    weilInvariantSubspace A hA = (weilRepSL2Z hA heven).invariants := by
  ext f
  rw [mem_weilInvariantSubspace_iff, Representation.mem_invariants]
  refine ⟨fun h M ↦ ?_, fun h ξ ↦ ?_⟩
  · obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M
    rw [weilRepSL2Z_toSL2Z]
    exact h ξ
  · rw [← weilRepSL2Z_toSL2Z hA heven ξ]
    exact h (toSL2Z ξ)

/-- An isometry `e : Isometry A B` maps `weilInvariantSubspace A hA` isomorphically onto
`weilInvariantSubspace B hB`. -/
noncomputable def isometryLinearEquiv_weilInvariantSubspace {A B : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (e : Isometry A B) :
    weilInvariantSubspace A hA ≃ₗ[ℂ] weilInvariantSubspace B (e.isNondegenerate hA) where
  toFun f := ⟨isometryLinearEquiv e f.1, fun ξ ↦ by
    have hcomp := DFunLike.congr_fun (weilRep_comp_isometryLinearEquiv hA e ξ) f.1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (mem_weilInvariantSubspace_iff hA f.1).mp f.2 ξ] at hcomp
    exact hcomp⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun g := ⟨(isometryLinearEquiv e).symm g.1, fun ξ ↦ by
    apply (isometryLinearEquiv e).injective
    have hcomp := DFunLike.congr_fun (weilRep_comp_isometryLinearEquiv hA e ξ)
      ((isometryLinearEquiv e).symm g.1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (isometryLinearEquiv e).apply_symm_apply,
      (mem_weilInvariantSubspace_iff (e.isNondegenerate hA) g.1).mp g.2 ξ] at hcomp
    simpa only [LinearEquiv.apply_symm_apply] using hcomp.symm⟩
  left_inv f := Subtype.ext ((isometryLinearEquiv e).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((isometryLinearEquiv e).apply_symm_apply g.1)

/-- Isometric nondegenerate finite quadratic modules have equal invariant-subspace dimension. -/
theorem finrank_weilInvariantSubspace_of_isometry {A B : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (e : Isometry A B) :
    Module.finrank ℂ (weilInvariantSubspace A hA) =
      Module.finrank ℂ (weilInvariantSubspace B (e.isNondegenerate hA)) :=
  (isometryLinearEquiv_weilInvariantSubspace hA e).finrank_eq

/-- For a subsingleton module `A`, `weilInvariantSubspace A hA = ⊤`. -/
theorem weilInvariantSubspace_eq_top_of_subsingleton {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) [Subsingleton A] :
    weilInvariantSubspace A hA = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_weilInvariantSubspace_iff_mpS_mpT]
  have hsgn : A.gaussSign = 0 :=
    gaussSign_eq_zero_of_isMetabolic (isMetabolic_of_subsingleton A)
  have h1 : Nat.card A = 1 := Nat.card_unique
  have : Unique A := uniqueOfSubsingleton 0
  constructor
  · ext x
    rw [Subsingleton.elim x 0, weilRep_mpS, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      hsgn, map_zero, neg_zero, AddChar.map_zero_eq_one, one_mul, A.weilS_apply,
      finsum_eq_sum_of_fintype, Fintype.sum_subsingleton _ 0, h1, Nat.cast_one, Real.sqrt_one,
      ofReal_one, inv_one, one_mul, FiniteBilinearModule.pairing_zero_left, neg_zero,
      AddChar.map_zero_eq_one, one_mul]
  · ext x
    rw [Subsingleton.elim x 0, weilRep_mpT, A.weilT_apply, A.quadratic.map_zero,
      AddChar.map_zero_eq_one, one_mul]
/-- For a subsingleton module `A`, `dim ℂ[A]^{inv} = 1`. -/
theorem finrank_weilInvariantSubspace_of_subsingleton {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) [Subsingleton A] :
    Module.finrank ℂ (weilInvariantSubspace A hA) = 1 := by
  have : Unique A := uniqueOfSubsingleton 0
  rw [weilInvariantSubspace_eq_top_of_subsingleton, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unique]

end InvariantSubspace

/-! ## Lemma 5.1 (`\label{invtriv}`) and Remark 5.2 (`\label{condinv}`) -/

section VanishingCriteria

/-- The set `D_{iso} = {γ ∈ D | q(γ) = 0}` of isotropic elements of `A`. -/
def isoSet (A : FiniteQuadraticModule.{u}) : Set A :=
  {γ : A | A.quadratic γ = 0}
@[simp] theorem mem_isoSet_iff {A : FiniteQuadraticModule.{u}} (γ : A) :
    γ ∈ isoSet A ↔ A.quadratic γ = 0 := Iff.rfl
/-- In `ZMod 8`, `4 • s ≠ 0` is equivalent to `Odd s.val`. -/
theorem four_nsmul_ne_zero_iff_odd_val (s : ZMod 8) :
    (4 : ℕ) • s ≠ 0 ↔ Odd s.val := by
  fin_cases s <;> decide

/-- **Lemma 5.1 (`\label{invtriv}`), part 1**: if `sgn D` is odd
(equivalently `4 • D.gaussSign ≠ 0`), then `ℂ[D]^{inv} = {0}` because `Z^2 = J` acts by `-1`. -/
theorem weilInvariantSubspace_eq_bot_of_odd_gaussSign {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (hodd : Odd A.gaussSign.val) :
    weilInvariantSubspace A hA = ⊥ := by
  have h4 : (4 : ℕ) • A.gaussSign ≠ 0 := (four_nsmul_ne_zero_iff_odd_val A.gaussSign).mpr hodd
  have h4val : (4 : ℕ) • A.gaussSign = 4 := by
    obtain ⟨k, hk⟩ := hodd
    have hlt : A.gaussSign.val < 8 := ZMod.val_lt _
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rw [← ZMod.natCast_zmod_val A.gaussSign, hk]
    rcases hk4 with rfl | rfl | rfl | rfl <;> decide
  have hexc : expCircle (-((4 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) = -1 := by
    rw [← map_nsmul, h4val, ← TauCeti.expCircle_one_div_two]
    congr 1
    rw [neg_eq_iff_add_eq_zero, ZMod.toRatAddCircle_apply, show (4 : ZMod 8).val = 4 by decide]
    norm_num
    rw [← AddCircle.coe_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℚ) by norm_num, AddCircle.coe_period]
  rw [eq_bot_iff]
  intro f hf
  have hJ : weilRep hA mpJ f = f := (mem_weilInvariantSubspace_iff hA f).mp hf mpJ
  have hjact := DFunLike.congr_fun (weilRep_mpJ hA) f
  rw [hexc, neg_smul, one_smul] at hjact
  rw [hjact, LinearMap.neg_apply, LinearMap.id_apply] at hJ
  rw [Submodule.mem_bot]
  ext x
  exact CharZero.eq_neg_self_iff.mp (congrFun hJ x).symm

/-- **Lemma 5.1 (`\label{invtriv}`), part 2**: if `D \ D_{iso}` surjects onto `D / D_{iso}⊥`
(where `D_{iso}⊥` is the orthogonal complement of `⟨D_{iso}⟩`), then `ℂ[D]^{inv} = {0}`. -/
theorem weilInvariantSubspace_eq_bot_of_compl_isoSet_surjective {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate)
    (hsurj : ∀ q : A ⧸ A.toFiniteBilinearModule.orthogonalComplement
        (AddSubgroup.closure (isoSet A)),
      ∃ δ : A, δ ∉ isoSet A ∧ QuotientAddGroup.mk δ = q) :
    weilInvariantSubspace A hA = ⊥ := by
  classical
  cases nonempty_fintype A
  let Diso : AddSubgroup A := AddSubgroup.closure (isoSet A)
  cases nonempty_fintype Diso
  cases nonempty_fintype (CharacterModule Diso)
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨hS, hT⟩ := (mem_weilInvariantSubspace_iff_mpS_mpT hA f).mp hf
  have hsupp : ∀ γ : A, γ ∉ isoSet A → f γ = 0 := by
    intro γ hγ
    have hval := congrFun hT γ
    rw [weilRep_mpT, A.weilT_apply] at hval
    have hne1 : expCircle (A.quadratic γ) - 1 ≠ 0 := by
      intro h0
      apply hγ
      rw [mem_isoSet_iff, ← TauCeti.expCircle_eq_one_iff]
      exact sub_eq_zero.mp h0
    have hmul : (expCircle (A.quadratic γ) - 1) * f γ = 0 := by
      rw [sub_mul, one_mul, hval, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne1
  have hsupp_sub : ∀ γ : A, γ ∉ Diso → f γ = 0 := fun γ hγ ↦
    hsupp γ fun hm ↦ hγ (AddSubgroup.subset_closure hm)
  have hS_van : ∀ δ : A, δ ∉ isoSet A →
      ∑ γ : Diso, f γ.1 * expCircle (-A.toFiniteBilinearModule.pairing γ.1 δ) = 0 := by
    intro δ hδ
    have hval := congrFun hS δ
    rw [hsupp δ hδ, weilRep_mpS, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, A.weilS_apply,
      finsum_eq_sum_of_fintype] at hval
    have hne : expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) * (√(Nat.card A) : ℂ)⁻¹ ≠ 0 := by
      refine mul_ne_zero ?_ (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))))
      intro h0
      have hn := TauCeti.norm_expCircle (-ZMod.toRatAddCircle 8 A.gaussSign)
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hsum0 : ∑ x : A, expCircle (-A.toFiniteBilinearModule.pairing δ x) * f x = 0 :=
      mul_left_cancel₀ hne (by rw [mul_zero, mul_assoc]; exact hval)
    have hsub : ∑ x : A, expCircle (-A.toFiniteBilinearModule.pairing δ x) * f x =
        ∑ γ : Diso, f γ.1 * expCircle (-A.toFiniteBilinearModule.pairing γ.1 δ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun γ : Diso ↦ (γ : A))
          Finset.univ)) (fun x _ hx ↦ by
            rw [hsupp_sub x fun hm ↦ hx (Finset.mem_image.mpr ⟨⟨x, hm⟩, Finset.mem_univ _, rfl⟩),
              mul_zero]),
        Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [mul_comm, A.toFiniteBilinearModule.pairing_comm]
    rwa [hsub] at hsum0
  have hS_all : ∀ δ : A,
      ∑ γ : Diso, f γ.1 * expCircle (-A.toFiniteBilinearModule.pairing γ.1 δ) = 0 := by
    intro δ
    obtain ⟨δ', hδ', hmk⟩ := hsurj (QuotientAddGroup.mk δ)
    have hsub : δ - δ' ∈ A.toFiniteBilinearModule.orthogonalComplement Diso :=
      QuotientAddGroup.eq_iff_sub_mem.mp hmk.symm
    have hpair : ∀ γ : Diso,
        A.toFiniteBilinearModule.pairing γ.1 δ = A.toFiniteBilinearModule.pairing γ.1 δ' := by
      intro γ
      have hp := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff Diso _).mp hsub γ.1 γ.2
      rwa [A.toFiniteBilinearModule.pairing_comm, map_sub, sub_eq_zero] at hp
    simpa only [hpair] using hS_van δ' hδ'
  have hchar : ∀ χ : CharacterModule Diso, ∑ γ : Diso, f γ.1 * expCircle (χ γ) = 0 := by
    intro χ
    obtain ⟨δ, hδ⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
      A.toFiniteBilinearModule hA Diso (-χ)
    have hval : ∀ γ : Diso, -A.toFiniteBilinearModule.pairing γ.1 δ = χ γ := fun γ ↦ by
      have hv := DFunLike.congr_fun hδ γ
      rw [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm] at hv
      exact neg_eq_iff_eq_neg.mpr hv
    simpa only [hval] using hS_all δ
  rw [Submodule.mem_bot]
  ext x
  rw [Pi.zero_apply]
  by_cases hx : x ∈ Diso
  · have hsum0 : ∑ χ : CharacterModule Diso,
        expCircle (-χ ⟨x, hx⟩) * ∑ γ : Diso, f γ.1 * expCircle (χ γ) = 0 :=
      Finset.sum_eq_zero fun χ _ ↦ by rw [hchar χ, mul_zero]
    simp_rw [Finset.mul_sum] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hterm : ∀ γ : Diso,
        (∑ χ : CharacterModule Diso, expCircle (-χ ⟨x, hx⟩) * (f γ.1 * expCircle (χ γ))) =
          f γ.1 * ∑ χ : CharacterModule Diso, expCircle (χ (γ - ⟨x, hx⟩)) := fun γ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [hterm] at hsum0
    have hortho : ∀ γ : Diso, (∑ χ : CharacterModule Diso, expCircle (χ (γ - ⟨x, hx⟩))) =
        if γ = ⟨x, hx⟩ then (Fintype.card (CharacterModule Diso) : ℂ) else 0 := fun γ ↦ by
      let ev : CharacterModule (CharacterModule Diso) :=
        { toFun := fun χ ↦ χ (γ - ⟨x, hx⟩), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hev := @CharacterModule.sum_expCircle (CharacterModule Diso) _ _ ev _
      have hker : ev = 0 ↔ γ = ⟨x, hx⟩ := by
        refine ⟨fun h ↦ sub_eq_zero.mp (CharacterModule.eval_injective Diso ?_), fun h ↦ ?_⟩
        · ext χ
          change χ (γ - ⟨x, hx⟩) = χ 0
          rw [map_zero]
          exact DFunLike.congr_fun h χ
        · ext χ
          change χ (γ - ⟨x, hx⟩) = 0
          rw [h, sub_self, map_zero]
      exact hev.trans (if_congr hker rfl rfl)
    simp_rw [hortho, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum0
    have hne0 : (Fintype.card (CharacterModule Diso) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact mul_right_cancel₀ hne0 (by simpa only [zero_mul] using hsum0)
  · exact hsupp_sub x hx

/-- **Remark 5.2 (`\label{condinv}`), general criterion**: if `D_{iso}` is a subgroup `H`
strictly contained in `H⊥`, then `D \ D_{iso}` surjects onto `D / D_{iso}⊥` and `ℂ[D]^{inv} = {0}`.
-/
theorem weilInvariantSubspace_eq_bot_of_isoSet_eq_subgroup_lt {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hiso : isoSet A = (H : Set A))
    (hlt : H < A.toFiniteBilinearModule.orthogonalComplement H) :
    weilInvariantSubspace A hA = ⊥ := by
  have hcl : AddSubgroup.closure (isoSet A) = H := by rw [hiso, AddSubgroup.closure_eq]
  apply weilInvariantSubspace_eq_bot_of_compl_isoSet_surjective hA
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [hcl]
  by_cases hx : x ∈ H
  · obtain ⟨y, hy_perp, hy_notH⟩ := IsConcreteLE.exists_of_lt hlt
    refine ⟨x + y, ?_, QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hy_perp)⟩
    rw [hiso, SetLike.mem_coe]
    intro hxy
    exact hy_notH (by simpa only [add_sub_cancel_left] using H.sub_mem hxy hx)
  · exact ⟨x, fun hm ↦ hx (by change x ∈ (H : Set A); rwa [← hiso]), rfl⟩

/-- **Remark 5.2 (`\label{condinv}`), anisotropic case**: for nontrivial anisotropic `A`,
`ℂ[A]^{inv} = {0}`. -/
theorem weilInvariantSubspace_eq_bot_of_isAnisotropic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) [Nontrivial A] (hAniso : IsAnisotropic A) :
    weilInvariantSubspace A hA = ⊥ := by
  refine weilInvariantSubspace_eq_bot_of_isoSet_eq_subgroup_lt hA (H := ⊥) ?_ ?_
  · ext x
    rw [mem_isoSet_iff, SetLike.mem_coe, AddSubgroup.mem_bot]
    exact ⟨hAniso.eq_zero_of_quadratic_eq_zero, fun hx ↦ hx ▸ A.quadratic.map_zero⟩
  · rw [A.toFiniteBilinearModule.orthogonalComplement_bot]
    exact bot_lt_top

/-- **Remark 5.2 (`\label{condinv}`), cyclic non-square case**: for nondegenerate cyclic `A` whose
cardinality is not a square, `ℂ[A]^{inv} = {0}`. -/
theorem weilInvariantSubspace_eq_bot_of_isAddCyclic_not_isSquare {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) [IsAddCyclic A] (hnsq : ¬ IsSquare (Nat.card A)) :
    weilInvariantSubspace A hA = ⊥ := by
  classical
  let s : Finset ℕ := (Nat.card A).divisors.filter fun M ↦ A.IsIsotropic (cyclicSubgroup A M)
  have hlcm : ∀ t : Finset ℕ, (∀ M ∈ t, M ∣ Nat.card A ∧ A.IsIsotropic (cyclicSubgroup A M)) →
      t.lcm id ∣ Nat.card A ∧ A.IsIsotropic (cyclicSubgroup A (t.lcm id)) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.lcm_empty, cyclicSubgroup_one]
      exact ⟨one_dvd _, A.isIsotropic_bot⟩
    | @insert a u ha ih =>
      rw [Finset.lcm_insert, id_eq]
      have ha_mem := ht a (Finset.mem_insert_self a u)
      have hu_mem := ih fun M hM ↦ ht M (Finset.mem_insert_of_mem hM)
      exact ⟨Nat.lcm_dvd ha_mem.1 hu_mem.1,
        isIsotropic_cyclicSubgroup_lcm A hA ha_mem.1 hu_mem.1 ha_mem.2 hu_mem.2⟩
  obtain ⟨hMmax_dvd, hMmax_iso⟩ := hlcm s fun M hM ↦ by
    have hf := Finset.mem_filter.mp hM
    exact ⟨Nat.dvd_of_mem_divisors hf.1, hf.2⟩
  let Mmax : ℕ := s.lcm id
  let H : AddSubgroup A := cyclicSubgroup A Mmax
  have hiso : isoSet A = (H : Set A) := by
    ext x
    rw [mem_isoSet_iff, SetLike.mem_coe]
    refine ⟨fun hqx ↦ ?_, fun hxH ↦ A.isIsotropic_def.mp hMmax_iso x hxH⟩
    have hz_iso : A.IsIsotropic (AddSubgroup.zmultiples x) :=
      (A.isIsotropic_zmultiples_iff x).mpr ((A.isIsotropicElem_def x).mpr hqx)
    let M : ℕ := Nat.card (AddSubgroup.zmultiples x)
    have hM_dvd : M ∣ Nat.card A := AddSubgroup.card_addSubgroup_dvd_card _
    have hz_eq : AddSubgroup.zmultiples x = cyclicSubgroup A M := eq_cyclicSubgroup_card A _
    have hMs : M ∈ s := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hM_dvd, Nat.card_pos.ne'⟩, hz_eq ▸ hz_iso⟩
    have hM_le_Mmax : M ∣ Mmax := Finset.dvd_lcm hMs
    have hsub : AddSubgroup.zmultiples x ≤ H := by
      rw [hz_eq]
      exact (cyclicSubgroup_le_iff A hM_dvd hMmax_dvd).mpr hM_le_Mmax
    exact hsub (AddSubgroup.mem_zmultiples x)
  have hle : H ≤ A.toFiniteBilinearModule.orthogonalComplement H :=
    hMmax_iso.le_orthogonalComplement A
  have hne : H ≠ A.toFiniteBilinearModule.orthogonalComplement H := fun heq ↦ hnsq <| by
    have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      A.toFiniteBilinearModule hA H
    rw [← heq] at hmul
    exact ⟨Nat.card H, by simpa only [pow_two] using hmul.symm⟩
  exact weilInvariantSubspace_eq_bot_of_isoSet_eq_subgroup_lt hA hiso (lt_of_le_of_ne hle hne)

/-- **Remark 5.2 (`\label{condinv}`), descent**: whenever `ℂ[D]^{inv} ≠ {0}`, `4 • D.gaussSign = 0`
and `weilRep` factors through `weilRepSL2Z`. -/
theorem four_nsmul_gaussSign_eq_zero_of_weilInvariantSubspace_ne_bot
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (hne : weilInvariantSubspace A hA ≠ ⊥) : (4 : ℕ) • A.gaussSign = 0 := by
  by_contra h4
  exact hne (weilInvariantSubspace_eq_bot_of_odd_gaussSign hA
    ((four_nsmul_ne_zero_iff_odd_val A.gaussSign).mp h4))

/-- **Remark 5.2 (`\label{condinv}`), `SL(2, ℤ)` representation factorization**: when
`ℂ[D]^{inv} ≠ {0}`, `weilRep hA` descends cleanly to `weilRepSL2Z`. -/
theorem exists_weilRepSL2Z_of_weilInvariantSubspace_ne_bot
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (hne : weilInvariantSubspace A hA ≠ ⊥) :
    ∃ heven : (4 : ℕ) • A.gaussSign = 0,
      (∀ ξ : Mp2Z, weilRepSL2Z hA heven (toSL2Z ξ) = weilRep hA ξ) ∧
        weilInvariantSubspace A hA = (weilRepSL2Z hA heven).invariants :=
  have heven := four_nsmul_gaussSign_eq_zero_of_weilInvariantSubspace_ne_bot hA hne
  ⟨heven, fun ξ ↦ weilRepSL2Z_toSL2Z hA heven ξ,
    weilInvariantSubspace_eq_invariants_weilRepSL2Z hA heven⟩

end VanishingCriteria

/-! ## `SL(2, ZMod n)` action on pairs and Lemma 5.3 (`\label{SLnongen}`) -/

section SL2ZModOrbits

private lemma intCast_zmod_cast_self {n : ℕ} (c : ZMod n) :
    ((ZMod.cast c : ℤ) : ZMod n) = c := by
  cases n with
  | zero => exact rfl
  | succ k => rw [ZMod.cast_eq_val, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zsmul_eq_of_intCast_zmod_eq {A : Type*} [AddCommGroup A] {n : ℕ}
    (hexp : ∀ x : A, n • x = 0) {k₁ k₂ : ℤ} (h : (k₁ : ZMod n) = (k₂ : ZMod n)) (x : A) :
    k₁ • x = k₂ • x := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg]
  have hdvd : (n : ℤ) ∣ k₁ - k₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, mul_comm (n : ℤ) q, mul_zsmul, natCast_zsmul, hexp x, smul_zero]

/-- Explicit matrix action of `SL(2, ZMod n)` on `A × A` via `ZMod.cast : ZMod n → ℤ`. -/
def slZModVecAct {A : Type*} [AddCommGroup A] (n : ℕ) (M : SL(2, ZMod n)) (v : A × A) : A × A :=
  ((ZMod.cast (M 0 0) : ℤ) • v.1 + (ZMod.cast (M 0 1) : ℤ) • v.2,
   (ZMod.cast (M 1 0) : ℤ) • v.1 + (ZMod.cast (M 1 1) : ℤ) • v.2)

/-- Definitional expansion of `slZModVecAct n M v`. -/
theorem slZModVecAct_def {A : Type*} [AddCommGroup A] (n : ℕ) (M : SL(2, ZMod n)) (v : A × A) :
    slZModVecAct n M v =
      ((ZMod.cast (M 0 0) : ℤ) • v.1 + (ZMod.cast (M 0 1) : ℤ) • v.2,
       (ZMod.cast (M 1 0) : ℤ) • v.1 + (ZMod.cast (M 1 1) : ℤ) • v.2) := rfl

/-- `slZModVecAct` is equivariant with respect to any `AddMonoidHom`. -/
theorem map_slZModVecAct {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ)
    (φ : A →+ B) (M : SL(2, ZMod n)) (v : A × A) :
    (φ (slZModVecAct n M v).1, φ (slZModVecAct n M v).2) =
      slZModVecAct n M (φ v.1, φ v.2) := by
  simp [slZModVecAct, map_add, map_zsmul]

/-- Under `∀ x : A, n • x = 0`, `slZModVecAct n 1 v = v`. -/
theorem slZModVecAct_one {A : Type*} [AddCommGroup A] {n : ℕ} (hexp : ∀ x : A, n • x = 0)
    (v : A × A) : slZModVecAct n (1 : SL(2, ZMod n)) v = v := by
  have h1 : ∀ x : A, (ZMod.cast (1 : ZMod n) : ℤ) • x = (1 : ℤ) • x := fun x ↦
    zsmul_eq_of_intCast_zmod_eq hexp (by rw [intCast_zmod_cast_self, Int.cast_one]) x
  have h0 : ∀ x : A, (ZMod.cast (0 : ZMod n) : ℤ) • x = (0 : ℤ) • x := fun x ↦
    zsmul_eq_of_intCast_zmod_eq hexp (by rw [intCast_zmod_cast_self, Int.cast_zero]) x
  simp only [slZModVecAct, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  rw [h1, h0, h0, h1, one_zsmul, zero_zsmul, zero_zsmul, one_zsmul, add_zero, zero_add]

/-- Under `∀ x : A, n • x = 0`, `slZModVecAct n` is associative wrt matrix multiplication. -/
theorem slZModVecAct_mul {A : Type*} [AddCommGroup A] {n : ℕ} (hexp : ∀ x : A, n • x = 0)
    (M N : SL(2, ZMod n)) (v : A × A) :
    slZModVecAct n (M * N) v = slZModVecAct n M (slZModVecAct n N v) := by
  have hc : ∀ (a b c d : ZMod n) (x : A),
      (ZMod.cast (a * b + c * d) : ℤ) • x =
        (ZMod.cast a : ℤ) • ((ZMod.cast b : ℤ) • x) +
          (ZMod.cast c : ℤ) • ((ZMod.cast d : ℤ) • x) := fun a b c d x ↦ by
    rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul]
    exact zsmul_eq_of_intCast_zmod_eq hexp (by
      rw [intCast_zmod_cast_self, Int.cast_add, Int.cast_mul, Int.cast_mul,
        intCast_zmod_cast_self, intCast_zmod_cast_self, intCast_zmod_cast_self,
        intCast_zmod_cast_self]) x
  simp only [slZModVecAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    smul_add]
  refine Prod.ext ?_ ?_
  · rw [hc (M 0 0) (N 0 0) (M 0 1) (N 1 0) v.1, hc (M 0 0) (N 0 1) (M 0 1) (N 1 1) v.2]
    abel_nf
  · rw [hc (M 1 0) (N 0 0) (M 1 1) (N 1 0) v.1, hc (M 1 0) (N 0 1) (M 1 1) (N 1 1) v.2]
    abel_nf

/-- Packaged `MulAction SL(2, ZMod n) (A × A)` when `∀ x : A, n • x = 0`. -/
@[instance_reducible]
def slZModVecMulAction {A : Type*} [AddCommGroup A] {n : ℕ} (hexp : ∀ x : A, n • x = 0) :
    MulAction SL(2, ZMod n) (A × A) where
  smul M v := slZModVecAct n M v
  one_smul := slZModVecAct_one hexp
  mul_smul := slZModVecAct_mul hexp

/-- Compatibility between `sl2zVecAct M` and `slZModVecAct n (M.map (Int.castRingHom (ZMod n)))`.
-/
theorem slZModVecAct_map_intCast {A : Type*} [AddCommGroup A] {n : ℕ} (hexp : ∀ x : A, n • x = 0)
    (M : SL(2, ℤ)) (v : A × A) :
    slZModVecAct n (M.map (Int.castRingHom (ZMod n))) v = sl2zVecAct M v := by
  have h : ∀ (k : ℤ) (x : A), (ZMod.cast ((k : ZMod n)) : ℤ) • x = k • x := fun k x ↦
    zsmul_eq_of_intCast_zmod_eq hexp (intCast_zmod_cast_self (k : ZMod n)) x
  simp [slZModVecAct, sl2zVecAct_def, h]

/-- Compatibility between `slZModVecAct n M` and `slZModVecAct m (M.map (ZMod.castHom hdvd _))`.
-/
theorem slZModVecAct_map_castHom {A : Type*} [AddCommGroup A] {m n : ℕ} (hdvd : m ∣ n)
    (hexp : ∀ x : A, m • x = 0) (M : SL(2, ZMod n)) (v : A × A) :
    slZModVecAct m (M.map (ZMod.castHom hdvd (ZMod m))) v = slZModVecAct n M v := by
  have h : ∀ (c : ZMod n) (x : A),
      (ZMod.cast (ZMod.castHom hdvd (ZMod m) c) : ℤ) • x = (ZMod.cast c : ℤ) • x := fun c x ↦
    zsmul_eq_of_intCast_zmod_eq hexp (by
      rw [intCast_zmod_cast_self, ← map_intCast (ZMod.castHom hdvd (ZMod m)) (ZMod.cast c),
        intCast_zmod_cast_self]) x
  dsimp only [slZModVecAct]
  change ((ZMod.cast (ZMod.castHom hdvd (ZMod m) (M 0 0)) : ℤ) • v.1 +
      (ZMod.cast (ZMod.castHom hdvd (ZMod m) (M 0 1)) : ℤ) • v.2,
    (ZMod.cast (ZMod.castHom hdvd (ZMod m) (M 1 0)) : ℤ) • v.1 +
      (ZMod.cast (ZMod.castHom hdvd (ZMod m) (M 1 1)) : ℤ) • v.2) = _
  rw [h (M 0 0) v.1, h (M 0 1) v.2, h (M 1 0) v.1, h (M 1 1) v.2]

/-- The set `X_{n, m}` of generating pairs of `ℤ/nℤ ⊕ ℤ/mℤ`. -/
def generatingPairSet (n m : ℕ) : Set ((ZMod n × ZMod m) × (ZMod n × ZMod m)) :=
  {v | AddSubgroup.closure ({v.1, v.2} : Set (ZMod n × ZMod m)) = ⊤}

theorem zmod_prod_nsmul_eq_zero {n m : ℕ} (hdvd : m ∣ n) (x : ZMod n × ZMod m) :
    n • x = 0 := by
  ext
  · simp [nsmul_eq_mul]
  · simp [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n m).mpr hdvd]

/-- The subgroup generated by `slZModVecAct n M v` equals that generated by `v`. -/
theorem closure_slZModVecAct {A : Type*} [AddCommGroup A] {n : ℕ} (hexp : ∀ x : A, n • x = 0)
    (M : SL(2, ZMod n)) (v : A × A) :
    AddSubgroup.closure ({(slZModVecAct n M v).1, (slZModVecAct n M v).2} : Set A) =
      AddSubgroup.closure ({v.1, v.2} : Set A) := by
  have hle : ∀ (N : SL(2, ZMod n)) (w : A × A),
      AddSubgroup.closure ({(slZModVecAct n N w).1, (slZModVecAct n N w).2} : Set A) ≤
        AddSubgroup.closure ({w.1, w.2} : Set A) := by
    intro N w
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl rfl)) _)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) _)
    · exact AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl rfl)) _)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) _)
  refine le_antisymm (hle M v) ?_
  have hinv := hle M⁻¹ (slZModVecAct n M v)
  rwa [← slZModVecAct_mul hexp, inv_mul_cancel, slZModVecAct_one hexp] at hinv

/-- `SL(2, ZMod n)` acts on `generatingPairSet n m` whenever `m ∣ n`. -/
@[instance_reducible]
def generatingPairMulAction {n m : ℕ} (hdvd : m ∣ n) :
    MulAction SL(2, ZMod n) (generatingPairSet n m) where
  smul M v := ⟨slZModVecAct n M v.1, by
    change AddSubgroup.closure _ = ⊤
    rw [closure_slZModVecAct (zmod_prod_nsmul_eq_zero hdvd), v.2]⟩
  one_smul v := Subtype.ext (slZModVecAct_one (zmod_prod_nsmul_eq_zero hdvd) v.1)
  mul_smul M N v := Subtype.ext (slZModVecAct_mul (zmod_prod_nsmul_eq_zero hdvd) M N v.1)

theorem isUnit_pairDet_aux {n m : ℕ} (hdvd : m ∣ n) (v : generatingPairSet n m) :
    IsUnit (ZMod.castHom hdvd (ZMod m) v.1.1.1 * v.1.2.2 -
      ZMod.castHom hdvd (ZMod m) v.1.2.1 * v.1.1.2) := by
  let proj : (ZMod n × ZMod m) →+ (ZMod m × ZMod m) :=
    { toFun := fun p ↦ (ZMod.castHom hdvd (ZMod m) p.1, p.2)
      map_zero' := Prod.ext (map_zero _) rfl
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) rfl }
  have hproj_surj : Function.Surjective proj := fun ⟨x, y⟩ ↦ by
    obtain ⟨x', hx'⟩ := ZMod.castHom_surjective hdvd x
    exact ⟨(x', y), Prod.ext hx' rfl⟩
  have hgen : AddSubgroup.closure ({proj v.1.1, proj v.1.2} : Set (ZMod m × ZMod m)) = ⊤ := by
    rw [← Set.image_pair, ← AddMonoidHom.map_closure, v.2, eq_top_iff]
    rintro z _
    obtain ⟨w, rfl⟩ := hproj_surj z
    exact ⟨w, trivial, rfl⟩
  have hrep : ∀ t : ZMod m × ZMod m, ∃ x y : ZMod m,
      (x • proj v.1.1 + y • proj v.1.2 : ZMod m × ZMod m) = t := by
    intro t
    have hm : t ∈ AddSubgroup.closure ({proj v.1.1, proj v.1.2} : Set (ZMod m × ZMod m)) := by
      rw [hgen]; exact AddSubgroup.mem_top t
    induction hm using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨x₁, y₁, h₁⟩ := ih1
      obtain ⟨x₂, y₂, h₂⟩ := ih2
      refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
      rw [add_smul, add_smul, ← h₁, ← h₂]
      abel
    | neg _ _ ih =>
      obtain ⟨x, y, h⟩ := ih
      refine ⟨-x, -y, ?_⟩
      rw [neg_smul, neg_smul, ← neg_add, h]
  obtain ⟨x₁, y₁, h₁⟩ := hrep (1, 0)
  obtain ⟨x₂, y₂, h₂⟩ := hrep (0, 1)
  let A : Matrix (Fin 2) (Fin 2) (ZMod m) :=
    !![(proj v.1.1).1, (proj v.1.2).1; (proj v.1.1).2, (proj v.1.2).2]
  let B : Matrix (Fin 2) (Fin 2) (ZMod m) := !![x₁, x₂; y₁, y₂]
  have hAB : A * B = 1 := by
    ext i j
    have h₁1 := congrArg (fun p : ZMod m × ZMod m ↦ p.1) h₁
    have h₁2 := congrArg (fun p : ZMod m × ZMod m ↦ p.2) h₁
    have h₂1 := congrArg (fun p : ZMod m × ZMod m ↦ p.1) h₂
    have h₂2 := congrArg (fun p : ZMod m × ZMod m ↦ p.2) h₂
    change x₁ * (proj v.1.1).1 + y₁ * (proj v.1.2).1 = 1 at h₁1
    change x₁ * (proj v.1.1).2 + y₁ * (proj v.1.2).2 = 0 at h₁2
    change x₂ * (proj v.1.1).1 + y₂ * (proj v.1.2).1 = 0 at h₂1
    change x₂ * (proj v.1.1).2 + y₂ * (proj v.1.2).2 = 1 at h₂2
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h₁1
    · linear_combination h₂1
    · linear_combination h₁2
    · linear_combination h₂2
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by simpa [A, proj, Matrix.det_fin_two] using hdet⟩

/-- Modulo-`m` determinant of a generating pair of `ℤ/nℤ ⊕ ℤ/mℤ`, valued in `(ZMod m)ˣ`. -/
noncomputable def pairDet {n m : ℕ} (hdvd : m ∣ n) (v : generatingPairSet n m) : (ZMod m)ˣ :=
  (isUnit_pairDet_aux hdvd v).unit

@[simp] theorem pairDet_coe {n m : ℕ} (hdvd : m ∣ n) (v : generatingPairSet n m) :
    ((pairDet hdvd v : (ZMod m)ˣ) : ZMod m) =
      ZMod.castHom hdvd (ZMod m) v.1.1.1 * v.1.2.2 -
        ZMod.castHom hdvd (ZMod m) v.1.2.1 * v.1.1.2 :=
  IsUnit.unit_spec (isUnit_pairDet_aux hdvd v)

/-- `pairDet` is invariant under the action of `SL(2, ZMod n)` on `generatingPairSet n m`. -/
theorem pairDet_smul {n m : ℕ} (hdvd : m ∣ n) (M : SL(2, ZMod n))
    (v : generatingPairSet n m) :
    pairDet hdvd ((generatingPairMulAction hdvd).smul M v) = pairDet hdvd v := by
  ext
  simp only [pairDet_coe]
  let proj := ZMod.castHom hdvd (ZMod m)
  let m00 := M 0 0; let m01 := M 0 1; let m10 := M 1 0; let m11 := M 1 1
  change proj ((ZMod.cast m00 : ℤ) • v.1.1.1 + (ZMod.cast m01 : ℤ) • v.1.2.1) *
        ((ZMod.cast m10 : ℤ) • v.1.1.2 + (ZMod.cast m11 : ℤ) • v.1.2.2) -
      proj ((ZMod.cast m10 : ℤ) • v.1.1.1 + (ZMod.cast m11 : ℤ) • v.1.2.1) *
        ((ZMod.cast m00 : ℤ) • v.1.1.2 + (ZMod.cast m01 : ℤ) • v.1.2.2) =
    proj v.1.1.1 * v.1.2.2 - proj v.1.2.1 * v.1.1.2
  have hcast : ∀ c : ZMod n, ((ZMod.cast c : ℤ) : ZMod m) = proj c := fun c ↦ by
    rw [← map_intCast proj (ZMod.cast c), intCast_zmod_cast_self]
  have hterm : ∀ (a b : ZMod n), proj ((ZMod.cast a : ℤ) • b) = proj a * proj b := fun a b ↦ by
    rw [zsmul_eq_mul, map_mul, map_intCast, hcast]
  have hdet : proj m00 * proj m11 - proj m01 * proj m10 = 1 := by
    have h := congrArg proj M.det_coe
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at h
    exact h
  rw [map_add, hterm, hterm, map_add, hterm, hterm]
  simp only [zsmul_eq_mul, hcast]
  calc
    (proj m00 * proj v.1.1.1 + proj m01 * proj v.1.2.1) *
          (proj m10 * v.1.1.2 + proj m11 * v.1.2.2) -
        (proj m10 * proj v.1.1.1 + proj m11 * proj v.1.2.1) *
          (proj m00 * v.1.1.2 + proj m01 * v.1.2.2)
        = (proj m00 * proj m11 - proj m01 * proj m10) *
            (proj v.1.1.1 * v.1.2.2 - proj v.1.2.1 * v.1.1.2) := by ring
    _ = proj v.1.1.1 * v.1.2.2 - proj v.1.2.1 * v.1.1.2 := by rw [hdet, one_mul]

/-- Canonical representative `((1, 0), (0, u))` of the orbit in `X_{n,m}` with determinant `u`. -/
def canonicalGeneratingPair {n m : ℕ} (u : (ZMod m)ˣ) : generatingPairSet n m :=
  ⟨(((1 : ZMod n), (0 : ZMod m)), ((0 : ZMod n), u.1)), by
    change AddSubgroup.closure _ = ⊤
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u⁻¹.1 * y)
    have hx : (x, (0 : ZMod m)) = (ZMod.cast x : ℤ) • ((1 : ZMod n), (0 : ZMod m)) := by
      ext <;> simp [zsmul_eq_mul]
    have hy : ((0 : ZMod n), y) = k • ((0 : ZMod n), u.1) := by
      ext
      · simp
      · change y = k • u.1
        rw [zsmul_eq_mul, hk]
        calc y = (u⁻¹.1 * u.1) * y := by simp
          _ = u⁻¹.1 * y * u.1 := by ring
    rw [show (x, y) = (x, (0 : ZMod m)) + ((0 : ZMod n), y) by ext <;> simp, hx, hy]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl rfl)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) _)⟩

theorem pairDet_canonicalGeneratingPair {n m : ℕ} (hdvd : m ∣ n) (u : (ZMod m)ˣ) :
    pairDet hdvd (canonicalGeneratingPair (n := n) u) = u := by
  ext
  rw [pairDet_coe]
  change ZMod.castHom hdvd (ZMod m) 1 * u.1 - ZMod.castHom hdvd (ZMod m) 0 * 0 = u.1
  rw [map_one, map_zero, one_mul, zero_mul, sub_zero]

private theorem exists_sl_smul_canonicalGeneratingPair {n m : ℕ} (hdvd : m ∣ n)
    (v : generatingPairSet n m) :
    ∃ M : SL(2, ZMod n),
      (generatingPairMulAction hdvd).smul M (canonicalGeneratingPair (n := n) (pairDet hdvd v)) =
        v := by
  let a₁ : ZMod n := v.1.1.1
  let b₁ : ZMod m := v.1.1.2
  let a₂ : ZMod n := v.1.2.1
  let b₂ : ZMod m := v.1.2.2
  let u := pairDet hdvd v
  have ha_gen : AddSubgroup.closure ({a₁, a₂} : Set (ZMod n)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let p₁ : ZMod n × ZMod m →+ ZMod n := AddMonoidHom.fst (ZMod n) (ZMod m)
    have hx : (x, (0 : ZMod m)) ∈ AddSubgroup.closure ({v.1.1, v.1.2} : Set (ZMod n × ZMod m)) := by
      rw [v.2]; exact AddSubgroup.mem_top _
    have hp := AddSubgroup.mem_map_of_mem p₁ hx
    rw [AddMonoidHom.map_closure, Set.image_pair] at hp
    exact hp
  have hlin : ∃ x y : ℤ, x • a₁ + y • a₂ = 1 := by
    have hall : ∀ z ∈ AddSubgroup.closure ({a₁, a₂} : Set (ZMod n)),
        ∃ x y : ℤ, x • a₁ + y • a₂ = z := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem w hw => rcases hw with rfl | rfl; exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
      | zero => exact ⟨0, 0, by simp⟩
      | add _ _ _ _ ih1 ih2 =>
        obtain ⟨x₁, y₁, h₁⟩ := ih1; obtain ⟨x₂, y₂, h₂⟩ := ih2
        exact ⟨x₁ + x₂, y₁ + y₂, by rw [add_zsmul, add_zsmul, ← h₁, ← h₂]; abel⟩
      | neg _ _ ih =>
        obtain ⟨x, y, h⟩ := ih
        exact ⟨-x, -y, by rw [neg_zsmul, neg_zsmul, ← neg_add, h]⟩
    exact hall 1 (ha_gen ▸ AddSubgroup.mem_top 1)
  obtain ⟨x₀, y₀, hxy₀⟩ := hlin
  let d₀ : ZMod n := (x₀ : ZMod n)
  let c₀ : ZMod n := -(y₀ : ZMod n)
  have hdet₀ : a₁ * d₀ - c₀ * a₂ = 1 := by
    dsimp [d₀, c₀]
    have h' : (x₀ : ZMod n) * a₁ + (y₀ : ZMod n) * a₂ = 1 := by
      simpa only [zsmul_eq_mul] using hxy₀
    linear_combination h'
  obtain ⟨c₁, hc₁⟩ := ZMod.castHom_surjective hdvd (u⁻¹.1 * b₁)
  obtain ⟨d₁, hd₁⟩ := ZMod.castHom_surjective hdvd (u⁻¹.1 * b₂)
  let δ : ZMod n := 1 - (a₁ * d₁ - c₁ * a₂)
  have hδ : ZMod.castHom hdvd (ZMod m) δ = 0 := by
    let proj := ZMod.castHom hdvd (ZMod m)
    change proj (1 - (a₁ * d₁ - c₁ * a₂)) = 0
    rw [map_sub, map_one, map_sub, map_mul, map_mul, hc₁, hd₁, sub_eq_zero]
    have hu : u.1 = proj a₁ * b₂ - proj a₂ * b₁ := pairDet_coe hdvd v
    calc
      1 = u⁻¹.1 * u.1 := (Units.inv_mul u).symm
      _ = u⁻¹.1 * (proj a₁ * b₂ - proj a₂ * b₁) := by rw [hu]
      _ = proj a₁ * (u⁻¹.1 * b₂) - (u⁻¹.1 * b₁) * proj a₂ := by ring
  let Mmat : Matrix (Fin 2) (Fin 2) (ZMod n) := !![a₁, c₁ + δ * c₀; a₂, d₁ + δ * d₀]
  have hdetM : Mmat.det = 1 := by
    dsimp [Mmat]
    rw [Matrix.det_fin_two]
    calc
      a₁ * (d₁ + δ * d₀) - (c₁ + δ * c₀) * a₂
          = (a₁ * d₁ - c₁ * a₂) + δ * (a₁ * d₀ - c₀ * a₂) := by ring
      _ = (a₁ * d₁ - c₁ * a₂) + (1 - (a₁ * d₁ - c₁ * a₂)) * 1 := by rw [hdet₀]
      _ = 1 := by ring
  let M : SL(2, ZMod n) := ⟨Mmat, hdetM⟩
  refine ⟨M, Subtype.ext ?_⟩
  change slZModVecAct n M (canonicalGeneratingPair (n := n) u).1 = v.1
  have hcast_n : ∀ c : ZMod n, ((ZMod.cast c : ℤ) : ZMod n) = c := intCast_zmod_cast_self
  have hcast : ∀ c : ZMod n, ((ZMod.cast c : ℤ) : ZMod m) = ZMod.castHom hdvd (ZMod m) c :=
    fun c ↦ by rw [← map_intCast (ZMod.castHom hdvd (ZMod m)) (ZMod.cast c), hcast_n]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (ZMod.cast a₁ : ℤ) • (1 : ZMod n) + (ZMod.cast (c₁ + δ * c₀) : ℤ) • (0 : ZMod n) = a₁
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_zero, add_zero, hcast_n]
  · change (ZMod.cast a₁ : ℤ) • (0 : ZMod m) + (ZMod.cast (c₁ + δ * c₀) : ℤ) • u.1 = b₁
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_zero, zero_add, hcast, map_add, map_mul, hc₁, hδ,
      zero_mul, add_zero, mul_assoc, mul_comm b₁ u.1, ← mul_assoc, Units.inv_mul, one_mul]
  · change (ZMod.cast a₂ : ℤ) • (1 : ZMod n) + (ZMod.cast (d₁ + δ * d₀) : ℤ) • (0 : ZMod n) = a₂
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_zero, add_zero, hcast_n]
  · change (ZMod.cast a₂ : ℤ) • (0 : ZMod m) + (ZMod.cast (d₁ + δ * d₀) : ℤ) • u.1 = b₂
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_zero, zero_add, hcast, map_add, map_mul, hd₁, hδ,
      zero_mul, add_zero, mul_assoc, mul_comm b₂ u.1, ← mul_assoc, Units.inv_mul, one_mul]

/-- Orbit equivalence classifying `SL(2, ZMod n)`-orbits on `X_{n,m}` by `(ZMod m)ˣ`. -/
noncomputable def sl2_zmod_generatingPair_orbitEquiv {n m : ℕ} (hdvd : m ∣ n) :
    let _ := generatingPairMulAction hdvd
    MulAction.orbitRel.Quotient SL(2, ZMod n) (generatingPairSet n m) ≃ (ZMod m)ˣ :=
  let M := generatingPairMulAction hdvd
  { toFun := @Quotient.lift _ _ (@MulAction.orbitRel _ _ _ M) (pairDet hdvd) fun _ b hab ↦ by
      obtain ⟨g, rfl⟩ := hab
      exact pairDet_smul hdvd g b
    invFun := fun u ↦ @Quotient.mk _ (@MulAction.orbitRel _ _ _ M) (canonicalGeneratingPair u)
    left_inv := @Quotient.ind _ (@MulAction.orbitRel _ _ _ M) _ fun v ↦ by
      apply Quotient.sound
      obtain ⟨g, hg⟩ := exists_sl_smul_canonicalGeneratingPair hdvd v
      refine ⟨g⁻¹, ?_⟩
      change M.smul g⁻¹ v = canonicalGeneratingPair (pairDet hdvd v)
      conv_lhs => rw [← hg]
      change @HSMul.hSMul _ _ _ (@instHSMul _ _ M.toSMul) g⁻¹
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ M.toSMul) g
          (canonicalGeneratingPair (pairDet hdvd v))) = _
      rw [← M.mul_smul, inv_mul_cancel, M.one_smul]
    right_inv := fun u ↦ pairDet_canonicalGeneratingPair hdvd u }

/-- **Lemma 5.3 (`\label{SLnongen}`)**: for `0 < m` and `m ∣ n`, `SL_2(ℤ/nℤ)` acts on the set
`X_{n,m}` of generating pairs of `ℤ/nℤ ⊕ ℤ/mℤ` with `φ(m)` orbits. -/
theorem sl2_zmod_generatingPair_card_orbits {n m : ℕ} (hm : 0 < m) (hdvd : m ∣ n) :
    let _ := generatingPairMulAction hdvd
    Nat.card (MulAction.orbitRel.Quotient SL(2, ZMod n) (generatingPairSet n m)) = m.totient := by
  dsimp only; have : NeZero m := ⟨hm.ne'⟩
  rw [Nat.card_congr (sl2_zmod_generatingPair_orbitEquiv hdvd), Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

end SL2ZModOrbits

end Papers.arxiv_2106_03247
