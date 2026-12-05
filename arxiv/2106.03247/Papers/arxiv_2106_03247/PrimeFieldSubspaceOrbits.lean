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
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2106_03247.PrimeFieldOrbits

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finiteness

/-!
# Prime-Field Complement Invariant Dimension via Subspace Orbits

Section 5 (`\label{InvVect}`, proof of Theorem 5.6 `\label{Fpvs}`) of Shaul Zemel,
*Integral Bases and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `finrank_perpWeilRep_invariants_prime_field`: exact dimension of the `SL(2, ZMod p)`-invariant
  subspace of `(↑_J ℂ[J⊥/J])⊥` for maximal isotropic `H ≤ D` of cardinality `p^(d + 1)`,
  anisotropic quotient `H⊥/H` of cardinality `p^r`, and isotropic subgroup `J ≤ H` of cardinality
  `p`, computed by partitioning Equation (10) (`\label{dimwithO}`) by the `1`- and
  `2`-dimensional subspaces of `D/H⊥` not contained in `J⊥/H⊥`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-! ## `ZMod p`-Vector Space Structure and Subspace Invariance -/

section ZModSpaceHelpers

@[instance_reducible]
private noncomputable def zmodPrimeModule {G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hG : ∀ x : G, p • x = 0) : Module (ZMod p) G where
  smul c x := c.val • x
  one_smul x := by
    have : Fact p.Prime := ⟨hp⟩
    change (1 : ZMod p).val • x = x
    rw [ZMod.val_one p, one_nsmul]
  mul_smul c d x := by
    have : Fact p.Prime := ⟨hp⟩
    change (c * d).val • x = c.val • (d.val • x)
    rw [ZMod.val_mul, ← mul_nsmul]
    have hmod : (c.val * d.val) • x = (c.val * d.val % p) • x := by
      have hdiv := Nat.div_add_mod (c.val * d.val) p
      conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, hG, smul_zero, zero_add]
    rw [Nat.mul_comm d.val c.val]
    exact hmod.symm
  smul_zero _ := nsmul_zero _
  smul_add c x y := nsmul_add x y c.val
  add_smul c d x := by
    have : Fact p.Prime := ⟨hp⟩
    change (c + d).val • x = c.val • x + d.val • x
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : (c.val + d.val) • x = ((c.val + d.val) % p) • x := by
      have hdiv := Nat.div_add_mod (c.val + d.val) p
      conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, hG, smul_zero, zero_add]
    exact hmod.symm
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

private lemma slZModVecAct_eq_zmod_smul {V : Type*} [AddCommGroup V]
    {p : ℕ} (hp : p.Prime) (hV : ∀ x : V, p • x = 0) (M : SL(2, ZMod p)) (v : V × V) :
    let _ := zmodPrimeModule hp hV
    slZModVecAct p M v = (M 0 0 • v.1 + M 0 1 • v.2, M 1 0 • v.1 + M 1 1 • v.2) := by
  let _ := zmodPrimeModule hp hV
  have hsmul : ∀ (c : ZMod p) (x : V), (ZMod.cast c : ℤ) • x = c • x := fun c x ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [ZMod.cast_eq_val, natCast_zsmul]
    rfl
  rw [slZModVecAct_def, hsmul, hsmul, hsmul, hsmul]

private noncomputable def pairSpan {V : Type*} [AddCommGroup V]
    {p : ℕ} (hp : p.Prime) (hV : ∀ x : V, p • x = 0) (v : V × V) :
    @Submodule (ZMod p) V (inferInstance) (inferInstance) (zmodPrimeModule hp hV) :=
  let _ := zmodPrimeModule hp hV
  Submodule.span (ZMod p) ({v.1, v.2} : Set V)

private lemma pairSpan_slZModVecAct {V : Type*} [AddCommGroup V]
    {p : ℕ} (hp : p.Prime) (hV : ∀ x : V, p • x = 0) (M : SL(2, ZMod p)) (v : V × V) :
    pairSpan hp hV (slZModVecAct p M v) = pairSpan hp hV v := by
  let _ := zmodPrimeModule hp hV
  have hle : ∀ (N : SL(2, ZMod p)) (w : V × V),
      pairSpan hp hV (slZModVecAct p N w) ≤ pairSpan hp hV w := fun N w ↦ by
    dsimp only [pairSpan]
    rw [Submodule.span_le, slZModVecAct_eq_zmod_smul hp hV N w]
    rintro x (rfl | rfl)
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  refine le_antisymm (hle M v) ?_
  have hinv := hle M⁻¹ (slZModVecAct p M v)
  rwa [← slZModVecAct_mul hV, inv_mul_cancel, slZModVecAct_one hV] at hinv

private lemma quad_nsmul_eq_zero_of_all {D : FiniteQuadraticModule.{u}} {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (lam : D) : p • D.quadratic lam = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact hII rfl lam
  · have h2p : (2 : ℤ) • (p • D.quadratic lam) = 0 := by
      rw [two_zsmul, ← two_nsmul, smul_comm, ← QuadraticMap.polar_self, D.polar_eq_pairing,
        ← D.toFiniteBilinearModule.pairing_nsmul_left, hexp lam,
        FiniteBilinearModule.pairing_zero_left]
    have hp2 : (p : ℤ) • (p • D.quadratic lam) = 0 := by
      rw [natCast_zsmul, ← mul_nsmul, ← natCast_zsmul, Nat.cast_mul,
        ← D.quadratic.map_smul (p : ℤ) lam, natCast_zsmul, hexp lam, D.quadratic.map_zero]
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun h2p_dvd ↦ by
        rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd.mp h2p_dvd) with h1 | rfl
        · exact hp.ne_one h1
        · exact (by decide : ¬ Odd 2) hp_odd).symm
    obtain ⟨a, b, hab⟩ := hcop
    calc p • D.quadratic lam
        = (1 : ℤ) • (p • D.quadratic lam) := (one_zsmul _).symm
      _ = (a * 2 + b * (p : ℤ)) • (p • D.quadratic lam) := by rw [← hab]
      _ = a • ((2 : ℤ) • (p • D.quadratic lam)) + b • ((p : ℤ) • (p • D.quadratic lam)) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h2p, hp2, smul_zero, smul_zero, add_zero]

private noncomputable def fpTransvection (p : ℕ) (l : ZMod p) : SL(2, ZMod p) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => l | 1, 0 => 0 | 1, 1 => 1,
    by simp [Matrix.det_fin_two]⟩

private lemma fpTransvection_eq_map_T_zpow {p : ℕ} (hp : p.Prime) (l : ZMod p) :
    fpTransvection p l = (ModularGroup.T ^ (l.val : ℤ)).map (Int.castRingHom (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext i j
  have hcoe : ((ModularGroup.T ^ (l.val : ℤ)).map (Int.castRingHom (ZMod p))) i j =
      (((ModularGroup.T ^ (l.val : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ZMod p) :=
    rfl
  rw [hcoe, ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [fpTransvection]

private lemma slZMod_eq_fpTransvection {p : ℕ} (M : SL(2, ZMod p))
    (h00 : M 0 0 = 1) (h10 : M 1 0 = 0) :
    M = fpTransvection p (M 0 1) := by
  have h11 : M 1 1 = 1 := by
    have hdet := M.det_coe
    rw [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] at hdet
    exact hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fpTransvection, h00, h10, h11]

private lemma fpTransvection_inj (p : ℕ) : Function.Injective (fpTransvection p) := by
  intro l₁ l₂ h
  have h01 := congrArg (fun M : SL(2, ZMod p) ↦ M 0 1) h
  simpa [fpTransvection] using h01

end ZModSpaceHelpers

/-! ## Stabilizer Actions and Subspace Fiber Enumeration -/

section SubspaceOrbits

private lemma perpAct_fpTransvection_inl {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (hJ : Nat.card J = p) (hJH : J ≤ H)
    (qη : {q : D ⧸ HPerp D H // (Quotient.out q : D) ∉ HPerp D J})
    (qlam : {q : D ⧸ H // (Quotient.out q : D) ∈ HPerp D J})
    (hlam_perp : (Quotient.out qlam.1 : D) ∈ HPerp D H) (l : ZMod p) :
    let i : VecBHJPerpIdx D H J := Sum.inl (qη, qlam)
    perpAct hD hH_iso hp hexp hII hJ hJH (fpTransvection p l) i = i ∧
      perpCoeff hD hH_iso hp hexp hII hJ hJH (fpTransvection p l) i =
        expCircle ((l.val : ℤ) • D.quadratic (Quotient.out qlam.1)) := by
  intro i
  let η : D := Quotient.out qη.1
  let lam : D := Quotient.out qlam.1
  let hc := isotropicComplement hH_iso
  have hξ0 : ∀ γ ∈ H, (l.val : ℤ) • D.quadratic γ = D.toFiniteBilinearModule.pairing γ 0 :=
    fun γ hγ ↦ by
      rw [D.isIsotropic_def.mp hH_iso γ hγ, smul_zero, FiniteBilinearModule.pairing_zero_right]
  have hact : fpWeilRep D hD hp hexp hII (fpTransvection p l) (vecBHJPerpBasis hD hc hp hJ i) =
      expCircle ((l.val : ℤ) • D.quadratic lam) • vecBHJPerpBasis hD hc hp hJ i := by
    rw [fpTransvection_eq_map_T_zpow hp l,
      show ModularGroup.T ^ (l.val : ℤ) = toSL2Z (mpT ^ (l.val : ℤ)) by
        rw [map_zpow, toSL2Z_mpT],
      fpWeilRep_toSL2Z, vecBHJPerpBasis_def, vecBHJPerpRep_inl,
      vecBHJ_of_mem_perp hD hc hp hJ qlam.2,
      weilRep_mpT_zpow_vecH_of_xi hD H η lam hξ0, add_zero,
      vecH_eq_of_sub_mem_orthogonalComplement (η₁ := η + (l.val : ℤ) • lam) (η₂ := η)
        (by simpa only [add_sub_cancel_left] using (HPerp D H).zsmul_mem hlam_perp _)]
  have hne0 : expCircle ((l.val : ℤ) • D.quadratic lam) ≠ 0 := by
    intro h0
    have hn := TauCeti.norm_expCircle ((l.val : ℤ) • D.quadratic lam)
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact perpAct_eq_and_perpCoeff_eq_of_fpWeilRep hD hH_iso hp hexp hII hJ hJH
    (fpTransvection p l) i i _ hne0 hact

private lemma sum_fpTransvection_phase {D : FiniteQuadraticModule.{u}}
    {H : AddSubgroup D} (hH_max : Maximal D.IsIsotropic H) {p : ℕ}
    [NeZero p] (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (lam : D) (hlam : lam ∈ HPerp D H)
    [Decidable (lam ∈ H)] :
    (∑ l : ZMod p, expCircle ((l.val : ℤ) • D.quadratic lam)) =
      if lam ∈ H then (p : ℂ) else 0 := by
  classical
  have hq : p • D.quadratic lam = 0 := quad_nsmul_eq_zero_of_all hp hexp hII lam
  let χ : CharacterModule (ZMod p) :=
    { toFun := fun l ↦ l.val • D.quadratic lam
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [ZMod.val_add]
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        have hsum : (a.val + b.val) • D.quadratic lam = ((a.val + b.val) % p) • D.quadratic lam :=
          by
            conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, hq, smul_zero, zero_add]
        rw [← hsum, add_nsmul] }
  have hsum : (∑ l : ZMod p, expCircle ((l.val : ℤ) • D.quadratic lam)) =
      ∑ l : ZMod p, expCircle (χ l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change expCircle ((l.val : ℤ) • D.quadratic lam) = expCircle (l.val • D.quadratic lam)
    rw [natCast_zsmul]
  rw [hsum, CharacterModule.sum_expCircle χ, ZMod.card p]
  have haniso : (D.orthogonalQuotient H hH_max.prop).IsAnisotropic :=
    (isAnisotropic_orthogonalQuotient_iff_maximal hH_max.prop).mpr hH_max
  have hker : χ = 0 ↔ lam ∈ H := by
    constructor
    · intro h0
      have h1 : χ 1 = 0 := by rw [h0]; rfl
      have hqlam : D.quadratic lam = 0 := by
        have : Fact (1 < p) := ⟨hp.one_lt⟩
        change (1 : ZMod p).val • D.quadratic lam = 0 at h1
        rwa [ZMod.val_one p, one_nsmul] at h1
      have hmk0 : D.orthogonalQuotientMk H hH_max.prop ⟨lam, hlam⟩ = 0 :=
        haniso.eq_zero_of_quadratic_eq_zero
          ((D.orthogonalQuotient_quadratic_mk H hH_max.prop ⟨lam, hlam⟩).trans hqlam)
      exact (D.orthogonalQuotientMk_eq_zero_iff H hH_max.prop ⟨lam, hlam⟩).mp hmk0
    · intro hmem
      have hqlam : D.quadratic lam = 0 := D.isIsotropic_def.mp hH_max.prop lam hmem
      ext l
      change l.val • D.quadratic lam = 0
      rw [hqlam, smul_zero]
  exact if_congr hker rfl rfl

private noncomputable def jperpSubmodule {D : FiniteQuadraticModule.{u}} (H J : AddSubgroup D)
    {p : ℕ} (hp : p.Prime) (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0) :
    @Submodule (ZMod p) (D ⧸ HPerp D H) inferInstance inferInstance
      (zmodPrimeModule hp hexpQ) :=
  let _ := zmodPrimeModule hp hexpQ
  { toAddSubmonoid := ((HPerp D J).map (QuotientAddGroup.mk' (HPerp D H))).toAddSubmonoid
    smul_mem' := fun c _ hx ↦
      AddSubgroup.nsmul_mem ((HPerp D J).map (QuotientAddGroup.mk' (HPerp D H))) hx c.val }

private lemma mem_jperpSubmodule_iff {D : FiniteQuadraticModule.{u}} (H J : AddSubgroup D)
    {p : ℕ} (hp : p.Prime) (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0) (q : D ⧸ HPerp D H) :
    q ∈ jperpSubmodule H J hp hexpQ ↔ q ∈ (HPerp D J).map (QuotientAddGroup.mk' (HPerp D H)) :=
  Iff.rfl

private lemma finrank_quotPerp_and_jperp {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} {p : ℕ}
    (hp : p.Prime) (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0)
    {d : ℕ} (hHd : Nat.card H = p ^ (d + 1)) (hJ : Nat.card J = p) (hJH : J ≤ H) :
    let _ := zmodPrimeModule hp hexpQ
    have : Fact p.Prime := ⟨hp⟩
    Module.finrank (ZMod p) (D ⧸ HPerp D H) = d + 1 ∧
      Module.finrank (ZMod p) (jperpSubmodule H J hp hexpQ) = d := by
  let Q := D ⧸ HPerp D H
  let _ := zmodPrimeModule hp hexpQ
  let jperpQ := jperpSubmodule H J hp hexpQ
  have : Fact p.Prime := ⟨hp⟩
  cases nonempty_fintype Q
  cases nonempty_fintype jperpQ
  have hQ_card : Nat.card Q = p ^ (d + 1) := by
    have h1 := (HPerp D H).card_mul_index
    rw [AddSubgroup.index_eq_card] at h1
    have h2 := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      D.toFiniteBilinearModule hD H
    rw [mul_comm] at h2
    exact (Nat.mul_left_cancel Nat.card_pos (h1.trans (h2.symm))).trans hHd
  have hjperp_card : Nat.card jperpQ = p ^ d := by
    have hle : HPerp D H ≤ HPerp D J := D.toFiniteBilinearModule.orthogonalComplement_anti hJH
    let f : HPerp D J →+ Q := (QuotientAddGroup.mk' (HPerp D H)).comp (HPerp D J).subtype
    have hker : Nat.card f.ker = Nat.card (HPerp D H) := Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (QuotientAddGroup.eq_zero_iff x.1.1).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, (QuotientAddGroup.eq_zero_iff y.1).mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrange : f.range = (HPerp D J).map (QuotientAddGroup.mk' (HPerp D H)) := by
      ext q
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have hmul_f := AddSubgroup.card_ker_mul_card_range f
    have heq_sub : (jperpQ : Type u) = ↥((HPerp D J).map (QuotientAddGroup.mk' (HPerp D H))) := rfl
    rw [hker, hrange, ← heq_sub] at hmul_f
    have hHJ : Nat.card J * Nat.card (HPerp D J) = Nat.card H * Nat.card (HPerp D H) :=
      (FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
        D.toFiniteBilinearModule hD J).trans
        (FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
          D.toFiniteBilinearModule hD H).symm
    rw [hJ, hHd, pow_succ', mul_assoc] at hHJ
    have hJperp_card := Nat.mul_left_cancel hp.pos hHJ
    rw [hJperp_card, mul_comm (p ^ d)] at hmul_f
    exact Nat.mul_left_cancel Nat.card_pos hmul_f
  have hQ_fin : Module.finrank (ZMod p) Q = d + 1 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := Q)
    rw [ZMod.card, ← Nat.card_eq_fintype_card (α := Q), hQ_card] at hcard
    exact Nat.pow_right_injective hp.one_lt hcard.symm
  have hjperp_fin : Module.finrank (ZMod p) jperpQ = d := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := jperpQ)
    rw [ZMod.card, ← Nat.card_eq_fintype_card (α := jperpQ), hjperp_card] at hcard
    exact Nat.pow_right_injective hp.one_lt hcard.symm
  exact ⟨hQ_fin, hjperp_fin⟩

private lemma notMem_jperpQ_iff {D : FiniteQuadraticModule.{u}} (H J : AddSubgroup D)
    (hJH : J ≤ H) {p : ℕ} (hp : p.Prime) (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0)
    (q : D ⧸ HPerp D H) :
    q ∉ jperpSubmodule H J hp hexpQ ↔ (Quotient.out q : D) ∉ HPerp D J := by
  let _ := zmodPrimeModule hp hexpQ
  have hle : HPerp D H ≤ HPerp D J := D.toFiniteBilinearModule.orthogonalComplement_anti hJH
  rw [mem_jperpSubmodule_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hxJ, hxq⟩
    have hsub : Quotient.out q - x ∈ HPerp D H :=
      QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq q).trans hxq.symm)
    simpa only [sub_add_cancel] using (HPerp D J).add_mem (hle hsub) hxJ
  · intro hqJ
    exact ⟨Quotient.out q, hqJ, Quotient.out_eq q⟩

private lemma projHPerp_mem_jperpQ_iff {D : FiniteQuadraticModule.{u}} (H J : AddSubgroup D)
    (hH_le : H ≤ HPerp D H) (hJH : J ≤ H) {p : ℕ} (hp : p.Prime)
    (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0) (q : D ⧸ H) :
    projHPerp D H hH_le q ∈ jperpSubmodule H J hp hexpQ ↔
      (Quotient.out q : D) ∈ HPerp D J := by
  let _ := zmodPrimeModule hp hexpQ
  have hle : HPerp D H ≤ HPerp D J := D.toFiniteBilinearModule.orthogonalComplement_anti hJH
  have hproj : projHPerp D H hH_le q = QuotientAddGroup.mk (Quotient.out q) := by
    calc projHPerp D H hH_le q
        = projHPerp D H hH_le (QuotientAddGroup.mk (Quotient.out q)) :=
          congrArg _ (Quotient.out_eq q).symm
      _ = QuotientAddGroup.mk (Quotient.out q) := projHPerp_mk D H hH_le _
  rw [mem_jperpSubmodule_iff, hproj]
  refine ⟨?_, fun h ↦ ⟨Quotient.out q, h, rfl⟩⟩
  rintro ⟨x, hxJ, hxq⟩
  have hsub : Quotient.out q - x ∈ HPerp D H := QuotientAddGroup.eq_iff_sub_mem.mp hxq.symm
  simpa only [sub_add_cancel] using (HPerp D J).add_mem (hle hsub) hxJ

private lemma not_pairSpan_le_jperpQ {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D}
    (hH_le : H ≤ HPerp D H) (hJH : J ≤ H) {p : ℕ} (hp : p.Prime)
    (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0) (i : VecBHJPerpIdx D H J) :
    ¬ pairSpan hp hexpQ (pairQ hH_le i) ≤ jperpSubmodule H J hp hexpQ := by
  let _ := zmodPrimeModule hp hexpQ
  have hnot := notMem_jperpQ_iff H J hJH hp hexpQ
  rcases i with ⟨qη, qlam⟩ | ⟨qlam, qη⟩
  · intro hle
    exact (hnot qη.1).mpr qη.2 (hle (by
      rw [pairQ_inl]
      exact Submodule.subset_span (Or.inl rfl)))
  · intro hle
    exact (hnot qlam.1).mpr qlam.2 (hle (by
      rw [pairQ_inr]
      exact Submodule.subset_span (Or.inr rfl)))

private lemma finrank_pairSpan_eq_one_or_two {V : Type*} [AddCommGroup V] [Finite V]
    {p : ℕ} (hp : p.Prime) (hV : ∀ x : V, p • x = 0)
    {Jsub : @Submodule (ZMod p) V inferInstance inferInstance (zmodPrimeModule hp hV)}
    {v : V × V} (hnot : ¬ pairSpan hp hV v ≤ Jsub) :
    let _ := zmodPrimeModule hp hV
    have : Fact p.Prime := ⟨hp⟩
    Module.finrank (ZMod p) (pairSpan hp hV v) = 1 ∨
      Module.finrank (ZMod p) (pairSpan hp hV v) = 2 := by
  let _ := zmodPrimeModule hp hV
  have : Fact p.Prime := ⟨hp⟩
  have hspan_sup : pairSpan hp hV v = (ZMod p ∙ v.1) ⊔ (ZMod p ∙ v.2) := by
    dsimp only [pairSpan]
    rw [← Set.union_singleton, Set.union_comm, Submodule.span_union]
  have hsing : ∀ x : V, Module.finrank (ZMod p) (ZMod p ∙ x) ≤ 1 := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hx]
  have hle : Module.finrank (ZMod p) (pairSpan hp hV v) ≤ 2 := by
    rw [hspan_sup]
    have h1 := hsing v.1
    have h2 := hsing v.2
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ZMod p ∙ v.1) (ZMod p ∙ v.2)
    omega
  have hpos : 0 < Module.finrank (ZMod p) (pairSpan hp hV v) := by
    by_contra h0
    have hbot : pairSpan hp hV v = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    exact hnot (hbot ▸ bot_le)
  omega

private lemma exists_dim2_basis_of_not_le {Q : Type*} [AddCommGroup Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hQ : ∀ q : Q, p • q = 0) {d : ℕ}
    (hQ_fin : let _ := zmodPrimeModule hp hQ; have : Fact p.Prime := ⟨hp⟩
      Module.finrank (ZMod p) Q = d + 1)
    (jperpQ : @Submodule (ZMod p) Q inferInstance inferInstance (zmodPrimeModule hp hQ))
    (hjperp_fin : let _ := zmodPrimeModule hp hQ; have : Fact p.Prime := ⟨hp⟩
      Module.finrank (ZMod p) jperpQ = d)
    (S : @Submodule (ZMod p) Q inferInstance inferInstance (zmodPrimeModule hp hQ))
    (hS2 : let _ := zmodPrimeModule hp hQ; have : Fact p.Prime := ⟨hp⟩
      Module.finrank (ZMod p) S = 2)
    (hS_not : ¬ S ≤ jperpQ) :
    let _ := zmodPrimeModule hp hQ
    have : Fact p.Prime := ⟨hp⟩
    ∃ e w : Q, e ∈ S ∧ e ∉ jperpQ ∧ w ∈ S ∧ w ∈ jperpQ ∧ w ≠ 0 ∧
      LinearIndependent (ZMod p) ![e, w] ∧ Submodule.span (ZMod p) ({e, w} : Set Q) = S := by
  let _ := zmodPrimeModule hp hQ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, heS, heJ⟩ := IsConcreteLE.not_le_iff_exists.mp hS_not
  have hlt : jperpQ < S ⊔ jperpQ := lt_of_le_of_ne le_sup_right fun heq ↦
    heJ (heq ▸ le_sup_left (a := S) (b := jperpQ) heS)
  have hsup_lt : d < Module.finrank (ZMod p) ↥(S ⊔ jperpQ) := by
    rw [← hjperp_fin]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank (ZMod p) ↥(S ⊔ jperpQ) ≤ d + 1 := by
    rw [← hQ_fin]; exact Submodule.finrank_le _
  have hsup_eq : Module.finrank (ZMod p) ↥(S ⊔ jperpQ) = d + 1 := by omega
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S jperpQ
  rw [hS2, hjperp_fin, hsup_eq] at hdim
  have hinf_pos : 0 < Module.finrank (ZMod p) ↥(S ⊓ jperpQ) := by omega
  have hinf_ne : S ⊓ jperpQ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hwS, hwJ⟩ := Submodule.mem_inf.mp hw_mem
  have hli : LinearIndependent (ZMod p) ![e, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • e + c 1 • w = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hc
    have hc0 : c 0 = 0 := by
      by_contra hne0
      have he_eq : e = (-(c 0)⁻¹ * c 1) • w := by
        have h1 : c 0 • e = -(c 1 • w) := eq_neg_of_add_eq_zero_left hc'
        calc e = (c 0)⁻¹ • (c 0 • e) := by rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • w)) := by rw [h1]
          _ = (-(c 0)⁻¹ * c 1) • w := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
      exact heJ (he_eq ▸ jperpQ.smul_mem _ hwJ)
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hc'
      exact (smul_eq_zero.mp hc').resolve_right hw_ne
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  have hspan_le : Submodule.span (ZMod p) ({e, w} : Set Q) ≤ S :=
    Submodule.span_le.mpr (Set.pair_subset heS hwS)
  have hspan_fin : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({e, w} : Set Q)) = 2 := by
    rw [show ({e, w} : Set Q) = Set.range ![e, w] by ext x; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hspan_eq : Submodule.span (ZMod p) ({e, w} : Set Q) = S :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_fin.trans hS2.symm)
  exact ⟨e, w, heS, heJ, hwS, hwJ, hw_ne, hli, hspan_eq⟩

private lemma exists_dim1_gen_of_not_le {Q : Type*} [AddCommGroup Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hQ : ∀ q : Q, p • q = 0)
    (jperpQ : @Submodule (ZMod p) Q inferInstance inferInstance (zmodPrimeModule hp hQ))
    (S : @Submodule (ZMod p) Q inferInstance inferInstance (zmodPrimeModule hp hQ))
    (hS1 : let _ := zmodPrimeModule hp hQ; have : Fact p.Prime := ⟨hp⟩
      Module.finrank (ZMod p) S = 1)
    (hS_not : ¬ S ≤ jperpQ) :
    let _ := zmodPrimeModule hp hQ
    have : Fact p.Prime := ⟨hp⟩
    ∃ e : Q, e ∈ S ∧ e ∉ jperpQ ∧ e ≠ 0 ∧ ZMod p ∙ e = S := by
  let _ := zmodPrimeModule hp hQ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, heS, heJ⟩ := IsConcreteLE.not_le_iff_exists.mp hS_not
  have he0 : e ≠ 0 := fun h0 ↦ heJ (h0 ▸ jperpQ.zero_mem)
  have hspan_le : ZMod p ∙ e ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heS)
  have hspan_fin : Module.finrank (ZMod p) (ZMod p ∙ e) = 1 :=
    finrank_span_singleton he0
  exact ⟨e, heS, heJ, he0, Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_fin.trans hS1.symm)⟩

private lemma slZMod_map_dim2_canon {Q : Type*} [AddCommGroup Q]
    {p : ℕ} (hp : p.Prime) (hQ : ∀ q : Q, p • q = 0)
    {e w : Q} (hli : let _ := zmodPrimeModule hp hQ; have : Fact p.Prime := ⟨hp⟩
      LinearIndependent (ZMod p) ![e, w])
    {v : Q × Q} (hspan : let _ := zmodPrimeModule hp hQ
      pairSpan hp hQ v = Submodule.span (ZMod p) ({e, w} : Set Q)) :
    let _ := zmodPrimeModule hp hQ
    have : Fact p.Prime := ⟨hp⟩
    ∃ (M : SL(2, ZMod p)) (u : (ZMod p)ˣ), slZModVecAct p M v = (e, u.1 • w) := by
  let _ := zmodPrimeModule hp hQ
  have : Fact p.Prime := ⟨hp⟩
  have hv1 : v.1 ∈ Submodule.span (ZMod p) ({e, w} : Set Q) :=
    hspan ▸ Submodule.subset_span (Or.inl rfl)
  have hv2 : v.2 ∈ Submodule.span (ZMod p) ({e, w} : Set Q) :=
    hspan ▸ Submodule.subset_span (Or.inr rfl)
  have he : e ∈ pairSpan hp hQ v := hspan.symm ▸ Submodule.subset_span (Or.inl rfl)
  have hw : w ∈ pairSpan hp hQ v := hspan.symm ▸ Submodule.subset_span (Or.inr rfl)
  rw [Submodule.mem_span_pair] at hv1 hv2
  dsimp only [pairSpan] at he hw
  rw [Submodule.mem_span_pair] at he hw
  obtain ⟨a, b, hab⟩ := hv1
  obtain ⟨c, d', hcd⟩ := hv2
  obtain ⟨x₁, y₁, he_eq⟩ := he
  obtain ⟨x₂, y₂, hw_eq⟩ := hw
  have hli' := Fintype.linearIndependent_iff.mp hli
  have hcoeff : ∀ r₁ r₂ : ZMod p, r₁ • e + r₂ • w = 0 → r₁ = 0 ∧ r₂ = 0 := fun r₁ r₂ h ↦ by
    have h0 := hli' ![r₁, r₂] (by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using h)
    exact ⟨h0 0, h0 1⟩
  have hcombine : ∀ x y : ZMod p,
      x • v.1 + y • v.2 = (x * a + y * c) • e + (x * b + y * d') • w := fun x y ↦ by
    rw [← hab, ← hcd, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul]
  have he' : (x₁ * a + y₁ * c - 1) • e + (x₁ * b + y₁ * d') • w = 0 := by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, ← hcombine x₁ y₁, he_eq, sub_self]
  have hw' : (x₂ * a + y₂ * c) • e + (x₂ * b + y₂ * d' - 1) • w = 0 := by
    rw [sub_smul, one_smul, ← add_sub_assoc, ← hcombine x₂ y₂, hw_eq, sub_self]
  obtain ⟨hc11, hc12⟩ := hcoeff _ _ he'
  obtain ⟨hc21, hc22⟩ := hcoeff _ _ hw'
  have ha1 : x₁ * a + y₁ * c = 1 := sub_eq_zero.mp hc11
  have hb2 : x₂ * b + y₂ * d' = 1 := sub_eq_zero.mp hc22
  have hdet1 : (x₁ * y₂ - y₁ * x₂) * (a * d' - b * c) = 1 := by
    calc (x₁ * y₂ - y₁ * x₂) * (a * d' - b * c)
        = (x₁ * a + y₁ * c) * (x₂ * b + y₂ * d') - (x₁ * b + y₁ * d') * (x₂ * a + y₂ * c) := by
          ring
      _ = 1 * 1 - 0 * 0 := by rw [ha1, hc12, hc21, hb2]
      _ = 1 := by ring
  have hdet_ne : a * d' - b * c ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet1
    exact zero_ne_one hdet1
  let u : (ZMod p)ˣ := Units.mk0 (a * d' - b * c) hdet_ne
  let M : SL(2, ZMod p) :=
    ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => d' * u⁻¹.1 | 0, 1 => -b * u⁻¹.1 | 1, 0 => -c | 1, 1 => a,
      by
        rw [Matrix.det_fin_two]
        dsimp only [Matrix.of_apply]
        calc d' * u⁻¹.1 * a - -b * u⁻¹.1 * -c
            = (a * d' - b * c) * u⁻¹.1 := by ring
          _ = u.1 * u⁻¹.1 := rfl
          _ = 1 := u.mul_inv⟩
  refine ⟨M, u, ?_⟩
  rw [slZModVecAct_eq_zmod_smul hp hQ M v]
  refine Prod.ext ?_ ?_
  · change (d' * u⁻¹.1) • v.1 + (-b * u⁻¹.1) • v.2 = e
    rw [hcombine]
    have h1 : (d' * u⁻¹.1) * a + (-b * u⁻¹.1) * c = 1 := by
      calc (d' * u⁻¹.1) * a + (-b * u⁻¹.1) * c = (a * d' - b * c) * u⁻¹.1 := by ring
        _ = u.1 * u⁻¹.1 := rfl
        _ = 1 := u.mul_inv
    have h2 : (d' * u⁻¹.1) * b + (-b * u⁻¹.1) * d' = 0 := by ring
    rw [h1, h2, one_smul, zero_smul, add_zero]
  · change (-c) • v.1 + a • v.2 = u.1 • w
    rw [hcombine]
    have h1 : (-c) * a + a * c = 0 := by ring
    have h2 : (-c) * b + a * d' = u.1 := by
      change (-c) * b + a * d' = a * d' - b * c
      ring
    rw [h1, h2, zero_smul, zero_add]

private lemma slZMod_map_dim1_canon {Q : Type*} [AddCommGroup Q]
    {p : ℕ} (hp : p.Prime) (hQ : ∀ q : Q, p • q = 0)
    {e : Q} (he : e ≠ 0)
    {v : Q × Q} (hspan : let _ := zmodPrimeModule hp hQ
      pairSpan hp hQ v = ZMod p ∙ e) :
    let _ := zmodPrimeModule hp hQ
    ∃ M : SL(2, ZMod p), slZModVecAct p M v = (e, 0) := by
  let _ := zmodPrimeModule hp hQ
  have : Fact p.Prime := ⟨hp⟩
  have hv1 : v.1 ∈ ZMod p ∙ e := hspan ▸ Submodule.subset_span (Or.inl rfl)
  have hv2 : v.2 ∈ ZMod p ∙ e := hspan ▸ Submodule.subset_span (Or.inr rfl)
  have he_mem : e ∈ pairSpan hp hQ v :=
    hspan.symm ▸ Submodule.subset_span (rfl : e ∈ ({e} : Set Q))
  rw [Submodule.mem_span_singleton] at hv1 hv2
  dsimp only [pairSpan] at he_mem
  rw [Submodule.mem_span_pair] at he_mem
  obtain ⟨x, hx⟩ := hv1
  obtain ⟨y, hy⟩ := hv2
  obtain ⟨a, b, hab⟩ := he_mem
  have hcomb : (a * x + b * y - 1) • e = 0 := by
    rw [sub_smul, one_smul, add_smul, ← smul_smul, ← smul_smul, hx, hy, hab, sub_self]
  have hdet : a * x + b * y = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right he)
  let M : SL(2, ZMod p) :=
    ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => -y | 1, 1 => x,
      by
        rw [Matrix.det_fin_two]
        dsimp only [Matrix.of_apply]
        calc a * x - b * -y = a * x + b * y := by ring
          _ = 1 := hdet⟩
  refine ⟨M, ?_⟩
  rw [slZModVecAct_eq_zmod_smul hp hQ M v, ← hx, ← hy]
  refine Prod.ext ?_ ?_
  · change a • (x • e) + b • (y • e) = e
    rw [smul_smul, smul_smul, ← add_smul, hdet, one_smul]
  · change (-y) • (x • e) + x • (y • e) = 0
    rw [smul_smul, smul_smul, ← add_smul, neg_mul, mul_comm y x, neg_add_cancel, zero_smul]

private lemma card_ker_projHPerp {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH_iso : D.IsIsotropic H) :
    Nat.card (projHPerp D H (hH_iso.le_orthogonalComplement D)).ker =
      Nat.card (D.orthogonalQuotient H hH_iso) := by
  let hH_le := hH_iso.le_orthogonalComplement D
  have hsurj : Function.Surjective (projHPerp D H hH_le) := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk x, projHPerp_mk D H hH_le x⟩
  have hker := AddSubgroup.card_ker_mul_card_range (projHPerp D H hH_le)
  rw [AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top] at hker
  have hQ_card : Nat.card (D ⧸ HPerp D H) = Nat.card H := by
    have h1 := (HPerp D H).card_mul_index
    rw [AddSubgroup.index_eq_card] at h1
    have h2 := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      D.toFiniteBilinearModule hD H
    rw [mul_comm] at h2
    exact Nat.mul_left_cancel Nat.card_pos (h1.trans h2.symm)
  have hH_card : Nat.card H * Nat.card (D ⧸ H) = Nat.card D := by
    simpa only [AddSubgroup.index_eq_card] using H.card_mul_index
  have hA_card := FiniteQuadraticModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq
    D hD hH_iso
  apply Nat.mul_right_cancel (Nat.pow_pos (Nat.card_pos (α := H)))
  calc Nat.card (projHPerp D H hH_le).ker * Nat.card H ^ 2
      = (Nat.card (projHPerp D H hH_le).ker * Nat.card (D ⧸ HPerp D H)) * Nat.card H := by
        rw [hQ_card, pow_two]; ring
    _ = Nat.card (D ⧸ H) * Nat.card H := by rw [hker]
    _ = Nat.card D := by rw [mul_comm, hH_card]
    _ = Nat.card (D.orthogonalQuotient H hH_iso) * Nat.card H ^ 2 := hA_card.symm

private lemma eq_inl_of_pairQ_snd_mem {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D}
    (hH_le : H ≤ HPerp D H) (hJH : J ≤ H) {p : ℕ} (hp : p.Prime)
    (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0)
    {i : VecBHJPerpIdx D H J} {e v : D ⧸ HPerp D H}
    (hv : let _ := zmodPrimeModule hp hexpQ; v ∈ jperpSubmodule H J hp hexpQ)
    (hpq : pairQ hH_le i = (e, v)) :
    ∃ (qη : {q : D ⧸ HPerp D H // (Quotient.out q : D) ∉ HPerp D J})
      (qlam : {q : D ⧸ H // (Quotient.out q : D) ∈ HPerp D J}),
      i = Sum.inl (qη, qlam) ∧ qη.1 = e ∧ projHPerp D H hH_le qlam.1 = v := by
  rcases i with ⟨qη, qlam⟩ | ⟨qlam, qη⟩
  · rw [pairQ_inl] at hpq
    exact ⟨qη, qlam, rfl, congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩
  · rw [pairQ_inr] at hpq
    exfalso
    have hqlam : qlam.1 = v := congrArg Prod.snd hpq
    exact (notMem_jperpQ_iff H J hJH hp hexpQ qlam.1).mpr qlam.2 (hqlam ▸ hv)

private lemma dim2_canon_unique_and_stab {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H)
    {hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0}
    {e w : D ⧸ HPerp D H}
    (hli : let _ := zmodPrimeModule hp hexpQ; have : Fact p.Prime := ⟨hp⟩
      LinearIndependent (ZMod p) ![e, w])
    {i₁ i₂ : VecBHJPerpIdx D H J} {u₁ u₂ : (ZMod p)ˣ}
    (hp1 : pairQ (hH_iso.le_orthogonalComplement D) i₁ = (e, by
      let _ := zmodPrimeModule hp hexpQ; exact u₁.1 • w))
    (hp2 : pairQ (hH_iso.le_orthogonalComplement D) i₂ = (e, by
      let _ := zmodPrimeModule hp hexpQ; exact u₂.1 • w))
    {M : SL(2, ZMod p)} (hM : perpAct hD hH_iso hp hexp hII hJ hJH M i₁ = i₂) :
    M = 1 ∧ i₁ = i₂ := by
  let _ := zmodPrimeModule hp hexpQ
  have : Fact p.Prime := ⟨hp⟩
  have hact : slZModVecAct p M (e, u₁.1 • w) = (e, u₂.1 • w) := by
    calc slZModVecAct p M (e, u₁.1 • w)
        = slZModVecAct p M (pairQ _ i₁) := by rw [hp1]
      _ = pairQ _ (perpAct hD hH_iso hp hexp hII hJ hJH M i₁) :=
          (pairQ_smul hD hH_iso hp hexp hII hJ hJH M i₁).symm
      _ = pairQ _ i₂ := by rw [hM]
      _ = (e, u₂.1 • w) := hp2
  rw [slZModVecAct_eq_zmod_smul hp hexpQ] at hact
  dsimp only at hact
  have hli' := Fintype.linearIndependent_iff.mp hli
  have h1 : (M 0 0 - 1) • e + (M 0 1 * u₁.1) • w = 0 := by
    have hf := congrArg Prod.fst hact
    dsimp only at hf
    rw [sub_smul, one_smul, ← smul_smul, sub_add_eq_add_sub, hf, sub_self]
  have h2 : (M 1 0) • e + (M 1 1 * u₁.1 - u₂.1) • w = 0 := by
    have hs := congrArg Prod.snd hact
    dsimp only at hs
    rw [sub_smul, ← smul_smul, ← add_sub_assoc, hs, sub_self]
  have hc1 := hli' ![M 0 0 - 1, M 0 1 * u₁.1] (by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h1)
  have hc2 := hli' ![M 1 0, M 1 1 * u₁.1 - u₂.1] (by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h2)
  have h00 : M 0 0 = 1 := sub_eq_zero.mp (hc1 0)
  have h01 : M 0 1 = 0 := (mul_eq_zero.mp (hc1 1)).resolve_right u₁.ne_zero
  have h10 : M 1 0 = 0 := hc2 0
  have h11 : M 1 1 = 1 := by
    have hdet := M.det_coe
    rwa [Matrix.det_fin_two, h00, h01, h10, one_mul, zero_mul, sub_zero] at hdet
  have hMeq : M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  refine ⟨hMeq, ?_⟩
  rw [← hM, hMeq, perpAct_one]

private lemma dim1_canon_unique_and_stab {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H)
    (hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0)
    {e : D ⧸ HPerp D H}
    (he0 : e ≠ 0) {i₁ i₂ : VecBHJPerpIdx D H J}
    (hp1 : pairQ (hH_iso.le_orthogonalComplement D) i₁ = (e, 0))
    {M : SL(2, ZMod p)} (hM : perpAct hD hH_iso hp hexp hII hJ hJH M i₁ = i₂)
    (hp2 : pairQ (hH_iso.le_orthogonalComplement D) i₂ = (e, 0)) :
    M = fpTransvection p (M 0 1) ∧ i₁ = i₂ := by
  let _ := zmodPrimeModule hp hexpQ
  have : Fact p.Prime := ⟨hp⟩
  have hact : slZModVecAct p M (e, (0 : D ⧸ HPerp D H)) = (e, 0) := by
    calc slZModVecAct p M (e, 0)
        = slZModVecAct p M (pairQ _ i₁) := by rw [hp1]
      _ = pairQ _ (perpAct hD hH_iso hp hexp hII hJ hJH M i₁) :=
          (pairQ_smul hD hH_iso hp hexp hII hJ hJH M i₁).symm
      _ = pairQ _ i₂ := by rw [hM]
      _ = (e, 0) := hp2
  rw [slZModVecAct_eq_zmod_smul hp hexpQ] at hact
  have h00 : M 0 0 = 1 := by
    have hf := congrArg Prod.fst hact
    dsimp only at hf
    rw [smul_zero, add_zero] at hf
    have hsub : (M 0 0 - 1) • e = 0 := by rw [sub_smul, one_smul, hf, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he0)
  have h10 : M 1 0 = 0 := by
    have hs := congrArg Prod.snd hact
    dsimp only at hs
    rw [smul_zero, add_zero] at hs
    exact (smul_eq_zero.mp hs).resolve_right he0
  have hMeq : M = fpTransvection p (M 0 1) := slZMod_eq_fpTransvection M h00 h10
  obtain ⟨qη, qlam, rfl, _, hqlam0⟩ := eq_inl_of_pairQ_snd_mem
    (hH_iso.le_orthogonalComplement D) hJH hp hexpQ (jperpSubmodule H J hp hexpQ).zero_mem hp1
  have hlam_perp : (Quotient.out qlam.1 : D) ∈ HPerp D H := by
    have hmk : (QuotientAddGroup.mk (Quotient.out qlam.1) : D ⧸ HPerp D H) = 0 := by
      calc (QuotientAddGroup.mk (Quotient.out qlam.1) : D ⧸ HPerp D H)
          = projHPerp D H (hH_iso.le_orthogonalComplement D)
              (QuotientAddGroup.mk (Quotient.out qlam.1)) := rfl
        _ = projHPerp D H (hH_iso.le_orthogonalComplement D) qlam.1 :=
              congrArg (projHPerp D H (hH_iso.le_orthogonalComplement D)) (Quotient.out_eq qlam.1)
        _ = 0 := hqlam0
    exact (QuotientAddGroup.eq_zero_iff _).mp hmk
  have hfix := (perpAct_fpTransvection_inl hD hH_iso hp hexp hII hJ hJH qη qlam hlam_perp
    (M 0 1)).1
  refine ⟨hMeq, ?_⟩
  rw [← hM, hMeq, hfix]

/-- Main Section 5 complement-orbit formula: for maximal isotropic `H ≤ D` of cardinality
`p^(d + 1)`, anisotropic quotient `H⊥/H` of cardinality `p^r`, and isotropic subgroup `J ≤ H`
of cardinality `p`,
`dim [(↑_J ℂ[J⊥/J])⊥]^{inv} = p^r (p - 1) (binom(d+1, 2)_p - binom(d, 2)_p) +`
`(binom(d+1, 1)_p - binom(d, 1)_p)`. -/
theorem finrank_perpWeilRep_invariants_prime_field {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_max : Maximal D.IsIsotropic H)
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) {d r : ℕ} (hHd : Nat.card H = p ^ (d + 1))
    (hAr : Nat.card (D.orthogonalQuotient H hH_max.prop) = p ^ r) (hJ : Nat.card J = p)
    (hJH : J ≤ H) :
    Module.finrank ℂ (perpWeilRep D hD hH_max.prop hp hexp hII hJ hJH).invariants =
      p ^ r * (p - 1) * (qBinom p (d + 1) 2 - qBinom p d 2) +
        (qBinom p (d + 1) 1 - qBinom p d 1) := by
  classical
  let hH_iso := hH_max.prop
  let hH_le : H ≤ HPerp D H := hH_iso.le_orthogonalComplement D
  let Q := D ⧸ HPerp D H
  have hexpQ : ∀ q : Q, p • q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, hexp x, QuotientAddGroup.mk_zero]
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let _ := zmodPrimeModule hp hexpQ
  let jperpQ := jperpSubmodule H J hp hexpQ
  let _ := perpMulAction hD hH_iso hp hexp hII hJ hJH
  let G := SL(2, ZMod p)
  let X := VecBHJPerpIdx D H J
  let Ω := MulAction.orbitRel.Quotient G X
  cases nonempty_fintype Q
  cases nonempty_fintype G
  cases nonempty_fintype X
  cases nonempty_fintype Ω
  cases nonempty_fintype (projHPerp D H hH_le).ker
  obtain ⟨hQ_fin, hjperp_fin⟩ := finrank_quotPerp_and_jperp hD hp hexpQ hHd hJ hJH
  let orbitSubspace : Ω → Submodule (ZMod p) Q :=
    Quotient.lift (fun i : X ↦ pairSpan hp hexpQ (pairQ hH_le i)) fun i j hij ↦ by
      obtain ⟨M, rfl⟩ := hij
      change pairSpan hp hexpQ (pairQ hH_le (perpAct hD hH_iso hp hexp hII hJ hJH M j)) =
        pairSpan hp hexpQ (pairQ hH_le j)
      rw [pairQ_smul, pairSpan_slZModVecAct]
  have horb_not : ∀ o : Ω, ¬ orbitSubspace o ≤ jperpQ := fun o ↦
    Quotient.inductionOn o fun i ↦ not_pairSpan_le_jperpQ hH_le hJH hp hexpQ i
  have horb_dim : ∀ o : Ω, Module.finrank (ZMod p) (orbitSubspace o) = 1 ∨
      Module.finrank (ZMod p) (orbitSubspace o) = 2 := fun o ↦
    Quotient.inductionOn o fun i ↦
      finrank_pairSpan_eq_one_or_two hp hexpQ (not_pairSpan_le_jperpQ hH_le hJH hp hexpQ i)
  let dim2Spec (S : Submodule (ZMod p) Q) (h2 : Module.finrank (ZMod p) S = 2)
      (hnot : ¬ S ≤ jperpQ) :=
    exists_dim2_basis_of_not_le hp hexpQ hQ_fin jperpQ hjperp_fin S h2 hnot
  let e2 (S : Submodule (ZMod p) Q) (h2 : Module.finrank (ZMod p) S = 2)
      (hnot : ¬ S ≤ jperpQ) : Q := (dim2Spec S h2 hnot).choose
  let w2 (S : Submodule (ZMod p) Q) (h2 : Module.finrank (ZMod p) S = 2)
      (hnot : ¬ S ≤ jperpQ) : Q := (dim2Spec S h2 hnot).choose_spec.choose
  let dim1Spec (S : Submodule (ZMod p) Q) (h1 : Module.finrank (ZMod p) S = 1)
      (hnot : ¬ S ≤ jperpQ) :=
    exists_dim1_gen_of_not_le hp hexpQ jperpQ S h1 hnot
  let e1 (S : Submodule (ZMod p) Q) (h1 : Module.finrank (ZMod p) S = 1)
      (hnot : ¬ S ≤ jperpQ) : Q := (dim1Spec S h1 hnot).choose
  have hexists_dim2 : ∀ (o : Ω) (h2 : Module.finrank (ZMod p) (orbitSubspace o) = 2),
      ∃ i : X, Quotient.mk (MulAction.orbitRel G X) i = o ∧ ∃ u : (ZMod p)ˣ,
        pairQ hH_le i = (e2 (orbitSubspace o) h2 (horb_not o),
          u.1 • w2 (orbitSubspace o) h2 (horb_not o)) := by
    intro o h2
    have hsp := (dim2Spec (orbitSubspace o) h2 (horb_not o)).choose_spec.choose_spec
    have hli := hsp.2.2.2.2.2.1
    have hspan_S := hsp.2.2.2.2.2.2
    let i₀ : X := Quotient.out o
    have hi₀ : Quotient.mk (MulAction.orbitRel G X) i₀ = o := Quotient.out_eq o
    have hspan0 : pairSpan hp hexpQ (pairQ hH_le i₀) =
        Submodule.span (ZMod p) ({e2 _ h2 (horb_not o), w2 _ h2 (horb_not o)} : Set Q) := by
      rw [hspan_S]; exact congrArg orbitSubspace hi₀
    obtain ⟨M, u, hM⟩ := slZMod_map_dim2_canon hp hexpQ hli hspan0
    refine ⟨perpAct hD hH_iso hp hexp hII hJ hJH M i₀, ?_, u, ?_⟩
    · exact (Quotient.sound (s := MulAction.orbitRel G X) ⟨M, rfl⟩).trans hi₀
    · rw [pairQ_smul, hM]
  have hexists_dim1 : ∀ (o : Ω) (h1 : Module.finrank (ZMod p) (orbitSubspace o) = 1),
      ∃ i : X, Quotient.mk (MulAction.orbitRel G X) i = o ∧
        pairQ hH_le i = (e1 (orbitSubspace o) h1 (horb_not o), 0) := by
    intro o h1
    have hsp := (dim1Spec (orbitSubspace o) h1 (horb_not o)).choose_spec
    have he0 := hsp.2.2.1
    have hspan_S := hsp.2.2.2
    let i₀ : X := Quotient.out o
    have hi₀ : Quotient.mk (MulAction.orbitRel G X) i₀ = o := Quotient.out_eq o
    have hspan0 : pairSpan hp hexpQ (pairQ hH_le i₀) =
        ZMod p ∙ e1 (orbitSubspace o) h1 (horb_not o) := by
      rw [hspan_S]; exact congrArg orbitSubspace hi₀
    obtain ⟨M, hM⟩ := slZMod_map_dim1_canon hp hexpQ he0 hspan0
    refine ⟨perpAct hD hH_iso hp hexp hII hJ hJH M i₀, ?_, ?_⟩
    · exact (Quotient.sound (s := MulAction.orbitRel G X) ⟨M, rfl⟩).trans hi₀
    · rw [pairQ_smul, hM]
  let rep (o : Ω) : X :=
    if h2 : Module.finrank (ZMod p) (orbitSubspace o) = 2 then
      (hexists_dim2 o h2).choose
    else
      (hexists_dim1 o ((horb_dim o).resolve_right h2)).choose
  have hrep : ∀ o, Quotient.mk (MulAction.orbitRel G X) (rep o) = o := fun o ↦ by
    dsimp only [rep]
    split_ifs with h2
    · exact (hexists_dim2 o h2).choose_spec.1
    · exact (hexists_dim1 o ((horb_dim o).resolve_right h2)).choose_spec.1
  have hrep2 : ∀ (o : Ω) (h2 : Module.finrank (ZMod p) (orbitSubspace o) = 2),
      ∃ u : (ZMod p)ˣ, pairQ hH_le (rep o) =
        (e2 (orbitSubspace o) h2 (horb_not o), u.1 • w2 (orbitSubspace o) h2 (horb_not o)) := by
    intro o h2
    dsimp only [rep]
    split_ifs
    exact (hexists_dim2 o h2).choose_spec.2
  have hrep1 : ∀ (o : Ω) (h1 : Module.finrank (ZMod p) (orbitSubspace o) = 1),
      pairQ hH_le (rep o) = (e1 (orbitSubspace o) h1 (horb_not o), 0) := by
    intro o h1
    dsimp only [rep]
    split_ifs with hne2
    · exact absurd hne2 (by omega)
    · refine (hexists_dim1 o ((horb_dim o).resolve_right hne2)).choose_spec.2.trans ?_
      exact Prod.ext
        (congrArg (fun p ↦ e1 (orbitSubspace o) p (horb_not o))
          (Subsingleton.elim ((horb_dim o).resolve_right hne2) h1))
        rfl
  let contrib (o : Ω) : ℂ :=
    (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ *
      ∑ᶠ M : MulAction.stabilizer G (rep o), perpCoeff hD hH_iso hp hexp hII hJ hJH M.1 (rep o)
  have heq10 : (Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants : ℂ) =
      ∑ o : Ω, contrib o := by
    rw [finrank_perpWeilRep_invariants_eq_sum_orbits hD hH_iso hp hexp hII hJ hJH rep hrep,
      finsum_eq_sum_of_fintype]
  have hS2_eval : ∀ S : Submodule (ZMod p) Q,
      ∀ h2 : Module.finrank (ZMod p) S = 2, ∀ hnot : ¬ S ≤ jperpQ,
      (∑ o ∈ Finset.univ.filter fun o : Ω ↦ orbitSubspace o = S, contrib o) =
        ((p ^ r * (p - 1) : ℕ) : ℂ) := by
    intro S h2 hnot
    let hsp := (dim2Spec S h2 hnot).choose_spec.choose_spec
    let e := e2 S h2 hnot
    let w := w2 S h2 hnot
    have he2_congr : ∀ S' h2' hnot', S' = S → e2 S' h2' hnot' = e := fun S' h2' hnot' hEq ↦ by
      cases hEq; rfl
    have hw2_congr : ∀ S' h2' hnot', S' = S → w2 S' h2' hnot' = w := fun S' h2' hnot' hEq ↦ by
      cases hEq; rfl
    have he_not : e ∉ jperpQ := hsp.2.1
    have hw_mem : w ∈ jperpQ := hsp.2.2.2.1
    have hw_ne : w ≠ 0 := hsp.2.2.2.2.1
    have hli : LinearIndependent (ZMod p) ![e, w] := hsp.2.2.2.2.2.1
    have hspan_S : Submodule.span (ZMod p) ({e, w} : Set Q) = S := hsp.2.2.2.2.2.2
    have he_not_perp : (Quotient.out e : D) ∉ HPerp D J :=
      (notMem_jperpQ_iff H J hJH hp hexpQ e).mp he_not
    obtain ⟨xW, hxW⟩ := QuotientAddGroup.mk_surjective w
    let qW : D ⧸ H := QuotientAddGroup.mk xW
    have hqW : projHPerp D H hH_le qW = w := by
      dsimp only [qW]; rw [projHPerp_mk, hxW]
    let mkIdx2 : (ZMod p)ˣ × (projHPerp D H hH_le).ker → X := fun ⟨u, k⟩ ↦
      Sum.inl (⟨e, he_not_perp⟩, ⟨u.1.val • qW + k.1,
        (projHPerp_mem_jperpQ_iff H J hH_le hJH hp hexpQ (u.1.val • qW + k.1)).mp (by
          have hpk : projHPerp D H hH_le (u.1.val • qW + k.1) = u.1 • w := by
            rw [map_add, map_nsmul, hqW, AddMonoidHom.mem_ker.mp k.2, add_zero]
            rfl
          rw [hpk]
          exact jperpQ.smul_mem u.1 hw_mem)⟩)
    have hmkIdx2_pair : ∀ p0, pairQ hH_le (mkIdx2 p0) = (e, p0.1.1 • w) := by
      rintro ⟨u, k⟩
      dsimp only [mkIdx2]
      rw [pairQ_inl]
      refine Prod.ext rfl ?_
      rw [map_add, map_nsmul, hqW, AddMonoidHom.mem_ker.mp k.2, add_zero]
      rfl
    have hmkIdx2_sub : ∀ p0, orbitSubspace (Quotient.mk (MulAction.orbitRel G X) (mkIdx2 p0)) =
        S := by
      intro p0
      change pairSpan hp hexpQ (pairQ hH_le (mkIdx2 p0)) = S
      rw [hmkIdx2_pair p0, ← hspan_S]
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact Submodule.subset_span (Or.inl rfl)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
      · refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact Submodule.subset_span (Or.inl rfl)
        · have hw_eq : w = p0.1⁻¹.1 • (p0.1.1 • w) := by
            rw [smul_smul, p0.1.inv_mul, one_smul]
          have hw_mem_span :
              p0.1⁻¹.1 • (p0.1.1 • w) ∈ Submodule.span (ZMod p) ({e, p0.1.1 • w} : Set Q) :=
            Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
          rwa [← hw_eq] at hw_mem_span
    let f2 : (ZMod p)ˣ × (projHPerp D H hH_le).ker → {o : Ω // orbitSubspace o = S} :=
      fun p0 ↦ ⟨Quotient.mk (MulAction.orbitRel G X) (mkIdx2 p0), hmkIdx2_sub p0⟩
    have hf2_bij : Function.Bijective f2 := by
      refine ⟨?_, ?_⟩
      · rintro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ heq
        have hrel : MulAction.orbitRel G X (mkIdx2 (u₁, k₁)) (mkIdx2 (u₂, k₂)) :=
          Quotient.exact (congrArg Subtype.val heq)
        obtain ⟨M, hM⟩ := hrel
        have hM' : perpAct hD hH_iso hp hexp hII hJ hJH M (mkIdx2 (u₂, k₂)) = mkIdx2 (u₁, k₁) :=
          hM
        have hact_eq := (dim2_canon_unique_and_stab hD hH_iso hp hexp hII hJ hJH hli
          (hmkIdx2_pair (u₂, k₂)) (hmkIdx2_pair (u₁, k₁)) hM').2.symm
        have hqlam_eq : u₁.1.val • qW + k₁.1 = u₂.1.val • qW + k₂.1 := by
          have h1 := congrArg (fun x : X ↦ match x with
            | Sum.inl (_, ql) => ql.1 | Sum.inr _ => 0) hact_eq
          exact h1
        have hu_smul : u₁.1 • w = u₂.1 • w := by
          have h1 := congrArg (projHPerp D H hH_le) hqlam_eq
          rw [map_add, map_nsmul, hqW, AddMonoidHom.mem_ker.mp k₁.2, add_zero,
            map_add, map_nsmul, hqW, AddMonoidHom.mem_ker.mp k₂.2, add_zero] at h1
          exact h1
        have hu : u₁ = u₂ := Units.ext <| by
          have hsub : (u₁.1 - u₂.1) • w = 0 := by rw [sub_smul, hu_smul, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)
        subst hu
        have hk : k₁ = k₂ := Subtype.ext (add_left_cancel hqlam_eq)
        exact Prod.ext rfl hk
      · rintro ⟨o, ho⟩
        have ho2 : Module.finrank (ZMod p) (orbitSubspace o) = 2 := by rw [ho, h2]
        obtain ⟨u, hpo⟩ := hrep2 o ho2
        have hp_rw : pairQ hH_le (rep o) = (e, u.1 • w) := by
          rw [hpo, he2_congr _ ho2 (horb_not o) ho, hw2_congr _ ho2 (horb_not o) ho]
        obtain ⟨qη, qlam, hrep_eq, hqη_eq, hqlam_eq⟩ := eq_inl_of_pairQ_snd_mem hH_le hJH hp
          hexpQ (jperpQ.smul_mem u.1 hw_mem) hp_rw
        have hk_mem : qlam.1 - u.1.val • qW ∈ (projHPerp D H hH_le).ker := by
          rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hqW, hqlam_eq]
          change u.1 • w - u.1 • w = 0
          rw [sub_self]
        refine ⟨(u, ⟨qlam.1 - u.1.val • qW, hk_mem⟩), Subtype.ext ?_⟩
        change Quotient.mk (MulAction.orbitRel G X) (mkIdx2 (u, ⟨qlam.1 - u.1.val • qW, hk_mem⟩)) =
          o
        have hmk_eq : mkIdx2 (u, ⟨qlam.1 - u.1.val • qW, hk_mem⟩) = rep o := by
          rw [hrep_eq]
          dsimp only [mkIdx2]
          congr 1
          refine Prod.ext (Subtype.ext hqη_eq.symm) (Subtype.ext ?_)
          change u.1.val • qW + (qlam.1 - u.1.val • qW) = qlam.1
          abel
        rw [hmk_eq, hrep]
    have hconst1 : ∀ o ∈ Finset.univ.filter (fun o : Ω ↦ orbitSubspace o = S), contrib o = 1 := by
      intro o ho
      have ho' : orbitSubspace o = S := (Finset.mem_filter.mp ho).2
      have ho2 : Module.finrank (ZMod p) (orbitSubspace o) = 2 := by rw [ho', h2]
      obtain ⟨u, hpo⟩ := hrep2 o ho2
      have hp_rw : pairQ hH_le (rep o) = (e, u.1 • w) := by
        rw [hpo, he2_congr _ ho2 (horb_not o) ho', hw2_congr _ ho2 (horb_not o) ho']
      have hstab_bot : MulAction.stabilizer G (rep o) = ⊥ := by
        rw [eq_bot_iff]
        intro M hM
        rw [Subgroup.mem_bot]
        exact (dim2_canon_unique_and_stab hD hH_iso hp hexp hII hJ hJH hli hp_rw hp_rw hM).1
      have : Unique (MulAction.stabilizer G (rep o)) :=
        ⟨⟨1⟩, fun M ↦ Subtype.ext (Subgroup.mem_bot.mp (hstab_bot ▸ M.2))⟩
      dsimp only [contrib]
      rw [Nat.card_unique, Nat.cast_one, inv_one, one_mul, finsum_eq_sum_of_fintype,
        Finset.sum_eq_single (1 : MulAction.stabilizer G (rep o))
          (fun M _ hM1 ↦
            absurd (Subtype.ext (Subgroup.mem_bot.mp (hstab_bot ▸ M.2))) hM1)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact perpCoeff_one hD hH_iso hp hexp hII hJ hJH (rep o)
    rw [Finset.sum_congr rfl hconst1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_filt : (Finset.univ.filter fun o : Ω ↦ orbitSubspace o = S).card =
        Fintype.card {o : Ω // orbitSubspace o = S} := (Fintype.card_subtype _).symm
    rw [hcard_filt, ← Fintype.card_of_bijective hf2_bij, Fintype.card_prod,
      ZMod.card_units_eq_totient, Nat.totient_prime hp, ← Nat.card_eq_fintype_card,
      card_ker_projHPerp hD hH_iso, hAr, mul_comm]
  have hS1_eval : ∀ S : Submodule (ZMod p) Q,
      ∀ h1 : Module.finrank (ZMod p) S = 1, ∀ hnot : ¬ S ≤ jperpQ,
      (∑ o ∈ Finset.univ.filter fun o : Ω ↦ orbitSubspace o = S, contrib o) = 1 := by
    intro S h1 hnot
    let hsp := (dim1Spec S h1 hnot).choose_spec
    let e := e1 S h1 hnot
    have he1_congr : ∀ S' h1' hnot', S' = S → e1 S' h1' hnot' = e := fun S' h1' hnot' hEq ↦ by
      cases hEq; rfl
    have he_not : e ∉ jperpQ := hsp.2.1
    have he_ne : e ≠ 0 := hsp.2.2.1
    have hspan_S : ZMod p ∙ e = S := hsp.2.2.2
    have he_not_perp : (Quotient.out e : D) ∉ HPerp D J :=
      (notMem_jperpQ_iff H J hJH hp hexpQ e).mp he_not
    let mkIdx1 : (projHPerp D H hH_le).ker → X := fun k ↦
      Sum.inl (⟨e, he_not_perp⟩, ⟨k.1, (projHPerp_mem_jperpQ_iff H J hH_le hJH hp hexpQ k.1).mp
        (by rw [AddMonoidHom.mem_ker.mp k.2]; exact jperpQ.zero_mem)⟩)
    have hmkIdx1_pair : ∀ k, pairQ hH_le (mkIdx1 k) = (e, 0) := fun k ↦ by
      dsimp only [mkIdx1]
      rw [pairQ_inl]
      exact Prod.ext rfl (AddMonoidHom.mem_ker.mp k.2)
    have hmkIdx1_sub : ∀ k, orbitSubspace (Quotient.mk (MulAction.orbitRel G X) (mkIdx1 k)) = S :=
      fun k ↦ by
        change pairSpan hp hexpQ (pairQ hH_le (mkIdx1 k)) = S
        rw [hmkIdx1_pair k, ← hspan_S]
        dsimp only [pairSpan]
        rw [← Set.union_singleton, Set.union_comm, Submodule.span_union,
          Submodule.span_zero_singleton, sup_bot_eq]
    let f1 : (projHPerp D H hH_le).ker → {o : Ω // orbitSubspace o = S} :=
      fun k ↦ ⟨Quotient.mk (MulAction.orbitRel G X) (mkIdx1 k), hmkIdx1_sub k⟩
    have hf1_bij : Function.Bijective f1 := by
      refine ⟨?_, ?_⟩
      · intro k₁ k₂ heq
        have hrel : MulAction.orbitRel G X (mkIdx1 k₁) (mkIdx1 k₂) :=
          Quotient.exact (congrArg Subtype.val heq)
        obtain ⟨M, hM⟩ := hrel
        have hM' : perpAct hD hH_iso hp hexp hII hJ hJH M (mkIdx1 k₂) = mkIdx1 k₁ := hM
        have hact_eq := (dim1_canon_unique_and_stab hD hH_iso hp hexp hII hJ hJH hexpQ he_ne
          (hmkIdx1_pair k₂) hM' (hmkIdx1_pair k₁)).2
        exact Subtype.ext (congrArg (fun x : X ↦ match x with
          | Sum.inl (_, ql) => ql.1 | Sum.inr _ => 0) hact_eq.symm)
      · rintro ⟨o, ho⟩
        have ho1 : Module.finrank (ZMod p) (orbitSubspace o) = 1 := by rw [ho, h1]
        have hpo := hrep1 o ho1
        have hp_rw : pairQ hH_le (rep o) = (e, 0) := by
          rw [hpo, he1_congr _ ho1 (horb_not o) ho]
        obtain ⟨qη, qlam, hrep_eq, hqη_eq, hqlam0⟩ := eq_inl_of_pairQ_snd_mem hH_le hJH hp
          hexpQ jperpQ.zero_mem hp_rw
        refine ⟨⟨qlam.1, hqlam0⟩, Subtype.ext ?_⟩
        change Quotient.mk (MulAction.orbitRel G X) (mkIdx1 ⟨qlam.1, hqlam0⟩) = o
        have hmk_eq : mkIdx1 ⟨qlam.1, hqlam0⟩ = rep o := by
          rw [hrep_eq]
          dsimp only [mkIdx1]
          congr 1
          exact Prod.ext (Subtype.ext hqη_eq.symm) rfl
        rw [hmk_eq, hrep]
    have hcontrib1 : ∀ k : (projHPerp D H hH_le).ker,
        contrib (Quotient.mk (MulAction.orbitRel G X) (mkIdx1 k)) =
          if k = 0 then (1 : ℂ) else 0 := by
      intro k
      let o := Quotient.mk (MulAction.orbitRel G X) (mkIdx1 k)
      have ho_sub : orbitSubspace o = S := hmkIdx1_sub k
      have ho1 : Module.finrank (ZMod p) (orbitSubspace o) = 1 := by rw [ho_sub, h1]
      have hpo := hrep1 o ho1
      have hp_rw : pairQ hH_le (rep o) = (e, 0) := by
        rw [hpo, he1_congr _ ho1 (horb_not o) ho_sub]
      have hrep_eq_mk : rep o = mkIdx1 k := by
        obtain ⟨M, hM⟩ := Quotient.exact (hrep o)
        have hM' : perpAct hD hH_iso hp hexp hII hJ hJH M (mkIdx1 k) = rep o := hM
        exact ((dim1_canon_unique_and_stab hD hH_iso hp hexp hII hJ hJH hexpQ he_ne
          (hmkIdx1_pair k) hM' hp_rw).2).symm
      have hlam_perp : (Quotient.out k.1 : D) ∈ HPerp D H := by
        have hmk : (QuotientAddGroup.mk (Quotient.out k.1) : D ⧸ HPerp D H) = 0 := by
          calc (QuotientAddGroup.mk (Quotient.out k.1) : D ⧸ HPerp D H)
              = projHPerp D H hH_le (QuotientAddGroup.mk (Quotient.out k.1)) := rfl
            _ = projHPerp D H hH_le k.1 := congrArg (projHPerp D H hH_le) (Quotient.out_eq k.1)
            _ = 0 := AddMonoidHom.mem_ker.mp k.2
        exact (QuotientAddGroup.eq_zero_iff _).mp hmk
      have hstab_eq : ∀ M : MulAction.stabilizer G (rep o), M.1 = fpTransvection p (M.1 0 1) :=
        fun M ↦ (dim1_canon_unique_and_stab hD hH_iso hp hexp hII hJ hJH hexpQ he_ne
          hp_rw M.2 hp_rw).1
      let eStab : ZMod p ≃ MulAction.stabilizer G (rep o) :=
        { toFun := fun l ↦ ⟨fpTransvection p l, by
            rw [MulAction.mem_stabilizer_iff, hrep_eq_mk]
            exact (perpAct_fpTransvection_inl hD hH_iso hp hexp hII hJ hJH
              ⟨e, he_not_perp⟩ _ hlam_perp l).1⟩
          invFun := fun M ↦ M.1 0 1
          left_inv := fun l ↦ rfl
          right_inv := fun M ↦ Subtype.ext (hstab_eq M).symm }
      have hcard_stab : Nat.card (MulAction.stabilizer G (rep o)) = p := by
        rw [← Nat.card_congr eStab, Nat.card_zmod]
      dsimp only [contrib]
      rw [hcard_stab, finsum_eq_sum_of_fintype, ← Fintype.sum_equiv eStab
        (fun l ↦ perpCoeff hD hH_iso hp hexp hII hJ hJH (fpTransvection p l) (rep o))
        _ fun _ ↦ rfl]
      have hcoeff_sum : (∑ l : ZMod p,
          perpCoeff hD hH_iso hp hexp hII hJ hJH (fpTransvection p l) (rep o)) =
          if (Quotient.out k.1 : D) ∈ H then (p : ℂ) else 0 := by
        have hterm : ∀ l : ZMod p,
            perpCoeff hD hH_iso hp hexp hII hJ hJH (fpTransvection p l) (rep o) =
              expCircle ((l.val : ℤ) • D.quadratic (Quotient.out k.1)) := fun l ↦ by
          rw [hrep_eq_mk]
          exact (perpAct_fpTransvection_inl hD hH_iso hp hexp hII hJ hJH
            ⟨e, he_not_perp⟩ _ hlam_perp l).2
        rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
        exact sum_fpTransvection_phase hH_max hp hexp hII _ hlam_perp
      have hmem_H : (Quotient.out k.1 : D) ∈ H ↔ k = 0 := by
        rw [← QuotientAddGroup.eq_zero_iff]
        have hq : (QuotientAddGroup.mk (Quotient.out k.1) : D ⧸ H) = k.1 := Quotient.out_eq k.1
        change (QuotientAddGroup.mk (Quotient.out k.1) : D ⧸ H) = 0 ↔ k = 0
        rw [hq]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [hcoeff_sum, if_congr hmem_H rfl rfl]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      by_cases hk : k = 0
      · rw [ite_eq_left hk, ite_eq_left hk, inv_mul_cancel₀ hp0]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    rw [Finset.sum_subtype (Finset.univ.filter fun o : Ω ↦ orbitSubspace o = S)
        (p := fun o ↦ orbitSubspace o = S) (fun o ↦ by simp) contrib,
      ← Fintype.sum_equiv (Equiv.ofBijective f1 hf1_bij)
        (fun k ↦ contrib (Quotient.mk (MulAction.orbitRel G X) (mkIdx1 k))) _ fun _ ↦ rfl]
    simp_rw [hcontrib1]
    simp
  let S2 := Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
    Module.finrank (ZMod p) S = 2 ∧ ¬ S ≤ jperpQ
  let S1 := Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
    Module.finrank (ZMod p) S = 1 ∧ ¬ S ≤ jperpQ
  have hS_split : ∀ S : Submodule (ZMod p) Q,
      (∑ o ∈ Finset.univ.filter (fun o : Ω ↦ orbitSubspace o = S), contrib o) =
        (if S ∈ S2 then ((p ^ r * (p - 1) : ℕ) : ℂ) else 0) +
        (if S ∈ S1 then (1 : ℂ) else 0) := by
    intro S
    by_cases hnot : ¬ S ≤ jperpQ
    · by_cases h2 : Module.finrank (ZMod p) S = 2
      · have hm2 : S ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hnot⟩
        have hm1 : S ∉ S1 := fun hm ↦ by
          have := (Finset.mem_filter.mp hm).2.1; omega
        rw [ite_eq_left hm2, ite_eq_right hm1, add_zero]
        exact hS2_eval S h2 hnot
      · by_cases h1 : Module.finrank (ZMod p) S = 1
        · have hm1 : S ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hnot⟩
          have hm2 : S ∉ S2 := fun hm ↦ by
            have := (Finset.mem_filter.mp hm).2.1; omega
          rw [ite_eq_right hm2, ite_eq_left hm1, zero_add]
          exact hS1_eval S h1 hnot
        · have hm2 : S ∉ S2 := fun hm ↦ h2 (Finset.mem_filter.mp hm).2.1
          have hm1 : S ∉ S1 := fun hm ↦ h1 (Finset.mem_filter.mp hm).2.1
          rw [ite_eq_right hm2, ite_eq_right hm1, add_zero, Finset.sum_eq_zero]
          intro o ho
          have hsub : orbitSubspace o = S := (Finset.mem_filter.mp ho).2
          rcases horb_dim o with hd1 | hd2
          · exact absurd (hsub ▸ hd1) h1
          · exact absurd (hsub ▸ hd2) h2
    · have hm2 : S ∉ S2 := fun hm ↦ hnot (Finset.mem_filter.mp hm).2.2
      have hm1 : S ∉ S1 := fun hm ↦ hnot (Finset.mem_filter.mp hm).2.2
      rw [ite_eq_right hm2, ite_eq_right hm1, add_zero, Finset.sum_eq_zero]
      intro o ho
      exact absurd ((Finset.mem_filter.mp ho).2 ▸ not_not.mp hnot) (horb_not o)
  have hsum_ite : ∀ (T : Finset (Submodule (ZMod p) Q)) (c : ℂ),
      (∑ S : Submodule (ZMod p) Q, if S ∈ T then c else 0) = (T.card : ℂ) * c := by
    intro T c
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun S : Submodule (ZMod p) Q ↦ S ∈ T) = T := by
      ext S; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
  have heq_C : (Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants : ℂ) =
      ((S2.card * (p ^ r * (p - 1)) + S1.card : ℕ) : ℂ) := by
    rw [heq10, ← Finset.sum_fiberwise_of_maps_to
      (g := orbitSubspace) (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [hS_split, Finset.sum_add_distrib, hsum_ite]
    push_cast
    ring
  have heq_nat : Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants =
      S2.card * (p ^ r * (p - 1)) + S1.card := Nat.cast_injective heq_C
  have hS2_card : S2.card = qBinom p (d + 1) 2 - qBinom p d 2 := by
    have htot := Submodule.card_finrank_eq (F := ZMod p) (V := Q) 2
    have hsub := Submodule.card_le_and_finrank_eq jperpQ 2
    rw [ZMod.card, hQ_fin] at htot
    rw [ZMod.card, hjperp_fin] at hsub
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun S : Submodule (ZMod p) Q ↦ Module.finrank (ZMod p) S = 2)
      (p := fun S ↦ S ≤ jperpQ)
    have hf1 : (Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
        Module.finrank (ZMod p) S = 2).filter (fun S ↦ S ≤ jperpQ) =
        Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
          S ≤ jperpQ ∧ Module.finrank (ZMod p) S = 2 := by
      ext S; simp [Finset.mem_filter, and_comm]
    have hf2 : (Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
        Module.finrank (ZMod p) S = 2).filter (fun S ↦ ¬ S ≤ jperpQ) = S2 := by
      ext S; simp [S2, Finset.mem_filter]
    rw [hf1, hf2, htot, hsub] at hpart
    omega
  have hS1_card : S1.card = qBinom p (d + 1) 1 - qBinom p d 1 := by
    have htot := Submodule.card_finrank_eq (F := ZMod p) (V := Q) 1
    have hsub := Submodule.card_le_and_finrank_eq jperpQ 1
    rw [ZMod.card, hQ_fin] at htot
    rw [ZMod.card, hjperp_fin] at hsub
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun S : Submodule (ZMod p) Q ↦ Module.finrank (ZMod p) S = 1)
      (p := fun S ↦ S ≤ jperpQ)
    have hf1 : (Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
        Module.finrank (ZMod p) S = 1).filter (fun S ↦ S ≤ jperpQ) =
        Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
          S ≤ jperpQ ∧ Module.finrank (ZMod p) S = 1 := by
      ext S; simp [Finset.mem_filter, and_comm]
    have hf2 : (Finset.univ.filter fun S : Submodule (ZMod p) Q ↦
        Module.finrank (ZMod p) S = 1).filter (fun S ↦ ¬ S ≤ jperpQ) = S1 := by
      ext S; simp [S1, Finset.mem_filter]
    rw [hf1, hf2, htot, hsub] at hpart
    omega
  rw [heq_nat, hS2_card, hS1_card]
  ring

end SubspaceOrbits

end Papers.arxiv_2106_03247
