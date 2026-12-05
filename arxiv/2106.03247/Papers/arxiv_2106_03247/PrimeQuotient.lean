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

public import Papers.arxiv_2106_03247.PrimeMilgram
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic

import TauCeti.GroupTheory.Coset.Fiber

/-!
# Quotients of Prime Exponent: Basis Vectors and Well-Definedness

Section 3, Lemma 3.5 (`\label{liftmodH0}`), Corollary 3.6 (`\label{veccomp}`), Equation (9)
(`\label{bHJvec}`), Lemma 3.7 (`\label{bwelldef}` with Erratum 1 counterexample and sharp
repairs), and Corollary 3.8 (`\label{basisTl}`) of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations* (`arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-- Shorthand for the orthogonal complement `H⊥` in `A`. -/
abbrev HPerp (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : AddSubgroup A :=
  A.toFiniteBilinearModule.orthogonalComplement H

/-- Shorthand for the quotient `H⊥ / H` inside `A`. -/
abbrev QPerp (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : Type u :=
  HPerp A H ⧸ H.addSubgroupOf (HPerp A H)

/-! ## Lemma 3.5 & Corollary 3.6: Lifting complements mod `H₀` and `xiHComp` -/

section ComplementModIsotropicPart
variable {A : FiniteQuadraticModule.{u}}

private lemma two_nsmul_quadratic_qiso {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {γ : A}
    (hγ : γ ∈ H) : 2 • A.quadratic γ = 0 := by
  rw [← QuadraticMap.polar_self, A.polar_eq_pairing]
  exact ((A.toFiniteBilinearModule.isIsotropic_def).mp ((isQuasiIsotropic_def A H).mp hH)) γ hγ γ hγ

private lemma two_mul_zsmul_zero {G : Type*} [AddCommGroup G] {x : G} (hx : 2 • x = 0) (c : ℤ) :
    (2 * c) • x = 0 := by rw [mul_comm, mul_zsmul, two_zsmul, ← two_nsmul, hx, smul_zero]

private lemma two_nsmul_pairing_perp_eq_zero {H : AddSubgroup A} {p : ℕ}
    (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) (hp2 : p = 2) {x y : A}
    (hx : x ∈ HPerp A H) (hy : y ∈ HPerp A H) :
    2 • A.toFiniteBilinearModule.pairing x y = 0 := by
  subst hp2
  rw [← A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm]
  exact (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H y).mp hy _ (hexp x hx)

private lemma two_nsmul_mem_isotropicPart_of_exp_two {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    (hexp : ∀ x ∈ HPerp A H, 2 • x ∈ H) {x : A} (hx : x ∈ HPerp A H) :
    2 • x ∈ isotropicPart hH := by
  refine ⟨hexp x hx, ?_⟩
  rw [two_nsmul, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, ← two_nsmul,
    show 2 • A.quadratic x = A.toFiniteBilinearModule.pairing x x from by
      rw [← QuadraticMap.polar_self, A.polar_eq_pairing],
    ← two_nsmul, two_nsmul_pairing_perp_eq_zero hexp rfl hx hx]

@[instance_reducible] private noncomputable def zmodPrimeModule {G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hG : ∀ x : G, p • x = 0) : Module (ZMod p) G where
  smul c x := c.val • x
  one_smul x := by
    let : Fact p.Prime := ⟨hp⟩
    have hv : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • x = x; rw [hv, one_nsmul]
  mul_smul c d x := by
    let : Fact p.Prime := ⟨hp⟩
    change (c * d).val • x = c.val • (d.val • x)
    rw [ZMod.val_mul, ← mul_nsmul]
    have hmod : (c.val * d.val) • x = (c.val * d.val % p) • x := by
      have hdiv := Nat.div_add_mod (c.val * d.val) p
      conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, hG, smul_zero, zero_add]
    rw [Nat.mul_comm d.val c.val]; exact hmod.symm
  smul_zero c := nsmul_zero _
  smul_add c x y := nsmul_add x y c.val
  add_smul c d x := by
    let : Fact p.Prime := ⟨hp⟩
    change (c + d).val • x = c.val • x + d.val • x
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : (c.val + d.val) • x = ((c.val + d.val) % p) • x := by
      have hdiv := Nat.div_add_mod (c.val + d.val) p
      conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul, hG, smul_zero, zero_add]
    exact hmod.symm
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

private lemma odd_prime_complement_aux {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) :
    ∃ HtildePerp : AddSubgroup A, isotropicPart hH ≤ HtildePerp ∧ HtildePerp ≤ HPerp A H ∧
      H ⊓ HtildePerp = isotropicPart hH ∧ H ⊔ HtildePerp = HPerp A H ∧
      ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH := by
  let H0 := isotropicPart hH
  have hle : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
  have h0H : H0 ≤ H := isotropicPart_le hH
  have h0p : H0 ≤ HPerp A H := h0H.trans hle
  let K : AddSubgroup (HPerp A H) :=
    { carrier := {x : HPerp A H | Odd (addOrderOf (QuotientAddGroup.mk x :
        HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)))}
      zero_mem' := by simp
      add_mem' {x y} hx hy := by
        rw [Set.mem_ofPred_eq, QuotientAddGroup.mk_add]
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero
          (x := (QuotientAddGroup.mk x + QuotientAddGroup.mk y :
            HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)))
          (n := addOrderOf (QuotientAddGroup.mk x :
            HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) *
            addOrderOf (QuotientAddGroup.mk y :
            HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)))
          (by rw [nsmul_add, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero, mul_comm,
                mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero, add_zero])
        exact Odd.of_dvd_nat (hx.mul hy) hdvd
      neg_mem' {x} hx := by
        simpa only [Set.mem_ofPred_eq, QuotientAddGroup.mk_neg, addOrderOf_neg] using hx }
  have hHK : H0.addSubgroupOf (HPerp A H) ≤ K := fun x hx ↦ by
    change Odd (addOrderOf (QuotientAddGroup.mk x : HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)))
    have hmk : (QuotientAddGroup.mk x : HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hx
    rw [hmk, addOrderOf_zero]; exact odd_one
  let HtildePerp : AddSubgroup A := K.map (HPerp A H).subtype
  have h0T : H0 ≤ HtildePerp := fun x hx ↦ ⟨⟨x, h0p hx⟩, hHK hx, rfl⟩
  have hTp : HtildePerp ≤ HPerp A H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have h2H : ∀ x ∈ H, 2 • x ∈ H0 := fun x hx ↦ ⟨H.nsmul_mem hx 2, by
    rw [two_nsmul, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
      ((A.toFiniteBilinearModule.isIsotropic_def).mp ((isQuasiIsotropic_def A H).mp hH)) x hx x hx,
      add_zero, ← two_nsmul, two_nsmul_quadratic_qiso hH hx]⟩
  have hinf : H ⊓ HtildePerp = H0 := by
    refine le_antisymm ?_ (le_inf h0H h0T)
    rintro x ⟨hxH, ⟨⟨x', hx'p⟩, hxK, rfl⟩⟩
    have hord2 : addOrderOf (QuotientAddGroup.mk ⟨x', hx'p⟩ :
        HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero <| by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf]; exact h2H x' hxH
    have hdvd1 : addOrderOf (QuotientAddGroup.mk ⟨x', hx'p⟩ :
        HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hord2 with h1 | h2
      · exact h1
      · exfalso; exact Nat.not_odd_iff_even.mpr (by rw [h2]; exact even_two) hxK
    exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp
      (AddMonoid.addOrderOf_eq_one_iff.mp hdvd1))
  have hp_mem : ∀ x ∈ HtildePerp, p • x ∈ H0 := by
    rintro _ ⟨⟨x, hxp⟩, hxK, rfl⟩
    have hpxH : p • x ∈ H := hexp x hxp
    have h2px : 2 • (p • x) ∈ H0 := h2H (p • x) hpxH
    have hord2 : addOrderOf (QuotientAddGroup.mk ⟨p • x, hle hpxH⟩ :
        HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero <| by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf]; exact h2px
    have hodd_ord : Odd (addOrderOf (QuotientAddGroup.mk ⟨p • x, hle hpxH⟩ :
        HPerp A H ⧸ H0.addSubgroupOf (HPerp A H))) := by
      have hm := hxK; change Odd (addOrderOf _) at hm
      have hdvd : addOrderOf (QuotientAddGroup.mk ⟨p • x, hle hpxH⟩ :
          HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) ∣
          addOrderOf (QuotientAddGroup.mk ⟨x, hxp⟩ : HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) := by
        have hmk : (QuotientAddGroup.mk ⟨p • x, hle hpxH⟩ :
            HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) = p • QuotientAddGroup.mk ⟨x, hxp⟩ := by
          rw [← QuotientAddGroup.mk_nsmul]; rfl
        rw [hmk]
        exact addOrderOf_dvd_of_nsmul_eq_zero <| by
          rw [← mul_nsmul, mul_comm p, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
      exact hm.of_dvd_nat hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hord2 with h1 | h2
    · exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp
        (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    · exfalso; exact Nat.not_odd_iff_even.mpr (by rw [h2]; exact even_two) hodd_ord
  have hsup : H ⊔ HtildePerp = HPerp A H := by
    refine le_antisymm (sup_le hle hTp) ?_
    intro x hxp
    by_cases h2p : 2 • p • x ∈ H0
    · obtain ⟨a, b, hab⟩ : IsCoprime (2 : ℤ) (p : ℤ) :=
        ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hd ↦ by
          rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd.mp hd) with h1 | rfl
          · exact hp.ne_one h1
          · exact (by decide : ¬ Odd 2) hp_odd).symm
      have hpxH : p • x ∈ H := hexp x hxp
      have hx_split : x = (b * p) • x + (a * 2) • x := by
        rw [← add_zsmul, show (b * (p : ℤ) + a * 2) = 1 by linarith, one_zsmul]
      rw [hx_split]
      refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
      · rw [mul_zsmul _ b (p : ℤ), natCast_zsmul]; exact H.zsmul_mem hpxH b
      · refine ⟨⟨(a * 2) • x, (HPerp A H).zsmul_mem hxp (a * 2)⟩, ?_, rfl⟩
        change Odd (addOrderOf (QuotientAddGroup.mk ⟨(a * 2) • x, _⟩ :
          HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)))
        have hp_zero : p • (QuotientAddGroup.mk ⟨(a * 2) • x, (HPerp A H).zsmul_mem hxp (a * 2)⟩ :
            HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)) = 0 := by
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
            AddSubgroup.mem_addSubgroupOf]
          have hmem : ↑(p • (⟨(a * 2) • x, (HPerp A H).zsmul_mem hxp (a * 2)⟩ : HPerp A H)) =
              a • (2 • (p • x)) := by
            calc ↑(p • (⟨(a * 2) • x, (HPerp A H).zsmul_mem hxp (a * 2)⟩ : HPerp A H))
                = (p : ℤ) • ((a * 2) • x) := (natCast_zsmul _ p).symm
              _ = ((p : ℤ) * (a * 2)) • x := (mul_zsmul x (p : ℤ) (a * 2)).symm
              _ = (a * (((2 : ℕ) : ℤ) * (p : ℤ))) • x := by push_cast; ring
              _ = a • (((2 : ℕ) : ℤ) • ((p : ℕ) : ℤ) • x) := by rw [mul_zsmul, mul_zsmul]
              _ = a • (2 • (p • x)) := by rw [natCast_zsmul _ 2, natCast_zsmul _ p]
          rw [hmem]; exact H0.zsmul_mem h2p a
        exact Odd.of_dvd_nat hp_odd (addOrderOf_dvd_of_nsmul_eq_zero hp_zero)
    · exfalso; exact h2p (h2H (p • x) (hexp x hxp))
  exact ⟨HtildePerp, h0T, hTp, hinf, hsup, hp_mem⟩

/-- Lemma 3.5 (`\label{liftmodH0}`): when `H⊥ / H` has prime exponent `p`, there exists a subgroup
`HtildePerp` between `H₀` and `H⊥` such that `HtildePerp / H₀` complements `H / H₀` in `H⊥ / H₀`,
and `p • x ∈ H₀` for all `x ∈ HtildePerp`. -/
theorem exists_complement_orthogonalComplement_mod_isotropicPart {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x ∈ A.toFiniteBilinearModule.orthogonalComplement H, p • x ∈ H) :
    ∃ HtildePerp : AddSubgroup A, isotropicPart hH ≤ HtildePerp ∧
      HtildePerp ≤ A.toFiniteBilinearModule.orthogonalComplement H ∧
      H ⊓ HtildePerp = isotropicPart hH ∧
      H ⊔ HtildePerp = A.toFiniteBilinearModule.orthogonalComplement H ∧
      ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · let H0 := isotropicPart hH
    have hle : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
    have h0H : H0 ≤ H := isotropicPart_le hH
    have h0p : H0 ≤ HPerp A H := h0H.trans hle
    let Q := HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)
    have hQ2 : ∀ q : Q, 2 • q = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact two_nsmul_mem_isotropicPart_of_exp_two hH hexp x.2
    let : Module (ZMod 2) Q := zmodPrimeModule Nat.prime_two hQ2
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let HbarAdd : AddSubgroup Q := (H.addSubgroupOf (HPerp A H)).map
      (QuotientAddGroup.mk' (H0.addSubgroupOf (HPerp A H)))
    let Hbar : Submodule (ZMod 2) Q :=
      { toAddSubmonoid := HbarAdd.toAddSubmonoid
        smul_mem' c q hq := by
          have : c.val • q ∈ HbarAdd := AddSubgroup.nsmul_mem HbarAdd hq c.val
          exact this }
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Hbar
    let K : AddSubgroup (HPerp A H) :=
      W.toAddSubgroup.comap (QuotientAddGroup.mk' (H0.addSubgroupOf (HPerp A H)))
    let HtildePerp : AddSubgroup A := K.map (HPerp A H).subtype
    refine ⟨HtildePerp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨⟨x, h0p hx⟩, ?_, rfl⟩
      change QuotientAddGroup.mk ⟨x, h0p hx⟩ ∈ W
      have hz : (QuotientAddGroup.mk ⟨x, h0p hx⟩ : Q) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hx
      rw [hz]; exact W.zero_mem
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · refine le_antisymm ?_ (le_inf h0H (fun x hx ↦ ⟨⟨x, h0p hx⟩, by
        have hz : (QuotientAddGroup.mk (⟨x, h0p hx⟩ : HPerp A H) : Q) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hx
        change (QuotientAddGroup.mk (⟨x, h0p hx⟩ : HPerp A H) : Q) ∈ W
        rw [hz]; exact W.zero_mem, rfl⟩))
      rintro x ⟨hxH, ⟨⟨x', hx'p⟩, hxW, rfl⟩⟩
      have hqH : QuotientAddGroup.mk ⟨x', hx'p⟩ ∈ Hbar := ⟨⟨x', hx'p⟩, hxH, rfl⟩
      have hqW : QuotientAddGroup.mk ⟨x', hx'p⟩ ∈ W := hxW
      have hq0 : (QuotientAddGroup.mk ⟨x', hx'p⟩ : Q) = 0 :=
        Submodule.disjoint_def.mp hW.disjoint _ hqH hqW
      exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp hq0)
    · refine le_antisymm (sup_le hle (by rintro _ ⟨x, _, rfl⟩; exact x.2)) ?_
      intro x hxp
      have hxQ : QuotientAddGroup.mk ⟨x, hxp⟩ ∈ Hbar ⊔ W := by
        rw [hW.codisjoint.eq_top]; exact Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxQ
      obtain ⟨y, hyH, rfl⟩ := hu
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
      have hzK : z ∈ K := hv
      have hdiff : x - y.1 - z.1 ∈ H0 := by
        have h0 : (QuotientAddGroup.mk (⟨x, hxp⟩ - y - z) : Q) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub]
          rw [← huv]
          change (QuotientAddGroup.mk y : Q) + QuotientAddGroup.mk z -
            QuotientAddGroup.mk y - QuotientAddGroup.mk z = 0
          abel_nf
        exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
      rw [show x = (y.1 + (x - y.1 - z.1)) + z.1 by abel]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (H.add_mem hyH (h0H hdiff)))
        (AddSubgroup.mem_sup_right ⟨z, hzK, rfl⟩)
    · rintro _ ⟨x, _, rfl⟩; exact two_nsmul_mem_isotropicPart_of_exp_two hH hexp x.2
  · exact odd_prime_complement_aux hH hp hp_odd hexp

/-- Structure bundling a complement `HtildePerp` of `H / H₀` inside `H⊥ / H₀`. -/
structure IsQuasiIsotropicComplement {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (HtildePerp : AddSubgroup A) : Prop where
  isotropicPart_le : isotropicPart hH ≤ HtildePerp
  le_orthogonalComplement : HtildePerp ≤ A.toFiniteBilinearModule.orthogonalComplement H
  inf_eq : H ⊓ HtildePerp = isotropicPart hH
  sup_eq : H ⊔ HtildePerp = A.toFiniteBilinearModule.orthogonalComplement H

lemma exists_xiHComp_aux (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    ∃ ξ : A, (∀ τ ∈ HtildePerp, A.toFiniteBilinearModule.pairing τ ξ = 0) ∧
      (∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ) := by
  let f : H × HtildePerp →+ AddCircle (1 : ℚ) :=
    { toFun := fun p ↦ A.quadratic p.1.1
      map_zero' := A.quadratic.map_zero
      map_add' := fun p₁ p₂ ↦ by
        rw [Prod.fst_add, AddSubgroup.coe_add, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
          ((A.toFiniteBilinearModule.isIsotropic_def).mp ((isQuasiIsotropic_def A H).mp hH))
            p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2, add_zero] }
  let s : H × HtildePerp →+ (H ⊔ HtildePerp : AddSubgroup A) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, AddSubgroup.add_mem _
        (AddSubgroup.mem_sup_left p.1.2) (AddSubgroup.mem_sup_right p.2.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun p₁ p₂ ↦ Subtype.ext (add_add_add_comm _ _ _ _) }
  have hs_surj : Function.Surjective s := fun x ↦ by
    obtain ⟨γ, hγ, τ, hτ, hsum⟩ := AddSubgroup.mem_sup.mp x.2
    exact ⟨(⟨γ, hγ⟩, ⟨τ, hτ⟩), Subtype.ext hsum⟩
  have hker : s.ker ≤ f.ker := by
    rintro ⟨γ, τ⟩ hp; rw [AddMonoidHom.mem_ker] at hp ⊢
    have hsum : γ.1 + τ.1 = 0 := congrArg Subtype.val hp
    have hmem : γ.1 ∈ H ⊓ HtildePerp := ⟨γ.2, by
      have hτeq : γ.1 = -τ.1 := eq_neg_of_add_eq_zero_left hsum
      rw [hτeq]; exact HtildePerp.neg_mem τ.2⟩
    rw [hc.inf_eq, mem_isotropicPart_iff] at hmem; exact hmem.2
  let χ : CharacterModule (H ⊔ HtildePerp : AddSubgroup A) :=
    (QuotientAddGroup.lift s.ker f hker).comp
      (QuotientAddGroup.quotientKerEquivOfSurjective s hs_surj).symm.toAddMonoidHom
  obtain ⟨ξ, hξ⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
    A.toFiniteBilinearModule hA (H ⊔ HtildePerp) χ
  have hχ_s : ∀ p : H × HtildePerp, χ (s p) = f p := fun p ↦ by
    change QuotientAddGroup.lift s.ker f hker
      ((QuotientAddGroup.quotientKerEquivOfSurjective s hs_surj).symm (s p)) = f p
    have hq : (QuotientAddGroup.quotientKerEquivOfSurjective s hs_surj).symm (s p) =
        QuotientAddGroup.mk p :=
      (QuotientAddGroup.quotientKerEquivOfSurjective s hs_surj).symm_apply_eq.mpr rfl
    rw [hq, QuotientAddGroup.lift_mk]
  refine ⟨ξ, fun τ hτ ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hval := DFunLike.congr_fun hξ (s (0, ⟨τ, hτ⟩))
    rw [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm] at hval
    change A.toFiniteBilinearModule.pairing (0 + τ) ξ = χ (s (0, ⟨τ, hτ⟩)) at hval
    rw [zero_add] at hval
    exact hval.trans ((hχ_s (0, ⟨τ, hτ⟩)).trans A.quadratic.map_zero)
  · have hval := DFunLike.congr_fun hξ (s (⟨γ, hγ⟩, 0))
    rw [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm] at hval
    change A.toFiniteBilinearModule.pairing (γ + 0) ξ = χ (s (⟨γ, hγ⟩, 0)) at hval
    rw [add_zero] at hval
    exact ((hχ_s (⟨γ, hγ⟩, 0)).symm.trans hval.symm)

/-- Chosen vector `ξ_{H, H̃}` (Corollary 3.6 `\label{veccomp}`) pairing trivially with `HtildePerp`
and linearizing `q|_H`. -/
noncomputable def xiHComp (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) : A :=
  Classical.choose (exists_xiHComp_aux hA hc)

theorem xiHComp_pairing_complement (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    ∀ τ ∈ HtildePerp, A.toFiniteBilinearModule.pairing τ (xiHComp hA hc) = 0 :=
  (Classical.choose_spec (exists_xiHComp_aux hA hc)).1

theorem xiHComp_pairing_sub (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    ∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ (xiHComp hA hc) :=
  (Classical.choose_spec (exists_xiHComp_aux hA hc)).2

/-- `xiHComp hA hc` lies in `H₀⊥` and represents `q|_H` modulo `H`. -/
theorem xiHComp_mem_orthogonalComplement_isotropicPart (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    xiHComp hA hc ∈ A.toFiniteBilinearModule.orthogonalComplement (isotropicPart hH) := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, ← xiHComp_pairing_sub hA hc γ hγ.1]; exact hγ.2

/-- When `H` is not quadratically isotropic, `xiHComp` pairs non-trivially with some `γ ∈ H`. -/
theorem xiHComp_pairing_nontrivial_of_not_isIsotropic (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) (hnot : ¬ A.IsIsotropic H) :
    ∃ γ ∈ H, A.toFiniteBilinearModule.pairing γ (xiHComp hA hc) ≠ 0 := by
  by_contra h; push Not at h
  apply hnot; rw [A.isIsotropic_def]; intro γ hγ
  rw [xiHComp_pairing_sub hA hc γ hγ]; exact h γ hγ

/-- Corollary 3.6: any vector pairing trivially with `HtildePerp` and equal to `xiHComp` on `H`
agrees with `xiHComp` modulo `H`. -/
theorem xiHComp_unique_mod_sub (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {ξ' : A}
    (hτ : ∀ τ ∈ HtildePerp, A.toFiniteBilinearModule.pairing τ ξ' = 0)
    (hγ : ∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ') :
    ξ' - xiHComp hA hc ∈ H := by
  suffices hmem : ξ' - xiHComp hA hc ∈
      A.toFiniteBilinearModule.orthogonalComplement
        (A.toFiniteBilinearModule.orthogonalComplement H) by
    rwa [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H] at hmem
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro x hx; rw [← hc.sup_eq] at hx
  obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [A.toFiniteBilinearModule.pairing_comm _ (γ + τ), A.toFiniteBilinearModule.pairing_add_left,
    map_sub, map_sub, ← hγ γ hγH, ← xiHComp_pairing_sub hA hc γ hγH,
    hτ τ hτT, xiHComp_pairing_complement hA hc τ hτT, sub_self, sub_self, add_zero]

/-- Corollary 3.6: `2 • xiHComp hA hc ∈ H`. -/
theorem two_nsmul_xiHComp_mem (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    2 • xiHComp hA hc ∈ H := by
  suffices hmem : 2 • xiHComp hA hc ∈
      A.toFiniteBilinearModule.orthogonalComplement
        (A.toFiniteBilinearModule.orthogonalComplement H) by
    rwa [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H] at hmem
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro x hx; rw [← hc.sup_eq] at hx
  obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [A.toFiniteBilinearModule.pairing_comm _ (γ + τ), A.toFiniteBilinearModule.pairing_add_left,
    map_nsmul (A.toFiniteBilinearModule.pairing γ) 2 (xiHComp hA hc),
    map_nsmul (A.toFiniteBilinearModule.pairing τ) 2 (xiHComp hA hc),
    ← xiHComp_pairing_sub hA hc γ hγH, two_nsmul_quadratic_qiso hH hγH,
    xiHComp_pairing_complement hA hc τ hτT, smul_zero, add_zero]

/-- Corollary 3.6: the order of `q(xiHComp hA hc)` in `ℚ/ℤ` divides `8`. -/
theorem eight_nsmul_quadratic_xiHComp (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) :
    8 • A.quadratic (xiHComp hA hc) = 0 := by
  have h2 := two_nsmul_xiHComp_mem hA hc
  have hq := two_nsmul_quadratic_qiso hH h2
  rw [← Nat.cast_smul_eq_nsmul ℤ 2 (xiHComp hA hc), A.quadratic.map_smul,
    show ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by norm_num, natCast_zsmul,
    ← mul_nsmul'] at hq
  exact hq

/-- `ξ_{l, H, H̃}` (`0` if `Even l` and `xiHComp hA hc` if `Odd l`). -/
noncomputable def xiLComp (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) : A :=
  if Even l then 0 else xiHComp hA hc

@[simp] theorem xiLComp_of_even (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {l : ℤ}
    (hl : Even l) : xiLComp hA hc l = 0 := ite_eq_left hl

@[simp] theorem xiLComp_of_odd (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {l : ℤ}
    (hl : Odd l) : xiLComp hA hc l = xiHComp hA hc := ite_eq_right (Int.not_even_iff_odd.mpr hl)

theorem xiLComp_spec (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) :
    ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ (xiLComp hA hc l) := by
  intro γ hγ; rcases Int.even_or_odd l with hev | hodd
  · rw [xiLComp_of_even hA hc hev, FiniteBilinearModule.pairing_zero_right]
    obtain ⟨t, rfl⟩ := hev
    rw [← two_mul, two_mul_zsmul_zero (two_nsmul_quadratic_qiso hH hγ) t]
  · rw [xiLComp_of_odd hA hc hodd, ← xiHComp_pairing_sub hA hc γ hγ]
    obtain ⟨t, rfl⟩ := hodd
    rw [add_zsmul, one_zsmul, two_mul_zsmul_zero (two_nsmul_quadratic_qiso hH hγ) t, zero_add]

theorem xiLComp_pairing_complement (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) :
    ∀ τ ∈ HtildePerp, A.toFiniteBilinearModule.pairing τ (xiLComp hA hc l) = 0 := by
  intro τ hτ; by_cases hev : Even l
  · rw [xiLComp_of_even hA hc hev, FiniteBilinearModule.pairing_zero_right]
  · rw [xiLComp_of_odd hA hc (Int.not_even_iff_odd.mp hev)]
    exact xiHComp_pairing_complement hA hc τ hτ

theorem xiLComp_add_two_mul (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l n : ℤ) :
    xiLComp hA hc (l + 2 * n) = xiLComp hA hc l := by
  simp only [xiLComp, Int.even_add, even_two, Even.mul_right, iff_true]

theorem two_nsmul_xiLComp_mem (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) :
    2 • xiLComp hA hc l ∈ H := by
  by_cases hev : Even l
  · rw [xiLComp_of_even hA hc hev, smul_zero]; exact H.zero_mem
  · rw [xiLComp_of_odd hA hc (Int.not_even_iff_odd.mp hev)]; exact two_nsmul_xiHComp_mem hA hc

end ComplementModIsotropicPart

/-! ## Equation (9) (`vecBHJ`), Lemma 3.7 (`bwelldef` + Erratum 1), and Corollary 3.8 -/

section VecBHJSection
variable {A : FiniteQuadraticModule.{u}}

private lemma card_quot_perp_eq (hA : A.IsNondegenerate) (J : AddSubgroup A) :
    Nat.card (A ⧸ HPerp A J) = Nat.card J := by
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA J
  have hidx := (HPerp A J).index_mul_card
  rw [AddSubgroup.index_eq_card] at hidx
  exact Nat.mul_right_cancel Nat.card_pos (hidx.trans hmul.symm)

lemma exists_nat_lt_prime_zsmul_sub_mem (hA : A.IsNondegenerate) {J : AddSubgroup A}
    {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p) (ηQ : A ⧸ HPerp A J)
    {lamQ : A ⧸ HPerp A J} (hlam : lamQ ≠ 0) :
    ∃ l : ℕ, l < p ∧ ηQ = (l : ℤ) • lamQ := by
  have hcard : Nat.card (A ⧸ HPerp A J) = p := (card_quot_perp_eq hA J).trans hJ
  have hord : addOrderOf lamQ = p := by
    have hdvd : addOrderOf lamQ ∣ p := by
      rw [← hcard]; exact addOrderOf_dvd_of_nsmul_eq_zero (card_nsmul_eq_zero' (x := lamQ))
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left
      (fun h1 ↦ hlam (AddMonoid.addOrderOf_eq_one_iff.mp h1))
  have hgen : AddSubgroup.zmultiples lamQ = ⊤ :=
    AddSubgroup.eq_of_le_of_card_ge le_top (by rw [AddSubgroup.card_top, hcard, Nat.card_zmultiples,
      hord])
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ▸ AddSubgroup.mem_top ηQ)
  refine ⟨(k % p).natAbs, ?_, ?_⟩
  · have hmod := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hp.pos)
    have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp.ne_zero)
    omega
  · have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hdvd : (p : ℤ) ∣ k - ((k % (p : ℤ)).natAbs : ℤ) := Int.dvd_iff_emod_eq_zero.mpr <| by
      rw [Int.natAbs_of_nonneg hnn, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hdvd
    rw [← hk, ← sub_eq_zero, sub_eq_add_neg, ← sub_zsmul, hq, mul_comm (p : ℤ) q,
      mul_zsmul _ q (p : ℤ), natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero]

/-- Canonical parameter `l ∈ [0, p)` satisfying `η - l • lam ∈ J⊥` for `lam ∉ J⊥`. -/
noncomputable def bParam (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) (η lam : A) : ℤ :=
  @dite ℤ ((QuotientAddGroup.mk lam : A ⧸ HPerp A J) = 0) (Classical.propDecidable _)
    (fun _ ↦ 0)
    (fun hlam ↦ ((Classical.choose (exists_nat_lt_prime_zsmul_sub_mem hA hp hJ
      (QuotientAddGroup.mk η) hlam) : ℕ) : ℤ))

theorem bParam_nonneg (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) (η lam : A) : 0 ≤ bParam hA hp hJ η lam := by
  dsimp only [bParam]
  rcases Classical.em ((QuotientAddGroup.mk lam : A ⧸ HPerp A J) = 0) with h | h
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]; exact Int.natCast_nonneg _

theorem bParam_lt (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) (η lam : A) : bParam hA hp hJ η lam < p := by
  dsimp only [bParam]
  rcases Classical.em ((QuotientAddGroup.mk lam : A ⧸ HPerp A J) = 0) with h | h
  · rw [dite_eq_left h]; exact Int.natCast_pos.mpr hp.pos
  · rw [dite_eq_right h]
    exact Int.ofNat_lt.mpr (Classical.choose_spec (exists_nat_lt_prime_zsmul_sub_mem hA hp hJ
      (QuotientAddGroup.mk η) h)).1

theorem sub_bParam_smul_mem (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) (η lam : A) (hlam : lam ∉ HPerp A J) :
    η - bParam hA hp hJ η lam • lam ∈ HPerp A J := by
  have hmk : (QuotientAddGroup.mk lam : A ⧸ HPerp A J) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hlam
  have hspec := (Classical.choose_spec (exists_nat_lt_prime_zsmul_sub_mem hA hp hJ
    (QuotientAddGroup.mk η) hmk)).2
  dsimp only [bParam]; rw [dite_eq_right hmk]
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]
  conv_lhs => arg 1; rw [hspec]
  rw [sub_self]

theorem bParam_eq_of_sub_mem (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) {η₁ η₂ lam₁ lam₂ : A}
    (hη : η₁ - η₂ ∈ HPerp A J) (hlam : lam₁ - lam₂ ∈ HPerp A J) :
    bParam hA hp hJ η₁ lam₁ = bParam hA hp hJ η₂ lam₂ := by
  have h1 : (QuotientAddGroup.mk η₁ : A ⧸ HPerp A J) = QuotientAddGroup.mk η₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hη
  have h2 : (QuotientAddGroup.mk lam₁ : A ⧸ HPerp A J) = QuotientAddGroup.mk lam₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hlam
  dsimp only [bParam]
  have hfn : ∀ (x y : A ⧸ HPerp A J), x = QuotientAddGroup.mk η₂ →
      y = QuotientAddGroup.mk lam₂ →
      @dite ℤ (y = 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hlam ↦ ((Classical.choose (exists_nat_lt_prime_zsmul_sub_mem hA hp hJ x hlam) :
          ℕ) : ℤ)) =
      @dite ℤ ((QuotientAddGroup.mk lam₂ : A ⧸ HPerp A J) = 0) (Classical.propDecidable _)
        (fun _ ↦ 0)
        (fun hlam ↦ ((Classical.choose (exists_nat_lt_prime_zsmul_sub_mem hA hp hJ
          (QuotientAddGroup.mk η₂) hlam) : ℕ) : ℤ)) := by
    rintro _ _ rfl rfl; rfl
  exact hfn _ _ h1 h2

private lemma exp_bHJ_shift (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ)
    (η lam : A) {τ₁ τ₂ : A} (_hτ₁ : τ₁ ∈ HPerp A H) (hτ₂ : τ₂ ∈ HPerp A H)
    (hsub : τ₁ - τ₂ ∈ H) :
    expCircle (A.toFiniteBilinearModule.pairing τ₁ (η - xiLComp hA hc l) + l • A.quadratic τ₁) •
        vecH A H η (lam + τ₁) =
      expCircle (A.toFiniteBilinearModule.pairing τ₂ (η - xiLComp hA hc l) + l • A.quadratic τ₂) •
        vecH A H η (lam + τ₂) := by
  have hτ : τ₁ = τ₂ + (τ₁ - τ₂) := by abel
  conv_lhs => rw [hτ, ← add_assoc, vecH_add_mem (η := η) (lam := lam + τ₂) hsub, smul_smul,
    ← AddChar.map_add_eq_mul]
  congr 2; rw [← hτ]
  have hq : l • A.quadratic τ₁ =
      l • A.quadratic τ₂ + A.toFiniteBilinearModule.pairing (τ₁ - τ₂) (xiLComp hA hc l) := by
    calc l • A.quadratic τ₁
        = l • A.quadratic (τ₂ + (τ₁ - τ₂)) := by rw [← hτ]
      _ = l • (A.quadratic τ₂ + A.quadratic (τ₁ - τ₂) +
          A.toFiniteBilinearModule.pairing τ₂ (τ₁ - τ₂)) := by
            rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing]
      _ = l • A.quadratic τ₂ + A.toFiniteBilinearModule.pairing (τ₁ - τ₂) (xiLComp hA hc l) := by
            rw [(A.toFiniteBilinearModule.mem_orthogonalComplement_iff H τ₂).mp hτ₂ (τ₁ - τ₂) hsub,
              add_zero, smul_add, xiLComp_spec hA hc l (τ₁ - τ₂) hsub]
  rw [hq, hτ, A.toFiniteBilinearModule.pairing_add_left,
    map_sub (A.toFiniteBilinearModule.pairing τ₂),
    map_sub (A.toFiniteBilinearModule.pairing (τ₁ - τ₂))]
  abel_nf

/-- Summand of `vecBHJSum` well-defined on `H⊥ / H`. -/
noncomputable def bHJTerm (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ)
    (η lam : A) (q : QPerp A H) : A → ℂ :=
  Quotient.liftOn' q
    (fun τ ↦ expCircle (A.toFiniteBilinearModule.pairing (τ : A) (η - xiLComp hA hc l) +
        l • A.quadratic (τ : A)) • vecH A H η (lam + (τ : A)))
    (fun τ₁ τ₂ hrel ↦ by
      have hd : (τ₂ : A) - (τ₁ : A) ∈ H := by
        have hmem := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hrel)
        rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, ← sub_eq_neg_add] at hmem
        exact hmem
      exact (exp_bHJ_shift hA hc l η lam τ₂.2 τ₁.2 hd).symm)

@[simp] theorem bHJTerm_mk (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ)
    (η lam : A) (τ : HPerp A H) :
    bHJTerm hA hc l η lam (QuotientAddGroup.mk τ) =
      expCircle (A.toFiniteBilinearModule.pairing (τ : A) (η - xiLComp hA hc l) +
          l • A.quadratic (τ : A)) • vecH A H η (lam + (τ : A)) := rfl

/-- Explicit `l`-parametrized average over `H⊥ / H` appearing in Equation (9). -/
noncomputable def vecBHJSum (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ)
    (η lam : A) : A → ℂ :=
  (√(Nat.card (QPerp A H)) : ℂ)⁻¹ • ∑ᶠ q : QPerp A H, bHJTerm hA hc l η lam q

/-- Equation (9) (`\label{bHJvec}`): modified basis vector `b_{η, λ}^{H, J}` adapted to
`J ≤ H` of prime order `p`. -/
noncomputable def vecBHJ (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hp : p.Prime) (hJ : Nat.card J = p) (η lam : A) : A → ℂ :=
  @ite (A → ℂ) (lam ∈ HPerp A J) (Classical.propDecidable _) (vecH A H η lam)
    (vecBHJSum hA hc (bParam hA hp hJ η lam) η lam)

/-- First assertion of Lemma 3.7 (`\label{bwelldef}`): for any `l : ℤ`, `vecBHJSum hA hc l η lam`
equals `e(-l q(λ)) ρ_A(T^l) a_{η - lλ - ξ_{l, H, H̃}, λ}^{H⊥}`. -/
theorem vecBHJSum_eq_mpT_zpow_vecH_perp (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ)
    (η lam : A) :
    vecBHJSum hA hc l η lam = expCircle (-(l • A.quadratic lam)) •
      weilRep hA (mpT ^ l) (vecH A (HPerp A H) (η - l • lam - xiLComp hA hc l) lam) := by
  classical
  cases nonempty_fintype (QPerp A H)
  let s : QPerp A H → HPerp A H := fun q ↦ Quotient.out q
  have hs : ∀ q, QuotientAddGroup.mk (s q) = q := fun q ↦ Quotient.out_eq q
  rw [weilRep_mpT_zpow_vecH_sup_of_le_orthogonalComplement hA
      ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH) le_rfl s hs
      (η - l • lam - xiLComp hA hc l) lam l (xiLComp_spec hA hc l),
    smul_smul, mul_left_comm _ ((√(Nat.card (QPerp A H)) : ℂ)⁻¹),
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  rw [vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← hs q, bHJTerm_mk, hs q]
  rw [show (η - l • lam - xiLComp hA hc l) + l • lam + xiLComp hA hc l = η by abel,
    show (η - l • lam - xiLComp hA hc l) + l • lam = η - xiLComp hA hc l by abel]

private lemma two_mul_prime_zsmul_quadratic_complement {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hexp : ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) {τ : A} (hτ : τ ∈ HtildePerp) :
    (2 * (p : ℤ)) • A.quadratic τ = 0 := by
  have h2q : (2 : ℤ) • A.quadratic τ = A.toFiniteBilinearModule.pairing τ τ := by
    rw [two_zsmul, ← two_nsmul, ← QuadraticMap.polar_self, A.polar_eq_pairing]
  rw [mul_comm, mul_zsmul _ (p : ℤ) (2 : ℤ), h2q, natCast_zsmul,
    ← A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm]
  have hpτ : p • τ ∈ H := (isotropicPart_le hH) (hexp τ hτ)
  exact (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H τ).mp
    (hc.le_orthogonalComplement hτ) (p • τ) hpτ

private lemma sq_prime_zsmul_quadratic_complement {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} {p : ℕ} (hexp : ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH)
    {τ : A} (hτ : τ ∈ HtildePerp) :
    ((p : ℤ) ^ 2) • A.quadratic τ = 0 := by
  rw [show (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) by ring, ← A.quadratic.map_smul, natCast_zsmul]
  exact (hexp τ hτ).2

private lemma prime_zsmul_quadratic_complement_of_odd {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hp_odd : Odd p) (hexp : ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) {τ : A}
    (hτ : τ ∈ HtildePerp) : (p : ℤ) • A.quadratic τ = 0 := by
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, show (2 : ℤ).natAbs = 2 from rfl,
      Int.natAbs_natCast]
    change Nat.Coprime 2 p
    exact Nat.coprime_two_left.mpr hp_odd
  obtain ⟨a, b, hab⟩ := hcop
  have hp_eq : (p : ℤ) = a * (2 * (p : ℤ)) + b * ((p : ℤ) ^ 2) := by
    calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
      _ = (p : ℤ) * (a * 2 + b * p) := by rw [hab]
      _ = a * (2 * (p : ℤ)) + b * ((p : ℤ) ^ 2) := by ring
  have h1 : (a * (2 * (p : ℤ))) • A.quadratic τ = a • ((2 * (p : ℤ)) • A.quadratic τ) :=
    mul_zsmul (A.quadratic τ) a (2 * (p : ℤ))
  have h2 : (b * ((p : ℤ) ^ 2)) • A.quadratic τ = b • (((p : ℤ) ^ 2) • A.quadratic τ) :=
    mul_zsmul (A.quadratic τ) b ((p : ℤ) ^ 2)
  rw [hp_eq, add_zsmul, h1, h2, two_mul_prime_zsmul_quadratic_complement hc hexp hτ,
    sq_prime_zsmul_quadratic_complement hexp hτ, smul_zero, smul_zero, add_zero]

private lemma bHJ_diff_char (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {l₁ l₂ : ℤ} (hl : (p : ℤ) ∣ l₂ - l₁) :
    ∃ δ ∈ HPerp A H,
      (∀ τ ∈ HPerp A H, A.toFiniteBilinearModule.pairing τ δ =
        (l₂ - l₁) • A.quadratic τ -
          A.toFiniteBilinearModule.pairing τ (xiLComp hA hc l₂ - xiLComp hA hc l₁)) ∧
      ((2 * (p : ℤ)) ∣ l₂ - l₁ → (∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) → δ ∈ H) ∧
      ((∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) →
        Odd p ∨ (Even p ∧ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) → δ ∈ H) := by
  obtain ⟨m, hm⟩ := hl
  have hp_bil : ∀ σ ρ : HPerp A H, (l₂ - l₁) • A.toFiniteBilinearModule.pairing σ.1 ρ.1 = 0 := by
    intro σ ρ
    rw [hm, mul_comm (p : ℤ) m, mul_zsmul _ m (p : ℤ), natCast_zsmul,
      ← A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H ρ.1).mp ρ.2 _ (hexp σ.1 σ.2),
      smul_zero]
  let φ : CharacterModule (HPerp A H) :=
    { toFun := fun τ ↦ (l₂ - l₁) • A.quadratic τ.1 -
        A.toFiniteBilinearModule.pairing τ.1 (xiLComp hA hc l₂ - xiLComp hA hc l₁)
      map_zero' := by
        change (l₂ - l₁) • A.quadratic 0 -
          A.toFiniteBilinearModule.pairing 0 (xiLComp hA hc l₂ - xiLComp hA hc l₁) = 0
        rw [QuadraticMap.map_zero, smul_zero, FiniteBilinearModule.pairing_zero_left, sub_self]
      map_add' := fun σ ρ ↦ by
        rw [AddSubgroup.coe_add, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
          smul_add, smul_add, hp_bil σ ρ, add_zero, A.toFiniteBilinearModule.pairing_add_left]
        abel }
  obtain ⟨δ, hδ⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
    A.toFiniteBilinearModule hA (HPerp A H) φ
  have hpair : ∀ τ ∈ HPerp A H, A.toFiniteBilinearModule.pairing τ δ =
      (l₂ - l₁) • A.quadratic τ -
        A.toFiniteBilinearModule.pairing τ (xiLComp hA hc l₂ - xiLComp hA hc l₁) := by
    intro τ hτ
    have hval := DFunLike.congr_fun hδ ⟨τ, hτ⟩
    rw [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm] at hval
    exact hval
  have hδ_perp : δ ∈ HPerp A H := by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
    rw [A.toFiniteBilinearModule.pairing_comm,
      hpair γ ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hγ),
      map_sub (A.toFiniteBilinearModule.pairing γ), sub_zsmul,
      xiLComp_spec hA hc l₂ γ hγ, xiLComp_spec hA hc l₁ γ hγ]
    abel
  have hkill_H : ∀ (hvanish : ∀ τ ∈ HtildePerp, (l₂ - l₁) • A.quadratic τ = 0), δ ∈ H := by
    intro hvanish
    rw [← FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
        A.toFiniteBilinearModule hA H, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    intro x hx; rw [← hc.sup_eq] at hx
    obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [A.toFiniteBilinearModule.pairing_comm δ (γ + τ), A.toFiniteBilinearModule.pairing_add_left,
      A.toFiniteBilinearModule.pairing_comm γ δ,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H δ).mp hδ_perp γ hγH, zero_add,
      hpair τ (hc.le_orthogonalComplement hτT), hvanish τ hτT,
      map_sub (A.toFiniteBilinearModule.pairing τ),
      xiLComp_pairing_complement hA hc l₂ τ hτT, xiLComp_pairing_complement hA hc l₁ τ hτT,
      sub_self, sub_self]
  refine ⟨δ, hδ_perp, hpair, ?_, ?_⟩
  · rintro ⟨q, hq⟩ hcomp
    exact hkill_H fun τ hτ ↦ by
      rw [hq, mul_comm, mul_zsmul, two_mul_prime_zsmul_quadratic_complement hc hcomp hτ, smul_zero]
  · rintro hcomp (hp_odd | ⟨⟨k, hk⟩, h2q⟩)
    · exact hkill_H fun τ hτ ↦ by
        rw [hm, mul_comm, mul_zsmul,
          prime_zsmul_quadratic_complement_of_odd hc hp_odd hcomp hτ, smul_zero]
    · exact hkill_H fun τ hτ ↦ by
        rw [hm, hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
        exact two_mul_zsmul_zero (h2q τ (hc.le_orthogonalComplement hτ)) _

/-- Lemma 3.7 (shift under `l₂ - l₁` divisible by `p`): shifts first index by `δ ∈ H⊥` (which
lies in `H` whenever `2p ∣ l₂ - l₁`, or `Odd p`, or `Even p ∧ ∀ τ ∈ H⊥, 2 • q(τ) = 0`). -/
theorem vecBHJSum_eq_add_of_dvd (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {l₁ l₂ : ℤ} (hl : (p : ℤ) ∣ l₂ - l₁) (η lam : A) :
    ∃ δ ∈ HPerp A H, vecBHJSum hA hc l₂ η lam = vecBHJSum hA hc l₁ (η + δ) lam ∧
      ((2 * (p : ℤ)) ∣ l₂ - l₁ → (∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) → δ ∈ H) ∧
      ((∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH) →
        Odd p ∨ (Even p ∧ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) → δ ∈ H) := by
  classical
  cases nonempty_fintype (QPerp A H)
  obtain ⟨δ, hδ_perp, hδ_pair, h1, h2⟩ := bHJ_diff_char hA hc hexp hl
  refine ⟨δ, hδ_perp, ?_, h1, h2⟩
  rw [vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [bHJTerm_mk, bHJTerm_mk,
    vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := η) (η₂ := η + δ)
      (by simpa only [sub_add_cancel_left] using (HPerp A H).neg_mem hδ_perp)]
  congr 2
  rw [map_sub (A.toFiniteBilinearModule.pairing τ.1),
    map_sub (A.toFiniteBilinearModule.pairing τ.1),
    A.toFiniteBilinearModule.pairing_add_right, hδ_pair τ.1 τ.2,
    map_sub (A.toFiniteBilinearModule.pairing τ.1), sub_zsmul]
  abel

/-- Repaired second assertion of Lemma 3.7 (`\label{bwelldef}`): `vecBHJSum` is invariant modulo
`2p` unconditionally, and modulo `p` whenever `Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0`. -/
theorem vecBHJSum_eq_of_modEq_two_mul_prime (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) (hcompExp : ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH)
    {l₁ l₂ : ℤ} (hmod : l₁ ≡ l₂ [ZMOD (2 * p : ℕ)]) (η lam : A) :
    vecBHJSum hA hc l₁ η lam = vecBHJSum hA hc l₂ η lam := by
  have hdvd : (2 * (p : ℤ)) ∣ l₂ - l₁ := by exact_mod_cast Int.modEq_iff_dvd.mp hmod
  obtain ⟨δ, _, heq, hδH, _⟩ := vecBHJSum_eq_add_of_dvd hA hc hexp
    ((dvd_mul_left (p : ℤ) 2).trans hdvd) η lam
  have hH_perp : δ ∈ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
    (hδH hdvd hcompExp)
  have heq0 : vecBHJSum hA hc l₁ (η + δ) lam = vecBHJSum hA hc l₁ η lam := by
    classical
    cases nonempty_fintype (QPerp A H)
    rw [vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [bHJTerm_mk, bHJTerm_mk,
      vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := η + δ) (η₂ := η)
        (by simpa only [add_sub_cancel_left] using hH_perp)]
    congr 2; rw [map_sub (A.toFiniteBilinearModule.pairing τ.1),
      A.toFiniteBilinearModule.pairing_add_right,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H τ.1).mp τ.2 δ (hδH hdvd hcompExp),
      add_zero, map_sub (A.toFiniteBilinearModule.pairing τ.1)]
  exact heq0.symm.trans heq.symm

/-- Repaired second assertion of Lemma 3.7 (`\label{bwelldef}`): invariance modulo prime `p`
under `Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0`. -/
theorem vecBHJSum_eq_of_modEq_prime (hA : A.IsNondegenerate) {H HtildePerp : AddSubgroup A}
    {hH : IsQuasiIsotropic A H} (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (hcond : Odd p ∨ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0)
    {l₁ l₂ : ℤ} (hmod : l₁ ≡ l₂ [ZMOD p]) (η lam : A) :
    vecBHJSum hA hc l₁ η lam = vecBHJSum hA hc l₂ η lam := by
  have hcompExp : ∀ x ∈ HtildePerp, p • x ∈ isotropicPart hH := fun x hx ↦
    hc.inf_eq ▸ ⟨hexp x (hc.le_orthogonalComplement hx), HtildePerp.nsmul_mem hx p⟩
  have hdvd : (p : ℤ) ∣ l₂ - l₁ := Int.modEq_iff_dvd.mp hmod
  obtain ⟨δ, _, heq, _, hδH⟩ := vecBHJSum_eq_add_of_dvd hA hc hexp hdvd η lam
  have hcond' : Odd p ∨ (Even p ∧ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) := by
    rcases hcond with hodd | h2q
    · exact Or.inl hodd
    · rcases hp.eq_two_or_odd' with rfl | hodd
      · exact Or.inr ⟨even_two, h2q⟩
      · exact Or.inl hodd
  have hH_mem := hδH hcompExp hcond'
  have hH_perp : δ ∈ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hH_mem
  have heq0 : vecBHJSum hA hc l₁ (η + δ) lam = vecBHJSum hA hc l₁ η lam := by
    classical
    cases nonempty_fintype (QPerp A H)
    rw [vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [bHJTerm_mk, bHJTerm_mk,
      vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := η + δ) (η₂ := η)
        (by simpa only [add_sub_cancel_left] using hH_perp)]
    congr 2; rw [map_sub (A.toFiniteBilinearModule.pairing τ.1),
      A.toFiniteBilinearModule.pairing_add_right,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H τ.1).mp τ.2 δ hH_mem,
      add_zero, map_sub (A.toFiniteBilinearModule.pairing τ.1)]
  exact heq0.symm.trans heq.symm

/-- Erratum 1 counterexample (`\label{bwelldef}`): for `p = 2` on `A = dyadicU 1 ⊥ dyadicCyclic 1 1`
with `H = J = ({0, 1} × {0}) × {0}` (isotropic, `|H⊥/H| = 2`), `l₁ = 0` and `l₂ = 2` satisfy
`0 ≡ 2 [ZMOD 2]` and `η - l • λ ∈ J⊥`, yet `vecBHJSum ... 0 ≠ vecBHJSum ... 2`. -/
theorem bwelldef_counterexample :
    ∃ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate) (H HtildePerp J : AddSubgroup A)
      (hH : IsQuasiIsotropic A H) (hc : IsQuasiIsotropicComplement hH HtildePerp)
      (_hexp : ∀ x ∈ A.toFiniteBilinearModule.orthogonalComplement H, 2 • x ∈ H)
      (_hJH : J ≤ H) (_hJcard : Nat.card J = 2) (η lam : A),
      lam ∉ A.toFiniteBilinearModule.orthogonalComplement J ∧
      η - (0 : ℤ) • lam ∈ A.toFiniteBilinearModule.orthogonalComplement J ∧
      η - (2 : ℤ) • lam ∈ A.toFiniteBilinearModule.orthogonalComplement J ∧
      vecBHJSum hA hc 0 η lam ≠ vecBHJSum hA hc 2 η lam := by
  let A : FiniteQuadraticModule.{0} := (dyadicU 1).prod (dyadicCyclic 1 1)
  have hA : A.IsNondegenerate := (FiniteBilinearModule.isNondegenerate_prod
    (dyadicU 1).toFiniteBilinearModule (dyadicCyclic 1 1).toFiniteBilinearModule).mpr
    ⟨isNondegenerate_dyadicU 1, (isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one⟩
  let H₀ : AddSubgroup (ZMod (2 ^ 1) × ZMod (2 ^ 1)) :=
    (⊤ : AddSubgroup (ZMod (2 ^ 1))).prod (⊥ : AddSubgroup (ZMod (2 ^ 1)))
  let H : AddSubgroup A := H₀.prod (⊥ : AddSubgroup (ZMod (2 ^ 1)))
  have hH_iso : A.IsIsotropic H := by
    rw [A.isIsotropic_def]; rintro ⟨⟨a, b⟩, c⟩ hx
    obtain ⟨hab, hc0⟩ := AddSubgroup.mem_prod.mp hx
    have hb0 : b = 0 := (AddSubgroup.mem_prod.mp hab).2
    have hc0' : c = 0 := AddSubgroup.mem_bot.mp hc0
    change (dyadicU 1).quadratic (a, b) + (dyadicCyclic 1 1).quadratic c = 0
    simp [hb0, hc0']
  have hH : IsQuasiIsotropic A H :=
    (isQuasiIsotropic_iff_le_orthogonalComplement A H).mpr (hH_iso.le_orthogonalComplement A)
  have hH_perp_iff : ∀ x : A, x ∈ A.toFiniteBilinearModule.orthogonalComplement H ↔
      x.1.2 = 0 := fun ⟨⟨a, b⟩, c⟩ ↦ by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; constructor
    · intro h
      have h1 := h ((1, 0), 0) (AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_prod.mpr
        ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩)
      change (dyadicU 1).toFiniteBilinearModule.pairing (a, b) (1, 0) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing c 0 = 0 at h1
      rw [FiniteBilinearModule.pairing_zero_right, add_zero, dyadicU_pairing,
        ZMod.toRatAddCircle_eq_zero] at h1
      simpa using h1
    · rintro rfl ⟨⟨x₁, x₂⟩, y⟩ hy
      obtain ⟨hx, hy0⟩ := AddSubgroup.mem_prod.mp hy
      have hx2 : x₂ = 0 := (AddSubgroup.mem_prod.mp hx).2
      have hy0' : y = 0 := AddSubgroup.mem_bot.mp hy0
      subst hx2; subst hy0'
      change (dyadicU 1).toFiniteBilinearModule.pairing (a, 0) (x₁, 0) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing c 0 = 0
      simp
  let HtildePerp : AddSubgroup A := A.toFiniteBilinearModule.orthogonalComplement H
  have h2all : ∀ x : A, 2 • x = 0 := fun ⟨⟨a, b⟩, c⟩ ↦ by
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    have hc_mul : (2 : ℕ) • c = 0 := by
      let c' : ZMod (2 ^ 1) := c
      change (2 : ℕ) • c' = 0; rw [nsmul_eq_mul]; simp [h2]
    refine Prod.ext (Prod.ext ?_ ?_) hc_mul
    · change (2 : ℕ) • (a : ZMod (2 ^ 1)) = 0; rw [nsmul_eq_mul]; simp [h2]
    · change (2 : ℕ) • (b : ZMod (2 ^ 1)) = 0; rw [nsmul_eq_mul]; simp [h2]
  have hc : IsQuasiIsotropicComplement hH HtildePerp :=
    { isotropicPart_le := (isotropicPart_eq_self_of_isIsotropic hH hH_iso).symm ▸
        ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)
      le_orthogonalComplement := le_rfl
      inf_eq := (inf_of_le_left ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)).trans
        (isotropicPart_eq_self_of_isIsotropic hH hH_iso).symm
      sup_eq := sup_of_le_right ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH) }
  have hexp : ∀ x ∈ A.toFiniteBilinearModule.orthogonalComplement H, 2 • x ∈ H :=
    fun x _ ↦ by rw [h2all x]; exact H.zero_mem
  have hHcard : Nat.card H = 2 := by
    let eH : ZMod (2 ^ 1) ≃ H :=
      { toFun := fun a ↦ ⟨((a, 0), 0), AddSubgroup.mem_prod.mpr
          ⟨AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩⟩
        invFun := fun x ↦ x.1.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨⟨a, b⟩, c⟩, hx⟩
          obtain ⟨hab, hc0⟩ := AddSubgroup.mem_prod.mp hx
          have hb0 : b = 0 := (AddSubgroup.mem_prod.mp hab).2
          have hc0' : c = 0 := AddSubgroup.mem_bot.mp hc0
          subst hb0; subst hc0'; rfl }
    rw [← Nat.card_congr eH, Nat.card_zmod]; norm_num
  let lam : A := ((0, (1 : ZMod (2 ^ 1))), (0 : ZMod (2 ^ 1)))
  let η : A := 0
  have hlam_notMem : lam ∉ A.toFiniteBilinearModule.orthogonalComplement H := by
    rw [hH_perp_iff]; decide
  have h0_mem : η - (0 : ℤ) • lam ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
    rw [zero_smul, sub_zero]
    exact (A.toFiniteBilinearModule.orthogonalComplement H).zero_mem
  have h2_mem : η - (2 : ℤ) • lam ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
    change η - ((2 : ℕ) : ℤ) • lam ∈ _
    rw [natCast_zsmul, h2all lam, sub_self]; exact zero_mem _
  refine ⟨A, hA, H, HtildePerp, H, hH, hc, hexp, le_rfl, hHcard, η, lam,
    hlam_notMem, h0_mem, h2_mem, ?_⟩
  intro heq
  have hQcard : Nat.card (QPerp A H) = 2 := by
    let ePerp : ZMod (2 ^ 1) × ZMod (2 ^ 1) ≃ HPerp A H :=
      { toFun := fun p ↦ ⟨((p.1, 0), p.2), (hH_perp_iff _).mpr rfl⟩
        invFun := fun x ↦ (x.1.1.1, x.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext (Prod.ext rfl
          ((hH_perp_iff x.1).mp x.2).symm) rfl) }
    have hPcard : Nat.card (HPerp A H) = 4 := by
      rw [← Nat.card_congr ePerp, Nat.card_prod, Nat.card_zmod]; norm_num
    have hle : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
    have hsub : Nat.card (H.addSubgroupOf (HPerp A H)) = 2 := by
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv, hHcard]
    have hmul : Nat.card (H.addSubgroupOf (HPerp A H)) * Nat.card (QPerp A H) =
        Nat.card (HPerp A H) := by
      simpa only [AddSubgroup.index_eq_card] using (H.addSubgroupOf (HPerp A H)).card_mul_index
    rw [hsub, hPcard] at hmul
    exact Nat.mul_left_cancel (by decide : 0 < 2) (hmul.trans (by norm_num))
  let x₀ : A := ((0, (1 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1)))
  let τ₁ : A := ((0, (0 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1)))
  have hτ₁_mem : τ₁ ∈ HPerp A H := (hH_perp_iff τ₁).mpr rfl
  let q₁ : QPerp A H := QuotientAddGroup.mk ⟨τ₁, hτ₁_mem⟩
  have hq_vanish : ∀ (l : ℤ) (q : QPerp A H), q ≠ q₁ →
      bHJTerm hA hc l η lam q x₀ = 0 := fun l q hq ↦ by
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, hτ⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hb : b = 0 := (hH_perp_iff _).mp hτ
    subst hb
    have hc0 : (c : ZMod (2 ^ 1)) = 0 := by
      let c' : ZMod (2 ^ 1) := c
      have hcv : c'.val = 0 ∨ c'.val = 1 := by have := ZMod.val_lt c'; omega
      change c' = 0
      rw [← ZMod.natCast_zmod_val c']
      rcases hcv with h0 | h1
      · simp [h0]
      · exfalso; apply hq; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
        change (((a, (0 : ZMod (2 ^ 1))), c) : A) - τ₁ ∈ H
        rw [show c = (c'.val : ZMod (2 ^ 1)) from (ZMod.natCast_zmod_val c').symm, h1, Nat.cast_one,
          show (((a, (0 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1))) : A) - τ₁ =
            ((a, (0 : ZMod (2 ^ 1))), (0 : ZMod (2 ^ 1))) from
            Prod.ext (Prod.ext (sub_zero _) (sub_zero _)) (sub_self _)]
        exact AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_prod.mpr
          ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩
    subst hc0
    rw [bHJTerm_mk, Pi.smul_apply, smul_eq_mul, vecH_apply_of_sub_notMem, mul_zero]
    intro hxH
    obtain ⟨_, h2⟩ := AddSubgroup.mem_prod.mp hxH
    have h2' := AddSubgroup.mem_bot.mp h2
    change ((1 : ZMod (2 ^ 1)) - ((0 : ZMod (2 ^ 1)) + 0)) = 0 at h2'
    rw [add_zero, sub_zero] at h2'
    exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h2'
  have hvec_q1 : vecH A H η (lam + τ₁) x₀ = (√(Nat.card H) : ℂ)⁻¹ := by
    have hxH : x₀ - (lam + τ₁) ∈ H := by
      have hsum : lam + τ₁ = x₀ := Prod.ext (Prod.ext (add_zero _) (add_zero _)) (zero_add _)
      rw [hsum, sub_self]; exact H.zero_mem
    rw [vecH_apply_of_sub_mem hxH, FiniteBilinearModule.pairing_zero_right,
      AddChar.map_zero_eq_one, mul_one]
  have hval := congrFun heq x₀
  classical
  cases nonempty_fintype (QPerp A H)
  simp only [vecBHJSum, Pi.smul_apply, smul_eq_mul, finsum_eq_sum_of_fintype, Finset.sum_apply,
    Finset.sum_eq_single q₁ (fun q _ hq ↦ hq_vanish _ q hq)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hval
  rw [bHJTerm_mk, bHJTerm_mk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hvec_q1,
    xiLComp_of_even hA hc (by decide : Even (0 : ℤ)),
    xiLComp_of_even hA hc (by decide : Even (2 : ℤ)), sub_zero, zero_smul,
    FiniteBilinearModule.pairing_zero_right, zero_add, AddChar.map_zero_eq_one, one_mul,
    zero_add] at hval
  have hqτ₁ : (2 : ℤ) • A.quadratic τ₁ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (2 : ℤ) • ((dyadicU 1).quadratic (0, 0) +
      (dyadicCyclic 1 1).quadratic (1 : ZMod (2 ^ 1))) = _
    rw [dyadicU_quadratic, MulZeroClass.mul_zero, map_zero, zero_add,
      show (1 : ZMod (2 ^ 1)) = ((1 : ℤ) : ZMod (2 ^ 1)) from Int.cast_one.symm,
      dyadicCyclic_quadratic_intCast, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    norm_num
  rw [hqτ₁, TauCeti.expCircle_one_div_two] at hval
  have hne0 : (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹ ≠ 0 := by
    rw [hQcard, hHcard]
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  apply hne0
  calc (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹
      = ((2 : ℂ)⁻¹) * ((√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹ -
          (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (-1 * (√(Nat.card H) : ℂ)⁻¹)) := by ring
    _ = 0 := by rw [hval, sub_self, mul_zero]

/-! ### Corollary 3.8 (`\label{basisTl}`): invariances and orthonormality of `vecBHJ` -/

section BasisTl
variable {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
  {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
  (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)

private lemma weilInner_sum_right_aux {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [FiniteQuadraticModule.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using
    Finset.sum_comm

theorem vecBHJ_of_mem_perp {η lam : A} (hlam : lam ∈ HPerp A J) :
    vecBHJ hA hc hp hJ η lam = vecH A H η lam := ite_eq_left hlam

theorem vecBHJ_of_notMem_perp {η lam : A} (hlam : lam ∉ HPerp A J) :
    vecBHJ hA hc hp hJ η lam = vecBHJSum hA hc (bParam hA hp hJ η lam) η lam := ite_eq_right hlam

/-- Corollary 3.8 (case `λ ∈ J⊥`): `vecBHJ` depends only on `η` modulo `H⊥`. -/
theorem vecBHJ_eq_of_sub_mem_orthogonalComplement_of_mem_perp {η₁ η₂ lam : A}
    (hlam : lam ∈ HPerp A J) (hη : η₁ - η₂ ∈ HPerp A H) :
    vecBHJ hA hc hp hJ η₁ lam = vecBHJ hA hc hp hJ η₂ lam := by
  rw [vecBHJ_of_mem_perp hA hc hp hJ hlam, vecBHJ_of_mem_perp hA hc hp hJ hlam]
  exact vecH_eq_of_sub_mem_orthogonalComplement hη

/-- Corollary 3.8 (case `λ ∈ J⊥`): adding `δ ∈ H` to `λ` scales by `e(-(δ, η))`. -/
theorem vecBHJ_add_mem_sub_of_mem_perp (hJH : J ≤ H) {η lam δ : A}
    (hlam : lam ∈ HPerp A J) (hδ : δ ∈ H) :
    vecBHJ hA hc hp hJ η (lam + δ) =
      expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecBHJ hA hc hp hJ η lam := by
  have hH_le_Jperp : H ≤ HPerp A J :=
    ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH).trans
      (A.toFiniteBilinearModule.orthogonalComplement_anti hJH)
  rw [vecBHJ_of_mem_perp hA hc hp hJ ((HPerp A J).add_mem hlam (hH_le_Jperp hδ)),
    vecBHJ_of_mem_perp hA hc hp hJ hlam]
  exact vecH_add_mem η lam hδ

/-- Corollary 3.8 (case `λ ∉ J⊥`): `vecBHJ` depends only on `η` modulo `H`. -/
theorem vecBHJ_eq_of_sub_mem_sub (hJH : J ≤ H) {η₁ η₂ lam : A}
    (hlam : lam ∉ HPerp A J) (hη : η₁ - η₂ ∈ H) :
    vecBHJ hA hc hp hJ η₁ lam = vecBHJ hA hc hp hJ η₂ lam := by
  have hη_perp : η₁ - η₂ ∈ HPerp A H :=
    (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hη
  have hη_Jperp : η₁ - η₂ ∈ HPerp A J :=
    A.toFiniteBilinearModule.orthogonalComplement_anti hJH hη_perp
  have hl : bParam hA hp hJ η₁ lam = bParam hA hp hJ η₂ lam :=
    bParam_eq_of_sub_mem hA hp hJ hη_Jperp (sub_self lam ▸ zero_mem _)
  rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam, vecBHJ_of_notMem_perp hA hc hp hJ hlam, ← hl]
  classical
  cases nonempty_fintype (QPerp A H)
  rw [vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [bHJTerm_mk, bHJTerm_mk, vecH_eq_of_sub_mem_orthogonalComplement hη_perp]
  congr 2; rw [map_sub (A.toFiniteBilinearModule.pairing τ.1),
    map_sub (A.toFiniteBilinearModule.pairing τ.1)]
  have hp_eq := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H τ.1).mp τ.2 _ hη
  rw [A.toFiniteBilinearModule.pairing_comm, map_sub] at hp_eq
  have hp_eq' : A.toFiniteBilinearModule.pairing η₁ τ.1 =
      A.toFiniteBilinearModule.pairing η₂ τ.1 := sub_eq_zero.mp hp_eq
  rw [A.toFiniteBilinearModule.pairing_comm τ.1 η₁,
    A.toFiniteBilinearModule.pairing_comm τ.1 η₂, hp_eq']

/-- Corollary 3.8 (case `λ ∉ J⊥`): adding `δ ∈ H⊥` to `λ` shifts `η` by `-l • δ` up to phase. -/
theorem vecBHJ_add_mem_orthogonalComplement (hJH : J ≤ H) {η lam δ : A}
    (hlam : lam ∉ HPerp A J) (hδ : δ ∈ HPerp A H) :
    let l := bParam hA hp hJ η lam
    vecBHJ hA hc hp hJ η (lam + δ) =
      expCircle (l • A.quadratic δ - A.toFiniteBilinearModule.pairing δ (η - xiLComp hA hc l)) •
        vecBHJ hA hc hp hJ (η - l • δ) lam := by
  intro l
  have hδ_Jperp : δ ∈ HPerp A J :=
    A.toFiniteBilinearModule.orthogonalComplement_anti hJH hδ
  have hlamδ : lam + δ ∉ HPerp A J := fun h ↦
    hlam (by simpa only [add_sub_cancel_right] using (HPerp A J).sub_mem h hδ_Jperp)
  have hl1 : bParam hA hp hJ η (lam + δ) = l := bParam_eq_of_sub_mem hA hp hJ
    (sub_self η ▸ zero_mem _) (by simpa only [add_sub_cancel_left] using hδ_Jperp)
  have hl2 : bParam hA hp hJ (η - l • δ) lam = l := bParam_eq_of_sub_mem hA hp hJ
    (by
      simpa only [sub_sub_cancel_left] using
        (HPerp A J).neg_mem ((HPerp A J).zsmul_mem hδ_Jperp l))
    (sub_self lam ▸ zero_mem _)
  rw [vecBHJ_of_notMem_perp hA hc hp hJ hlamδ, vecBHJ_of_notMem_perp hA hc hp hJ hlam, hl1, hl2]
  classical
  cases nonempty_fintype (QPerp A H)
  let qδ : QPerp A H := QuotientAddGroup.mk ⟨δ, hδ⟩
  rw [vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, smul_smul,
    mul_comm (expCircle _), ← smul_smul]
  congr 1; rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft qδ) _ _ fun q ↦ ?_
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hmk : qδ + QuotientAddGroup.mk τ = QuotientAddGroup.mk ⟨δ + τ.1,
      (HPerp A H).add_mem hδ τ.2⟩ := rfl
  rw [Equiv.coe_addLeft]
  change bHJTerm hA hc l η (lam + δ) (QuotientAddGroup.mk τ) =
    expCircle (l • A.quadratic δ - A.toFiniteBilinearModule.pairing δ (η - xiLComp hA hc l)) •
      bHJTerm hA hc l (η - l • δ) lam (qδ + QuotientAddGroup.mk τ)
  rw [hmk, bHJTerm_mk, bHJTerm_mk, smul_smul, ← AddChar.map_add_eq_mul,
    show lam + (δ + τ.1) = (lam + δ) + τ.1 by abel,
    vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := η - l • δ) (η₂ := η)
      (by simpa only [sub_sub_cancel_left] using
        (HPerp A H).neg_mem ((HPerp A H).zsmul_mem hδ l))]
  dsimp only
  congr 2
  have h2qδ : (2 : ℤ) • A.quadratic δ = A.toFiniteBilinearModule.pairing δ δ := by
    rw [two_zsmul, ← two_nsmul, ← QuadraticMap.polar_self, A.polar_eq_pairing]
  rw [A.toFiniteBilinearModule.pairing_add_left, QuadraticMap.map_add A.quadratic,
    A.polar_eq_pairing, smul_add, smul_add,
    show η - l • δ - xiLComp hA hc l = (η - xiLComp hA hc l) - l • δ by abel,
    map_sub (A.toFiniteBilinearModule.pairing δ) (η - xiLComp hA hc l),
    map_sub (A.toFiniteBilinearModule.pairing τ.1) (η - xiLComp hA hc l),
    map_zsmul, map_zsmul, A.toFiniteBilinearModule.pairing_comm τ.1 δ,
    ← h2qδ, two_zsmul, smul_add]
  abel

/-- Corollary 3.8: every `vecBHJ` has unit norm under `A.weilInner`. -/
@[simp] theorem weilInner_vecBHJ_self (η lam : A) :
    A.weilInner (vecBHJ hA hc hp hJ η lam) (vecBHJ hA hc hp hJ η lam) = 1 := by
  by_cases hlam : lam ∈ HPerp A J
  · rw [vecBHJ_of_mem_perp hA hc hp hJ hlam, weilInner_vecH_self]
  · rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam, vecBHJSum_eq_mpT_zpow_vecH_perp,
      weilInner_smul_left, weilInner_smul_right, weilInner_weilRep, weilInner_vecH_self, mul_one,
      mul_comm (starRingEnd ℂ _), mul_conj, Complex.normSq_eq_norm_sq, norm_expCircle, one_pow,
      ofReal_one]

/-- Corollary 3.8: full orthogonality and inner-product formula for `vecBHJ`. -/
theorem weilInner_vecBHJ (hJH : J ≤ H) (η₁ lam₁ η₂ lam₂ : A) :
    A.weilInner (vecBHJ hA hc hp hJ η₁ lam₁) (vecBHJ hA hc hp hJ η₂ lam₂) =
      @ite ℂ (lam₁ ∈ HPerp A J) (Classical.propDecidable _)
        (@ite ℂ (lam₂ ∈ HPerp A J) (Classical.propDecidable _)
          (A.weilInner (vecH A H η₁ lam₁) (vecH A H η₂ lam₂)) 0)
        (@ite ℂ (lam₂ ∈ HPerp A J) (Classical.propDecidable _) 0
          (@ite ℂ (lam₁ - lam₂ ∈ HPerp A H ∧
              η₁ - bParam hA hp hJ η₁ lam₁ • (lam₁ - lam₂) - η₂ ∈ H)
            (Classical.propDecidable _)
            (expCircle (A.toFiniteBilinearModule.pairing (lam₁ - lam₂)
              (η₁ - xiLComp hA hc (bParam hA hp hJ η₁ lam₁)) -
              bParam hA hp hJ η₁ lam₁ • A.quadratic (lam₁ - lam₂))) 0)) := by
  classical
  have hH_le_Jperp : H ≤ HPerp A J :=
    ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH).trans
      (A.toFiniteBilinearModule.orthogonalComplement_anti hJH)
  have hHperp_le_Jperp : HPerp A H ≤ HPerp A J :=
    A.toFiniteBilinearModule.orthogonalComplement_anti hJH
  have hmixed : ∀ {u₁ v₁ u₂ v₂ : A}, v₁ ∈ HPerp A J → v₂ ∉ HPerp A J →
      A.weilInner (vecBHJ hA hc hp hJ u₁ v₁) (vecBHJ hA hc hp hJ u₂ v₂) = 0 := by
    intro u₁ v₁ u₂ v₂ hv₁ hv₂
    cases nonempty_fintype A; cases nonempty_fintype (QPerp A H)
    rw [vecBHJ_of_mem_perp hA hc hp hJ hv₁, vecBHJ_of_notMem_perp hA hc hp hJ hv₂,
      vecBHJSum, finsum_eq_sum_of_fintype, weilInner_smul_right,
      weilInner_sum_right_aux, Finset.sum_eq_zero, mul_zero]
    intro q _
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [bHJTerm_mk, weilInner_smul_right, weilInner_vecH, ite_eq_right, mul_zero]
    rintro ⟨hdiff, _⟩
    have hv2_mem : v₂ ∈ HPerp A J := by
      have h1 : v₂ + τ.1 - v₁ ∈ HPerp A J := hH_le_Jperp hdiff
      have h2 : v₂ = (v₂ + τ.1 - v₁) + v₁ - τ.1 := by abel
      rw [h2]; exact (HPerp A J).sub_mem ((HPerp A J).add_mem h1 hv₁) (hHperp_le_Jperp τ.2)
    exact hv₂ hv2_mem
  by_cases h₁ : lam₁ ∈ HPerp A J
  · rw [ite_eq_left h₁]
    by_cases h₂ : lam₂ ∈ HPerp A J
    · rw [ite_eq_left h₂, vecBHJ_of_mem_perp hA hc hp hJ h₁, vecBHJ_of_mem_perp hA hc hp hJ h₂]
    · rw [ite_eq_right h₂]; exact hmixed h₁ h₂
  · rw [ite_eq_right h₁]
    by_cases h₂ : lam₂ ∈ HPerp A J
    · rw [ite_eq_left h₂, ← conj_weilInner, hmixed h₂ h₁, map_zero]
    · rw [ite_eq_right h₂]
      by_cases hdiff : lam₁ - lam₂ ∈ HPerp A H
      · set δ := lam₁ - lam₂
        set l := bParam hA hp hJ η₁ lam₁
        have hlam1_eq : lam₁ = lam₂ + δ := by dsimp [δ]; abel
        have hadd_phase : bParam hA hp hJ η₁ lam₂ = l :=
          bParam_eq_of_sub_mem hA hp hJ (sub_self η₁ ▸ zero_mem _)
            (by simpa only [δ, neg_sub] using (HPerp A J).neg_mem (hHperp_le_Jperp hdiff))
        have hbp_sub : bParam hA hp hJ (η₁ - l • δ) lam₂ = l :=
          (bParam_eq_of_sub_mem hA hp hJ (η₁ := η₁ - l • δ) (η₂ := η₁)
            (by simpa only [sub_sub_cancel_left] using
              (HPerp A J).neg_mem ((HPerp A J).zsmul_mem (hHperp_le_Jperp hdiff) l))
            (sub_self lam₂ ▸ zero_mem _)).trans hadd_phase
        have hshift := vecBHJ_add_mem_orthogonalComplement hA hc hp hJ hJH h₂ hdiff (η := η₁)
        dsimp only at hshift
        rw [hadd_phase] at hshift
        conv_lhs => rw [hlam1_eq, hshift]
        rw [weilInner_smul_left, ← expCircle_neg, neg_sub]
        have heq_l : vecBHJ hA hc hp hJ (η₁ - l • δ) lam₂ =
            vecBHJSum hA hc l (η₁ - l • δ) lam₂ := by
          rw [vecBHJ_of_notMem_perp hA hc hp hJ h₂, hbp_sub]
        by_cases hη : η₁ - l • δ - η₂ ∈ H
        · have hη_perp : η₁ - l • δ - η₂ ∈ HPerp A H :=
            (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hη
          have hη_Jperp : η₁ - l • δ - η₂ ∈ HPerp A J := hHperp_le_Jperp hη_perp
          have hl2 : bParam hA hp hJ η₂ lam₂ = l := by
            rw [← hbp_sub]
            exact (bParam_eq_of_sub_mem hA hp hJ hη_Jperp (sub_self lam₂ ▸ zero_mem _)).symm
          have hinner_eq : A.weilInner (vecBHJ hA hc hp hJ (η₁ - l • δ) lam₂)
              (vecBHJ hA hc hp hJ η₂ lam₂) = 1 := by
            rw [vecBHJ_of_notMem_perp hA hc hp hJ h₂, vecBHJ_of_notMem_perp hA hc hp hJ h₂,
              hbp_sub, hl2, vecBHJSum_eq_mpT_zpow_vecH_perp, vecBHJSum_eq_mpT_zpow_vecH_perp,
              weilInner_smul_left, weilInner_smul_right, weilInner_weilRep, weilInner_vecH]
            have hcond_Hperp : lam₂ - lam₂ ∈ HPerp A H ∧
                (η₁ - l • δ - l • lam₂ - xiLComp hA hc l) -
                  (η₂ - l • lam₂ - xiLComp hA hc l) ∈
                  A.toFiniteBilinearModule.orthogonalComplement (HPerp A H) := by
              refine ⟨by rw [sub_self]; exact (HPerp A H).zero_mem, ?_⟩
              rw [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
                  A.toFiniteBilinearModule hA H]
              simpa only [sub_sub_sub_cancel_right] using hη
            rw [ite_eq_left hcond_Hperp, sub_self, FiniteBilinearModule.pairing_zero_left,
              neg_zero, AddChar.map_zero_eq_one, mul_one, mul_comm (starRingEnd ℂ _), mul_conj,
              Complex.normSq_eq_norm_sq, norm_expCircle, one_pow, ofReal_one]
          rw [hinner_eq, mul_one, ite_eq_left ⟨hdiff, hη⟩]
        · have hzero : A.weilInner (vecBHJ hA hc hp hJ (η₁ - l • δ) lam₂)
              (vecBHJ hA hc hp hJ η₂ lam₂) = 0 := by
            by_cases hηperp : η₁ - l • δ - η₂ ∈ HPerp A H
            · have hl2 : bParam hA hp hJ η₂ lam₂ = l := by
                rw [← hbp_sub]
                exact (bParam_eq_of_sub_mem hA hp hJ (hHperp_le_Jperp hηperp)
                  (sub_self lam₂ ▸ zero_mem _)).symm
              rw [vecBHJ_of_notMem_perp hA hc hp hJ h₂, vecBHJ_of_notMem_perp hA hc hp hJ h₂,
                hbp_sub, hl2, vecBHJSum_eq_mpT_zpow_vecH_perp, vecBHJSum_eq_mpT_zpow_vecH_perp,
                weilInner_smul_left, weilInner_smul_right, weilInner_weilRep, weilInner_vecH,
                ite_eq_right, mul_zero, mul_zero]
              rintro ⟨_, hbad⟩
              rw [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
                  A.toFiniteBilinearModule hA H,
                show (η₁ - l • δ - l • lam₂ - xiLComp hA hc l) -
                  (η₂ - l • lam₂ - xiLComp hA hc l) = η₁ - l • δ - η₂ by abel] at hbad
              exact hη hbad
            · cases nonempty_fintype (QPerp A H)
              rw [heq_l, vecBHJ_of_notMem_perp hA hc hp hJ h₂, vecBHJSum, vecBHJSum,
                finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
                weilInner_smul_left, weilInner_smul_right, weilInner_sum_right_aux,
                Finset.sum_eq_zero, mul_zero, mul_zero]
              intro q₂ _
              obtain ⟨τ₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
              rw [bHJTerm_mk, weilInner_smul_right, ← conj_weilInner,
                weilInner_sum_right_aux, Finset.sum_eq_zero, map_zero, mul_zero]
              intro q₁ _
              obtain ⟨τ₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
              rw [bHJTerm_mk, weilInner_smul_right, weilInner_vecH, ite_eq_right, mul_zero]
              rintro ⟨_, hbad⟩
              exact hηperp (by simpa only [neg_sub] using (HPerp A H).neg_mem hbad)
          rw [hzero, mul_zero, ite_eq_right (fun h ↦ hη h.2)]
      · have hzero : A.weilInner (vecBHJ hA hc hp hJ η₁ lam₁)
            (vecBHJ hA hc hp hJ η₂ lam₂) = 0 := by
          cases nonempty_fintype (QPerp A H)
          rw [vecBHJ_of_notMem_perp hA hc hp hJ h₁, vecBHJ_of_notMem_perp hA hc hp hJ h₂,
            vecBHJSum, vecBHJSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
            weilInner_smul_left, weilInner_smul_right, weilInner_sum_right_aux,
            Finset.sum_eq_zero, mul_zero, mul_zero]
          intro q₂ _
          obtain ⟨τ₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
          rw [bHJTerm_mk, weilInner_smul_right, ← conj_weilInner,
            weilInner_sum_right_aux, Finset.sum_eq_zero, map_zero, mul_zero]
          intro q₁ _
          obtain ⟨τ₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
          rw [bHJTerm_mk, weilInner_smul_right, weilInner_vecH, ite_eq_right, mul_zero]
          rintro ⟨hsub, _⟩
          have hmem : lam₁ - lam₂ ∈ HPerp A H := by
            have hH_le : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
            have heq_sub : lam₁ - lam₂ = (lam₁ + τ₁.1 - (lam₂ + τ₂.1)) + (τ₂.1 - τ₁.1) := by abel
            rw [heq_sub]
            exact (HPerp A H).add_mem (hH_le hsub) ((HPerp A H).sub_mem τ₂.2 τ₁.2)
          exact hdiff hmem
        rw [hzero, ite_eq_right (fun h ↦ hdiff h.1)]

end BasisTl

end VecBHJSection
end Papers.arxiv_2106_03247
