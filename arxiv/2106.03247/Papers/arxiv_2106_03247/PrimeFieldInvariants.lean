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

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
public import Papers.arxiv_2106_03247.PrimeFieldSubspaceOrbits

import PaperLib.LinearAlgebra.FiniteBilinearModule.Subquotient
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Prod

/-!
# Invariant Vector Dimensions for Discriminant Forms over Prime Fields (Theorem 5.6)

Section 5 (`\label{InvVect}`, Theorem 5.6 `\label{Fpvs}`) of Shaul Zemel, *Integral Bases and
Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `finrank_weilInvariantSubspace_prime_field_qBinom`: Gaussian `q`-binomial form
  `dim ℂ[D]^{inv} = p^r (p - 1) binom(d, 2)_p + binom(d, 1)_p + δ_{r, 0}`.
- `finrank_weilInvariantSubspace_prime_field`: Theorem 5.6 (`\label{Fpvs}`),
  `dim ℂ[D]^{inv} = p^r ((p^d - 1)(p^{d-1} - 1) / (p^2 - 1)) + (p^d - 1) / (p - 1) + δ_{r, 0}`.
- `primeFieldInvariants_witness_odd_d2_r1`, `primeFieldInvariants_witness_dyadic_d1_r2`: joint
  intended-domain witnesses on `(H(ZMod 3) ⊥ H(ZMod 3)) ⊥ q_1^{(3)}(3)` (`p = 3, d = 2, r = 1`,
  `dim = 10`) and `u^{(2)}(2) ⊥ v^{(2)}(2)` (`p = 2, d = 1, r = 2`, `dim = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex TauCeti TauCeti.FiniteQuadraticModule

universe u

/-! ## Gaussian `q`-Binomial Quotients and Divisibility Helpers -/

section QBinomDiv

private lemma qBinom_one_eq_div {p : ℕ} (hp : p.Prime) (d : ℕ) :
    qBinom p d 1 = (p ^ d - 1) / (p - 1) :=
  Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt hp.one_lt)
    (qBinom_one_right_mul_sub_one p d)

private lemma qBinom_two_mul_sub_one_eq_div {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (p - 1) * qBinom p d 2 = (p ^ d - 1) * (p ^ (d - 1) - 1) / (p ^ 2 - 1) := by
  have hp2 : p ^ 2 - 1 ≠ 0 := by
    have := hp.two_le
    exact Nat.sub_ne_zero_of_lt (by nlinarith)
  have hmul : (p - 1) * qBinom p d 2 * (p ^ 2 - 1) = (p ^ d - 1) * (p ^ (d - 1) - 1) := by
    calc (p - 1) * qBinom p d 2 * (p ^ 2 - 1)
        = (p - 1) * (qBinom p d 2 * (p ^ 2 - 1)) := mul_assoc _ _ _
      _ = (p - 1) * (qBinom p d 1 * (p ^ (d - 1) - 1)) := by rw [qBinom_mul_pow_sub_one p d 1]
      _ = (qBinom p d 1 * (p - 1)) * (p ^ (d - 1) - 1) := by ring
      _ = (p ^ d - 1) * (p ^ (d - 1) - 1) := by rw [qBinom_one_right_mul_sub_one]
  exact Nat.eq_div_of_mul_eq_left hp2 hmul

/-- Exact divisibility of `p ^ d - 1` by `p - 1`. -/
theorem prime_sub_one_dvd_pow_sub_one (p d : ℕ) : p - 1 ∣ p ^ d - 1 :=
  ⟨qBinom p d 1, by rw [← qBinom_one_right_mul_sub_one, mul_comm]⟩

/-- Exact divisibility of `(p ^ d - 1) * (p ^ (d - 1) - 1)` by `p ^ 2 - 1`. -/
theorem prime_sq_sub_one_dvd_prod_pow_sub_one (p d : ℕ) :
    p ^ 2 - 1 ∣ (p ^ d - 1) * (p ^ (d - 1) - 1) :=
  ⟨(p - 1) * qBinom p d 2, by
    calc (p ^ d - 1) * (p ^ (d - 1) - 1)
        = (qBinom p d 1 * (p - 1)) * (p ^ (d - 1) - 1) := by rw [qBinom_one_right_mul_sub_one]
      _ = (p - 1) * (qBinom p d 1 * (p ^ (d - 1) - 1)) := by ring
      _ = (p - 1) * (qBinom p d 2 * (p ^ 2 - 1)) := by rw [qBinom_mul_pow_sub_one p d 1]
      _ = (p ^ 2 - 1) * ((p - 1) * qBinom p d 2) := by ring⟩

end QBinomDiv

/-! ## Theorem 5.6 (`\label{Fpvs}`) -/

section PrimeFieldFormula

/-- Gaussian `q`-binomial formulation of Theorem 5.6 (`\label{Fpvs}`): for a nondegenerate finite
quadratic module `D` of prime exponent `p` (with index `II` when `p = 2`), maximal isotropic
subgroup `H` of cardinality `p^d`, and anisotropic quotient `H⊥/H` of cardinality `p^r`,
`dim ℂ[D]^{inv} = p^r (p - 1) binom(d, 2)_p + binom(d, 1)_p + δ_{r, 0}`. -/
theorem finrank_weilInvariantSubspace_prime_field_qBinom {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H : AddSubgroup D} (hH_max : Maximal D.IsIsotropic H)
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) {d r : ℕ} (hHd : Nat.card H = p ^ d)
    (hAr : Nat.card (D.orthogonalQuotient H hH_max.prop) = p ^ r) :
    Module.finrank ℂ (weilInvariantSubspace D hD) =
      p ^ r * (p - 1) * qBinom p d 2 + qBinom p d 1 + (if r = 0 then 1 else 0) := by
  induction d generalizing D hD H hH_max hexp hII hAr with
  | zero =>
    rw [pow_zero] at hHd
    have hSubH : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hH_bot : H = ⊥ := by
      ext x
      rw [AddSubgroup.mem_bot]
      exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (0 : H)),
        fun hx ↦ hx ▸ H.zero_mem⟩
    have hAniso : D.IsAnisotropic := by
      rw [isAnisotropic_iff_forall_isIsotropic_eq_bot]
      intro K hK
      have hHK : H ≤ K := hH_bot ▸ bot_le
      exact (le_antisymm (hH_max.2 hK hHK) hHK).trans hH_bot
    have hD_card : Nat.card D = p ^ r := by
      have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq D hD hH_max.prop
      rw [hAr, hHd, one_pow, mul_one] at hmul
      exact hmul.symm
    rw [show qBinom p 0 2 = 0 from rfl, show qBinom p 0 1 = 0 from rfl, mul_zero, add_zero,
      zero_add]
    by_cases hr : r = 0
    · subst hr
      rw [ite_eq_left rfl]
      rw [pow_zero] at hD_card
      have : Subsingleton D := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact finrank_weilInvariantSubspace_of_subsingleton hD
    · rw [ite_eq_right hr]
      have hD_gt : 1 < Nat.card D := by
        rw [hD_card]
        exact Nat.one_lt_pow hr hp.one_lt
      have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp hD_gt
      rw [weilInvariantSubspace_eq_bot_of_isAnisotropic hD hAniso, finrank_bot]
  | succ d ih =>
    have hH_gt : 1 < Nat.card H := by
      rw [hHd]
      exact Nat.one_lt_pow (Nat.succ_ne_zero d) hp.one_lt
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hH_gt
    obtain ⟨x, hx0⟩ := exists_ne (0 : H)
    have hxH : x.1 ∈ H := x.2
    have hxD0 : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    let J : AddSubgroup D := AddSubgroup.zmultiples x.1
    have hJH : J ≤ H := AddSubgroup.zmultiples_le.mpr hxH
    have hord : addOrderOf x.1 = p := by
      have hdvd : addOrderOf x.1 ∣ p := addOrderOf_dvd_of_nsmul_eq_zero (hexp x.1)
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hxD0
      · exact hp_eq
    have hJ_card : Nat.card J = p := (Nat.card_zmultiples x.1).trans hord
    let hJ_iso : D.IsIsotropic J := hH_max.prop.mono D hJH
    let B := D.orthogonalQuotient J hJ_iso
    have hB : B.IsNondegenerate := hD.isNondegenerate_orthogonalQuotient D hJ_iso
    have hexpB : ∀ y : B, p • y = 0 := fun y ↦ by
      induction y using orthogonalQuotient_induction_on with
      | mk z =>
        have hz0 : p • z = 0 := Subtype.ext (hexp z.1)
        rw [← map_nsmul, hz0, map_zero]
    have hIIB : p = 2 → ∀ γ : B, 2 • B.quadratic γ = 0 := fun hp2 γ ↦ by
      induction γ using orthogonalQuotient_induction_on with
      | mk z =>
        rw [D.orthogonalQuotient_quadratic_mk]
        exact hII hp2 z.1
    let Hbar : AddSubgroup B :=
      (H.addSubgroupOf (D.toFiniteBilinearModule.orthogonalComplement J)).map
        (D.orthogonalQuotientMk J hJ_iso)
    have hH_le_Jperp : H ≤ D.toFiniteBilinearModule.orthogonalComplement J :=
      IsIsotropic.le_orthogonalComplement_of_le hH_max.prop hJH
    have hHbar_iso : B.IsIsotropic Hbar := hH_max.prop.map_orthogonalQuotientMk hJ_iso
    let eTower := orthogonalQuotientTowerIsometry hJ_iso hH_max.prop hJH
    have hHbar_max : Maximal B.IsIsotropic Hbar := by
      have hAnisoA : (D.orthogonalQuotient H hH_max.prop).IsAnisotropic :=
        (isAnisotropic_orthogonalQuotient_iff_maximal hH_max.prop).mpr hH_max
      have hAnisoB : (B.orthogonalQuotient Hbar hHbar_iso).IsAnisotropic :=
        (eTower.isAnisotropic_iff).mpr hAnisoA
      exact (isAnisotropic_orthogonalQuotient_iff_maximal hHbar_iso).mp hAnisoB
    have hHbar_Ar : Nat.card (B.orthogonalQuotient Hbar hHbar_max.prop) = p ^ r :=
      (Nat.card_congr eTower.toLinearEquiv.toEquiv).trans hAr
    have hHbar_card : Nat.card Hbar = p ^ d := by
      let πH : H →+ B := (D.orthogonalQuotientMk J hJ_iso).comp (AddSubgroup.inclusion hH_le_Jperp)
      have hrange : πH.range = Hbar := by
        ext b
        constructor
        · rintro ⟨⟨y, hyH⟩, rfl⟩
          exact ⟨⟨y, hH_le_Jperp hyH⟩, hyH, rfl⟩
        · rintro ⟨⟨y, hyperp⟩, hyH, rfl⟩
          exact ⟨⟨y, hyH⟩, rfl⟩
      have hker : Nat.card πH.ker = p := by
        have heq_ker : Nat.card πH.ker = Nat.card J := Nat.card_congr
          { toFun := fun z ↦ ⟨z.1.1, (D.orthogonalQuotientMk_eq_zero_iff J hJ_iso
              ⟨z.1.1, hH_le_Jperp z.1.2⟩).mp z.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hJH y.2⟩,
              (D.orthogonalQuotientMk_eq_zero_iff J hJ_iso
                ⟨y.1, hH_le_Jperp (hJH y.2)⟩).mpr y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact heq_ker.trans hJ_card
      have hmul := AddSubgroup.card_ker_mul_card_range πH
      rw [hker, hrange, hHd, pow_succ'] at hmul
      exact Nat.mul_left_cancel hp.pos hmul
    have hih := ih hB hHbar_max hexpB hIIB hHbar_card hHbar_Ar
    have hsplit := finrank_weilInvariantSubspace_eq_add_perp hD hH_max.prop hp hexp hII hJ_card hJH
    have hperp := finrank_perpWeilRep_invariants_prime_field hD hH_max hp hexp hII hHd hAr
      hJ_card hJH
    have hle1 : qBinom p d 1 ≤ qBinom p (d + 1) 1 := by
      rw [qBinom_succ_succ_dual]
      exact Nat.le_add_left _ _
    have hle2 : qBinom p d 2 ≤ qBinom p (d + 1) 2 := by
      rw [qBinom_succ_succ_dual]
      exact Nat.le_add_left _ _
    have h1_eq : qBinom p (d + 1) 1 = qBinom p d 1 + (qBinom p (d + 1) 1 - qBinom p d 1) :=
      (Nat.add_sub_of_le hle1).symm
    have h2_eq : qBinom p (d + 1) 2 = qBinom p d 2 + (qBinom p (d + 1) 2 - qBinom p d 2) :=
      (Nat.add_sub_of_le hle2).symm
    rw [hsplit, hih, hperp]
    conv_rhs => rw [h1_eq, h2_eq]
    ring

/-- **Theorem 5.6 (`\label{Fpvs}`)**: if `D` is a nondegenerate finite quadratic module over
`𝔽_p` (of index `II` when `p = 2`) with a maximal isotropic subgroup `H` of cardinality `p^d` and
anisotropic quotient `A = H⊥ / H` of cardinality `p^r`, then
`dim ℂ[D]^{inv} = p^r * ((p^d - 1)(p^{d-1} - 1) / (p^2 - 1)) + (p^d - 1) / (p - 1) + δ_{r, 0}`.
-/
theorem finrank_weilInvariantSubspace_prime_field {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H : AddSubgroup D} (hH_max : Maximal D.IsIsotropic H)
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) {d r : ℕ} (hHd : Nat.card H = p ^ d)
    (hAr : Nat.card (D.orthogonalQuotient H hH_max.prop) = p ^ r) :
    Module.finrank ℂ (weilInvariantSubspace D hD) =
      p ^ r * ((p ^ d - 1) * (p ^ (d - 1) - 1) / (p ^ 2 - 1)) +
        (p ^ d - 1) / (p - 1) + (if r = 0 then 1 else 0) := by
  rw [finrank_weilInvariantSubspace_prime_field_qBinom hD hH_max hp hexp hII hHd hAr,
    mul_assoc (p ^ r) (p - 1) (qBinom p d 2), qBinom_two_mul_sub_one_eq_div hp d,
    qBinom_one_eq_div hp d]

end PrimeFieldFormula

/-! ## Joint Intended-Domain Witnesses -/

section Witnesses

private lemma prod_lagrangian_bot_maximal_and_card {A B : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) {L : AddSubgroup A}
    (hLA : A.IsLagrangian L) (hBaniso : B.IsAnisotropic) :
    let D := A.prod B
    let H : AddSubgroup D := L.prod (⊥ : AddSubgroup B)
    ∃ (_ : D.IsNondegenerate) (hH_max : Maximal D.IsIsotropic H),
      Nat.card H = Nat.card L ∧
        Nat.card (D.orthogonalQuotient H hH_max.prop) = Nat.card B := by
  intro D H
  have hD : D.IsNondegenerate := (A.isNondegenerate_prod B).mpr ⟨hA, hB⟩
  have hH_iso : D.IsIsotropic H :=
    ((A.isIsotropic_prod_iff B L ⊥).mpr ⟨hLA.isIsotropic A, B.isIsotropic_bot⟩)
  have hL_bil := IsLagrangian.toFiniteBilinearModule A hLA
  have hL_perp : A.toFiniteBilinearModule.orthogonalComplement L = L :=
    ((A.toFiniteBilinearModule.isLagrangian_def L).mp hL_bil).symm
  have hQ_aniso : (D.orthogonalQuotient H hH_iso).IsAnisotropic := by
    rw [isAnisotropic_def]
    intro q hq
    induction q using orthogonalQuotient_induction_on with
    | mk z =>
      have hz_perp : z.1.1 ∈ A.toFiniteBilinearModule.orthogonalComplement L ∧
          z.1.2 ∈ B.toFiniteBilinearModule.orthogonalComplement (⊥ : AddSubgroup B) :=
        (A.toFiniteBilinearModule.mem_orthogonalComplement_prod_iff B.toFiniteBilinearModule
          L ⊥ z.1).mp z.2
      have hxL : z.1.1 ∈ L := hL_perp ▸ hz_perp.1
      have hqx1 : A.quadratic z.1.1 = 0 := A.isIsotropic_def.mp (hLA.isIsotropic A) z.1.1 hxL
      have hqx2 : B.quadratic z.1.2 = 0 := by
        have hq' := (D.orthogonalQuotient_quadratic_mk H hH_iso z).symm.trans hq
        change A.quadratic z.1.1 + B.quadratic z.1.2 = 0 at hq'
        rwa [hqx1, zero_add] at hq'
      have hx2 : z.1.2 = 0 := hBaniso.eq_zero_of_quadratic_eq_zero hqx2
      exact (D.orthogonalQuotientMk_eq_zero_iff H hH_iso z).mpr
        (AddSubgroup.mem_prod.mpr ⟨hxL, hx2⟩)
  have hH_max : Maximal D.IsIsotropic H :=
    (isAnisotropic_orthogonalQuotient_iff_maximal hH_iso).mp hQ_aniso
  have hH_card : Nat.card H = Nat.card L := by
    rw [Nat.card_congr (AddSubgroup.prodEquiv L (⊥ : AddSubgroup B)).toEquiv, Nat.card_prod]
    simp
  have hQ_card : Nat.card (D.orthogonalQuotient H hH_max.prop) = Nat.card B := by
    have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq D hD hH_max.prop
    have hL_sq : Nat.card L ^ 2 = Nat.card A :=
      FiniteBilinearModule.IsLagrangian.card_sq A.toFiniteBilinearModule hL_bil hA
    have hD_card : Nat.card D = Nat.card A * Nat.card B := Nat.card_prod A B
    rw [hH_card, hD_card, hL_sq, mul_comm (Nat.card A) (Nat.card B)] at hmul
    exact Nat.mul_right_cancel Nat.card_pos hmul
  exact ⟨hD, hH_max, hH_card, hQ_card⟩

private lemma isAnisotropic_dyadicV_one : (dyadicV 1).IsAnisotropic := by
  rw [isAnisotropic_def]
  rintro ⟨x₁, x₂⟩ hx
  rw [dyadicV_quadratic, ZMod.toRatAddCircle_eq_zero] at hx
  fin_cases x₁ <;> fin_cases x₂ <;> first | rfl | exact absurd hx (by decide)

/-- Intended-domain joint witness for Theorem 5.6 (`p = 3, d = 2, r = 1`): on
`D = (H(ℤ/3ℤ) ⊥ H(ℤ/3ℤ)) ⊥ q_1^{(3)}(3)`, all hypotheses are jointly satisfied and
`dim ℂ[D]^{inv} = 10`. -/
theorem primeFieldInvariants_witness_odd_d2_r1 :
    let D := ((hyperbolic (ZMod 3)).prod (hyperbolic (ZMod 3))).prod
      (oddCyclic 3 (Nat.odd_iff.mpr rfl) 1)
    ∃ (hD : D.IsNondegenerate) (H : AddSubgroup D) (hH_max : Maximal D.IsIsotropic H),
      (∀ x : D, 3 • x = 0) ∧
      (3 = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) ∧
      Nat.card H = 3 ^ 2 ∧
      Nat.card (D.orthogonalQuotient H hH_max.prop) = 3 ^ 1 ∧
      Module.finrank ℂ (weilInvariantSubspace D hD) = 10 := by
  let L₁ : AddSubgroup (hyperbolic (ZMod 3)) :=
    (⊤ : AddSubgroup (ZMod 3)).prod (⊥ : AddSubgroup (CharacterModule (ZMod 3)))
  have hL₁ := isLagrangian_hyperbolic_top_prod_bot (ZMod 3)
  let A := (hyperbolic (ZMod 3)).prod (hyperbolic (ZMod 3))
  have hA : A.IsNondegenerate :=
    ((hyperbolic (ZMod 3)).isNondegenerate_prod (hyperbolic (ZMod 3))).mpr
      ⟨isNondegenerate_hyperbolic (ZMod 3), isNondegenerate_hyperbolic (ZMod 3)⟩
  let L : AddSubgroup A := L₁.prod L₁
  have hLA : A.IsLagrangian L :=
    ((hyperbolic (ZMod 3)).isLagrangian_prod_iff (hyperbolic (ZMod 3)) L₁ L₁).mpr ⟨hL₁, hL₁⟩
  let B := oddCyclic 3 (Nat.odd_iff.mpr rfl) 1
  have hB : B.IsNondegenerate :=
    (isNondegenerate_oddCyclic_iff 3 (Nat.odd_iff.mpr rfl) 1).mpr isCoprime_one_right
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hBaniso : B.IsAnisotropic :=
    isAnisotropic_oddCyclic_prime (Nat.odd_iff.mpr rfl) isCoprime_one_right
  obtain ⟨hD, hH_max, hH_card, hQ_card⟩ :=
    prod_lagrangian_bot_maximal_and_card hA hB hLA hBaniso
  have hz3 : ∀ z : ZMod 3, (3 : ℕ) • z = 0 := fun z ↦ by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hchar3 : ∀ φ : CharacterModule (ZMod 3), (3 : ℕ) • φ = 0 := fun φ ↦ by
    ext a
    change (3 : ℕ) • φ a = 0
    rw [← map_nsmul, hz3 a, map_zero]
  have hexp : ∀ x : A.prod B, (3 : ℕ) • x = 0 := fun ⟨⟨⟨a₁, φ₁⟩, ⟨a₂, φ₂⟩⟩, b⟩ ↦ by
    refine Prod.ext (Prod.ext (Prod.ext (hz3 a₁) (hchar3 φ₁)) (Prod.ext (hz3 a₂) (hchar3 φ₂)))
      (hz3 b)
  have hII : 3 = 2 → ∀ γ : A.prod B, 2 • (A.prod B).quadratic γ = 0 :=
    fun h ↦ absurd h (by decide)
  have hL_card : Nat.card L = 3 ^ 2 := by
    have hL₁_card : Nat.card L₁ = 3 := by
      change Nat.card ↥((⊤ : AddSubgroup (ZMod 3)).prod
        (⊥ : AddSubgroup (CharacterModule (ZMod 3)))) = 3
      rw [Nat.card_congr (AddSubgroup.prodEquiv (⊤ : AddSubgroup (ZMod 3))
        (⊥ : AddSubgroup (CharacterModule (ZMod 3)))).toEquiv, Nat.card_prod]
      simp
    change Nat.card ↥(L₁.prod L₁) = 3 ^ 2
    rw [Nat.card_congr (AddSubgroup.prodEquiv L₁ L₁).toEquiv, Nat.card_prod, hL₁_card]
    norm_num
  have hH_card' : Nat.card (L.prod (⊥ : AddSubgroup B)) = 3 ^ 2 := hH_card.trans hL_card
  have hQ_card' : Nat.card ((A.prod B).orthogonalQuotient (L.prod ⊥) hH_max.prop) = 3 ^ 1 := by
    rw [hQ_card, natCard_oddCyclic]
    norm_num
  have hfin := finrank_weilInvariantSubspace_prime_field hD hH_max (by decide : Nat.Prime 3)
    hexp hII hH_card' hQ_card'
  norm_num at hfin
  exact ⟨hD, L.prod ⊥, hH_max, hexp, hII, hH_card', hQ_card', hfin⟩

/-- Intended-domain joint witness for Theorem 5.6 (`p = 2, d = 1, r = 2`): on
`D = u^{(2)}(2) ⊥ v^{(2)}(2)` (`2^{-4}_{II}`), all hypotheses are jointly satisfied and
`dim ℂ[D]^{inv} = 1`. -/
theorem primeFieldInvariants_witness_dyadic_d1_r2 :
    let D := (dyadicU 1).prod (dyadicV 1)
    ∃ (hD : D.IsNondegenerate) (H : AddSubgroup D) (hH_max : Maximal D.IsIsotropic H),
      (∀ x : D, 2 • x = 0) ∧
      (2 = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) ∧
      Nat.card H = 2 ^ 1 ∧
      Nat.card (D.orthogonalQuotient H hH_max.prop) = 2 ^ 2 ∧
      Module.finrank ℂ (weilInvariantSubspace D hD) = 1 := by
  let L : AddSubgroup (dyadicU 1) :=
    (⊤ : AddSubgroup (ZMod (2 ^ 1))).prod (⊥ : AddSubgroup (ZMod (2 ^ 1)))
  have hL := isLagrangian_dyadicU_top_prod_bot 1
  obtain ⟨hD, hH_max, hH_card, hQ_card⟩ := prod_lagrangian_bot_maximal_and_card
    (isNondegenerate_dyadicU 1) (isNondegenerate_dyadicV (k := 1)) hL isAnisotropic_dyadicV_one
  have hz2 : ∀ z : ZMod (2 ^ 1), (2 : ℕ) • z = 0 := fun z ↦ by
    have h2 : ((2 : ℕ) : ZMod (2 ^ 1)) = 0 := by
      change ((2 ^ 1 : ℕ) : ZMod (2 ^ 1)) = 0
      exact ZMod.natCast_self (2 ^ 1)
    rw [nsmul_eq_mul, h2, zero_mul]
  have hexp : ∀ x : (dyadicU 1).prod (dyadicV 1), (2 : ℕ) • x = 0 :=
    fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ↦
      Prod.ext (Prod.ext (hz2 a₁) (hz2 a₂)) (Prod.ext (hz2 b₁) (hz2 b₂))
  have hII : 2 = 2 → ∀ γ : (dyadicU 1).prod (dyadicV 1),
      2 • ((dyadicU 1).prod (dyadicV 1)).quadratic γ = 0 := fun _ ⟨a, b⟩ ↦ by
    change 2 • ((dyadicU 1).quadratic a + (dyadicV 1).quadratic b) = 0
    rw [nsmul_add, two_nsmul, two_nsmul, dyadicU_one_quadratic_add_self_eq_zero a,
      dyadicV_one_quadratic_add_self_eq_zero b, add_zero]
  have hH_card' : Nat.card (L.prod (⊥ : AddSubgroup (dyadicV 1))) = 2 ^ 1 := by
    rw [hH_card]
    change Nat.card ↥((⊤ : AddSubgroup (ZMod (2 ^ 1))).prod
      (⊥ : AddSubgroup (ZMod (2 ^ 1)))) = 2 ^ 1
    rw [Nat.card_congr (AddSubgroup.prodEquiv (⊤ : AddSubgroup (ZMod (2 ^ 1)))
      (⊥ : AddSubgroup (ZMod (2 ^ 1)))).toEquiv, Nat.card_prod]
    simp
  have hQ_card' :
      Nat.card (((dyadicU 1).prod (dyadicV 1)).orthogonalQuotient (L.prod ⊥) hH_max.prop) =
        2 ^ 2 := by
    rw [hQ_card, natCard_dyadicV]
    norm_num
  have hfin := finrank_weilInvariantSubspace_prime_field hD hH_max (by decide : Nat.Prime 2)
    hexp hII hH_card' hQ_card'
  norm_num at hfin
  exact ⟨hD, L.prod ⊥, hH_max, hexp, hII, hH_card', hQ_card', hfin⟩

end Witnesses

end Papers.arxiv_2106_03247
