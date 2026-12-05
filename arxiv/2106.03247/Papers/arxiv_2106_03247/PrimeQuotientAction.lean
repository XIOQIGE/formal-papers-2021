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

public import Papers.arxiv_2106_03247.PrimeQuotient
public import Papers.arxiv_2106_03247.TrivialQuotient

/-!
# Weil Generator Actions on `vecBHJ` and Repaired Theorem 3.10

Section 3 (Remark 3.4, Proposition 3.9, and Theorem 3.10) of Shaul Zemel,
*Integral Bases and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `weilRep_mpS_mul_mpT_zpow_vecHAut_perp`, `weilRep_mpS_mul_mpT_zpow_vecHSign_perp`: Remark 3.4
  (`\label{rhoSsym}`) extending Proposition 3.3 (`\label{actofS}`) to `vecHAut` and `vecHSign`.
- `weilRep_mpT_vecBHJ_exists_shift`, `weilRep_mpS_vecBHJ_exists_shift`: unconditional `mpT` and
  `mpS` actions on `vecBHJ` up to an `H⊥`-shift.
- `formbHJ_T_repaired`, `formbHJ_S_repaired`: repaired Proposition 3.9 (`\label{formbHJ}`) under
  `A.IsIsotropic J` (for `T`) and `Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0`.
- `weilRep_vecBHJ_of_isIsotropic_J`: repaired Theorem 3.10 (`\label{arrowJperp}`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

private lemma two_nsmul_quadratic_qiso {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {γ : A} (hγ : γ ∈ H) : 2 • A.quadratic γ = 0 := by
  rw [← QuadraticMap.polar_self, A.polar_eq_pairing]
  exact A.toFiniteBilinearModule.isIsotropic_def.mp ((isQuasiIsotropic_def A H).mp hH) γ hγ γ hγ

private lemma isPrimitiveRoot_expCircle (θ : AddCircle (1 : ℚ)) :
    ∃ n : ℕ, 0 < n ∧ expCircle θ ^ n = 1 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨q.den, q.pos, ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm,
    Rat.mul_den_eq_num, (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨q.num, by simp⟩,
    AddChar.map_zero_eq_one]

theorem isIntegral_expCircle (θ : AddCircle (1 : ℚ)) : IsIntegral ℤ (expCircle θ) := by
  obtain ⟨n, hn, hpow⟩ := isPrimitiveRoot_expCircle θ
  exact ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_one hn.ne', by simp [hpow]⟩

theorem isIntegral_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    IsIntegral ℤ z :=
  ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_one hn.ne', by simp [hz]⟩

private lemma isMilgramInverse_pos {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {l : ℤ} {ξ_l : A} {k : ℤ} (hcase : A.IsIsotropic H ∨ Odd l) :
    IsMilgramInverse A H l ξ_l k ↔
      (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
          (k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l = 0) ∧
        (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
          (k * l - 1) • A.quadratic γ = 0) ∧ (k * l - 1) • A.quadratic ξ_l = 0 := by
  change (@ite Prop (A.IsIsotropic H ∨ Odd l) (Classical.propDecidable _) _ _) ↔ _
  rw [ite_eq_left hcase]

private lemma isMilgramInverse_neg {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {l : ℤ} {ξ_l : A} {k : ℤ} (hcase : ¬ (A.IsIsotropic H ∨ Odd l)) :
    IsMilgramInverse A H l ξ_l k ↔
      Even k ∧ ∃ j : ℕ,
        (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
            (2 ^ j : ℤ) • ((k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l) = 0) ∧
          (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
            (2 ^ j : ℤ) • ((k * l - 1) • A.quadratic γ) = 0) ∧
          (2 ^ j : ℤ) • ((k * l - 1) • A.quadratic ξ_l) = 0 := by
  change (@ite Prop (A.IsIsotropic H ∨ Odd l) (Classical.propDecidable _) _ _) ↔ _
  rw [ite_eq_right hcase]

private lemma vecHAut_apply_sum {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam : A) [Fintype G] :
    vecHAut A H G hGH ψ η lam =
      (√(Nat.card G * Nat.card (autStab G H hGH η lam)) : ℂ)⁻¹ •
        ∑ φ : G, ((ψ φ)⁻¹ : ℂ) •
          vecH A H ((φ : orthogonalGroup A) • η) ((φ : orthogonalGroup A) • lam) := by
  change (√(Nat.card G * Nat.card (autStab G H hGH η lam)) : ℂ)⁻¹ • ∑ᶠ φ : G, _ = _
  rw [finsum_eq_sum_of_fintype]

private lemma hPerp_eq (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) :
    HPerp A H = A.toFiniteBilinearModule.orthogonalComplement H := rfl

private lemma mp2zVecAct_eq' {A : Type*} [AddCommGroup A] (M : Mp2Z) (v : A × A) :
    mp2zVecAct M v = sl2zVecAct (toSL2Z M) v := rfl

private lemma natCard_quotient_orthogonalComplement {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hJ : Nat.card J = p) :
    Nat.card (A ⧸ HPerp A J) = p := by
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA J
  have hidx := (HPerp A J).index_mul_card
  rw [AddSubgroup.index_eq_card] at hidx
  exact (Nat.mul_right_cancel Nat.card_pos (hidx.trans hmul.symm)).trans hJ

private lemma prime_dvd_of_zsmul_mem_orthogonalComplement {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) {x : A} (hx : x ∉ HPerp A J) {m : ℤ}
    (hm : m • x ∈ HPerp A J) : (p : ℤ) ∣ m := by
  have hq : m • (QuotientAddGroup.mk x : A ⧸ HPerp A J) = 0 := by
    rwa [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
  have hcard := natCard_quotient_orthogonalComplement hA hJ
  have hord : addOrderOf (QuotientAddGroup.mk x : A ⧸ HPerp A J) = p := by
    have hd : addOrderOf (QuotientAddGroup.mk x : A ⧸ HPerp A J) ∣ p := by
      rw [← hcard]; exact addOrderOf_dvd_of_nsmul_eq_zero card_nsmul_eq_zero'
    exact (Nat.dvd_prime hp).mp hd |>.resolve_left fun h1 ↦
      hx ((QuotientAddGroup.eq_zero_iff _).mp (AddMonoid.addOrderOf_eq_one_iff.mp h1))
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hq
  rwa [hord] at hd

private lemma prime_nsmul_mem_orthogonalComplement {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {J : AddSubgroup A} {p : ℕ} (hJ : Nat.card J = p) (x : A) :
    p • x ∈ HPerp A J := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul,
    ← natCard_quotient_orthogonalComplement hA hJ]
  exact card_nsmul_eq_zero'

/-! ## Remark 3.4 (`\label{rhoSsym}`): `ST^l` on `vecHAut` and `vecHSign` -/

section RhoSsymSection

private lemma autStab_milgram_eq {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ)) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l) {k : ℤ}
    (hk : IsMilgramInverse A H l ξ_l k) (η lam : A) :
    autStab G (HPerp A H)
        (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx)
        ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l) =
      autStab G (HPerp A H)
        (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx) η lam := by
  have hGHperp : ∀ g : G, ∀ γ ∈ HPerp A H, (g : orthogonalGroup A) • γ ∈ HPerp A H :=
    fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx
  have hperp2 : HPerp A (HPerp A H) = H :=
    FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H
  have hH_le : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
  have hpair0 : ∀ σ ∈ HPerp A H, ∀ ρ ∈ HPerp A H,
      (k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ = 0 := by
    by_cases hcase : A.IsIsotropic H ∨ Odd l
    · rw [isMilgramInverse_pos hcase] at hk
      intro σ hσ ρ hρ
      rw [← A.polar_eq_pairing, QuadraticMap.polar, smul_sub, smul_sub,
        hk.2.1 _ ((HPerp A H).add_mem hσ hρ), hk.2.1 σ hσ, hk.2.1 ρ hρ, sub_zero, sub_zero]
    · rw [isMilgramInverse_neg hcase] at hk
      obtain ⟨_, j, _, hq, _⟩ := hk
      have hl_even : Even l := Int.not_odd_iff_even.mp (hcase ∘ Or.inr)
      have hm_odd : Odd (Nat.card (QPerp A H)) := by
        by_contra hnot; obtain ⟨a, b, hab⟩ := hl; obtain ⟨t, rfl⟩ := hl_even
        obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hnot
        exact (by decide : ¬ Even (1 : ℤ))
          (hab ▸ Even.add ⟨a * t, by ring⟩ ⟨b * s, by rw [hs]; push_cast; ring⟩)
      intro σ hσ ρ hρ
      have h2j : (2 ^ j) • ((k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ) = 0 := by
        have hz := hq _ ((HPerp A H).add_mem hσ hρ)
        have hz1 := hq σ hσ
        have hz2 := hq ρ hρ
        rw [← Nat.cast_smul_eq_nsmul ℤ (2 ^ j), Nat.cast_pow, Nat.cast_ofNat,
          ← A.polar_eq_pairing, QuadraticMap.polar, smul_sub, smul_sub, smul_sub, smul_sub,
          hz, hz1, hz2, sub_zero, sub_zero]
      have hm : Nat.card (QPerp A H) •
          ((k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ) = 0 := by
        have hq0 : (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
            (Nat.card (QPerp A H) • (⟨σ, hσ⟩ : HPerp A H)) = 0 := by
          rw [map_nsmul, card_nsmul_eq_zero']
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf] at hq0
        change Nat.card (QPerp A H) • σ ∈ H at hq0
        rw [smul_comm, ← A.toFiniteBilinearModule.pairing_nsmul_left,
          A.toFiniteBilinearModule.pairing_comm,
          (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H ρ).mp hρ _ hq0, smul_zero]
      exact (nsmul_eq_zero_iff_of_coprime
        (Nat.Coprime.pow_left j hm_odd.coprime_two_left)).mp ⟨h2j, hm⟩
  have hkl_mem_H : ∀ x ∈ HPerp A H, (k * l - 1) • x ∈ H := fun x hx ↦ by
    rw [← hperp2, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    intro σ hσ
    rw [A.toFiniteBilinearModule.pairing_comm, map_zsmul, hpair0 σ hσ x hx]
  have hξ_sub (g : G) : (g : orthogonalGroup A) • ξ_l - ξ_l ∈ HPerp A H := by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
    have h1 : A.toFiniteBilinearModule.pairing γ ((g : orthogonalGroup A) • ξ_l) =
        A.toFiniteBilinearModule.pairing (((g⁻¹ : G) : orthogonalGroup A) • γ) ξ_l := by
      rw [← A.pairing_smul ((g⁻¹ : G) : orthogonalGroup A), Subgroup.coe_inv, inv_smul_smul]
    rw [A.toFiniteBilinearModule.pairing_comm, map_sub]
    change A.toFiniteBilinearModule.pairing γ ((g : orthogonalGroup A) • ξ_l) -
      A.toFiniteBilinearModule.pairing γ ξ_l = 0
    rw [h1, ← hξ _ (hGH g⁻¹ γ hγ), A.quadratic_smul, ← hξ γ hγ, sub_self]
  ext g
  simp only [mem_autStab_iff, hperp2]
  have hsm (c : ℤ) (x : A) :
      (g : orthogonalGroup A) • (c • x) = c • ((g : orthogonalGroup A) • x) :=
    map_zsmul (g : A ≃ₗ[ℤ] A) c x
  set u := (g : orthogonalGroup A) • η - η
  set v := (g : orthogonalGroup A) • lam - lam
  have hu_eq : (g : orthogonalGroup A) • ((k * l - 1) • lam + k • η) -
      ((k * l - 1) • lam + k • η) = (k * l - 1) • v + k • u := by
    simp only [smul_add, hsm, u, v, smul_sub]; abel
  have hv_eq : (g : orthogonalGroup A) • (η + l • lam + ξ_l) - (η + l • lam + ξ_l) =
      u + l • v + ((g : orthogonalGroup A) • ξ_l - ξ_l) := by
    simp only [smul_add, hsm, u, v, smul_sub]; abel
  rw [hu_eq, hv_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have huv : u + l • v ∈ HPerp A H := by
      simpa only [add_sub_cancel_right] using (HPerp A H).sub_mem h2 (hξ_sub g)
    have h1p : (k * l - 1) • v + k • u ∈ HPerp A H := hH_le h1
    have hv_perp : v ∈ HPerp A H := by
      have hneg : -v = ((k * l - 1) • v + k • u) - k • (u + l • v) := by
        rw [smul_add, ← mul_zsmul, sub_zsmul, one_zsmul, mul_zsmul]; abel
      rw [← neg_mem_iff, hneg]
      exact (HPerp A H).sub_mem h1p ((HPerp A H).zsmul_mem huv k)
    have hu_perp : u ∈ HPerp A H := by
      simpa only [add_sub_cancel_right] using
        (HPerp A H).sub_mem huv ((HPerp A H).zsmul_mem hv_perp l)
    have hku_H : k • u ∈ H := by
      simpa only [add_sub_cancel_left] using H.sub_mem h1 (hkl_mem_H v hv_perp)
    have hu_H : u ∈ H := by
      rw [← hperp2, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
      intro σ hσ
      have hb1 : A.toFiniteBilinearModule.pairing σ ((k * l) • u) = 0 := by
        rw [mul_comm, mul_zsmul, map_zsmul,
          (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H σ).mp hσ _ hku_H, smul_zero]
      have hb2 : A.toFiniteBilinearModule.pairing σ ((k * l - 1) • u) = 0 := by
        rw [map_zsmul, hpair0 σ hσ u hu_perp]
      have hsub : u = (k * l) • u - (k * l - 1) • u := by
        rw [sub_zsmul, one_zsmul]; abel
      rw [hsub, A.toFiniteBilinearModule.pairing_comm, map_sub (A.toFiniteBilinearModule.pairing σ),
        hb1, hb2, sub_zero]
    exact ⟨hu_H, hv_perp⟩
  · rintro ⟨hu_H, hv_perp⟩
    refine ⟨H.add_mem (hkl_mem_H v hv_perp) (H.zsmul_mem hu_H k), ?_⟩
    exact (HPerp A H).add_mem
      ((HPerp A H).add_mem (hH_le hu_H) ((HPerp A H).zsmul_mem hv_perp l)) (hξ_sub g)

private lemma weilRep_eq_smul_weilRep_vecHAut {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H₁ H₂ : AddSubgroup A} (G : Subgroup (orthogonalGroup A))
    (hGH₁ : ∀ g : G, ∀ γ ∈ H₁, (g : orthogonalGroup A) • γ ∈ H₁)
    (hGH₂ : ∀ g : G, ∀ γ ∈ H₂, (g : orthogonalGroup A) • γ ∈ H₂)
    (ψ : G →* ℂˣ) {ξ₁ ξ₂ : Mp2Z} {η₁ lam₁ η₂ lam₂ : A} {c : ℂ}
    (hact : weilRep hA ξ₁ (vecH A H₁ η₁ lam₁) = c • weilRep hA ξ₂ (vecH A H₂ η₂ lam₂))
    (hstab : autStab G H₂ hGH₂ η₂ lam₂ = autStab G H₁ hGH₁ η₁ lam₁) :
    weilRep hA ξ₁ (vecHAut A H₁ G hGH₁ ψ η₁ lam₁) =
      c • weilRep hA ξ₂ (vecHAut A H₂ G hGH₂ ψ η₂ lam₂) := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype (autStab G H₁ hGH₁ η₁ lam₁)
  cases nonempty_fintype (autStab G H₂ hGH₂ η₂ lam₂)
  let s₁ := (√(Nat.card G * Nat.card (autStab G H₁ hGH₁ η₁ lam₁)) : ℂ)⁻¹
  let s₂ := (√(Nat.card G * Nat.card (autStab G H₂ hGH₂ η₂ lam₂)) : ℂ)⁻¹
  have hs_eq : s₁ = s₂ := by dsimp [s₁, s₂]; rw [hstab]
  have h1 : vecHAut A H₁ G hGH₁ ψ η₁ lam₁ =
      s₁ • ∑ φ : G, ((ψ φ)⁻¹ : ℂ) • A.orthogonalAction φ (vecH A H₁ η₁ lam₁) := by
    rw [vecHAut_apply_sum]; congr 1
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [orthogonalAction_vecH H₁ φ (hGH₁ φ)]
  have h2 : vecHAut A H₂ G hGH₂ ψ η₂ lam₂ =
      s₂ • ∑ φ : G, ((ψ φ)⁻¹ : ℂ) • A.orthogonalAction φ (vecH A H₂ η₂ lam₂) := by
    rw [vecHAut_apply_sum]; congr 1
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [orthogonalAction_vecH H₂ φ (hGH₂ φ)]
  rw [h1, h2, map_smul, map_smul, map_sum, map_sum, smul_comm c s₂, hs_eq]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [map_smul, map_smul, ← LinearMap.comp_apply, weilRep_comp_orthogonalAction,
    ← LinearMap.comp_apply, weilRep_comp_orthogonalAction, LinearMap.comp_apply,
    LinearMap.comp_apply, hact, map_smul, smul_comm ((ψ φ)⁻¹ : ℂ) c]

/-- Remark 3.4 (`\label{rhoSsym}`): Proposition 3.3 extended to automorphism-averaged vectors
`vecHAut` on `H⊥`. -/
theorem weilRep_mpS_mul_mpT_zpow_vecHAut_perp {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ)) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l) {k : ℤ}
    (hk : IsMilgramInverse A H l ξ_l k) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) (η lam : A) :
    let hGHp := fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx
    weilRep hA (mpS * mpT ^ l) (vecHAut A (HPerp A H) G hGHp ψ η lam) =
      (expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
          ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle ((k * l - 1) • (l • A.quadratic lam +
          A.toFiniteBilinearModule.pairing lam (η + ξ_l)) +
          k • A.quadratic η + k • A.toFiniteBilinearModule.pairing η ξ_l)) •
        weilRep hA (mpT ^ (-k)) (vecHAut A (HPerp A H) G hGHp ψ
          ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l)) := by
  intro hGHp
  exact weilRep_eq_smul_weilRep_vecHAut hA G hGHp hGHp ψ
    (weilRep_mpS_mul_mpT_zpow_vecH_perp hA hH hl hξ hk η lam)
    (autStab_milgram_eq hA hH G hGH hl hξ hk η lam)

/-- Remark 3.4 (`\label{rhoSsym}`): Proposition 3.3 extended to signed vectors `vecHSign` on
`H⊥`. -/
theorem weilRep_mpS_mul_mpT_zpow_vecHSign_perp {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ)) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l) {k : ℤ}
    (hk : IsMilgramInverse A H l ξ_l k) (ε : ℤˣ) (η lam : A) :
    weilRep hA (mpS * mpT ^ l) (vecHSign A (HPerp A H) ε η lam) =
      (expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
          ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle ((k * l - 1) • (l • A.quadratic lam +
          A.toFiniteBilinearModule.pairing lam (η + ξ_l)) +
          k • A.quadratic η + k • A.toFiniteBilinearModule.pairing η ξ_l)) •
        weilRep hA (mpT ^ (-k)) (vecHSign A (HPerp A H) ε
          ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l)) := by
  classical
  by_cases hneg : QuadraticMap.negOrthogonal A.quadratic = 1
  · have h2x : ∀ x : A, 2 • x = 0 := fun x ↦ by
      have hx : -x = x := by
        simpa [QuadraticMap.coe_negOrthogonal] using
          congrArg (fun g : orthogonalGroup A ↦ (g : A ≃ₗ[ℤ] A) x) hneg
      rw [two_nsmul, ← eq_neg_iff_add_eq_zero, hx]
    have hperp2 : HPerp A (HPerp A H) = H :=
      FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
        A.toFiniteBilinearModule hA H
    have hlam1 : 2 • lam ∈ HPerp A H := by rw [h2x]; exact zero_mem _
    have hη1 : 2 • η ∈ HPerp A (HPerp A H) := by rw [h2x]; exact zero_mem _
    have hlam2 : 2 • (η + l • lam + ξ_l) ∈ HPerp A H := by rw [h2x]; exact zero_mem _
    have hη2 : 2 • ((k * l - 1) • lam + k • η) ∈ HPerp A (HPerp A H) := by
      rw [h2x]; exact zero_mem _
    rw [vecHSign_eq_ite_of_mem _ ε hlam1 hη1, vecHSign_eq_ite_of_mem _ ε hlam2 hη2]
    simp only [h2x, FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, ↓reduceIte]
      exact weilRep_mpS_mul_mpT_zpow_vecH_perp hA hH hl hξ hk η lam
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        ite_eq_right (by norm_num : (1 : ℂ) ≠ -1), map_zero, smul_zero]
  · let g₀ : orthogonalGroup A := QuadraticMap.negOrthogonal A.quadratic
    let G := Subgroup.zpowers g₀
    have hg₀_smul : ∀ x : A, g₀ • x = -x := fun x ↦ by
      change (g₀ : A ≃ₗ[ℤ] A) x = -x; simp [g₀, QuadraticMap.coe_negOrthogonal]
    let g₀' : G := ⟨g₀, Subgroup.mem_zpowers g₀⟩
    have hg₀2 : g₀ ^ 2 = 1 := by rw [sq]; exact QuadraticMap.negOrthogonal_mul_self A.quadratic
    have hmemG (x : G) : x = 1 ∨ x = g₀' := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.2
      have hpow : g₀ ^ m = 1 ∨ g₀ ^ m = g₀ := by
        rw [← Int.emod_add_mul_ediv m 2, zpow_add, zpow_mul,
          show g₀ ^ (2 : ℤ) = 1 from by simpa using hg₀2, one_zpow, mul_one]
        rcases Int.emod_two_eq_zero_or_one m with h0 | h1 <;> [left; right] <;> simp [*]
      exact hpow.imp (fun h0 ↦ Subtype.ext (hm.symm.trans h0))
        fun h1 ↦ Subtype.ext (hm.symm.trans h1)
    have hG_sub : ∀ (K : AddSubgroup A) (g : G) (γ : A), γ ∈ K →
        (g : orthogonalGroup A) • γ ∈ K := fun K g γ hγ ↦ by
      rcases hmemG g with rfl | rfl
      · simpa using hγ
      · change g₀ • γ ∈ K; rw [hg₀_smul]; exact K.neg_mem hγ
    let epsU : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom ε
    have hne : (1 : G) ≠ g₀' := fun h ↦ hneg (congrArg Subtype.val h).symm
    have hg0sq : g₀' * g₀' = 1 := Subtype.ext hg₀2
    let ψ : G →* ℂˣ :=
      { toFun := fun g ↦ if g = 1 then 1 else epsU
        map_one' := ite_eq_left rfl
        map_mul' := fun x y ↦ by
          rcases hmemG x with rfl | rfl <;> rcases hmemG y with rfl | rfl
          · simp
          · simp [hne.symm]
          · simp [hne.symm]
          · simp only [hg0sq, ↓reduceIte, hne.symm]
            dsimp only [epsU]
            rcases Int.units_eq_one_or ε with rfl | rfl <;> ext <;> norm_num }
    have hψ : ψ g₀' = epsU := ite_eq_right hne.symm
    have hGHperp : ∀ g : G, ∀ γ ∈ HPerp A H, (g : orthogonalGroup A) • γ ∈ HPerp A H :=
      hG_sub (HPerp A H)
    have hsign1 := vecHSign_eq_vecHAut (HPerp A H) ε hneg η lam hGHperp ψ hψ
    have hsign2 := vecHSign_eq_vecHAut (HPerp A H) ε hneg
      ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l) hGHperp ψ hψ
    rw [hsign1, hsign2]
    exact weilRep_mpS_mul_mpT_zpow_vecHAut_perp hA hH hl hξ hk G (hG_sub H) ψ η lam

end RhoSsymSection

/-! ## Proposition 3.9 (`\label{formbHJ}`) and Erratum 2 Counterexamples -/

section FormbHJSection

private lemma xiLComp_step_mem_sub {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) :
    xiLComp hA hc l + xiHComp hA hc - xiLComp hA hc (l + 1) ∈ H := by
  rcases Int.even_or_odd l with hl | hl
  · have hl1 : Odd (l + 1) := hl.add_one
    rw [xiLComp_of_even hA hc hl, xiLComp_of_odd hA hc hl1, zero_add, sub_self]
    exact H.zero_mem
  · have hl1 : Even (l + 1) := hl.add_one
    rw [xiLComp_of_odd hA hc hl, xiLComp_of_even hA hc hl1, sub_zero, ← two_nsmul]
    exact two_nsmul_xiHComp_mem hA hc

/-- Unconditional `mpT` action on `vecBHJSum`: shifts `l ↦ l + 1` and `η ↦ η + λ + ξ_{H, H̃}`. -/
theorem weilRep_mpT_vecBHJSum {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) (η lam : A) :
    weilRep hA mpT (vecBHJSum hA hc l η lam) =
      expCircle (A.quadratic lam) •
        vecBHJSum hA hc (l + 1) (η + lam + xiHComp hA hc) lam := by
  rw [vecBHJSum_eq_mpT_zpow_vecH_perp, map_smul, ← LinearMap.comp_apply,
    ← Module.End.mul_eq_comp, ← map_mul, ← zpow_one_add, add_comm 1 l,
    vecBHJSum_eq_mpT_zpow_vecH_perp, smul_smul]
  have hsc : expCircle (-(l • A.quadratic lam)) =
      expCircle (A.quadratic lam) * expCircle (-((l + 1) • A.quadratic lam)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; rw [add_zsmul, one_zsmul]; abel
  rw [hsc]; congr 2
  have hsub : (η - l • lam - xiLComp hA hc l) -
      (η + lam + xiHComp hA hc - (l + 1) • lam - xiLComp hA hc (l + 1)) ∈ HPerp A (HPerp A H) := by
    rw [hPerp_eq, hPerp_eq]
    rw [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H,
      show (η - l • lam - xiLComp hA hc l) -
        (η + lam + xiHComp hA hc - (l + 1) • lam - xiLComp hA hc (l + 1)) =
        -(xiLComp hA hc l + xiHComp hA hc - xiLComp hA hc (l + 1)) by
        rw [add_zsmul, one_zsmul]; abel]
    exact H.neg_mem (xiLComp_step_mem_sub hA hc l)
  exact vecH_eq_of_sub_mem_orthogonalComplement hsub

private lemma xiHComp_mem_orthogonalComplement_of_isIsotropic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) :
    xiHComp hA hc ∈ HPerp A J := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, ← xiHComp_pairing_sub hA hc γ (hJH hγ)]
  exact A.isIsotropic_def.mp hJ_iso γ hγ

/-- Unconditional `mpT` action on `vecBHJ` for isotropic `J`: either exact (`λ ∈ J⊥`) or
`H⊥`-shifted in `η` (`λ ∉ J⊥`). -/
theorem weilRep_mpT_vecBHJ_exists_shift {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) (η lam : A) :
    ∃ δ ∈ HPerp A H, (lam ∈ HPerp A J → δ = 0) ∧
      weilRep hA mpT (vecBHJ hA hc hp hJ η lam) =
        expCircle (A.quadratic lam) • vecBHJ hA hc hp hJ (η + lam + xiHComp hA hc + δ) lam := by
  by_cases hlam : lam ∈ HPerp A J
  · refine ⟨0, zero_mem _, fun _ ↦ rfl, ?_⟩
    rw [vecBHJ_of_mem_perp hA hc hp hJ hlam, vecBHJ_of_mem_perp hA hc hp hJ hlam, add_zero,
      show mpT = mpT ^ (1 : ℤ) from (zpow_one _).symm,
      weilRep_mpT_zpow_vecH_of_xi hA H η lam (l := 1)
        (fun γ hγ ↦ by rw [one_zsmul, xiHComp_pairing_sub hA hc γ hγ]),
      one_zsmul, one_zsmul]
  · set l := bParam hA hp hJ η lam
    set η' := η + lam + xiHComp hA hc
    have hξJ : xiHComp hA hc ∈ HPerp A J :=
      xiHComp_mem_orthogonalComplement_of_isIsotropic hA hc hJH hJ_iso
    have hmem : η' - (l + 1) • lam ∈ HPerp A J := by
      have h1 : η' - (l + 1) • lam = (η - l • lam) + xiHComp hA hc := by
        dsimp [η']; rw [add_zsmul, one_zsmul]; abel
      rw [h1]
      exact (HPerp A J).add_mem (sub_bParam_smul_mem hA hp hJ η lam hlam) hξJ
    have hdvd_p : (p : ℤ) ∣ (l + 1) - bParam hA hp hJ η' lam := by
      set l' := bParam hA hp hJ η' lam
      have hdiff : (l' - (l + 1)) • lam ∈ HPerp A J := by
        have heq : (l' - (l + 1)) • lam = (η' - (l + 1) • lam) - (η' - l' • lam) := by
          rw [sub_zsmul]; abel
        rw [heq]
        exact (HPerp A J).sub_mem hmem (sub_bParam_smul_mem hA hp hJ η' lam hlam)
      exact dvd_sub_comm.mp (prime_dvd_of_zsmul_mem_orthogonalComplement hA hp hJ hlam hdiff)
    obtain ⟨δ, hδ_perp, heq, _, _⟩ := vecBHJSum_eq_add_of_dvd hA hc hexp hdvd_p η' lam
    have hδ_Jperp : δ ∈ HPerp A J := A.toFiniteBilinearModule.orthogonalComplement_anti hJH hδ_perp
    have hbp : bParam hA hp hJ (η' + δ) lam = bParam hA hp hJ η' lam :=
      bParam_eq_of_sub_mem hA hp hJ (by simpa using hδ_Jperp) (sub_self lam ▸ zero_mem _)
    refine ⟨δ, hδ_perp, fun h ↦ absurd h hlam, ?_⟩
    rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam, vecBHJ_of_notMem_perp hA hc hp hJ hlam,
      weilRep_mpT_vecBHJSum, hbp, heq]

/-- Repaired Proposition 3.9 (`\label{formbHJ}`, `T` formula): under `A.IsIsotropic J` and
`Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0` (together with `∀ x ∈ HtildePerp, p • x ∈ H₀`), `mpT` acts
exactly without `H⊥` shift. -/
theorem formbHJ_T_repaired {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (hcond : Odd p ∨ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) (η lam : A) :
    weilRep hA mpT (vecBHJ hA hc hp hJ η lam) =
      expCircle (A.quadratic lam) • vecBHJ hA hc hp hJ (η + lam + xiHComp hA hc) lam := by
  by_cases hlam : lam ∈ HPerp A J
  · rw [vecBHJ_of_mem_perp hA hc hp hJ hlam, vecBHJ_of_mem_perp hA hc hp hJ hlam,
      show mpT = mpT ^ (1 : ℤ) from (zpow_one _).symm,
      weilRep_mpT_zpow_vecH_of_xi hA H η lam (l := 1)
        (fun γ hγ ↦ by rw [one_zsmul, xiHComp_pairing_sub hA hc γ hγ]),
      one_zsmul, one_zsmul]
  · set l := bParam hA hp hJ η lam
    set η' := η + lam + xiHComp hA hc
    have hξJ : xiHComp hA hc ∈ HPerp A J :=
      xiHComp_mem_orthogonalComplement_of_isIsotropic hA hc hJH hJ_iso
    have hmem : η' - (l + 1) • lam ∈ HPerp A J := by
      have h1 : η' - (l + 1) • lam = (η - l • lam) + xiHComp hA hc := by
        dsimp [η']; rw [add_zsmul, one_zsmul]; abel
      rw [h1]
      exact (HPerp A J).add_mem (sub_bParam_smul_mem hA hp hJ η lam hlam) hξJ
    have hmod : l + 1 ≡ bParam hA hp hJ η' lam [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      set l' := bParam hA hp hJ η' lam
      have hdiff : (l' - (l + 1)) • lam ∈ HPerp A J := by
        have heq : (l' - (l + 1)) • lam = (η' - (l + 1) • lam) - (η' - l' • lam) := by
          rw [sub_zsmul]; abel
        rw [heq]
        exact (HPerp A J).sub_mem hmem (sub_bParam_smul_mem hA hp hJ η' lam hlam)
      exact prime_dvd_of_zsmul_mem_orthogonalComplement hA hp hJ hlam hdiff
    rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam, vecBHJ_of_notMem_perp hA hc hp hJ hlam,
      weilRep_mpT_vecBHJSum, vecBHJSum_eq_of_modEq_prime hA hc hp hexp hcond hmod]

private lemma prime_dvd_natCard_qperp {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Nat.card (QPerp A H)) : q = p := by
  cases nonempty_fintype (Multiplicative (QPerp A H))
  have : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ Fintype.card (Multiplicative (QPerp A H)) := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card q hd
  have hp_zero : p • Multiplicative.toAdd x = 0 := by
    obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    rw [← hτ, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    exact hexp τ.1 τ.2
  have hp1 : x ^ p = 1 := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = 1
    rw [hp_zero]; rfl
  have hqp : q ∣ p := hx ▸ orderOf_dvd_of_pow_eq_one hp1
  exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one

private lemma isCoprime_of_lt_prime_natCard_qperp {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} {p : ℕ} (hp : p.Prime) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    {l : ℤ} (hl_pos : 0 < l) (hl_lt : l < p) :
    IsCoprime l (Nat.card (QPerp A H) : ℤ) := by
  have hl_nat : 0 < l.natAbs := Int.natAbs_pos.mpr hl_pos.ne'
  have hl_lt_nat : l.natAbs < p := by omega
  have hcop : Nat.Coprime l.natAbs (Nat.card (QPerp A H)) := by
    by_contra hnot
    have hg : Nat.gcd l.natAbs (Nat.card (QPerp A H)) ≠ 1 := hnot
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
    have hq_eq := prime_dvd_natCard_qperp hp hexp hq (hqd.trans (Nat.gcd_dvd_right _ _))
    subst hq_eq
    have hq_le := Nat.le_of_dvd hl_nat (hqd.trans (Nat.gcd_dvd_left _ _))
    omega
  rw [← Int.natAbs_of_nonneg hl_pos.le]
  exact_mod_cast hcop.isCoprime

private lemma exists_milgramInverse_modEq {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {l : ℤ} (hl_pos : 0 < l) (hl_lt : l < p) :
    ∃ k : ℤ, IsMilgramInverse A H l (xiLComp hA hc l) k ∧ (p : ℤ) ∣ k * l - 1 := by
  by_cases hl1 : l = 1
  · subst hl1
    refine ⟨1, ?_, by norm_num⟩
    by_cases hcase : A.IsIsotropic H ∨ Odd (1 : ℤ)
    · rw [isMilgramInverse_pos hcase]; simp
    · exact absurd (Or.inr odd_one) hcase
  · have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · omega
      · exact hodd
    set m := Nat.card (QPerp A H)
    have hm_odd : Odd m := by
      by_contra hev
      have h2 : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2eq := prime_dvd_natCard_qperp hp hexp Nat.prime_two h2
      subst h2eq; exact (by decide : ¬ Odd 2) hp_odd
    have hl_cop_m : IsCoprime l (m : ℤ) := isCoprime_of_lt_prime_natCard_qperp hp hexp hl_pos hl_lt
    have hl_cop_p : IsCoprime l (p : ℤ) := by
      rw [← Int.natAbs_of_nonneg hl_pos.le]
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hl_pos.ne') hd
        omega).symm.isCoprime
    have hl_cop_pm : IsCoprime l ((p * m : ℕ) : ℤ) := by
      push_cast; exact hl_cop_p.mul_right hl_cop_m
    have hm_perp_pair (z : A) (hz : z ∈ HPerp A H) (γ : A) (hγ : γ ∈ HPerp A H) :
        m • A.toFiniteBilinearModule.pairing γ z = 0 := by
      have hm_mem : m • γ ∈ H := by
        have hq0 : (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
            (m • (⟨γ, hγ⟩ : HPerp A H)) = 0 := by rw [map_nsmul, card_nsmul_eq_zero']
        rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf] at hq0
      rw [← A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm]
      exact (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H z).mp hz _ hm_mem
    by_cases hiso : A.IsIsotropic H
    · have hξ_perp : xiLComp hA hc l ∈ HPerp A H := by
        rcases Int.even_or_odd l with hl_ev | hl_od
        · rw [xiLComp_of_even hA hc hl_ev]; exact zero_mem _
        · rw [xiLComp_of_odd hA hc hl_od, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro γ hγ
          rw [A.toFiniteBilinearModule.pairing_comm, ← xiHComp_pairing_sub hA hc γ hγ]
          exact A.isIsotropic_def.mp hiso γ hγ
      have hq_m : ∀ γ ∈ HPerp A H, m • A.quadratic γ = 0 := fun γ hγ ↦ by
        have h := (A.orthogonalQuotient H hiso).nsmul_quadratic_of_odd hm_odd
          (A.orthogonalQuotientMk H hiso ⟨γ, hγ⟩) (by
            rw [← map_nsmul, A.orthogonalQuotientMk_eq_zero_iff]
            have hq0 : (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
                (m • (⟨γ, hγ⟩ : HPerp A H)) = 0 := by rw [map_nsmul, card_nsmul_eq_zero']
            rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
              AddSubgroup.mem_addSubgroupOf] at hq0)
        simpa only [A.orthogonalQuotient_quadratic_mk] using h
      obtain ⟨k, b, hkb⟩ := hl_cop_pm
      have hkl : k * l - 1 = -(b * ((p * m : ℕ) : ℤ)) := by linarith
      refine ⟨k, ?_, ⟨-b * m, by rw [hkl]; push_cast; ring⟩⟩
      rw [isMilgramInverse_pos (Or.inl hiso)]
      refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_, ?_⟩
      · rw [hkl, neg_zsmul, mul_zsmul, show ((p * m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) by push_cast; rfl,
          mul_zsmul, natCast_zsmul, natCast_zsmul, hm_perp_pair _ hξ_perp γ hγ,
          smul_zero, smul_zero, neg_zero]
      · rw [hkl, neg_zsmul, mul_zsmul, show ((p * m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) by push_cast; rfl,
          mul_zsmul, natCast_zsmul, natCast_zsmul, hq_m γ hγ, smul_zero, smul_zero, neg_zero]
      · rw [hkl, neg_zsmul, mul_zsmul, show ((p * m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) by push_cast; rfl,
          mul_zsmul, natCast_zsmul, natCast_zsmul, hq_m _ hξ_perp, smul_zero, smul_zero, neg_zero]
    · by_cases hl_odd : Odd l
      · have hH0 := isIsotropic_isotropicPart hH
        let H0 := isotropicPart hH
        let A0 := A.orthogonalQuotient H0 hH0
        have hcard_mul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA hH0
        have hcard_prod := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
          A.toFiniteBilinearModule hA H
        have hm_mul : m * Nat.card H = Nat.card (HPerp A H) := by
          have hi := (H.addSubgroupOf (HPerp A H)).card_mul_index
          rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe
              ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)).toEquiv,
            AddSubgroup.index_eq_card, mul_comm] at hi
          exact hi
        rw [← hm_mul, index_isotropicPart_of_not_isIsotropic hH hiso] at hcard_prod
        have hcardA0 : Nat.card A0 = 4 * m := by
          apply Nat.mul_right_cancel (pow_pos (Nat.card_pos (α := H0)) 2)
          rw [hcard_mul, ← hcard_prod]; ring
        have hξp : xiLComp hA hc l ∈ HPerp A H0 := by
          rw [xiLComp_of_odd hA hc hl_odd, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro γ hγ
          rw [A.toFiniteBilinearModule.pairing_comm, ← xiHComp_pairing_sub hA hc γ hγ.1]
          exact hγ.2
        have hle0 : HPerp A H ≤ HPerp A H0 :=
          A.toFiniteBilinearModule.orthogonalComplement_anti (isotropicPart_le hH)
        have hq0 : ∀ γ ∈ HPerp A H0, (8 * m) • A.quadratic γ = 0 := fun γ hγ ↦ by
          have h := A0.two_mul_natCard_nsmul_quadratic (A.orthogonalQuotientMk H0 hH0 ⟨γ, hγ⟩)
          rw [hcardA0, show 2 * (4 * m) = 8 * m by ring] at h
          rwa [A.orthogonalQuotient_quadratic_mk] at h
        have hp0 : ∀ γ ∈ HPerp A H0,
            (8 * m) • A.toFiniteBilinearModule.pairing γ (xiLComp hA hc l) = 0 := fun γ hγ ↦ by
          have h0 : (4 * m) • A.orthogonalQuotientMk H0 hH0 ⟨xiLComp hA hc l, hξp⟩ = 0 := by
            rw [← hcardA0]; exact card_nsmul_eq_zero'
          have h1 := congrArg (A0.toFiniteBilinearModule.pairing
            (A.orthogonalQuotientMk H0 hH0 ⟨γ, hγ⟩)) h0
          rw [map_nsmul, map_zero, A.orthogonalQuotient_pairing_mk] at h1
          rw [← show 4 * m + 4 * m = 8 * m by ring, add_nsmul, h1, add_zero]
        have hl_cop_8 : IsCoprime l (8 : ℤ) := by
          obtain ⟨t, rfl⟩ := hl_odd
          have h2 : IsCoprime (2 * t + 1) 2 := ⟨1, -t, by ring⟩
          exact (h2.pow_right : IsCoprime (2 * t + 1) (2 ^ 3))
        have hl_cop_8pm : IsCoprime l ((p * (8 * m) : ℕ) : ℤ) := by
          push_cast; exact hl_cop_p.mul_right (hl_cop_8.mul_right hl_cop_m)
        obtain ⟨k, b, hkb⟩ := hl_cop_8pm
        have hkl : k * l - 1 = -(b * ((p * (8 * m) : ℕ) : ℤ)) := by linarith
        refine ⟨k, ?_, ⟨-b * (8 * m), by rw [hkl]; push_cast; ring⟩⟩
        rw [isMilgramInverse_pos (Or.inr hl_odd)]
        refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_, ?_⟩
        · rw [hkl, neg_zsmul, mul_zsmul,
            show ((p * (8 * m) : ℕ) : ℤ) = (p : ℤ) * ((8 * m : ℕ) : ℤ) by push_cast; rfl,
            mul_zsmul, natCast_zsmul, natCast_zsmul, hp0 γ (hle0 hγ),
            smul_zero, smul_zero, neg_zero]
        · rw [hkl, neg_zsmul, mul_zsmul,
            show ((p * (8 * m) : ℕ) : ℤ) = (p : ℤ) * ((8 * m : ℕ) : ℤ) by push_cast; rfl,
            mul_zsmul, natCast_zsmul, natCast_zsmul, hq0 γ (hle0 hγ),
            smul_zero, smul_zero, neg_zero]
        · rw [hkl, neg_zsmul, mul_zsmul,
            show ((p * (8 * m) : ℕ) : ℤ) = (p : ℤ) * ((8 * m : ℕ) : ℤ) by push_cast; rfl,
            mul_zsmul, natCast_zsmul, natCast_zsmul, hq0 _ hξp, smul_zero, smul_zero, neg_zero]
      · have hl_even : Even l := Int.not_odd_iff_even.mp hl_odd
        have hξ0 : xiLComp hA hc l = 0 := xiLComp_of_even hA hc hl_even
        have h2m2 : ∀ γ ∈ HPerp A H, (2 * m ^ 2) • A.quadratic γ = 0 := fun γ hγ ↦ by
          have hm_mem : m • γ ∈ H := by
            have hq0 : (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
                (m • (⟨γ, hγ⟩ : HPerp A H)) = 0 := by rw [map_nsmul, card_nsmul_eq_zero']
            rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
              AddSubgroup.mem_addSubgroupOf] at hq0
          have hm2 := two_nsmul_quadratic_qiso hH hm_mem
          have hp0 := A.quadratic_zsmul_add_zsmul γ 0 (m : ℤ) 0
          simp only [zero_zsmul, add_zero, A.quadratic.map_zero, smul_zero, mul_zero] at hp0
          rwa [← natCast_zsmul _ m, hp0, ← Nat.cast_mul, ← pow_two, natCast_zsmul,
            ← mul_nsmul, mul_comm] at hm2
        have hl_cop_pm2 : IsCoprime l ((p * m ^ 2 : ℕ) : ℤ) := by
          push_cast; exact hl_cop_p.mul_right hl_cop_m.pow_right
        obtain ⟨a, b, hab⟩ := hl_cop_pm2
        let k : ℤ := if Even a then a else a + (p * m ^ 2 : ℕ)
        have hk_even : Even k := by
          dsimp only [k]; split_ifs with ha
          · exact ha
          · exact (Int.not_even_iff_odd.mp ha).add_odd (by exact_mod_cast hp_odd.mul hm_odd.pow)
        obtain ⟨c, hkl⟩ : ((p * m ^ 2 : ℕ) : ℤ) ∣ k * l - 1 := by
          dsimp only [k]; split_ifs with ha
          · exact ⟨-b, by push_cast at hab ⊢; linear_combination hab⟩
          · exact ⟨-b + l, by push_cast at hab ⊢; linear_combination hab⟩
        refine ⟨k, ?_, dvd_trans (by exact_mod_cast dvd_mul_right p (m ^ 2)) ⟨c, hkl⟩⟩
        rw [isMilgramInverse_neg (not_or.mpr ⟨hiso, hl_odd⟩)]
        refine ⟨hk_even, 1, ?_⟩; simp only [pow_one, hξ0, FiniteBilinearModule.pairing_zero_right,
          A.quadratic.map_zero, smul_zero, implies_true, and_true, true_and]
        intro γ hγ
        rw [hkl, ← mul_zsmul,
          show (2 : ℤ) * (↑(p * m ^ 2) * c) = (p * c : ℤ) * ((2 * m ^ 2 : ℕ) : ℤ) by
            push_cast; ring,
          mul_zsmul, natCast_zsmul, h2m2 γ hγ, smul_zero]

private lemma mpS_vecBHJ_case3_aux {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (_hJH : J ≤ H) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {η lam : A} (hlam : lam ∉ HPerp A J)
    (hη : η ∉ HPerp A J) :
    ∃ (ε : ℂ) (k : ℤ), ε ^ 8 = 1 ∧ (p : ℤ) ∣ k * bParam hA hp hJ η lam - 1 ∧
      weilRep hA mpS (vecBHJ hA hc hp hJ η lam) =
        (ε * expCircle (-A.toFiniteBilinearModule.pairing lam η)) •
          vecBHJSum hA hc (-k) (-lam) η := by
  set l := bParam hA hp hJ η lam
  have hl_ne0 : l ≠ 0 := fun hl0 ↦ by
    have hm := sub_bParam_smul_mem hA hp hJ η lam hlam
    dsimp [l] at hl0; rw [hl0, zero_smul, sub_zero] at hm; exact hη hm
  have hl_pos : 0 < l := lt_of_le_of_ne (bParam_nonneg hA hp hJ η lam) hl_ne0.symm
  have hl_lt : l < p := bParam_lt hA hp hJ η lam
  have hl_cop : IsCoprime l (Nat.card (QPerp A H) : ℤ) :=
    isCoprime_of_lt_prime_natCard_qperp hp hexp hl_pos hl_lt
  obtain ⟨k, hk, hkl_p⟩ := exists_milgramInverse_modEq hA hc hp hexp hl_pos hl_lt
  let ε : ℂ := expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
    ZMod.toRatAddCircle 8 A.gaussSign - k • A.quadratic (xiLComp hA hc l))
  have hε8 : ε ^ 8 = 1 := by
    dsimp [ε]; rw [← AddChar.map_nsmul_eq_pow, smul_sub, smul_sub,
      show (8 : ℕ) • ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign = 0 by
        rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero],
      show (8 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign = 0 by
        rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero],
      sub_zero, zero_sub, smul_comm (8 : ℕ) k,
      show (8 : ℕ) • A.quadratic (xiLComp hA hc l) = 0 by
        rcases Int.even_or_odd l with hl_ev | hl_od
        · rw [xiLComp_of_even hA hc hl_ev, A.quadratic.map_zero, smul_zero]
        · rw [xiLComp_of_odd hA hc hl_od]; exact eight_nsmul_quadratic_xiHComp hA hc,
      smul_zero, neg_zero, AddChar.map_zero_eq_one]
  refine ⟨ε, k, hε8, hkl_p, ?_⟩
  have hxi_diff : k • xiLComp hA hc l - xiLComp hA hc (-k) ∈ H := by
    by_cases hiso : A.IsIsotropic H
    · have hmem : xiHComp hA hc ∈ H := by
        suffices hpp : xiHComp hA hc ∈ HPerp A (HPerp A H) by
          rw [hPerp_eq, hPerp_eq] at hpp
          rwa [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
            A.toFiniteBilinearModule hA H] at hpp
        rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
        intro x hx; rw [hPerp_eq] at hx; rw [← hc.sup_eq] at hx
        obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
        rw [A.toFiniteBilinearModule.pairing_comm, A.toFiniteBilinearModule.pairing_add_left,
          xiHComp_pairing_complement hA hc τ hτT, add_zero, ← xiHComp_pairing_sub hA hc γ hγH,
          A.isIsotropic_def.mp hiso γ hγH]
      have hL (m : ℤ) : xiLComp hA hc m ∈ H := by
        rcases Int.even_or_odd m with hm | hm
        · rw [xiLComp_of_even hA hc hm]; exact H.zero_mem
        · rw [xiLComp_of_odd hA hc hm]; exact hmem
      exact H.sub_mem (H.zsmul_mem (hL l) k) (hL (-k))
    · rcases Int.even_or_odd l with hl_ev | hl_od
      · have hk_ev : Even k := by
          rw [isMilgramInverse_neg (not_or.mpr ⟨hiso, Int.not_odd_iff_even.mpr hl_ev⟩)] at hk
          exact hk.1
        rw [xiLComp_of_even hA hc hl_ev, xiLComp_of_even hA hc hk_ev.neg, smul_zero, sub_self]
        exact H.zero_mem
      · have hk_odd : Odd k := by
          rw [isMilgramInverse_pos (Or.inr hl_od)] at hk
          by_contra hk_not
          obtain ⟨t, rfl⟩ := Int.not_odd_iff_even.mp hk_not
          have hnot_iso : ∃ γ ∈ H, A.quadratic γ ≠ 0 := by
            by_contra hn; push Not at hn; exact hiso (A.isIsotropic_def.mpr hn)
          obtain ⟨γ, hγH, hqγ⟩ := hnot_iso
          have h1 : (1 : ℤ) • A.quadratic γ =
              (2 * (t * l)) • A.quadratic γ - ((t + t) * l - 1) • A.quadratic γ := by module
          rw [hk.2.1 γ ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hγH), sub_zero,
            one_zsmul] at h1
          have h2q := two_nsmul_quadratic_qiso hH hγH
          rw [mul_comm 2, mul_zsmul, two_zsmul, ← two_nsmul, h2q, smul_zero] at h1
          exact hqγ h1
        rw [xiLComp_of_odd hA hc hl_od, xiLComp_of_odd hA hc hk_odd.neg,
          show k • xiHComp hA hc - xiHComp hA hc = (k - 1) • xiHComp hA hc by module]
        obtain ⟨t, rfl⟩ := hk_odd
        rw [show (2 * t + 1 - 1) = t * 2 by ring, mul_zsmul, two_zsmul, ← two_nsmul]
        exact H.zsmul_mem (two_nsmul_xiHComp_mem hA hc) t
  let η₀ := η - l • lam - xiLComp hA hc l
  have hS := congrArg (weilRep hA mpS) (vecBHJSum_eq_mpT_zpow_vecH_perp hA hc l η lam)
  rw [map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
    weilRep_mpS_mul_mpT_zpow_vecH_perp hA hH hl_cop (xiLComp_spec hA hc l) hk η₀ lam] at hS
  have hidx1 : η₀ + l • lam + xiLComp hA hc l = η := by dsimp [η₀]; abel
  have hidx2 : (k * l - 1) • lam + k • η₀ = -lam - (-k) • η - k • xiLComp hA hc l := by
    dsimp [η₀]; module
  have hvec_shift :
      vecH A (HPerp A H) ((k * l - 1) • lam + k • η₀) (η₀ + l • lam + xiLComp hA hc l) =
        vecH A (HPerp A H) (-lam - (-k) • η - xiLComp hA hc (-k)) η := by
    rw [hidx1, hidx2]
    refine vecH_eq_of_sub_mem_orthogonalComplement ?_
    rw [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H,
      show (-lam - (-k) • η - k • xiLComp hA hc l) -
        (-lam - (-k) • η - xiLComp hA hc (-k)) =
        -(k • xiLComp hA hc l - xiLComp hA hc (-k)) by abel]
    exact H.neg_mem hxi_diff
  rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam, hS, hvec_shift,
    vecBHJSum_eq_mpT_zpow_vecH_perp hA hc (-k) (-lam) η, smul_smul, smul_smul]
  congr 1
  have hq0 : l • A.quadratic lam + A.toFiniteBilinearModule.pairing lam (η₀ + xiLComp hA hc l) =
      A.toFiniteBilinearModule.pairing lam η - l • A.quadratic lam := by
    have h2q : (2 : ℤ) • A.quadratic lam = A.toFiniteBilinearModule.pairing lam lam := by
      rw [two_zsmul, ← two_nsmul, ← QuadraticMap.polar_self, A.polar_eq_pairing]
    rw [show η₀ + xiLComp hA hc l = η - l • lam by dsimp [η₀]; abel,
      map_sub (A.toFiniteBilinearModule.pairing lam),
      map_zsmul (A.toFiniteBilinearModule.pairing lam), ← h2q, two_zsmul, smul_add]; abel
  have hqη0 : A.quadratic η₀ + A.toFiniteBilinearModule.pairing η₀ (xiLComp hA hc l) =
      A.quadratic (η - l • lam) - A.quadratic (xiLComp hA hc l) := by
    have h2 := QuadraticMap.map_add A.quadratic η₀ (xiLComp hA hc l)
    rw [A.polar_eq_pairing, add_right_comm,
      show η₀ + xiLComp hA hc l = η - l • lam by dsimp [η₀]; abel] at h2
    exact eq_sub_of_add_eq h2.symm
  have hqηl : A.quadratic (η - l • lam) = A.quadratic η + (l * l) • A.quadratic lam -
      l • A.toFiniteBilinearModule.pairing lam η := by
    have hm := A.quadratic_zsmul_add_zsmul η lam 1 (-l)
    simp only [one_zsmul, one_mul, mul_neg, neg_mul, neg_neg] at hm
    rw [show η - l • lam = η + (-l) • lam by rw [neg_zsmul]; abel, hm,
      A.toFiniteBilinearModule.pairing_comm η lam, neg_zsmul, ← sub_eq_add_neg]; abel
  have hkη : k • A.quadratic η₀ + k • A.toFiniteBilinearModule.pairing η₀ (xiLComp hA hc l) =
      k • A.quadratic (η - l • lam) - k • A.quadratic (xiLComp hA hc l) := by
    rw [← smul_add, hqη0, smul_sub]
  simp only [ε, ← AddChar.map_add_eq_mul]
  congr 1
  rw [hq0, smul_sub, add_assoc _ _ (k • A.toFiniteBilinearModule.pairing η₀ (xiLComp hA hc l)),
    hkη, hqηl, smul_sub, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
    show -((-k) • A.quadratic η) = k • A.quadratic η by rw [neg_zsmul, neg_neg]]
  have hc_lam : -(l • A.quadratic lam) - (k * l - 1) • (l • A.quadratic lam) +
      (k * (l * l)) • A.quadratic lam = 0 := by
    rw [sub_eq_add_neg]; simp only [← mul_zsmul, ← neg_zsmul, ← add_zsmul]
    rw [show -l + -((k * l - 1) * l) + k * (l * l) = 0 by ring, zero_zsmul]
  have hc_pair : (k * l - 1) • A.toFiniteBilinearModule.pairing lam η -
      (k * l) • A.toFiniteBilinearModule.pairing lam η =
      -A.toFiniteBilinearModule.pairing lam η := by
    rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul,
      show (k * l - 1) + -(k * l) = -1 by ring, neg_one_zsmul]
  rw [show -(l • A.quadratic lam) + ((ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
        ZMod.toRatAddCircle 8 A.gaussSign) + ((k * l - 1) • A.toFiniteBilinearModule.pairing lam η -
        ((k * l - 1) * l) • A.quadratic lam + (k • A.quadratic η + (k * (l * l)) • A.quadratic lam -
        (k * l) • A.toFiniteBilinearModule.pairing lam η - k • A.quadratic (xiLComp hA hc l)))) =
      (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
        ZMod.toRatAddCircle 8 A.gaussSign - k • A.quadratic (xiLComp hA hc l)) +
        (-(l • A.quadratic lam) - (k * l - 1) • (l • A.quadratic lam) +
          (k * (l * l)) • A.quadratic lam) +
        ((k * l - 1) • A.toFiniteBilinearModule.pairing lam η -
          (k * l) • A.toFiniteBilinearModule.pairing lam η) + k • A.quadratic η by
    rw [← mul_zsmul]; abel]
  rw [hc_lam, hc_pair, add_zero]

private lemma mpS_vecBHJ_case12_aux {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    {η lam : A} (hnot : η ∉ HPerp A J ∨ lam ∉ HPerp A J) (hor : lam ∈ HPerp A J ∨ η ∈ HPerp A J) :
    weilRep hA mpS (vecBHJ hA hc hp hJ η lam) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-A.toFiniteBilinearModule.pairing lam η)) • vecBHJ hA hc hp hJ (-lam) η := by
  have hb0 : ∀ u v : A, u ∈ HPerp A J → v ∉ HPerp A J → bParam hA hp hJ u v = 0 := by
    intro u v hu hv
    have heq := bParam_eq_of_sub_mem hA hp hJ (η₁ := u) (η₂ := 0) (lam₁ := v) (lam₂ := v)
      (by simpa using hu) (sub_self v ▸ zero_mem _)
    rw [heq]
    by_contra hne
    have hpos : 0 < bParam hA hp hJ 0 v := lt_of_le_of_ne (bParam_nonneg hA hp hJ 0 v) (Ne.symm hne)
    have hlt := bParam_lt hA hp hJ 0 v
    have hmem := sub_bParam_smul_mem hA hp hJ 0 v hv
    rw [zero_sub, neg_mem_iff] at hmem
    have hdvd : (p : ℤ) ∣ bParam hA hp hJ 0 v :=
      prime_dvd_of_zsmul_mem_orthogonalComplement hA hp hJ hv hmem
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by nlinarith
    nlinarith
  have hvec0 : ∀ u v : A, vecBHJSum hA hc 0 u v = vecH A (HPerp A H) u v := fun u v ↦ by
    rw [vecBHJSum_eq_mpT_zpow_vecH_perp, zero_smul, neg_zero, AddChar.map_zero_eq_one,
      one_smul, zpow_zero, map_one, Module.End.one_eq_id, LinearMap.id_apply,
      xiLComp_of_even hA hc (by decide : Even (0 : ℤ)), zero_smul, sub_zero, sub_zero]
  rcases hor with hlam | hη
  · have hη_not : η ∉ HPerp A J := hnot.resolve_right (not_not.mpr hlam)
    rw [vecBHJ_of_mem_perp hA hc hp hJ hlam, vecBHJ_of_notMem_perp hA hc hp hJ hη_not,
      hb0 (-lam) η ((HPerp A J).neg_mem hlam) hη_not, hvec0, weilRep_mpS_vecH]
  · have hlam_not : lam ∉ HPerp A J := hnot.resolve_left (not_not.mpr hη)
    rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam_not, hb0 η lam hη hlam_not, hvec0,
      vecBHJ_of_mem_perp hA hc hp hJ hη, weilRep_mpS_vecH,
      FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
        A.toFiniteBilinearModule hA H]

/-- Unconditional `mpS` action on `vecBHJ` when `η ∉ J⊥ ∨ λ ∉ J⊥` and `J ≤ H`: returns
an 8th root of unity `ε` and a shift `δ ∈ H⊥` (which is `0` when `λ ∈ J⊥ ∨ η ∈ J⊥`). -/
theorem weilRep_mpS_vecBHJ_exists_shift {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) {η lam : A}
    (hnot : η ∉ HPerp A J ∨ lam ∉ HPerp A J) :
    ∃ (ε : ℂ) (δ : A), ε ^ 8 = 1 ∧ δ ∈ HPerp A H ∧
      ((lam ∈ HPerp A J ∨ η ∈ HPerp A J) → δ = 0) ∧
      weilRep hA mpS (vecBHJ hA hc hp hJ η lam) =
        (ε * expCircle (-A.toFiniteBilinearModule.pairing lam η)) •
          vecBHJ hA hc hp hJ (-lam + δ) η := by
  by_cases hor : lam ∈ HPerp A J ∨ η ∈ HPerp A J
  · refine ⟨expCircle (-ZMod.toRatAddCircle 8 A.gaussSign), 0, ?_, zero_mem _, fun _ ↦ rfl, ?_⟩
    · rw [← AddChar.map_nsmul_eq_pow, smul_neg, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero,
        zero_mul, map_zero, neg_zero, AddChar.map_zero_eq_one]
    · rw [add_zero]; exact mpS_vecBHJ_case12_aux hA hc hp hJ hnot hor
  · push Not at hor
    obtain ⟨ε, k, hε8, hkl_p, hS⟩ := mpS_vecBHJ_case3_aux hA hc hp hJ hJH hexp hor.1 hor.2
    set l := bParam hA hp hJ η lam
    have hmem : (-lam) - (-k) • η ∈ HPerp A J := by
      have hsub : (-lam) - (-k) • η = (k * l - 1) • lam + k • (η - l • lam) := by module
      rw [hsub]
      obtain ⟨q, hq⟩ := hkl_p
      have hp_lam : p • lam ∈ HPerp A J := prime_nsmul_mem_orthogonalComplement hA hJ lam
      exact (HPerp A J).add_mem
        (by rw [hq, mul_comm (p : ℤ) q, mul_zsmul, natCast_zsmul]
            exact (HPerp A J).zsmul_mem hp_lam q)
        ((HPerp A J).zsmul_mem (sub_bParam_smul_mem hA hp hJ η lam hor.1) k)
    have hdvd : (p : ℤ) ∣ (-k) - bParam hA hp hJ (-lam) η := by
      set l' := bParam hA hp hJ (-lam) η
      have hdiff : (l' - (-k)) • η ∈ HPerp A J := by
        rw [show (l' - (-k)) • η = ((-lam) - (-k) • η) - ((-lam) - l' • η) by rw [sub_zsmul]; abel]
        exact (HPerp A J).sub_mem hmem (sub_bParam_smul_mem hA hp hJ (-lam) η hor.2)
      exact dvd_sub_comm.mp (prime_dvd_of_zsmul_mem_orthogonalComplement hA hp hJ hor.2 hdiff)
    obtain ⟨δ, hδ_perp, heq, _, _⟩ := vecBHJSum_eq_add_of_dvd hA hc hexp hdvd (-lam) η
    have hδ_Jperp : δ ∈ HPerp A J := A.toFiniteBilinearModule.orthogonalComplement_anti hJH hδ_perp
    have hbp : bParam hA hp hJ (-lam + δ) η = bParam hA hp hJ (-lam) η :=
      bParam_eq_of_sub_mem hA hp hJ (by simpa using hδ_Jperp) (sub_self η ▸ zero_mem _)
    refine ⟨ε, δ, hε8, hδ_perp, fun h ↦ absurd h (not_or.mpr hor), ?_⟩
    rw [hS, vecBHJ_of_notMem_perp hA hc hp hJ hor.2, hbp, heq]

/-- Repaired Proposition 3.9 (`\label{formbHJ}`, `S` formula): under `J ≤ H`,
`∀ x ∈ H⊥, p • x ∈ H`, and `Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0`, `mpS` maps `vecBHJ η λ`
to `ε_J(S, v) * e(-(λ, η)) • vecBHJ (-λ) η` with `ε_J(S, v) ^ 8 = 1`. -/
theorem formbHJ_S_repaired {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (hcond : Odd p ∨ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) {η lam : A}
    (hnot : η ∉ HPerp A J ∨ lam ∉ HPerp A J) :
    ∃ ε : ℂ, ε ^ 8 = 1 ∧
      weilRep hA mpS (vecBHJ hA hc hp hJ η lam) =
        (ε * expCircle (-A.toFiniteBilinearModule.pairing lam η)) •
          vecBHJ hA hc hp hJ (-lam) η := by
  by_cases hor : lam ∈ HPerp A J ∨ η ∈ HPerp A J
  · refine ⟨expCircle (-ZMod.toRatAddCircle 8 A.gaussSign), ?_,
      mpS_vecBHJ_case12_aux hA hc hp hJ hnot hor⟩
    rw [← AddChar.map_nsmul_eq_pow, smul_neg, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul, map_zero, neg_zero, AddChar.map_zero_eq_one]
  · push Not at hor
    obtain ⟨ε, k, hε8, hkl_p, hS⟩ := mpS_vecBHJ_case3_aux hA hc hp hJ hJH hexp hor.1 hor.2
    set l := bParam hA hp hJ η lam
    have hmem : (-lam) - (-k) • η ∈ HPerp A J := by
      have hsub : (-lam) - (-k) • η = (k * l - 1) • lam + k • (η - l • lam) := by module
      rw [hsub]
      obtain ⟨q, hq⟩ := hkl_p
      have hp_lam : p • lam ∈ HPerp A J := prime_nsmul_mem_orthogonalComplement hA hJ lam
      exact (HPerp A J).add_mem
        (by rw [hq, mul_comm (p : ℤ) q, mul_zsmul, natCast_zsmul]
            exact (HPerp A J).zsmul_mem hp_lam q)
        ((HPerp A J).zsmul_mem (sub_bParam_smul_mem hA hp hJ η lam hor.1) k)
    have hmod : (-k) ≡ bParam hA hp hJ (-lam) η [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      set l' := bParam hA hp hJ (-lam) η
      have hdiff : (l' - (-k)) • η ∈ HPerp A J := by
        rw [show (l' - (-k)) • η = ((-lam) - (-k) • η) - ((-lam) - l' • η) by rw [sub_zsmul]; abel]
        exact (HPerp A J).sub_mem hmem (sub_bParam_smul_mem hA hp hJ (-lam) η hor.2)
      exact prime_dvd_of_zsmul_mem_orthogonalComplement hA hp hJ hor.2 hdiff
    refine ⟨ε, hε8, ?_⟩
    rw [hS, vecBHJ_of_notMem_perp hA hc hp hJ hor.2,
      vecBHJSum_eq_of_modEq_prime hA hc hp hexp hcond hmod]

end FormbHJSection

/-! ## Theorem 3.10 (`\label{arrowJperp}`): Full Repaired `Mp2Z` Action on `vecBHJ` -/

section ArrowJperpSection

private lemma sl2zVecAct_notBothPerp {A : FiniteQuadraticModule.{u}} {J : AddSubgroup A}
    (M : SL(2, ℤ)) {v : A × A} (hv : v.1 ∉ HPerp A J ∨ v.2 ∉ HPerp A J) :
    (sl2zVecAct M v).1 ∉ HPerp A J ∨ (sl2zVecAct M v).2 ∉ HPerp A J := by
  by_contra h
  push Not at h
  have hinv := show v = sl2zVecAct M⁻¹ (sl2zVecAct M v) by
    rw [← sl2zVecAct_mul, inv_mul_cancel, sl2zVecAct_one]
  have hmem (u : A × A) (hu : u.1 ∈ HPerp A J ∧ u.2 ∈ HPerp A J) (N : SL(2, ℤ)) :
      (sl2zVecAct N u).1 ∈ HPerp A J ∧ (sl2zVecAct N u).2 ∈ HPerp A J :=
    ⟨(HPerp A J).add_mem ((HPerp A J).zsmul_mem hu.1 _) ((HPerp A J).zsmul_mem hu.2 _),
      (HPerp A J).add_mem ((HPerp A J).zsmul_mem hu.1 _) ((HPerp A J).zsmul_mem hu.2 _)⟩
  have hbot := hmem _ h M⁻¹
  rw [← hinv] at hbot
  exact hv.elim (fun h1 ↦ h1 hbot.1) (fun h2 ↦ h2 hbot.2)

private lemma vecBHJ_add_sub_left {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) {η δ lam : A} (hδ : δ ∈ H) :
    vecBHJ hA hc hp hJ (η + δ) lam = vecBHJ hA hc hp hJ η lam := by
  by_cases hlam : lam ∈ HPerp A J
  · refine vecBHJ_eq_of_sub_mem_orthogonalComplement_of_mem_perp hA hc hp hJ hlam ?_
    simpa only [add_sub_cancel_left] using
      ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hδ)
  · exact vecBHJ_eq_of_sub_mem_sub hA hc hp hJ hJH hlam (by simpa using hδ)

/-- Theorem 3.10 (`\label{arrowJperp}`): repaired full `Mp2Z` action on `vecBHJ`.
Assuming `J ≤ H`, `A.IsIsotropic J`, `∀ x ∈ H⊥, p • x ∈ H`, and
`Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0`, every `M : Mp2Z` sends `vecBHJ v` (with
`v.1 ∉ J⊥ ∨ v.2 ∉ J⊥`) to `ε * e(twistQ ξ₀ M v) • vecBHJ (twistAct ξ₀ M v)` for an 8th root of
unity `ε`. -/
theorem weilRep_vecBHJ_of_isIsotropic_J {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (hcond : Odd p ∨ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0) (M : Mp2Z) {v : A × A}
    (hv : v.1 ∉ HPerp A J ∨ v.2 ∉ HPerp A J) :
    ∃ ε : ℂ, ε ^ 8 = 1 ∧
      weilRep hA M (vecBHJ hA hc hp hJ v.1 v.2) =
        (ε * expCircle (twistQ A (xiHComp hA hc) M v)) •
          vecBHJ hA hc hp hJ
            (twistAct (xiHComp hA hc) M v).1 (twistAct (xiHComp hA hc) M v).2 := by
  let ξ₀ := xiHComp hA hc
  have hξJ : ξ₀ ∈ HPerp A J := xiHComp_mem_orthogonalComplement_of_isIsotropic hA hc hJH hJ_iso
  have hgamma : ∀ N ∈ Subgroup.closure ({mpT ^ 2, mpS} : Set Mp2Z), ∀ u : A × A,
      (u.1 ∉ HPerp A J ∨ u.2 ∉ HPerp A J) →
      ∃ ε : ℂ, ε ^ 8 = 1 ∧
        weilRep hA N (vecBHJ hA hc hp hJ u.1 u.2) =
          (ε * expCircle (cocycleQ A (toSL2Z N) u)) •
            vecBHJ hA hc hp hJ (sl2zVecAct (toSL2Z N) u).1 (sl2zVecAct (toSL2Z N) u).2 := by
    intro N hN; induction hN using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> intro u hu
      · refine ⟨1, one_pow 8, ?_⟩
        conv_lhs =>
          rw [sq, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
            formbHJ_T_repaired hA hc hp hJ hJH hJ_iso hexp hcond u.1 u.2, map_smul,
            formbHJ_T_repaired hA hc hp hJ hJH hJ_iso hexp hcond (u.1 + u.2 + ξ₀) u.2]
        rw [smul_smul, ← AddChar.map_add_eq_mul, ← two_zsmul, one_mul, map_pow, toSL2Z_mpT,
          show (ModularGroup.T : SL(2, ℤ)) ^ 2 = ModularGroup.T ^ (2 : ℤ) from rfl,
          cocycleQ_T_zpow, sl2zVecAct_T_zpow, two_zsmul]
        congr 1
        rw [show u.1 + u.2 + ξ₀ + u.2 + ξ₀ = (u.1 + (2 : ℤ) • u.2) + 2 • ξ₀ by
          rw [two_zsmul, two_nsmul]; abel]
        dsimp only [ξ₀]
        exact vecBHJ_add_sub_left hA hc hp hJ hJH (two_nsmul_xiHComp_mem hA hc)
      · rw [toSL2Z_mpS, cocycleQ_S, sl2zVecAct_S]
        exact formbHJ_S_repaired hA hc hp hJ hJH hexp hcond hu
    | one =>
      intro u _; refine ⟨1, one_pow 8, ?_⟩
      simp [sl2zVecAct_one, cocycleQ_one]
    | mul x y _ _ ihx ihy =>
      intro u hu
      obtain ⟨ε₂, hε₂, hy⟩ := ihy u hu
      obtain ⟨ε₁, hε₁, hx⟩ := ihx (sl2zVecAct (toSL2Z y) u) (sl2zVecAct_notBothPerp (toSL2Z y) hu)
      refine ⟨ε₁ * ε₂, by rw [mul_pow, hε₁, hε₂, mul_one], ?_⟩
      rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hy, map_smul, hx, smul_smul,
        map_mul, cocycleQ_mul, sl2zVecAct_mul, AddChar.map_add_eq_mul]; ring_nf
    | inv x _ ihx =>
      intro u hu
      let w := sl2zVecAct (toSL2Z x⁻¹) u
      have hw : w.1 ∉ HPerp A J ∨ w.2 ∉ HPerp A J := sl2zVecAct_notBothPerp (toSL2Z x⁻¹) hu
      obtain ⟨ε, hε8, hx⟩ := ihx w hw
      have hact : sl2zVecAct (toSL2Z x) w = u := by
        dsimp [w]; rw [← sl2zVecAct_mul, ← map_mul, mul_inv_cancel, map_one, sl2zVecAct_one]
      rw [hact] at hx
      have heq := congrArg (weilRep hA x⁻¹) hx
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_eq_id, LinearMap.id_apply, map_smul] at heq
      have hε_ne : ε ≠ 0 := fun h ↦ by simp [h] at hε8
      have heq2 := congrArg ((ε⁻¹ * expCircle (-cocycleQ A (toSL2Z x) w)) • ·) heq
      rw [smul_smul, show (ε⁻¹ * expCircle (-cocycleQ A (toSL2Z x) w)) *
          (ε * expCircle (cocycleQ A (toSL2Z x) w)) = 1 by
            rw [mul_mul_mul_comm, inv_mul_cancel₀ hε_ne, one_mul, ← AddChar.map_add_eq_mul,
              neg_add_cancel, AddChar.map_zero_eq_one], one_smul] at heq2
      refine ⟨ε⁻¹, by rw [inv_pow, hε8, inv_one], ?_⟩
      rw [toSL2Z.map_inv, cocycleQ_inv]
      dsimp only [w] at heq2
      rw [toSL2Z.map_inv] at heq2
      exact heq2.symm
  have stepT (N : gammaOdd) (u : A × A) (hu : u.1 ∉ HPerp A J ∨ u.2 ∉ HPerp A J) :
      ∃ ε : ℂ, ε ^ 8 = 1 ∧
        weilRep hA (mpT * N) (vecBHJ hA hc hp hJ u.1 u.2) =
          (ε * expCircle (cocycleQ A (toSL2Z (mpT * N)) u)) •
            vecBHJ hA hc hp hJ
              ((sl2zVecAct (toSL2Z (mpT * N)) u).1 + ξ₀) (sl2zVecAct (toSL2Z (mpT * N)) u).2 := by
    obtain ⟨ε, hε8, hN⟩ := hgamma N.1 (gammaOdd_def ▸ N.2) u hu
    refine ⟨ε, hε8, ?_⟩
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hN, map_smul,
      formbHJ_T_repaired hA hc hp hJ hJH hJ_iso hexp hcond, smul_smul,
      mul_assoc ε, ← AddChar.map_add_eq_mul]
    have hc_eq : cocycleQ A (toSL2Z (N : Mp2Z)) u +
        A.quadratic (sl2zVecAct (toSL2Z (N : Mp2Z)) u).2 =
        cocycleQ A (toSL2Z (mpT * N)) u := by
      conv_rhs => rw [map_mul, toSL2Z_mpT, cocycleQ_mul,
        show ModularGroup.T = ModularGroup.T ^ (1 : ℤ) from (zpow_one _).symm, cocycleQ_T_zpow]
      rw [one_zsmul]
    have ha_eq : sl2zVecAct (toSL2Z (mpT * N)) u =
        ((sl2zVecAct (toSL2Z (N : Mp2Z)) u).1 + (sl2zVecAct (toSL2Z (N : Mp2Z)) u).2,
          (sl2zVecAct (toSL2Z (N : Mp2Z)) u).2) := by
      rw [map_mul, toSL2Z_mpT, sl2zVecAct_mul,
        show ModularGroup.T = ModularGroup.T ^ (1 : ℤ) from (zpow_one _).symm, sl2zVecAct_T_zpow,
        one_zsmul]
    rw [hc_eq, ha_eq]
  rcases gammaOdd_coset_trichotomy M with ⟨h0, _, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h2⟩
  · rw [twistQ_of_notMem A ξ₀ h2, twistAct_of_mem ξ₀ h0]
    exact hgamma M (gammaOdd_def ▸ h0) v hv
  · let N : gammaOdd := ⟨mpT⁻¹ * M, h1⟩; have hMN : M = mpT * N := by simp [N]
    rw [hMN]
    obtain ⟨ε, hε8, hT⟩ := stepT N v hv
    refine ⟨ε, hε8, ?_⟩
    rw [← hMN] at hT ⊢
    rw [twistQ_of_notMem A ξ₀ h2, twistAct_of_mpT_inv_mul_mem ξ₀ h1]
    rw [mp2zVecAct_eq', Prod.fst_add, Prod.snd_add, add_zero]
    exact hT
  · let N : gammaOdd := ⟨(mpS * mpT)⁻¹ * M, h2⟩
    have hM_coset : M = mpS * (mpT * N) := by simp [N, mul_assoc]
    obtain ⟨ε₁, hε₁, hT⟩ := stepT N v hv
    have hT_not : ((sl2zVecAct (toSL2Z (mpT * N)) v).1 + ξ₀) ∉ HPerp A J ∨
        (sl2zVecAct (toSL2Z (mpT * N)) v).2 ∉ HPerp A J := by
      have hm := sl2zVecAct_notBothPerp (toSL2Z (mpT * N)) hv
      rcases hm with hf | hs
      · left; intro hsum
        exact hf (by simpa only [add_sub_cancel_right] using (HPerp A J).sub_mem hsum hξJ)
      · exact Or.inr hs
    obtain ⟨ε₂, hε₂, hS⟩ := formbHJ_S_repaired hA hc hp hJ hJH hexp hcond hT_not
    have hMv : sl2zVecAct (toSL2Z M) v =
        (-(sl2zVecAct (toSL2Z (mpT * N)) v).2, (sl2zVecAct (toSL2Z (mpT * N)) v).1) := by
      conv_lhs => rw [hM_coset, map_mul, toSL2Z_mpS, sl2zVecAct_mul, sl2zVecAct_S]
    have hMc : cocycleQ A (toSL2Z M) v = cocycleQ A (toSL2Z (mpT * N)) v +
        (-A.toFiniteBilinearModule.pairing
          (sl2zVecAct (toSL2Z (mpT * N)) v).2 (sl2zVecAct (toSL2Z (mpT * N)) v).1) := by
      conv_lhs => rw [hM_coset, map_mul, toSL2Z_mpS, cocycleQ_mul, cocycleQ_S]
    have hqc : cocycleQ A (toSL2Z (mpT * N)) v + -A.toFiniteBilinearModule.pairing
        (sl2zVecAct (toSL2Z (mpT * N)) v).2 ((sl2zVecAct (toSL2Z (mpT * N)) v).1 + ξ₀) =
        twistQ A ξ₀ M v := by
      rw [twistQ_of_mpS_mul_mpT_inv_mul_mem A ξ₀ h2]
      rw [mp2zVecAct_eq', hMc, hMv, A.toFiniteBilinearModule.pairing_add_right, neg_add,
        A.toFiniteBilinearModule.pairing_neg_right, A.toFiniteBilinearModule.pairing_comm _ ξ₀]
      abel
    refine ⟨ε₂ * ε₁, by rw [mul_pow, hε₂, hε₁, mul_one], ?_⟩
    conv_lhs => rw [hM_coset, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hT, map_smul,
      hS]
    rw [smul_smul, show (ε₁ * expCircle _) * (ε₂ * expCircle _) =
        (ε₂ * ε₁) * (expCircle (cocycleQ A (toSL2Z (mpT * N)) v) *
          expCircle (-A.toFiniteBilinearModule.pairing
            (sl2zVecAct (toSL2Z (mpT * N)) v).2
            ((sl2zVecAct (toSL2Z (mpT * N)) v).1 + ξ₀))) by ring,
      ← AddChar.map_add_eq_mul, hqc, twistAct_of_mpS_mul_mpT_inv_mul_mem ξ₀ h2]
    rw [mp2zVecAct_eq', hMv, Prod.fst_add, Prod.snd_add, add_zero]

end ArrowJperpSection

end Papers.arxiv_2106_03247
