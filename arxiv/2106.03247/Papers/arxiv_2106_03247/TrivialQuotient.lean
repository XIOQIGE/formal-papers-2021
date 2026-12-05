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

public import Papers.arxiv_2106_03247.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Weil Representations for Self-Dual Subgroups and Automorphism-Twisted Vectors

Section 2 (`\label{TrivQuot}`) of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations* (`arXiv:2106.03247`): `cocycleQ` (Eq. (4), `\label{QMv}`), Lemma 2.1
(`\label{cocycle}`), Theorem 2.2 (`\label{genact}`), Lemma 2.3 (`\label{Gammaodd}`), Eqs.
(5)–(6), Theorem 2.4 (`\label{qisotriv}`), Remarks 2.5–2.6 (`\label{actwdqiso}`,
`\label{discqiso}`), and Eqs. (7)–(8) / Proposition 2.7 (`\label{withaut}`, `\label{symvec}`,
`\label{propsym}`, correcting `ε → ψ`). Theorem 2.8 is in `CyclicDecomp.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

private lemma two_zsmul_q {A : FiniteQuadraticModule.{u}} (x : A) :
    (2 : ℤ) • A.quadratic x = A.toFiniteBilinearModule.pairing x x := by
  rw [← A.polar_eq_pairing, QuadraticMap.polar_self, ofNat_zsmul]
private lemma two_nsmul_ac_iff (x : AddCircle (1 : ℚ)) :
    2 • x = 0 ↔ x = 0 ∨ x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
  ⟨fun h ↦ AddCircle.eq_zero_or_eq_coe_period_div_two (1 : ℚ) (by norm_num)
      (by simpa [ofNat_zsmul] using h),
   by rintro (rfl | rfl); · simp
      · exact AddCircle.zsmul_coe_eq_zero (k := 2) (c := 1) (by norm_num)⟩
private lemma pair_eq_of_sub_perp {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A} {x y γ : A}
    (hxy : x - y ∈ A.toFiniteBilinearModule.orthogonalComplement H) (hγ : γ ∈ H) :
    A.toFiniteBilinearModule.pairing γ x = A.toFiniteBilinearModule.pairing γ y := by
  have h := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H _).mp hxy γ hγ
  rwa [A.toFiniteBilinearModule.pairing_comm, map_sub, sub_eq_zero] at h
private lemma sl2zVecAct_fst {A : Type*} [AddCommGroup A] (M : SL(2, ℤ)) (v : A × A) :
    (sl2zVecAct M v).1 = M 0 0 • v.1 + M 0 1 • v.2 := rfl
private lemma sl2zVecAct_snd {A : Type*} [AddCommGroup A] (M : SL(2, ℤ)) (v : A × A) :
    (sl2zVecAct M v).2 = M 1 0 • v.1 + M 1 1 • v.2 := rfl
private lemma mp2zVecAct_eq {A : Type*} [AddCommGroup A] (ξ : Mp2Z) (v : A × A) :
    mp2zVecAct ξ v = sl2zVecAct (toSL2Z ξ) v := rfl

/-! ## Self-dual subgroups, cocycle `Q(M, v)`, and isotropic action -/
section SelfDualIsotropic

/-- A subgroup `H ≤ A` is self-dual if `H⊥ = H`. -/
def IsSelfDual (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : Prop :=
  A.toFiniteBilinearModule.orthogonalComplement H = H
theorem isSelfDual_def (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) :
    IsSelfDual A H ↔ A.toFiniteBilinearModule.orthogonalComplement H = H := Iff.rfl
theorem IsSelfDual.isQuasiIsotropic {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsSelfDual A H) : IsQuasiIsotropic A H :=
  (isQuasiIsotropic_iff_le_orthogonalComplement A H).mpr hH.ge
theorem IsSelfDual.isLagrangian {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hSelf : IsSelfDual A H) (hIso : A.IsIsotropic H) : A.IsLagrangian H :=
  (A.isLagrangian_def H).mpr ⟨hIso, (A.toFiniteBilinearModule.isLagrangian_def H).mpr hSelf.symm⟩
/-- For self-dual isotropic `H ≤ A`, `A.gaussSign = 0` and `4 • A.gaussSign = 0`. -/
theorem gaussSign_eq_zero_of_isSelfDual_isIsotropic {A : FiniteQuadraticModule.{u}}
    (H : AddSubgroup A) (hIso : A.IsIsotropic H) (hSelf : IsSelfDual A H) :
    A.gaussSign = 0 ∧ (4 : ℕ) • A.gaussSign = 0 :=
  have hs := gaussSign_eq_zero_of_isMetabolic ((A.isMetabolic_def).mpr ⟨H, hSelf.isLagrangian hIso⟩)
  ⟨hs, by simp [hs]⟩
/-- The quadratic cocycle `Q(M, v) = ac q(η) + bd q(λ) + bc b(λ, η)` in `ℚ/ℤ` (Eq. (4)). -/
def cocycleQ (A : FiniteQuadraticModule.{u}) (M : SL(2, ℤ)) (v : A × A) : AddCircle (1 : ℚ) :=
  (M 0 0 * M 1 0) • A.quadratic v.1 + (M 0 1 * M 1 1) • A.quadratic v.2 +
    (M 0 1 * M 1 0) • A.toFiniteBilinearModule.pairing v.2 v.1
theorem cocycleQ_def (A : FiniteQuadraticModule.{u}) (M : SL(2, ℤ)) (v : A × A) :
    cocycleQ A M v = (M 0 0 * M 1 0) • A.quadratic v.1 + (M 0 1 * M 1 1) • A.quadratic v.2 +
      (M 0 1 * M 1 0) • A.toFiniteBilinearModule.pairing v.2 v.1 := rfl
@[simp] theorem cocycleQ_one (A : FiniteQuadraticModule.{u}) (v : A × A) :
    cocycleQ A (1 : SL(2, ℤ)) v = 0 := by simp [cocycleQ]
@[simp] theorem cocycleQ_S (A : FiniteQuadraticModule.{u}) (v : A × A) :
    cocycleQ A ModularGroup.S v = -A.toFiniteBilinearModule.pairing v.2 v.1 := by
  simp [cocycleQ, ModularGroup.coe_S]
@[simp] theorem cocycleQ_T_zpow (A : FiniteQuadraticModule.{u}) (l : ℤ) (v : A × A) :
    cocycleQ A (ModularGroup.T ^ l) v = l • A.quadratic v.2 := by
  simp [cocycleQ, ModularGroup.coe_T_zpow]
private lemma cocycleQ_T_mul {A : FiniteQuadraticModule.{u}} (N : SL(2, ℤ)) (v : A × A) :
    cocycleQ A (ModularGroup.T * N) v =
      cocycleQ A N v + cocycleQ A ModularGroup.T (sl2zVecAct N v) := by
  have hTN (i j : Fin 2) : (ModularGroup.T * N) i j = if i = 0 then N 0 j + N 1 j else N 1 j := by
    fin_cases i <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_T]
  rw [cocycleQ_def, cocycleQ_def, hTN, hTN, hTN, hTN,
    show cocycleQ A ModularGroup.T (sl2zVecAct N v) = A.quadratic (sl2zVecAct N v).2 by
      simpa using cocycleQ_T_zpow A 1 (sl2zVecAct N v),
    sl2zVecAct_snd, A.quadratic_zsmul_add_zsmul]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, add_mul, add_smul]
  rw [mul_comm (N 1 0) (N 1 1), A.toFiniteBilinearModule.pairing_comm v.1 v.2]; abel
private lemma cocycleQ_S_mul {A : FiniteQuadraticModule.{u}} (N : SL(2, ℤ)) (v : A × A) :
    cocycleQ A (ModularGroup.S * N) v =
      cocycleQ A N v + cocycleQ A ModularGroup.S (sl2zVecAct N v) := by
  have hSN (i j : Fin 2) : (ModularGroup.S * N) i j = if i = 0 then -N 1 j else N 0 j := by
    fin_cases i <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_S]
  have hcr (k m : ℤ) (u w : A) :
      A.toFiniteBilinearModule.pairing (k • u) (m • w) =
        (m * k) • A.toFiniteBilinearModule.pairing w u := by
    rw [map_zsmul, A.toFiniteBilinearModule.pairing_comm, map_zsmul, ← mul_smul]
  rw [cocycleQ_S, cocycleQ_def, cocycleQ_def, sl2zVecAct_fst, sl2zVecAct_snd, hSN, hSN, hSN, hSN]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, A.toFiniteBilinearModule.pairing_add_left,
    A.toFiniteBilinearModule.pairing_add_right, hcr]
  rw [← two_zsmul_q v.1, ← two_zsmul_q v.2]
  simp only [neg_mul, neg_smul, neg_add, two_zsmul, smul_add]
  rw [A.toFiniteBilinearModule.pairing_comm v.1 v.2, mul_comm (N 0 0) (N 1 0),
    mul_comm (N 0 1) (N 1 1), mul_comm (N 0 0) (N 1 1)]
  abel
/-- **Lemma 2.1 (`\label{cocycle}`)**: `Q(M * N, v) = Q(N, v) + Q(M, N • v)`. -/
theorem cocycleQ_mul (A : FiniteQuadraticModule.{u}) (M N : SL(2, ℤ)) (v : A × A) :
    cocycleQ A (M * N) v = cocycleQ A N v + cocycleQ A M (sl2zVecAct N v) := by
  obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M
  have hcl : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z), ∀ Y : SL(2, ℤ), ∀ u : A × A,
      cocycleQ A (toSL2Z η * Y) u = cocycleQ A Y u + cocycleQ A (toSL2Z η) (sl2zVecAct Y u) := by
    intro η hη; induction hη using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;>
        [simpa only [toSL2Z_mpS] using cocycleQ_S_mul; simpa only [toSL2Z_mpT] using cocycleQ_T_mul]
    | one => intro Y u; simp
    | mul x y _ _ ihx ihy => intro Y u; rw [map_mul, mul_assoc, ihx _ u, ihy Y u, sl2zVecAct_mul,
        ihx (toSL2Z y) (sl2zVecAct Y u)]; abel
    | inv x _ ihx =>
      intro Y u; have h1 := ihx ((toSL2Z x)⁻¹ * Y) u; rw [mul_inv_cancel_left] at h1
      have h2 := ihx (toSL2Z x)⁻¹ (sl2zVecAct Y u)
      rw [mul_inv_cancel, cocycleQ_one, ← sl2zVecAct_mul] at h2
      rw [map_inv, eq_sub_of_add_eq h1.symm, eq_neg_of_add_eq_zero_left h2.symm, sub_eq_add_neg]
  exact hcl ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ) N v
/-- Evaluation of `cocycleQ` at `M⁻¹`. -/
theorem cocycleQ_inv (A : FiniteQuadraticModule.{u}) (M : SL(2, ℤ)) (v : A × A) :
    cocycleQ A M⁻¹ v = -cocycleQ A M (sl2zVecAct M⁻¹ v) := by
  have h := cocycleQ_mul A M M⁻¹ v; rw [mul_inv_cancel, cocycleQ_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm
end SelfDualIsotropic

/-! ## Odd theta subgroup `Γ_odd`, character extension, and quasi-isotropic action -/
section SelfDualQuasiIsotropic

private lemma mpT_inv_mul_mpS_mul_mpT_notMem : mpT⁻¹ * (mpS * mpT) ∉ gammaOdd := by
  rw [mem_gammaOdd_iff, map_mul, map_inv, map_mul, toSL2Z_mpT, toSL2Z_mpS, mem_GammaTheta_iff]
  norm_num [coe_T_inv, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
/-- Pairwise disjointness of `gammaOdd`, `mpT • gammaOdd`, and `(mpS * mpT) • gammaOdd`. -/
theorem gammaOdd_cosets_disjoint (ξ : Mp2Z) :
    (ξ ∈ gammaOdd → mpT⁻¹ * ξ ∉ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) ∧
      (mpT⁻¹ * ξ ∈ gammaOdd → (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) :=
  ⟨fun h0 ↦ ⟨fun h1 ↦ mpT_notMem_gammaOdd <|
      by simpa [mul_assoc] using gammaOdd.mul_mem h0 (gammaOdd.inv_mem h1),
    fun h2 ↦ mpS_mul_mpT_notMem_gammaOdd <|
      by simpa [mul_assoc] using gammaOdd.mul_mem h0 (gammaOdd.inv_mem h2)⟩,
   fun h1 h2 ↦ mpT_inv_mul_mpS_mul_mpT_notMem <|
     by simpa [mul_assoc] using gammaOdd.mul_mem h1 (gammaOdd.inv_mem h2)⟩
/-- Disjoint left coset trichotomy for `gammaOdd` in `Mp2Z`. -/
theorem gammaOdd_coset_trichotomy (ξ : Mp2Z) :
    (ξ ∈ gammaOdd ∧ mpT⁻¹ * ξ ∉ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) ∨
      (ξ ∉ gammaOdd ∧ mpT⁻¹ * ξ ∈ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) ∨
      (ξ ∉ gammaOdd ∧ mpT⁻¹ * ξ ∉ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∈ gammaOdd) := by
  have hd := gammaOdd_cosets_disjoint ξ
  rcases gammaOdd_left_coset_decomp ξ with h0 | h1 | h2
  · exact .inl ⟨h0, hd.1 h0⟩
  · exact .inr (.inl ⟨fun h0 ↦ (hd.1 h0).1 h1, h1, hd.2 h1⟩)
  · exact .inr (.inr ⟨fun h0 ↦ (hd.1 h0).2 h2, fun h1 ↦ hd.2 h1 h2, h2⟩)
/-- **Lemma 2.3 (`\label{Gammaodd}`)**: generators, index `3`, semidirect product, and cosets. -/
theorem gammaOdd_structure :
    gammaOdd = Subgroup.closure {mpT ^ 2, mpS} ∧ gammaOdd.index = 3 ∧
    Nonempty (FreeGroup (Fin 2) ≃* sanovSubgroupMp2Z) ∧
    Nonempty (sanovInGammaOdd ⋊[(sanovInGammaOdd.normalizerMonoidHom).comp
      (Subgroup.inclusion (sanovInGammaOdd.normalizer_eq_top ▸ le_top))]
      zpowersInGammaOdd ≃* gammaOdd) ∧
    (∀ ξ : Mp2Z, (ξ ∈ gammaOdd ∧ mpT⁻¹ * ξ ∉ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) ∨
      (ξ ∉ gammaOdd ∧ mpT⁻¹ * ξ ∈ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∉ gammaOdd) ∨
      (ξ ∉ gammaOdd ∧ mpT⁻¹ * ξ ∉ gammaOdd ∧ (mpS * mpT)⁻¹ * ξ ∈ gammaOdd)) :=
  ⟨gammaOdd_def, index_gammaOdd, ⟨sanovSubgroupMp2ZEquiv⟩, ⟨gammaOddEquivSemidirectProduct⟩,
    gammaOdd_coset_trichotomy⟩
/-- The generator `mpS` has exact order `8` in `Mp2Z`. -/
theorem orderOf_mpS : orderOf mpS = 8 := by
  have hdvd : orderOf mpS ∣ 8 := orderOf_dvd_of_pow_eq_one mpS_pow_eight
  have h4 : mpS ^ 4 ≠ 1 := mpJ_def ▸ mpJ_ne_one
  rcases (by decide : ∀ d : ℕ, d ≤ 8 → d ∣ 8 → d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8)
      (orderOf mpS) (Nat.le_of_dvd (by decide) hdvd) hdvd with h | h | h | h
  · exact absurd (orderOf_eq_one_iff.mp h) fun h1 ↦ h4 (by rw [h1, one_pow])
  · exact absurd (h ▸ pow_orderOf_eq_one mpS) fun h2 ↦
      h4 (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow])
  · exact absurd (h ▸ pow_orderOf_eq_one mpS) h4
  · exact h
lemma zpow_eq_of_mpS_eq {ζ : ℂ} (hζ : ζ ^ 8 = 1) {k₁ k₂ : ℤ} (hk : mpS ^ k₁ = mpS ^ k₂) :
    ζ ^ k₁ = ζ ^ k₂ := by
  have hζne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  obtain ⟨m, hm⟩ : ((8 : ℕ) : ℤ) ∣ k₁ - k₂ := by
    rw [← orderOf_mpS, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hk, mul_inv_cancel]
  rw [show k₁ = 8 * m + k₂ by omega, zpow_add₀ hζne, zpow_mul,
    show ζ ^ (8 : ℤ) = 1 from by simpa using hζ, one_zpow, one_mul]
lemma zpowersInGammaOdd_eq {b : zpowersInGammaOdd} :
    (b : Mp2Z) = mpS ^ Classical.choose (Subgroup.mem_zpowers_iff.mp b.2) :=
  (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp b.2)).symm
/-- Character on `<mpS> ∩ gammaOdd` sending `mpS ↦ ζ` when `ζ ^ 8 = 1`. -/
noncomputable def zpowersChar (ζ : ℂ) (hζ : ζ ^ 8 = 1) : zpowersInGammaOdd →* ℂ where
  toFun b := ζ ^ Classical.choose (Subgroup.mem_zpowers_iff.mp b.2)
  map_one' := (zpow_eq_of_mpS_eq hζ (zpowersInGammaOdd_eq.symm.trans
    (by simp))).trans (zpow_zero ζ)
  map_mul' b₁ b₂ := by
    have hζne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    rw [← zpow_add₀ hζne]; apply zpow_eq_of_mpS_eq hζ
    rw [zpow_add, ← zpowersInGammaOdd_eq, ← zpowersInGammaOdd_eq, ← zpowersInGammaOdd_eq]; rfl
/-- Character `gammaOdd →* ℂ` trivial on `sanovInGammaOdd` and sending `mpS ↦ ζ` (`ζ ^ 8 = 1`). -/
noncomputable def gammaOddChar (ζ : ℂ) (hζ : ζ ^ 8 = 1) : gammaOdd →* ℂ :=
  (zpowersChar ζ hζ).comp
    (SemidirectProduct.rightHom.comp gammaOddEquivSemidirectProduct.symm.toMonoidHom)
@[simp] theorem gammaOddChar_mpS (ζ : ℂ) (hζ : ζ ^ 8 = 1) :
    gammaOddChar ζ hζ ⟨mpS, mpS_mem_gammaOdd⟩ = ζ := by
  let b : zpowersInGammaOdd := ⟨⟨mpS, mpS_mem_gammaOdd⟩, Subgroup.mem_zpowers mpS⟩
  have hinr : gammaOddEquivSemidirectProduct.symm ⟨mpS, mpS_mem_gammaOdd⟩ =
      SemidirectProduct.inr b :=
    gammaOddEquivSemidirectProduct.injective (Subtype.ext (by simp [b]))
  rw [gammaOddChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hinr,
    SemidirectProduct.rightHom_inr, zpowersChar, MonoidHom.coe_mk, OneHom.coe_mk]
  exact (zpow_eq_of_mpS_eq hζ (zpowersInGammaOdd_eq.symm.trans (zpow_one mpS).symm)).trans
    (zpow_one ζ)
@[simp] theorem gammaOddChar_of_mem_sanov (ζ : ℂ) (hζ : ζ ^ 8 = 1) {x : Mp2Z}
    (hx : x ∈ sanovSubgroupMp2Z) : gammaOddChar ζ hζ ⟨x, sanovSubgroupMp2Z_le_gammaOdd hx⟩ = 1 := by
  let a : sanovInGammaOdd := ⟨⟨x, sanovSubgroupMp2Z_le_gammaOdd hx⟩, hx⟩
  have hinl : gammaOddEquivSemidirectProduct.symm ⟨x, sanovSubgroupMp2Z_le_gammaOdd hx⟩ =
      SemidirectProduct.inl a :=
    gammaOddEquivSemidirectProduct.injective (Subtype.ext (by simp [a]))
  rw [gammaOddChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hinl,
    SemidirectProduct.rightHom_inl, map_one]
@[simp] theorem gammaOddChar_mpT_sq (ζ : ℂ) (hζ : ζ ^ 8 = 1) :
    gammaOddChar ζ hζ ⟨mpT ^ 2, mpT_sq_mem_gammaOdd⟩ = 1 :=
  gammaOddChar_of_mem_sanov ζ hζ ⟨FreeGroup.of 0, by simp [sanovLiftMp2Z_def]⟩
/-- Canonical character of `gammaOdd` attached to `A`, sending `mpS ↦ e(-sgn(A)/8)`. -/
noncomputable def qisoGammaOddChar (A : FiniteQuadraticModule.{u}) : gammaOdd →* ℂ :=
  gammaOddChar (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign)) <| by
    rw [← AddChar.map_nsmul_eq_pow, smul_neg, ← map_nsmul,
      show (8 : ℕ) • A.gaussSign = 0 from by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul],
      map_zero, neg_zero, AddChar.map_zero_eq_one]
/-- Coset extension `χ : Mp2Z → ℂ` of `qisoGammaOddChar A` along `{1, mpT, mpS * mpT}`. -/
noncomputable def qisoChar (A : FiniteQuadraticModule.{u}) (ξ : Mp2Z) : ℂ :=
  @dite ℂ (ξ ∈ gammaOdd) (Classical.propDecidable _) (fun h ↦ qisoGammaOddChar A ⟨ξ, h⟩)
    (fun _ ↦ @dite ℂ (mpT⁻¹ * ξ ∈ gammaOdd) (Classical.propDecidable _)
      (fun h ↦ qisoGammaOddChar A ⟨mpT⁻¹ * ξ, h⟩)
      (fun _ ↦ @dite ℂ ((mpS * mpT)⁻¹ * ξ ∈ gammaOdd) (Classical.propDecidable _)
        (fun h ↦ expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
          qisoGammaOddChar A ⟨(mpS * mpT)⁻¹ * ξ, h⟩) (fun _ ↦ 0)))
theorem qisoChar_of_mem (A : FiniteQuadraticModule.{u}) {ξ : Mp2Z} (h : ξ ∈ gammaOdd) :
    qisoChar A ξ = qisoGammaOddChar A ⟨ξ, h⟩ := by rw [qisoChar, dite_eq_left h]
theorem qisoChar_of_mpT_mul (A : FiniteQuadraticModule.{u}) (N : gammaOdd) :
    qisoChar A (mpT * N) = qisoGammaOddChar A N := by
  have hN : mpT⁻¹ * (mpT * (N : Mp2Z)) ∈ gammaOdd := by simp
  rw [qisoChar, dite_eq_right (fun h ↦ ((gammaOdd_cosets_disjoint _).1 h).1 hN), dite_eq_left hN]
  congr 1; exact Subtype.ext (by group)
theorem qisoChar_of_mpS_mul_mpT_mul (A : FiniteQuadraticModule.{u}) (N : gammaOdd) :
    qisoChar A (mpS * mpT * N) =
      expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) * qisoGammaOddChar A N := by
  have hN : (mpS * mpT)⁻¹ * (mpS * mpT * (N : Mp2Z)) ∈ gammaOdd := by
    rw [← mul_assoc, inv_mul_cancel, one_mul]; exact N.2
  rw [qisoChar, dite_eq_right (fun h ↦ ((gammaOdd_cosets_disjoint _).1 h).2 hN),
    dite_eq_right (fun h ↦ (gammaOdd_cosets_disjoint _).2 h hN), dite_eq_left hN]
  congr 2; exact Subtype.ext (by group)
@[simp] theorem qisoChar_mpS (A : FiniteQuadraticModule.{u}) :
    qisoChar A mpS = expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) := by
  rw [qisoChar_of_mem A mpS_mem_gammaOdd, qisoGammaOddChar, gammaOddChar_mpS]
@[simp] theorem qisoChar_mpT (A : FiniteQuadraticModule.{u}) : qisoChar A mpT = 1 := by
  simpa using qisoChar_of_mpT_mul A 1
/-- When `A.gaussSign = 0`, `qisoChar A` is identically `1`. -/
theorem qisoChar_eq_one_of_gaussSign_eq_zero {A : FiniteQuadraticModule.{u}}
    (hsgn : A.gaussSign = 0) (ξ : Mp2Z) : qisoChar A ξ = 1 := by
  have h1 : expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) = 1 := by simp [hsgn]
  have hchar : ∀ N : gammaOdd, qisoGammaOddChar A N = 1 := fun N ↦ by
    rcases gammaOddEquivSemidirectProduct.surjective N with ⟨p, rfl⟩
    rw [qisoGammaOddChar, gammaOddChar, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, zpowersChar, MonoidHom.coe_mk,
      OneHom.coe_mk, h1, one_zpow]
  rcases gammaOdd_left_coset_decomp ξ with h0 | h1' | h2'
  · rw [qisoChar_of_mem A h0, hchar]
  · have h := qisoChar_of_mpT_mul A ⟨mpT⁻¹ * ξ, h1'⟩; rwa [mul_inv_cancel_left, hchar] at h
  · have h := qisoChar_of_mpS_mul_mpT_mul A ⟨(mpS * mpT)⁻¹ * ξ, h2'⟩
    rwa [mul_inv_cancel_left, h1, hchar, mul_one] at h

/-- Twisted action `M * v` of `Mp2Z` on `A × A` with shift vector `ξ₀ : A` (Eq. (5)). -/
noncomputable def twistAct {A : Type*} [AddCommGroup A] (ξ₀ : A) (M : Mp2Z) (v : A × A) : A × A :=
  @ite (A × A) (M ∈ gammaOdd) (Classical.propDecidable _) (mp2zVecAct M v)
    (@ite (A × A) (mpT⁻¹ * M ∈ gammaOdd) (Classical.propDecidable _)
      (mp2zVecAct M v + (ξ₀, 0)) (mp2zVecAct M v + (0, ξ₀)))
theorem twistAct_of_mem {A : Type*} [AddCommGroup A] (ξ₀ : A) {M : Mp2Z} (h : M ∈ gammaOdd)
    (v : A × A) : twistAct ξ₀ M v = mp2zVecAct M v := by rw [twistAct, ite_eq_left h]
theorem twistAct_of_mpT_inv_mul_mem {A : Type*} [AddCommGroup A] (ξ₀ : A) {M : Mp2Z}
    (h : mpT⁻¹ * M ∈ gammaOdd) (v : A × A) : twistAct ξ₀ M v = mp2zVecAct M v + (ξ₀, 0) := by
  rw [twistAct, ite_eq_right (fun h0 ↦ ((gammaOdd_cosets_disjoint M).1 h0).1 h), ite_eq_left h]
theorem twistAct_of_mpS_mul_mpT_inv_mul_mem {A : Type*} [AddCommGroup A] (ξ₀ : A) {M : Mp2Z}
    (h : (mpS * mpT)⁻¹ * M ∈ gammaOdd) (v : A × A) :
    twistAct ξ₀ M v = mp2zVecAct M v + (0, ξ₀) := by
  rw [twistAct, ite_eq_right (fun h0 ↦ ((gammaOdd_cosets_disjoint M).1 h0).2 h),
    ite_eq_right (fun h1 ↦ (gammaOdd_cosets_disjoint M).2 h1 h)]
/-- Twisted quadratic cocycle `Q̃_H(M, v)` with shift vector `ξ₀ : A` (Eq. (6)). -/
noncomputable def twistQ (A : FiniteQuadraticModule.{u}) (ξ₀ : A) (M : Mp2Z) (v : A × A) :
    AddCircle (1 : ℚ) :=
  @ite (AddCircle (1 : ℚ)) ((mpS * mpT)⁻¹ * M ∈ gammaOdd) (Classical.propDecidable _)
    (cocycleQ A (toSL2Z M) v + A.toFiniteBilinearModule.pairing ξ₀ (mp2zVecAct M v).1)
    (cocycleQ A (toSL2Z M) v)
theorem twistQ_of_notMem (A : FiniteQuadraticModule.{u}) (ξ₀ : A) {M : Mp2Z}
    (h : (mpS * mpT)⁻¹ * M ∉ gammaOdd) (v : A × A) :
    twistQ A ξ₀ M v = cocycleQ A (toSL2Z M) v := by rw [twistQ, ite_eq_right h]
theorem twistQ_of_mpS_mul_mpT_inv_mul_mem (A : FiniteQuadraticModule.{u}) (ξ₀ : A) {M : Mp2Z}
    (h : (mpS * mpT)⁻¹ * M ∈ gammaOdd) (v : A × A) :
    twistQ A ξ₀ M v =
      cocycleQ A (toSL2Z M) v + A.toFiniteBilinearModule.pairing ξ₀ (mp2zVecAct M v).1 := by
  rw [twistQ, ite_eq_left h]
private lemma weilRep_gammaOdd_qiso {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hSelf : IsSelfDual A H) {M : Mp2Z} (hM : M ∈ gammaOdd) (v : A × A) :
    weilRep hA M (vecH A H v.1 v.2) =
      (qisoGammaOddChar A ⟨M, hM⟩ * expCircle (cocycleQ A (toSL2Z M) v)) •
        vecH A H (mp2zVecAct M v).1 (mp2zVecAct M v).2 := by
  have hQiso := (A.toFiniteBilinearModule.isIsotropic_def).mp
    ((isQuasiIsotropic_def A H).mp hSelf.isQuasiIsotropic)
  have hcl : ∀ η ∈ Subgroup.closure ({mpT ^ 2, mpS} : Set Mp2Z), ∀ hη : η ∈ gammaOdd,
      ∀ u : A × A, weilRep hA η (vecH A H u.1 u.2) =
        (qisoGammaOddChar A ⟨η, hη⟩ * expCircle (cocycleQ A (toSL2Z η) u)) •
          vecH A H (mp2zVecAct η u).1 (mp2zVecAct η u).2 := by
    intro η hη; induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> intro hx' u
      · have hxi : ∀ γ ∈ H, (2 : ℤ) • A.quadratic γ = A.toFiniteBilinearModule.pairing γ 0 :=
          fun γ hγ ↦ by rw [two_zsmul_q, hQiso γ hγ γ hγ, FiniteBilinearModule.pairing_zero_right]
        have hT2 := weilRep_mpT_zpow_vecH_of_xi hA H u.1 u.2 (l := 2) (ξ := 0) hxi
        rw [show (mpT ^ (2 : ℤ) : Mp2Z) = mpT ^ 2 from rfl] at hT2
        rw [hT2, add_zero,
          show (⟨mpT ^ 2, hx'⟩ : gammaOdd) = ⟨mpT ^ 2, mpT_sq_mem_gammaOdd⟩ from rfl,
          qisoGammaOddChar, gammaOddChar_mpT_sq, one_mul, map_pow, toSL2Z_mpT,
          show (ModularGroup.T : SL(2, ℤ)) ^ 2 = ModularGroup.T ^ (2 : ℤ) from rfl,
          cocycleQ_T_zpow, mp2zVecAct_eq, map_pow, toSL2Z_mpT,
          show (ModularGroup.T : SL(2, ℤ)) ^ 2 = ModularGroup.T ^ (2 : ℤ) from rfl,
          sl2zVecAct_T_zpow]
      · rw [weilRep_mpS_vecH_pair, hSelf,
          show (⟨mpS, hx'⟩ : gammaOdd) = ⟨mpS, mpS_mem_gammaOdd⟩ from rfl,
          qisoGammaOddChar, gammaOddChar_mpS, toSL2Z_mpS, cocycleQ_S, mp2zVecAct_eq, toSL2Z_mpS]
    | one =>
      intro hx' u; simp only [map_one, Module.End.one_eq_id, LinearMap.id_apply, mp2zVecAct_eq,
        sl2zVecAct_one, cocycleQ_one, AddChar.map_zero_eq_one, mul_one]
      rw [show (⟨1, hx'⟩ : gammaOdd) = 1 from rfl, map_one, one_smul]
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ gammaOdd := gammaOdd_def ▸ hx; have hy' : y ∈ gammaOdd := gammaOdd_def ▸ hy
      intro hxy u
      rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ihy hy' u, map_smul,
        ihx hx' (mp2zVecAct y u), smul_smul, mp2zVecAct_eq, mp2zVecAct_eq, mp2zVecAct_eq, map_mul,
        sl2zVecAct_mul, show (⟨x * y, hxy⟩ : gammaOdd) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, map_mul,
        cocycleQ_mul, AddChar.map_add_eq_mul]; ring_nf
    | inv x hx ihx =>
      have hx' : x ∈ gammaOdd := gammaOdd_def ▸ hx; intro hxinv u
      have hact : mp2zVecAct x (mp2zVecAct x⁻¹ u) = u := by
        rw [mp2zVecAct_eq, mp2zVecAct_eq, ← sl2zVecAct_mul, ← map_mul, mul_inv_cancel, map_one,
          sl2zVecAct_one]
      have heq := congrArg (weilRep hA x⁻¹) (by simpa [hact] using ihx hx' (mp2zVecAct x⁻¹ u))
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_eq_id, LinearMap.id_apply, map_smul] at heq
      have hchi : qisoGammaOddChar A ⟨x⁻¹, hxinv⟩ * qisoGammaOddChar A ⟨x, hx'⟩ = 1 := by
        rw [← map_mul,
          show (⟨x⁻¹, hxinv⟩ * ⟨x, hx'⟩ : gammaOdd) = 1 from Subtype.ext (inv_mul_cancel x),
          map_one]
      have hsc : (qisoGammaOddChar A ⟨x⁻¹, hxinv⟩ *
            expCircle (-cocycleQ A (toSL2Z x) (mp2zVecAct x⁻¹ u))) *
          (qisoGammaOddChar A ⟨x, hx'⟩ *
            expCircle (cocycleQ A (toSL2Z x) (mp2zVecAct x⁻¹ u))) = 1 := by
        rw [mul_mul_mul_comm, hchi, one_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
          AddChar.map_zero_eq_one]
      have heq2 := congrArg ((qisoGammaOddChar A ⟨x⁻¹, hxinv⟩ *
        expCircle (-cocycleQ A (toSL2Z x) (mp2zVecAct x⁻¹ u))) • ·) heq
      rw [smul_smul, hsc, one_smul] at heq2
      rw [show cocycleQ A (toSL2Z x⁻¹) u = -cocycleQ A (toSL2Z x) (mp2zVecAct x⁻¹ u) from by
        rw [map_inv, cocycleQ_inv, mp2zVecAct_eq, map_inv]]
      exact heq2.symm
  exact hcl M (gammaOdd_def ▸ hM) hM v
/-- **Theorem 2.4 (`\label{qisotriv}`)**: `Mp2Z` Weil action on `vecH A H` for self-dual
quasi-isotropic `H ≤ A`, parameterized by `ξ₀ : A` with `ξ₀ - xiH hA hSelf.isQuasiIsotropic ∈ H`. -/
theorem weilRep_selfDual_quasiIsotropic {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hSelf : IsSelfDual A H) {ξ₀ : A}
    (hξ₀ : ξ₀ - xiH hA hSelf.isQuasiIsotropic ∈ H) (M : Mp2Z) (v : A × A) :
    weilRep hA M (vecH A H v.1 v.2) =
      (qisoChar A M * expCircle (twistQ A ξ₀ M v)) •
        vecH A H (twistAct ξ₀ M v).1 (twistAct ξ₀ M v).2 := by
  have hspec : ∀ γ ∈ H, (1 : ℤ) • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ₀ :=
    fun γ hγ ↦ by
      rw [one_zsmul, xiH_spec hA hSelf.isQuasiIsotropic γ hγ]
      exact (pair_eq_of_sub_perp (hSelf.symm ▸ hξ₀) hγ).symm
  have hT_c (N : gammaOdd) : cocycleQ A (toSL2Z N) v + A.quadratic (mp2zVecAct (N : Mp2Z) v).2 =
      cocycleQ A (toSL2Z (mpT * N)) v := by
    conv_rhs => rw [map_mul, toSL2Z_mpT, cocycleQ_mul,
      show ModularGroup.T = ModularGroup.T ^ (1 : ℤ) from (zpow_one _).symm, cocycleQ_T_zpow]
    rw [one_zsmul, mp2zVecAct_eq]
  have hT_act (N : gammaOdd) : mp2zVecAct (mpT * N) v =
      ((mp2zVecAct (N : Mp2Z) v).1 + (mp2zVecAct (N : Mp2Z) v).2, (mp2zVecAct (N : Mp2Z) v).2) := by
    rw [mp2zVecAct_eq, mp2zVecAct_eq, map_mul, toSL2Z_mpT, sl2zVecAct_mul,
      show ModularGroup.T = ModularGroup.T ^ (1 : ℤ) from (zpow_one _).symm, sl2zVecAct_T_zpow,
      one_zsmul]
  have stepT (N : gammaOdd) : weilRep hA (mpT * N) (vecH A H v.1 v.2) =
      (qisoGammaOddChar A N * expCircle (cocycleQ A (toSL2Z (mpT * N)) v)) •
        vecH A H ((mp2zVecAct (mpT * N) v).1 + ξ₀) (mp2zVecAct (mpT * N) v).2 := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, weilRep_gammaOdd_qiso hA hSelf N.2 v,
      map_smul, show mpT = mpT ^ (1 : ℤ) from (zpow_one mpT).symm,
      weilRep_mpT_zpow_vecH_of_xi hA H _ _ hspec, smul_smul, one_zsmul,
      show mpT ^ (1 : ℤ) = mpT from zpow_one mpT, mul_assoc (qisoGammaOddChar A N),
      ← AddChar.map_add_eq_mul, hT_c N, hT_act N]
    simp only [one_zsmul]
  rcases gammaOdd_coset_trichotomy M with ⟨h0, _, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h2⟩
  · rw [qisoChar_of_mem A h0, twistQ_of_notMem A ξ₀ h2, twistAct_of_mem ξ₀ h0]
    exact weilRep_gammaOdd_qiso hA hSelf h0 v
  · let N : gammaOdd := ⟨mpT⁻¹ * M, h1⟩; have hMN : M = mpT * N := by simp [N]
    rw [hMN, stepT N, ← hMN, twistAct_of_mpT_inv_mul_mem ξ₀ h1, twistQ_of_notMem A ξ₀ h2,
      show qisoGammaOddChar A N = qisoChar A M by rw [hMN, qisoChar_of_mpT_mul]]
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
  · let N : gammaOdd := ⟨(mpS * mpT)⁻¹ * M, h2⟩
    have hM_coset : M = mpS * (mpT * N) := by simp [N, mul_assoc]
    have hMv : mp2zVecAct M v = (-(mp2zVecAct (mpT * N) v).2, (mp2zVecAct (mpT * N) v).1) := by
      conv_lhs => rw [hM_coset, mp2zVecAct_eq, map_mul, toSL2Z_mpS, sl2zVecAct_mul, sl2zVecAct_S]
      rfl
    rw [hM_coset, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, stepT N, map_smul,
      weilRep_mpS_vecH, hSelf, smul_smul, ← hM_coset, twistAct_of_mpS_mul_mpT_inv_mul_mem ξ₀ h2,
      twistQ_of_mpS_mul_mpT_inv_mul_mem A ξ₀ h2, hMv]
    simp only [Prod.fst_add, Prod.snd_add, add_zero]; congr 1
    have hMc : cocycleQ A (toSL2Z M) v = cocycleQ A (toSL2Z (mpT * N)) v +
        (-A.toFiniteBilinearModule.pairing
          (mp2zVecAct (mpT * N) v).2 (mp2zVecAct (mpT * N) v).1) := by
      conv_lhs => rw [hM_coset, map_mul, toSL2Z_mpS, cocycleQ_mul, cocycleQ_S]
      rfl
    have hqc : cocycleQ A (toSL2Z (mpT * N)) v + -A.toFiniteBilinearModule.pairing
        (mp2zVecAct (mpT * N) v).2 ((mp2zVecAct (mpT * N) v).1 + ξ₀) =
        cocycleQ A (toSL2Z M) v +
          A.toFiniteBilinearModule.pairing ξ₀ (-(mp2zVecAct (mpT * N) v).2) := by
      rw [hMc, A.toFiniteBilinearModule.pairing_add_right, neg_add,
        A.toFiniteBilinearModule.pairing_neg_right, A.toFiniteBilinearModule.pairing_comm _ ξ₀]
      abel
    have hMchar : qisoChar A M =
        expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) * qisoGammaOddChar A N := by
      conv_lhs => rw [hM_coset, ← mul_assoc]; exact qisoChar_of_mpS_mul_mpT_mul A N
    rw [hMchar, mul_mul_mul_comm, mul_comm (qisoGammaOddChar A N), ← AddChar.map_add_eq_mul,
      hqc, mul_assoc]
/-- **Remark 2.5 (`\label{actwdqiso}`)**: independence under shifting `ξ₀` by `δ ∈ H`. -/
theorem twistVecH_independent_of_xi {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hSelf : IsSelfDual A H) {ξ₀ ξ₁ : A} (hdiff : ξ₁ - ξ₀ ∈ H) (M : Mp2Z) (v : A × A) :
    expCircle (twistQ A ξ₁ M v) • vecH A H (twistAct ξ₁ M v).1 (twistAct ξ₁ M v).2 =
      expCircle (twistQ A ξ₀ M v) • vecH A H (twistAct ξ₀ M v).1 (twistAct ξ₀ M v).2 := by
  rcases gammaOdd_coset_trichotomy M with ⟨h0, _, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h2⟩
  · rw [twistQ_of_notMem A _ h2, twistQ_of_notMem A _ h2, twistAct_of_mem _ h0,
      twistAct_of_mem _ h0]
  · rw [twistQ_of_notMem A _ h2, twistQ_of_notMem A _ h2, twistAct_of_mpT_inv_mul_mem _ h1,
      twistAct_of_mpT_inv_mul_mem _ h1]
    congr 1; refine vecH_eq_of_sub_mem_orthogonalComplement ?_
    rw [hSelf]; simpa [add_sub_add_left_eq_sub] using hdiff
  · rw [twistQ_of_mpS_mul_mpT_inv_mul_mem A _ h2, twistQ_of_mpS_mul_mpT_inv_mul_mem A _ h2,
      twistAct_of_mpS_mul_mpT_inv_mul_mem _ h2, twistAct_of_mpS_mul_mpT_inv_mul_mem _ h2]
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [show (mp2zVecAct M v).2 + ξ₁ = ((mp2zVecAct M v).2 + ξ₀) + (ξ₁ - ξ₀) by abel,
      vecH_add_mem _ _ hdiff, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2; rw [A.toFiniteBilinearModule.pairing_comm ξ₁, A.toFiniteBilinearModule.pairing_comm ξ₀,
      A.toFiniteBilinearModule.pairing_comm (ξ₁ - ξ₀), map_sub]; abel_nf
/-- **Remark 2.5 (`\label{actwdqiso}`)**: reduction to untwisted action when `A.IsIsotropic H`. -/
theorem twistVecH_eq_untwisted_of_isSelfDual_isIsotropic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hIso : A.IsIsotropic H) (hSelf : IsSelfDual A H)
    (M : Mp2Z) (v : A × A) :
    qisoChar A M = 1 ∧
      expCircle (twistQ A (xiH hA hSelf.isQuasiIsotropic) M v) •
          vecH A H (twistAct (xiH hA hSelf.isQuasiIsotropic) M v).1
            (twistAct (xiH hA hSelf.isQuasiIsotropic) M v).2 =
        expCircle (cocycleQ A (toSL2Z M) v) •
          vecH A H (mp2zVecAct M v).1 (mp2zVecAct M v).2 := by
  refine ⟨qisoChar_eq_one_of_gaussSign_eq_zero
    (gaussSign_eq_zero_of_isSelfDual_isIsotropic H hIso hSelf).1 M, ?_⟩
  have hxi : xiH hA hSelf.isQuasiIsotropic - (0 : A) ∈ H := by
    have hm := (xiH_mem_orthogonalComplement_iff_isIsotropic hA hSelf.isQuasiIsotropic).mpr hIso
    rw [(isSelfDual_def A H).mp hSelf] at hm; simpa using hm
  rw [twistVecH_independent_of_xi hSelf hxi M v]
  rcases gammaOdd_coset_trichotomy M with ⟨h0, _, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h2⟩
  · rw [twistQ_of_notMem A _ h2, twistAct_of_mem _ h0]
  · rw [twistQ_of_notMem A _ h2, twistAct_of_mpT_inv_mul_mem _ h1]; simp
  · rw [twistQ_of_mpS_mul_mpT_inv_mul_mem A _ h2, twistAct_of_mpS_mul_mpT_inv_mul_mem _ h2]
    change expCircle (cocycleQ A (toSL2Z M) v +
      A.toFiniteBilinearModule.pairing 0 _) • _ = _
    rw [FiniteBilinearModule.pairing_zero_left, add_zero]; simp
/-- **Theorem 2.2 (`\label{genact}`)**: `Mp2Z` action on `vecH A H` for self-dual isotropic `H`. -/
theorem weilRep_selfDual_isIsotropic {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hIso : A.IsIsotropic H) (hSelf : IsSelfDual A H) (ξ : Mp2Z) (v : A × A) :
    weilRep hA ξ (vecH A H v.1 v.2) =
      expCircle (cocycleQ A (toSL2Z ξ) v) •
        vecH A H (mp2zVecAct ξ v).1 (mp2zVecAct ξ v).2 := by
  have h := twistVecH_eq_untwisted_of_isSelfDual_isIsotropic hA hIso hSelf ξ v
  have hxi : xiH hA hSelf.isQuasiIsotropic - xiH hA hSelf.isQuasiIsotropic ∈ H := by
    rw [sub_self]; exact zero_mem H
  rw [weilRep_selfDual_quasiIsotropic hA hSelf hxi ξ v, h.1, one_mul, h.2]
/-- **Theorem 2.2 (`\label{genact}`)**: `SL(2, ℤ)` action on `vecH A H` for self-dual isotropic
`H`. -/
theorem weilRepSL2Z_selfDual_isIsotropic {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hIso : A.IsIsotropic H) (hSelf : IsSelfDual A H)
    (M : SL(2, ℤ)) (v : A × A) :
    weilRepSL2Z hA (gaussSign_eq_zero_of_isSelfDual_isIsotropic H hIso hSelf).2 M
        (vecH A H v.1 v.2) =
      expCircle (cocycleQ A M v) • vecH A H (sl2zVecAct M v).1 (sl2zVecAct M v).2 := by
  obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M; rw [weilRepSL2Z_toSL2Z]
  exact weilRep_selfDual_isIsotropic hA hIso hSelf ξ v
/-- **Remark 2.6 (`\label{discqiso}`)**: cardinality `1` or `4` and Gauss sign of `H₀⊥ / H₀`. -/
theorem card_orthogonalQuotient_isotropicPart {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hSelf : IsSelfDual A H) :
    Nat.card (A.orthogonalQuotient (isotropicPart hSelf.isQuasiIsotropic)
        (isIsotropic_isotropicPart hSelf.isQuasiIsotropic)) =
        @ite ℕ (A.IsIsotropic H) (Classical.propDecidable _) 1 4 ∧
      (A.orthogonalQuotient (isotropicPart hSelf.isQuasiIsotropic)
        (isIsotropic_isotropicPart hSelf.isQuasiIsotropic)).gaussSign = A.gaussSign := by
  have hQiso := hSelf.isQuasiIsotropic; have hH₀ := isIsotropic_isotropicPart hQiso
  have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA hH₀
  have hcardA : Nat.card A = Nat.card H ^ 2 := by
    have hcm := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      A.toFiniteBilinearModule hA H
    rw [hSelf, ← pow_two] at hcm; exact hcm.symm
  refine ⟨?_, A.gaussSign_orthogonalQuotient hA hH₀⟩
  by_cases hiso : A.IsIsotropic H
  · rw [ite_eq_left hiso]
    have hcongr := Nat.card_congr (A.orthogonalQuotientCongr hH₀ hiso
      (isotropicPart_eq_self_of_isIsotropic hQiso hiso)).toEquiv
    have hmul' := IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA hiso
    rw [hcardA] at hmul'
    exact hcongr.trans (Nat.mul_right_cancel (pow_pos Nat.card_pos 2)
      (hmul'.trans (one_mul _).symm))
  · rw [ite_eq_right hiso]
    rw [index_isotropicPart_of_not_isIsotropic hQiso hiso, mul_pow,
      show (2 : ℕ) ^ 2 = 4 by norm_num] at hcardA
    rw [hcardA] at hmul; exact Nat.mul_right_cancel (pow_pos Nat.card_pos 2) hmul
/-- **Remark 2.6 (`\label{discqiso}`)**: exponent-`4` vs Klein-`4` dichotomy for
`qisoChar A mpS ^ 4`. -/
theorem qiso_orderFour_dichotomy {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hSelf : IsSelfDual A H) (hnot : ¬ A.IsIsotropic H) :
    let H₀ := isotropicPart hSelf.isQuasiIsotropic
    let hH₀ := isIsotropic_isotropicPart hSelf.isQuasiIsotropic
    let A₀ := A.orthogonalQuotient H₀ hH₀
    ((∃ x : A₀, (2 : ℕ) • x ≠ 0) → qisoChar A mpS ^ 4 = -1) ∧
      ((∀ x : A₀, (2 : ℕ) • x = 0) → qisoChar A mpS ^ 4 = 1) := by
  classical
  intro H₀ hH₀ A₀; cases nonempty_fintype A₀
  have hcard4 : Nat.card A₀ = 4 := by
    have h := (card_orthogonalQuotient_isotropicPart hA hSelf).1; rwa [ite_eq_right hnot] at h
  have hFcard : Fintype.card A₀ = 4 := (Nat.card_eq_fintype_card (α := A₀)).symm.trans hcard4
  have hA₀ : A₀.IsNondegenerate := hA.isNondegenerate_orthogonalQuotient A hH₀
  have hrt4 : √(4 : ℕ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow4 (z : ℂ) (hz : A₀.gaussSum = 2 * z) : qisoChar A mpS ^ 4 = z⁻¹ ^ 4 := by
    have hgs : z = expCircle (ZMod.toRatAddCircle 8 A.gaussSign) := mul_left_cancel₀ two_ne_zero <|
      hz.symm.trans <| by
        have hg := hA₀.gaussSum_eq
        rwa [hcard4, (card_orthogonalQuotient_isotropicPart hA hSelf).2, hrt4, ofReal_ofNat] at hg
    rw [qisoChar_mpS, AddChar.map_neg_eq_inv, hgs]
  constructor
  · rintro ⟨x, hx2⟩
    have hord : addOrderOf x = 4 := by
      have hd : addOrderOf x ∣ 4 := hcard4 ▸ addOrderOf_dvd_natCard x
      rcases (by decide : ∀ d : ℕ, d ≤ 4 → d ∣ 4 → d = 1 ∨ d = 2 ∨ d = 4) (addOrderOf x)
          (Nat.le_of_dvd (by decide) hd) hd with h | h | h
      · exact absurd (by rw [AddMonoid.addOrderOf_eq_one_iff.mp h, smul_zero]) hx2
      · exact absurd (by rw [← h, addOrderOf_nsmul_eq_zero]) hx2
      · exact h
    have h4x : (4 : ℕ) • x = 0 := hord ▸ addOrderOf_nsmul_eq_zero (x := x)
    have hbij : Function.Bijective (fun k : Fin 4 ↦ (k : ℕ) • x) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ Fin.ext (by
        wlog hle : (a : ℕ) ≤ b generalizing a b; · exact (this b a hab.symm (by omega)).symm
        have hd : addOrderOf x ∣ ((b : ℕ) - a) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
          have h : ((b : ℕ) - a) • x + (a : ℕ) • x = (b : ℕ) • x := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          dsimp only at hab; rw [hab] at h; simpa using h)
        rw [hord] at hd; have : (b : ℕ) - a = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega),
        by simp [hFcard]⟩
    have hbx : A₀.toFiniteBilinearModule.pairing x (2 • x) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
      (two_nsmul_ac_iff _).mp (by
        rw [A₀.toFiniteBilinearModule.pairing_comm, ← FiniteBilinearModule.pairing_nsmul_left,
          ← mul_nsmul', show 2 * 2 = 4 by norm_num, h4x, FiniteBilinearModule.pairing_zero_left])
      |>.resolve_left fun h0 ↦ hx2 <|
        FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero _ hA₀ fun y ↦ by
          obtain ⟨k, rfl⟩ := hbij.2 y
          rw [A₀.toFiniteBilinearModule.pairing_comm, FiniteBilinearModule.pairing_nsmul_left, h0,
            smul_zero]
    have h4q : (4 : ℤ) • A₀.quadratic x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [← hbx, A₀.toFiniteBilinearModule.pairing_comm, FiniteBilinearModule.pairing_nsmul_left,
        A₀.toFiniteBilinearModule.pairing_comm, ← two_zsmul_q, ← ofNat_zsmul, ← mul_smul]
      norm_num
    have hq2x : A₀.quadratic (2 • x) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [← ofNat_zsmul, QuadraticMap.map_smul, show (2 : ℤ) * 2 = 4 by norm_num, h4q]
    have hq3x : A₀.quadratic (3 • x) = A₀.quadratic x := by
      rw [show 3 • x = -x by rw [eq_neg_iff_add_eq_zero, show 3 • x + x = 4 • x by module, h4x],
        QuadraticMap.map_neg]
    have hgs : A₀.gaussSum = 2 * expCircle (A₀.quadratic x) := by
      rw [gaussSum_eq_sum, (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).symm, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.val_zero, zero_smul, A₀.quadratic.map_zero,
        AddChar.map_zero_eq_one, Fin.val_one, one_smul, Fin.val_two]
      change 1 + expCircle (A₀.quadratic x) + expCircle (A₀.quadratic (2 • x)) +
        expCircle (A₀.quadratic (3 • x)) = _
      rw [hq2x, hq3x, expCircle_one_div_two]; ring
    have hz4 : (expCircle (A₀.quadratic x)) ^ 4 = -1 := by
      rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℤ 4, Nat.cast_ofNat, h4q,
        expCircle_one_div_two]
    rw [hpow4 _ hgs, inv_pow, hz4, inv_neg, inv_one]
  · intro hall
    obtain ⟨γ₀, hγ₀, hq₀⟩ : ∃ γ₀ ∈ H, A.quadratic γ₀ ≠ 0 := by
      by_contra h; push Not at h; exact hnot (A.isIsotropic_def.mpr h)
    have hq₀_half : A.quadratic γ₀ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
      (two_nsmul_ac_iff _).mp (by
        rw [← QuadraticMap.polar_self, A.polar_eq_pairing,
          (A.toFiniteBilinearModule.isIsotropic_def).mp
            ((isQuasiIsotropic_def A H).mp hSelf.isQuasiIsotropic) γ₀ hγ₀ γ₀ hγ₀])
      |>.resolve_left hq₀
    have hγ₀_perp : γ₀ ∈ A.toFiniteBilinearModule.orthogonalComplement H₀ := by
      rw [orthogonalComplement_isotropicPart hA hSelf.isQuasiIsotropic]; left
      exact ((isSelfDual_def A H).mp hSelf).symm ▸ hγ₀
    let τ : A₀ := A.orthogonalQuotientMk H₀ hH₀ ⟨γ₀, hγ₀_perp⟩
    have hτ0 : τ ≠ 0 := fun h ↦
      hq₀ ((A.orthogonalQuotientMk_eq_zero_iff H₀ hH₀ ⟨γ₀, hγ₀_perp⟩).mp h).2
    have hqτ : A₀.quadratic τ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      change A₀.quadratic (A.orthogonalQuotientMk H₀ hH₀ ⟨γ₀, hγ₀_perp⟩) = _
      rw [A.orthogonalQuotient_quadratic_mk, hq₀_half]
    obtain ⟨y, hy⟩ : ∃ y : A₀, y ≠ 0 ∧ y ≠ τ := by
      by_contra h; push Not at h
      have hc := (Finset.card_le_card (fun z _ ↦ by
        by_cases hz : z = 0 <;> [simp [hz]; simp [h z hz]] :
        (Finset.univ : Finset A₀) ⊆ {0, τ})).trans Finset.card_le_two
      rw [Finset.card_univ, hFcard] at hc; omega
    let f : Fin 2 × Fin 2 → A₀ := fun p ↦ (p.1 : ℕ) • τ + (p.2 : ℕ) • y
    have hy0 : y ≠ 0 := hy.1
    have hinj : Function.Injective f := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
      have hsame {u : A₀} (h : u + y = y) : u = 0 := by
        have := congrArg (· - y) h; simpa using this
      have hsame' {u : A₀} (h : τ + u = τ) : u = 0 := by
        have := congrArg (-τ + ·) h; simpa using this
      have hswap (h : τ + y = 0) : y = τ := by
        have h1 := congrArg (· + y) h
        rw [add_assoc, ← two_nsmul, hall y, add_zero, zero_add] at h1; exact h1.symm
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2
      all_goals dsimp only [f] at hab
      all_goals simp only [zero_smul, one_smul, add_zero, zero_add] at hab
      · rfl
      · exact absurd hab.symm hy0
      · exact absurd hab.symm hτ0
      · exact absurd (hswap hab.symm) hy.2
      · exact absurd hab hy0
      · rfl
      · exact absurd hab hy.2
      · exact absurd (hsame hab.symm) hτ0
      · exact absurd hab hτ0
      · exact absurd hab.symm hy.2
      · rfl
      · exact absurd (hsame' hab.symm) hy0
      · exact absurd (hswap hab) hy.2
      · exact absurd (hsame hab) hτ0
      · exact absurd (hsame' hab) hy0
      · rfl
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hFcard]⟩
    have hsum : A₀.gaussSum = expCircle (A₀.quadratic y) + expCircle (A₀.quadratic (τ + y)) := by
      rw [gaussSum_eq_sum, (Fintype.sum_bijective f hbij _ _ fun _ ↦ rfl).symm,
        Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, f]
      simp only [Fin.isValue, Fin.val_zero, zero_smul, add_zero, A₀.quadratic.map_zero,
        AddChar.map_zero_eq_one, Fin.val_one, one_smul, zero_add]
      rw [hqτ, expCircle_one_div_two]; ring
    have hbyτ : A₀.toFiniteBilinearModule.pairing τ y = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
      (two_nsmul_ac_iff _).mp (by
        rw [← FiniteBilinearModule.pairing_nsmul_left, hall τ,
          FiniteBilinearModule.pairing_zero_left]) |>.resolve_left fun hb0 ↦ by
        have hqyt : A₀.quadratic (τ + y) = A₀.quadratic y + ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
          rw [QuadraticMap.map_add A₀.quadratic, A₀.polar_eq_pairing, hqτ, hb0, add_zero, add_comm]
        rw [hqyt, AddChar.map_add_eq_mul, expCircle_one_div_two, mul_neg_one, add_neg_cancel]
          at hsum
        have hnorm := hA₀.norm_gaussSum; rw [hsum, norm_zero, hcard4, hrt4] at hnorm
        norm_num at hnorm
    have hqyt : A₀.quadratic (τ + y) = A₀.quadratic y := by
      rw [QuadraticMap.map_add A₀.quadratic, A₀.polar_eq_pairing, hqτ, hbyτ]
      have hhalf : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) + ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
        rw [← AddCircle.coe_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, AddCircle.coe_period]
      rw [add_right_comm, hhalf, zero_add]
    have hgs : A₀.gaussSum = 2 * expCircle (A₀.quadratic y) := by rw [hsum, hqyt]; ring
    have hz4 : (expCircle (A₀.quadratic y)) ^ 4 = 1 := by
      have h2y : (2 : ℤ) • y = 0 := by
        change ((2 : ℕ) : ℤ) • y = 0; rw [natCast_zsmul]; exact hall y
      rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℤ 4,
        show ((4 : ℕ) : ℤ) = (2 : ℤ) * 2 by norm_num, ← QuadraticMap.map_smul, h2y,
        A₀.quadratic.map_zero, AddChar.map_zero_eq_one]
    rw [hpow4 _ hgs, inv_pow, hz4, inv_one]
end SelfDualQuasiIsotropic

/-! ## Automorphism-averaged vectors `vecHAut`, `vecHSign`, and Proposition 2.7 -/
section AutomorphismAveraged

private lemma weilInner_sum_right {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using Finset.sum_comm
private lemma weilInner_sum_left {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → A → ℂ) (g : A → ℂ) :
    A.weilInner (∑ i ∈ s, f i) g = ∑ i ∈ s, A.weilInner (f i) g := by
  cases nonempty_fintype A
  simpa only [weilInner_eq_sum, Finset.sum_apply, map_sum, Finset.sum_mul] using Finset.sum_comm
private lemma smul_mem_iff_of_fixes {A : FiniteQuadraticModule.{u}}
    {G : Subgroup (orthogonalGroup A)} {H : AddSubgroup A}
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (g : G) {γ : A} :
    (g : orthogonalGroup A) • γ ∈ H ↔ γ ∈ H :=
  ⟨fun h ↦ by simpa only [Subgroup.coe_inv, inv_smul_smul] using hGH g⁻¹ _ h, hGH g γ⟩
/-- If `G ≤ O(A)` preserves `H` setwise, it preserves `H⊥` setwise. -/
theorem smul_mem_orthogonalComplement_iff_of_fixes {A : FiniteQuadraticModule.{u}}
    {G : Subgroup (orthogonalGroup A)} {H : AddSubgroup A}
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (g : G) {x : A} :
    (g : orthogonalGroup A) • x ∈ A.toFiniteBilinearModule.orthogonalComplement H ↔
      x ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff,
    A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h γ hγ ↦ ?_⟩
  · have := h ((g : orthogonalGroup A) • γ) (hGH g γ hγ); rwa [A.pairing_smul] at this
  · have := h (((g⁻¹ : G) : orthogonalGroup A) • γ) (hGH g⁻¹ γ hγ)
    rwa [← A.pairing_smul (g : orthogonalGroup A), Subgroup.coe_inv, smul_inv_smul] at this
/-- Stabilizer subgroup `G_{η, λ}^H ≤ G` of `(η + H⊥, λ + H)`. -/
def autStab {A : FiniteQuadraticModule.{u}} (G : Subgroup (orthogonalGroup A)) (H : AddSubgroup A)
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (η lam : A) : Subgroup G where
  carrier := {g : G | (g : orthogonalGroup A) • η - η ∈
    A.toFiniteBilinearModule.orthogonalComplement H ∧ (g : orthogonalGroup A) • lam - lam ∈ H}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    have hs (K : AddSubgroup A) (hK : ∀ g : G, ∀ γ ∈ K, (g : orthogonalGroup A) • γ ∈ K) (x : A)
        (hx₁ : (g₁ : orthogonalGroup A) • x - x ∈ K)
        (hx₂ : (g₂ : orthogonalGroup A) • x - x ∈ K) :
        ((g₁ * g₂ : G) : orthogonalGroup A) • x - x ∈ K := by
      rw [show ((g₁ * g₂ : G) : orthogonalGroup A) • x - x = (g₁ : orthogonalGroup A) •
          ((g₂ : orthogonalGroup A) • x - x) + ((g₁ : orthogonalGroup A) • x - x) by
        rw [Subgroup.coe_mul, mul_smul, smul_sub]; abel]
      exact K.add_mem (hK g₁ _ hx₂) hx₁
    exact ⟨hs _ (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx) η
      h₁.1 h₂.1, hs H hGH lam h₁.2 h₂.2⟩
  inv_mem' {g} hg := by
    have hi (K : AddSubgroup A) (hK : ∀ g : G, ∀ γ ∈ K, (g : orthogonalGroup A) • γ ∈ K) (x : A)
        (hx : (g : orthogonalGroup A) • x - x ∈ K) :
        ((g⁻¹ : G) : orthogonalGroup A) • x - x ∈ K := by
      rw [show ((g⁻¹ : G) : orthogonalGroup A) • x - x =
          -(((g⁻¹ : G) : orthogonalGroup A) • ((g : orthogonalGroup A) • x - x)) by
        rw [smul_sub, Subgroup.coe_inv, inv_smul_smul]; abel]
      exact neg_mem (hK g⁻¹ _ hx)
    exact ⟨hi _ (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx) η hg.1,
      hi H hGH lam hg.2⟩
@[simp] theorem mem_autStab_iff {A : FiniteQuadraticModule.{u}} (G : Subgroup (orthogonalGroup A))
    (H : AddSubgroup A) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (η lam : A) (g : G) :
    g ∈ autStab G H hGH η lam ↔
      (g : orthogonalGroup A) • η - η ∈ A.toFiniteBilinearModule.orthogonalComplement H ∧
        (g : orthogonalGroup A) • lam - lam ∈ H := Iff.rfl
private lemma autStab_eq_of_sub {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    {η₁ η₂ lam₁ lam₂ : A} (hη : η₁ - η₂ ∈ A.toFiniteBilinearModule.orthogonalComplement H)
    (hlam : lam₁ - lam₂ ∈ H) :
    autStab G H hGH η₁ lam₁ = autStab G H hGH η₂ lam₂ := by
  have heq (K : AddSubgroup A) (hK : ∀ g : G, ∀ γ ∈ K, (g : orthogonalGroup A) • γ ∈ K)
      {x₁ x₂ : A} (hx : x₁ - x₂ ∈ K) (g : G) :
      (g : orthogonalGroup A) • x₁ - x₁ ∈ K ↔ (g : orthogonalGroup A) • x₂ - x₂ ∈ K := by
    have hd : ((g : orthogonalGroup A) • x₁ - x₁) - ((g : orthogonalGroup A) • x₂ - x₂) ∈ K := by
      rw [show ((g : orthogonalGroup A) • x₁ - x₁) - ((g : orthogonalGroup A) • x₂ - x₂) =
          (g : orthogonalGroup A) • (x₁ - x₂) - (x₁ - x₂) by rw [smul_sub]; abel]
      exact K.sub_mem (hK g _ hx) hx
    exact ⟨fun h ↦ by simpa using K.sub_mem h hd, fun h ↦ by simpa using K.add_mem hd h⟩
  ext g; simp only [mem_autStab_iff]
  exact and_congr (heq _ (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx)
    hη g) (heq H hGH hlam g)
/-- Automorphism-averaged subgroup vector `a_{η, λ}^{H, ψ}` (Eq. (7), `\label{withaut}`). -/
noncomputable def vecHAut (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam : A) : A → ℂ :=
  (√(Nat.card G * Nat.card (autStab G H hGH η lam)) : ℂ)⁻¹ • ∑ᶠ φ : G, ((ψ φ)⁻¹ : ℂ) •
    vecH A H ((φ : orthogonalGroup A) • η) ((φ : orthogonalGroup A) • lam)
/-- Action of `g ∈ O(A)` fixing `H` on `vecH A H η lam`. -/
theorem orthogonalAction_vecH {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (g : orthogonalGroup A) (hg : ∀ γ ∈ H, g • γ ∈ H) (η lam : A) :
    A.orthogonalAction g (vecH A H η lam) = vecH A H (g • η) (g • lam) := by
  ext x; rw [orthogonalAction_apply]
  have hg' : ∀ γ : A, g⁻¹ • γ ∈ H ↔ γ ∈ H := fun γ ↦
    ⟨fun h ↦ by simpa using hg _ h, fun h ↦ by
      have hinj : Function.Injective (fun y : H ↦ (⟨g • y.1, hg y.1 y.2⟩ : H)) :=
        fun _ _ hab ↦ Subtype.ext ((MulAction.toPerm g).injective (congrArg Subtype.val hab))
      cases nonempty_fintype H; obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨γ, h⟩
      rw [← show g • (y : A) = γ from congrArg Subtype.val hy, inv_smul_smul]; exact y.2⟩
  have hsub : g⁻¹ • x - lam ∈ H ↔ x - g • lam ∈ H := by
    rw [show g⁻¹ • x - lam = g⁻¹ • (x - g • lam) by rw [smul_sub, inv_smul_smul]]; exact hg' _
  by_cases hx : x - g • lam ∈ H
  · rw [vecH_apply_of_sub_mem (hsub.mpr hx), vecH_apply_of_sub_mem hx,
      show g⁻¹ • x - lam = g⁻¹ • (x - g • lam) by rw [smul_sub, inv_smul_smul],
      ← A.pairing_smul g, smul_inv_smul]
  · rw [vecH_apply_of_sub_notMem (mt hsub.mp hx), vecH_apply_of_sub_notMem hx]
private noncomputable def autAvg (A : FiniteQuadraticModule.{u}) (G : Subgroup (orthogonalGroup A))
    [Fintype G] (ψ : G →* ℂˣ) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  ∑ φ : G, ((ψ φ)⁻¹ : ℂ) • A.orthogonalAction (φ : orthogonalGroup A)
private lemma autAvg_apply {A : FiniteQuadraticModule.{u}} (G : Subgroup (orthogonalGroup A))
    [Fintype G] (ψ : G →* ℂˣ) (f : A → ℂ) :
    autAvg A G ψ f = ∑ φ : G, ((ψ φ)⁻¹ : ℂ) • A.orthogonalAction (φ : orthogonalGroup A) f := by
  dsimp [autAvg]; rw [LinearMap.sum_apply]; rfl
private lemma vecHAut_eq_smul_autAvg {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) [Fintype G]
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) (η lam : A) :
    vecHAut A H G hGH ψ η lam = (√(Nat.card G * Nat.card (autStab G H hGH η lam)) : ℂ)⁻¹ •
      autAvg A G ψ (vecH A H η lam) := by
  rw [vecHAut, finsum_eq_sum_of_fintype, autAvg_apply]
  congr 1; refine Finset.sum_congr rfl fun φ _ ↦ ?_; rw [orthogonalAction_vecH H _ (hGH φ)]
private lemma autStab_smul_card {A : FiniteQuadraticModule.{u}} (G : Subgroup (orthogonalGroup A))
    (H : AddSubgroup A) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (g : G) (η lam : A) :
    Nat.card (autStab G H hGH ((g : orthogonalGroup A) • η) ((g : orthogonalGroup A) • lam)) =
      Nat.card (autStab G H hGH η lam) := by
  have hconj (a b : G) (x : A) :
      ((a⁻¹ * b * a : G) : orthogonalGroup A) • x - x = ((a⁻¹ : G) : orthogonalGroup A) •
        ((b : orthogonalGroup A) • ((a : orthogonalGroup A) • x) - (a : orthogonalGroup A) • x) :=
    by simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_sub, inv_smul_smul]
  have hconj2 (a b : G) (x : A) :
      ((a * b * a⁻¹ : G) : orthogonalGroup A) • ((a : orthogonalGroup A) • x) -
          (a : orthogonalGroup A) • x =
        (a : orthogonalGroup A) • ((b : orthogonalGroup A) • x - x) :=
    by simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_sub, inv_smul_smul]
  refine Nat.card_congr
    { toFun := fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h * g, ⟨by
          rw [mem_autStab_iff] at hh; rw [hconj g h]
          exact (smul_mem_orthogonalComplement_iff_of_fixes hGH g⁻¹).mpr hh.1, by
          rw [mem_autStab_iff] at hh; rw [hconj g h]
          exact (smul_mem_iff_of_fixes hGH g⁻¹).mpr hh.2⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨g * h * g⁻¹, ⟨by
          rw [mem_autStab_iff] at hh; rw [hconj2 g h]
          exact (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hh.1, by
          rw [mem_autStab_iff] at hh; rw [hconj2 g h]
          exact (smul_mem_iff_of_fixes hGH g).mpr hh.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }
private lemma orthogonalAction_autAvg {A : FiniteQuadraticModule.{u}}
    (G : Subgroup (orthogonalGroup A)) [Fintype G] (ψ : G →* ℂˣ) (g : G) (f : A → ℂ) :
    A.orthogonalAction (g : orthogonalGroup A) (autAvg A G ψ f) =
      (ψ g : ℂ) • autAvg A G ψ f := by
  rw [autAvg_apply, map_sum, Finset.smul_sum,
    ← Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← Subgroup.coe_mul,
    Equiv.coe_mulLeft, mul_inv_cancel_left, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, smul_smul, mul_comm ((ψ φ : ℂ)⁻¹)]
/-- Action of `g ∈ G` on `vecHAut` multiplies by `ψ g`. -/
theorem orthogonalAction_vecHAut {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (g : G) (η lam : A) :
    A.orthogonalAction (g : orthogonalGroup A) (vecHAut A H G hGH ψ η lam) =
      (ψ g : ℂ) • vecHAut A H G hGH ψ η lam := by
  cases nonempty_fintype G
  rw [vecHAut_eq_smul_autAvg, map_smul, orthogonalAction_autAvg, smul_comm]
/-- Reindexing `vecHAut` at `(g • η, g • lam)` multiplies by `ψ g`. -/
theorem vecHAut_smul {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (g : G) (η lam : A) :
    vecHAut A H G hGH ψ ((g : orthogonalGroup A) • η) ((g : orthogonalGroup A) • lam) =
      (ψ g : ℂ) • vecHAut A H G hGH ψ η lam := by
  cases nonempty_fintype G
  rw [vecHAut_eq_smul_autAvg, vecHAut_eq_smul_autAvg, autStab_smul_card,
    ← orthogonalAction_vecH H (g : orthogonalGroup A) (hGH g), autAvg_apply, autAvg_apply,
    smul_comm]; congr 1
  refine (Fintype.sum_equiv (Equiv.mulRight g)
    (fun φ : G ↦ ((ψ φ)⁻¹ : ℂ) •
      A.orthogonalAction (φ : orthogonalGroup A)
        (A.orthogonalAction (g : orthogonalGroup A) (vecH A H η lam)))
    (fun φ : G ↦ (ψ g : ℂ) • (((ψ φ)⁻¹ : ℂ) •
      A.orthogonalAction (φ : orthogonalGroup A) (vecH A H η lam))) fun φ ↦ ?_).trans
    (Finset.smul_sum.symm)
  dsimp only [Equiv.coe_mulRight]
  rw [map_mul, Units.val_mul, mul_inv_rev, Subgroup.coe_mul, map_mul,
    Module.End.mul_eq_comp, LinearMap.comp_apply, smul_smul]; congr 1
  rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
/-- `vecHAut` depends only on `η` modulo `H⊥`. -/
theorem vecHAut_eq_of_sub_mem_orthogonalComplement {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) {η₁ η₂ lam : A}
    (hη : η₁ - η₂ ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    vecHAut A H G hGH ψ η₁ lam = vecHAut A H G hGH ψ η₂ lam := by
  cases nonempty_fintype G
  have hstab := autStab_eq_of_sub G hGH hη (sub_self lam ▸ zero_mem _)
  simp only [vecHAut, finsum_eq_sum_of_fintype, hstab]; congr 1
  refine Finset.sum_congr rfl fun φ _ ↦ ?_; congr 1
  refine vecH_eq_of_sub_mem_orthogonalComplement ?_
  rw [← smul_sub]; exact (smul_mem_orthogonalComplement_iff_of_fixes hGH φ).mpr hη
/-- Adding `δ ∈ H` to `lam` multiplies `vecHAut` by `e(-(δ, η))`. -/
theorem vecHAut_add_mem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam : A) {δ : A} (hδ : δ ∈ H) :
    vecHAut A H G hGH ψ η (lam + δ) =
      expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecHAut A H G hGH ψ η lam := by
  cases nonempty_fintype G
  have hlam : (lam + δ) - lam ∈ H := by simpa only [add_sub_cancel_left] using hδ
  have hstab := autStab_eq_of_sub G hGH (sub_self η ▸ zero_mem _) hlam
  rw [vecHAut, vecHAut, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hstab,
    smul_comm (expCircle _)]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [smul_add, vecH_add_mem _ _ (hGH φ δ hδ), A.pairing_smul, smul_smul, smul_smul, mul_comm]
private lemma conj_units_inv_of_finite {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    starRingEnd ℂ ((ψ g)⁻¹ : ℂ) = (ψ g : ℂ) := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
  have hpow : (ψ g : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hgn, map_one, Units.val_one]
  have hns : Complex.normSq (ψ g : ℂ) = 1 := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _)
    hn.ne').mp (by rw [← map_pow Complex.normSq, hpow, map_one])
  have hconj : starRingEnd ℂ (ψ g : ℂ) = ((ψ g)⁻¹ : ℂ) := (inv_eq_of_mul_eq_one_right <|
    by rw [Complex.mul_conj]; exact (congrArg ((↑) : ℝ → ℂ) hns).trans ofReal_one).symm
  simpa using congrArg (starRingEnd ℂ) hconj.symm
private lemma sum_hom_eq_ite {S : Type*} [Group S] [Fintype S] (f : S →* ℂ) :
    ∑ s : S, f s =
      @ite ℂ (∀ s : S, f s = 1) (Classical.propDecidable _) (Fintype.card S : ℂ) 0 := by
  by_cases hall : ∀ s : S, f s = 1
  · rw [ite_eq_left hall]; simp [hall]
  · rw [ite_eq_right hall]; push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    have heq : f s₀ * ∑ s : S, f s = ∑ s : S, f s := by
      rw [Finset.mul_sum]; simp_rw [← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft s₀) _ _ fun _ ↦ rfl
    exact mul_left_cancel₀ (sub_ne_zero.mpr hs₀) (by linear_combination heq)
private lemma weilInner_autAvg_autAvg {A : FiniteQuadraticModule.{u}}
    (G : Subgroup (orthogonalGroup A)) [Fintype G] (ψ : G →* ℂˣ) (u v : A → ℂ) :
    A.weilInner (autAvg A G ψ u) (autAvg A G ψ v) =
      (Nat.card G : ℂ) * A.weilInner u (autAvg A G ψ v) := by
  cases nonempty_fintype A
  have hcomp : autAvg A G ψ (autAvg A G ψ v) = (Nat.card G : ℂ) • autAvg A G ψ v := by
    rw [autAvg_apply]
    simp_rw [orthogonalAction_autAvg, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hadj (g : orthogonalGroup A) (a b : A → ℂ) :
      A.weilInner (A.orthogonalAction g a) b = A.weilInner a (A.orthogonalAction g⁻¹ b) := by
    rw [weilInner_eq_sum, weilInner_eq_sum]
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun y ↦ by
      simp [MulAction.toPerm_apply, orthogonalAction_apply, inv_smul_smul]).symm
  rw [autAvg_apply, weilInner_sum_left]
  simp_rw [weilInner_smul_left, conj_units_inv_of_finite, hadj]
  have hinv : (∑ φ : G, (ψ φ : ℂ) * A.weilInner u (A.orthogonalAction
      ((φ : orthogonalGroup A)⁻¹) (autAvg A G ψ v))) = ∑ φ : G, ((ψ φ)⁻¹ : ℂ) *
      A.weilInner u (A.orthogonalAction (φ : orthogonalGroup A) (autAvg A G ψ v)) :=
    (Fintype.sum_equiv (Equiv.inv G) _ _ fun φ ↦ by simp [Equiv.inv_apply]).symm
  have hstep : ∑ φ : G, ((ψ φ)⁻¹ : ℂ) *
      A.weilInner u (A.orthogonalAction (φ : orthogonalGroup A) (autAvg A G ψ v)) =
      A.weilInner u (autAvg A G ψ (autAvg A G ψ v)) := by
    conv_rhs => rw [autAvg_apply]
    rw [weilInner_sum_right]; refine Finset.sum_congr rfl fun φ _ ↦ ?_; rw [weilInner_smul_right]
  rw [hinv, hstep, hcomp, weilInner_smul_right]
private noncomputable def stabChar {A : FiniteQuadraticModule.{u}}
    (G : Subgroup (orthogonalGroup A)) (H : AddSubgroup A)
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam : A) : autStab G H hGH η lam →* ℂ where
  toFun σ := ((ψ σ.1)⁻¹ : ℂ) *
    expCircle (-A.toFiniteBilinearModule.pairing ((σ.1 : orthogonalGroup A) • lam - lam) η)
  map_one' := by
    change ((ψ 1)⁻¹ : ℂ) * expCircle (-A.toFiniteBilinearModule.pairing
      (((1 : G) : orthogonalGroup A) • lam - lam) η) = 1
    simp only [OneMemClass.coe_one, one_smul, sub_self, FiniteBilinearModule.pairing_zero_left,
      neg_zero, AddChar.map_zero_eq_one, map_one, inv_one, Units.val_one, mul_one]
  map_mul' σ₁ σ₂ := by
    have hσ₁ := (mem_autStab_iff G H hGH η lam σ₁.1).mp σ₁.2
    have hσ₂ := (mem_autStab_iff G H hGH η lam σ₂.1).mp σ₂.2
    have hp : A.toFiniteBilinearModule.pairing
          (((σ₁.1 * σ₂.1 : G) : orthogonalGroup A) • lam - lam) η =
        A.toFiniteBilinearModule.pairing ((σ₁.1 : orthogonalGroup A) • lam - lam) η +
          A.toFiniteBilinearModule.pairing ((σ₂.1 : orthogonalGroup A) • lam - lam) η := by
      have horth := pair_eq_of_sub_perp hσ₁.1 ((smul_mem_iff_of_fixes hGH σ₁.1).mpr hσ₂.2)
      rw [A.toFiniteBilinearModule.pairing_comm, A.pairing_smul,
        A.toFiniteBilinearModule.pairing_comm] at horth
      rw [show ((σ₁.1 * σ₂.1 : G) : orthogonalGroup A) • lam - lam =
          (σ₁.1 : orthogonalGroup A) • ((σ₂.1 : orthogonalGroup A) • lam - lam) +
            ((σ₁.1 : orthogonalGroup A) • lam - lam) by
          rw [Subgroup.coe_mul, mul_smul, smul_sub]; abel,
        A.toFiniteBilinearModule.pairing_add_left, horth, add_comm]
    have hψ : ((ψ (σ₁.1 * σ₂.1 : G))⁻¹ : ℂ) = ((ψ σ₁.1)⁻¹ : ℂ) * ((ψ σ₂.1)⁻¹ : ℂ) := by
      rw [map_mul, Units.val_mul, mul_inv, mul_comm]
    change ((ψ (σ₁.1 * σ₂.1))⁻¹ : ℂ) *
        expCircle (-A.toFiniteBilinearModule.pairing
          (((σ₁.1 * σ₂.1 : G) : orthogonalGroup A) • lam - lam) η) = _
    rw [hψ, hp, neg_add, AddChar.map_add_eq_mul]; ring
/-- **Proposition 2.7 (`\label{propsym}`)**: norm of `vecHAut` (`1` when compatible, `0` else). -/
@[simp] theorem weilInner_vecHAut_self (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam : A) :
    A.weilInner (vecHAut A H G hGH ψ η lam) (vecHAut A H G hGH ψ η lam) =
      @ite ℂ (∀ σ : autStab G H hGH η lam, expCircle (-A.toFiniteBilinearModule.pairing
        ((σ : orthogonalGroup A) • lam - lam) η) = (ψ σ : ℂ)) (Classical.propDecidable _) 1 0 := by
  classical
  cases nonempty_fintype G; cases nonempty_fintype (autStab G H hGH η lam)
  let S := autStab G H hGH η lam
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hS_ne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hconj_inv : starRingEnd ℂ ((√(Nat.card G * Nat.card S : ℝ) : ℂ)⁻¹) =
      (√(Nat.card G * Nat.card S : ℝ) : ℂ)⁻¹ := by rw [map_inv₀, conj_ofReal]
  have hsq : (√(Nat.card G * Nat.card S : ℝ) : ℂ)⁻¹ *
      (√(Nat.card G * Nat.card S : ℝ) : ℂ)⁻¹ = ((Nat.card G : ℂ) * (Nat.card S : ℂ))⁻¹ := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_mul, ofReal_natCast,
      ofReal_natCast]
  rw [vecHAut_eq_smul_autAvg, weilInner_smul_left, weilInner_smul_right, hconj_inv,
    ← mul_assoc, hsq, weilInner_autAvg_autAvg, autAvg_apply, weilInner_sum_right]
  have hterm (φ : G) : ((ψ φ)⁻¹ : ℂ) * A.weilInner (vecH A H η lam)
      (A.orthogonalAction (φ : orthogonalGroup A) (vecH A H η lam)) = @dite ℂ (φ ∈ S)
        (Classical.propDecidable _) (fun h ↦ stabChar G H hGH ψ η lam ⟨φ, h⟩) (fun _ ↦ 0) := by
    rw [orthogonalAction_vecH H _ (hGH φ), weilInner_vecH]
    have hcond : ((φ : orthogonalGroup A) • lam - lam ∈ H ∧
        η - (φ : orthogonalGroup A) • η ∈ A.toFiniteBilinearModule.orthogonalComplement H) ↔
        φ ∈ S := by
      rw [mem_autStab_iff, and_comm]; refine and_congr_left fun _ ↦ ?_; rw [← neg_mem_iff]; simp
    by_cases hφ : φ ∈ S
    · have hφm := (mem_autStab_iff G H hGH η lam φ).mp hφ
      rw [dite_eq_left hφ, ite_eq_left (hcond.mpr hφ)]
      change ((ψ φ)⁻¹ : ℂ) *
          expCircle (-A.toFiniteBilinearModule.pairing
            ((φ : orthogonalGroup A) • lam - lam) ((φ : orthogonalGroup A) • η)) =
        ((ψ φ)⁻¹ : ℂ) * expCircle (-A.toFiniteBilinearModule.pairing
          ((φ : orthogonalGroup A) • lam - lam) η)
      rw [pair_eq_of_sub_perp hφm.1 hφm.2]
    · rw [dite_eq_right hφ, ite_eq_right (mt hcond.mp hφ), mul_zero]
  simp_rw [weilInner_smul_right, hterm]
  have hsum_S : (∑ φ : G, @dite ℂ (φ ∈ S) (Classical.propDecidable _)
      (fun h ↦ stabChar G H hGH ψ η lam ⟨φ, h⟩) (fun _ ↦ 0)) =
      ∑ σ : S, stabChar G H hGH ψ η lam σ := by
    have hs : ∑ φ : G, @dite ℂ (φ ∈ S) (Classical.propDecidable _)
        (fun h ↦ stabChar G H hGH ψ η lam ⟨φ, h⟩) (fun _ ↦ 0) =
        ∑ φ ∈ (Finset.univ : Finset G).filter (· ∈ S), @dite ℂ (φ ∈ S) (Classical.propDecidable _)
          (fun h ↦ stabChar G H hGH ψ η lam ⟨φ, h⟩) (fun _ ↦ 0) := by
      refine (Finset.sum_filter_of_ne ?_).symm; intro φ _ hne; by_contra hnot
      exact hne (dite_eq_right hnot)
    rw [hs, ← Finset.sum_coe_sort ((Finset.univ : Finset G).filter (· ∈ S))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun g ↦
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ g))) _ _ fun σ ↦
        dite_eq_left ((Finset.mem_filter.mp σ.2).2)
  rw [hsum_S, sum_hom_eq_ite (stabChar G H hGH ψ η lam)]
  have hiff : (∀ σ : S, stabChar G H hGH ψ η lam σ = 1) ↔
      (∀ σ : S, expCircle (-A.toFiniteBilinearModule.pairing
        ((σ : orthogonalGroup A) • lam - lam) η) = (ψ σ : ℂ)) :=
    forall_congr' fun σ ↦ by
      change ((ψ σ.1)⁻¹ : ℂ) * expCircle (-A.toFiniteBilinearModule.pairing
        ((σ.1 : orthogonalGroup A) • lam - lam) η) = 1 ↔ _
      rw [inv_mul_eq_one₀ (Units.ne_zero _), eq_comm]
  by_cases hcond : ∀ σ : S, stabChar G H hGH ψ η lam σ = 1
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond),
      show (Fintype.card S : ℂ) = (Nat.card S : ℂ) from by rw [Nat.card_eq_fintype_card]]
    field_simp
  · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond), mul_zero, mul_zero]
/-- Vanishing of `vecHAut` when compatibility on `autStab` fails. -/
theorem vecHAut_eq_zero_of_not_compatible {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) {η lam : A}
    (hnot : ¬ ∀ σ : autStab G H hGH η lam, expCircle (-A.toFiniteBilinearModule.pairing
      ((σ : orthogonalGroup A) • lam - lam) η) = (ψ σ : ℂ)) :
    vecHAut A H G hGH ψ η lam = 0 := by
  rw [← weilInner_self_eq_zero_iff, weilInner_vecHAut_self, ite_eq_right hnot]
/-- **Proposition 2.7 (`\label{propsym}`)**: inner product when `(κ, ν)` is `g`-related to
`(η, lam)`. -/
theorem weilInner_vecHAut_of_rel (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) {η lam κ ν : A} {g : G}
    (hη : (g : orthogonalGroup A) • η - κ ∈ A.toFiniteBilinearModule.orthogonalComplement H)
    (hlam : (g : orthogonalGroup A) • lam - ν ∈ H) :
    A.weilInner (vecHAut A H G hGH ψ η lam) (vecHAut A H G hGH ψ κ ν) =
      @ite ℂ (∀ σ : autStab G H hGH η lam, expCircle (-A.toFiniteBilinearModule.pairing
          ((σ : orthogonalGroup A) • lam - lam) η) = (ψ σ : ℂ)) (Classical.propDecidable _)
        (expCircle (-A.toFiniteBilinearModule.pairing (ν - (g : orthogonalGroup A) • lam) κ) *
          (ψ g : ℂ)) 0 := by
  have h1 : vecHAut A H G hGH ψ κ ν = vecHAut A H G hGH ψ ((g : orthogonalGroup A) • η) ν :=
    (vecHAut_eq_of_sub_mem_orthogonalComplement G hGH ψ hη).symm
  have hmem : ν - (g : orthogonalGroup A) • lam ∈ H := by simpa only [neg_sub] using neg_mem hlam
  have h2 : ν = (g : orthogonalGroup A) • lam + (ν - (g : orthogonalGroup A) • lam) := by abel
  have hb : A.toFiniteBilinearModule.pairing
        (ν - (g : orthogonalGroup A) • lam) ((g : orthogonalGroup A) • η) =
      A.toFiniteBilinearModule.pairing (ν - (g : orthogonalGroup A) • lam) κ :=
    pair_eq_of_sub_perp hη hmem
  rw [h1, h2, vecHAut_add_mem G hGH ψ _ _ hmem, vecHAut_smul, weilInner_smul_right,
    weilInner_smul_right, weilInner_vecHAut_self, ← h2, hb]
  split_ifs <;> ring
/-- **Proposition 2.7 (`\label{propsym}`)**: full orthogonality and norm formula for `vecHAut`. -/
theorem weilInner_vecHAut (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (η lam κ ν : A) :
    A.weilInner (vecHAut A H G hGH ψ η lam) (vecHAut A H G hGH ψ κ ν) =
      @dite ℂ (∃ g : G, (g : orthogonalGroup A) • η - κ ∈
          A.toFiniteBilinearModule.orthogonalComplement H ∧ (g : orthogonalGroup A) • lam - ν ∈ H)
        (Classical.propDecidable _)
        (fun hex ↦ @ite ℂ (∀ σ : autStab G H hGH η lam, expCircle (-A.toFiniteBilinearModule.pairing
              ((σ : orthogonalGroup A) • lam - lam) η) = (ψ σ : ℂ)) (Classical.propDecidable _)
            (expCircle (-A.toFiniteBilinearModule.pairing
              (ν - (hex.choose : orthogonalGroup A) • lam) κ) * (ψ hex.choose : ℂ)) 0)
        (fun _ ↦ 0) := by
  by_cases hex : ∃ g : G, (g : orthogonalGroup A) • η - κ ∈
      A.toFiniteBilinearModule.orthogonalComplement H ∧ (g : orthogonalGroup A) • lam - ν ∈ H
  · rw [dite_eq_left hex]
    exact weilInner_vecHAut_of_rel A H G hGH ψ hex.choose_spec.1 hex.choose_spec.2
  · rw [dite_eq_right hex]; cases nonempty_fintype G
    rw [vecHAut_eq_smul_autAvg, vecHAut_eq_smul_autAvg, weilInner_smul_left, weilInner_smul_right,
      weilInner_autAvg_autAvg, autAvg_apply, weilInner_sum_right]; simp_rw [weilInner_smul_right]
    rw [Finset.sum_eq_zero, mul_zero, mul_zero, mul_zero]; intro φ _
    rw [orthogonalAction_vecH H _ (hGH φ), weilInner_vecH, ite_eq_right fun ⟨h1, h2⟩ ↦ by
      refine not_exists.mp hex φ⁻¹ ⟨?_, ?_⟩
      · rw [show ((φ⁻¹ : G) : orthogonalGroup A) • η - κ =
            ((φ⁻¹ : G) : orthogonalGroup A) • (η - (φ : orthogonalGroup A) • κ) by
          rw [smul_sub, Subgroup.coe_inv, inv_smul_smul]]
        exact (smul_mem_orthogonalComplement_iff_of_fixes hGH φ⁻¹).mpr h2
      · rw [show ((φ⁻¹ : G) : orthogonalGroup A) • lam - ν =
            ((φ⁻¹ : G) : orthogonalGroup A) • (lam - (φ : orthogonalGroup A) • ν) by
          rw [smul_sub, Subgroup.coe_inv, inv_smul_smul]]
        simpa only [← neg_sub lam ((φ : orthogonalGroup A) • ν), smul_neg, neg_mem_iff] using
          (smul_mem_iff_of_fixes hGH φ⁻¹).mpr h1, mul_zero]
/-- Symmetric (`ε = 1`) and antisymmetric (`ε = -1`) subgroup vectors (Eq. (8), `\label{symvec}`).
-/
noncomputable def vecHSign (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (ε : ℤˣ)
    (η lam : A) : A → ℂ :=
  @ite (A → ℂ) (2 • lam ∉ H ∨ 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H)
    (Classical.propDecidable _)
    ((√2 : ℂ)⁻¹ • (vecH A H η lam + ((ε : ℤ) : ℂ) • vecH A H (-η) (-lam)))
    ((2 : ℂ)⁻¹ • (vecH A H η lam + ((ε : ℤ) : ℂ) • vecH A H (-η) (-lam)))
/-- Symmetric (`+1`) signed vector `a_{η, λ}^{H,+}` in Equation (8). -/
noncomputable abbrev vecHPlus (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (η lam : A) :
    A → ℂ := vecHSign A H 1 η lam
/-- Antisymmetric (`-1`) signed vector `a_{η, λ}^{H,-}` in Equation (8). -/
noncomputable abbrev vecHMinus (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (η lam : A) :
    A → ℂ := vecHSign A H (-1) η lam
private lemma inv_sqrt_two_mul_natCard {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A) :
    (√2 : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹ = (√(2 * Nat.card H : ℝ) : ℂ)⁻¹ := by
  rw [Real.sqrt_mul (by norm_num), ofReal_mul, mul_inv]
/-- Eq. (8), first branch: expansion when `2 • lam ∉ H`. -/
theorem vecHSign_eq_sum_of_two_nsmul_notMem {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (ε : ℤˣ) {η lam : A} (hlam : 2 • lam ∉ H) :
    vecHSign A H ε η lam = ∑ᶠ γ : H, (expCircle (A.toFiniteBilinearModule.pairing γ η) /
        (√(2 * Nat.card H : ℝ) : ℂ)) •
        (A.weilE (lam + γ) + ((ε : ℤ) : ℂ) • A.weilE (-(lam + γ))) := by
  cases nonempty_fintype H
  have hneg : ∑ γ : H, expCircle (A.toFiniteBilinearModule.pairing (γ : A) (-η)) •
        A.weilE (-lam + (γ : A)) =
      ∑ γ : H, expCircle (A.toFiniteBilinearModule.pairing (γ : A) η) •
        A.weilE (-(lam + (γ : A))) :=
    (Fintype.sum_equiv (Equiv.neg H) _ _ fun γ ↦ by
      rw [Equiv.neg_apply, AddSubgroup.coe_neg, FiniteBilinearModule.pairing_neg_left,
        FiniteBilinearModule.pairing_neg_right, neg_neg,
        show -lam + -(γ : A) = -(lam + γ) by abel]).symm
  rw [vecHSign, ite_eq_left (.inl hlam), vecH_eq_sum, vecH_eq_sum, hneg,
    finsum_eq_sum_of_fintype, smul_add, smul_smul, smul_comm ((ε : ℤ) : ℂ), smul_smul,
    inv_sqrt_two_mul_natCard H, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul, div_eq_mul_inv]
  congr 1; · rw [mul_comm (expCircle _)]
  · congr 1; ring
/-- Eq. (8), second branch: expansion when `2 • lam ∈ H` and `2 • η ∉ H⊥`. -/
theorem vecHSign_eq_sum_of_two_nsmul_mem {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (ε : ℤˣ) {η lam : A} (hlam : 2 • lam ∈ H)
    (hη : 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    vecHSign A H ε η lam = ∑ᶠ γ : H, ((expCircle (A.toFiniteBilinearModule.pairing γ η) +
        ((ε : ℤ) : ℂ) * expCircle (-A.toFiniteBilinearModule.pairing (2 • lam + γ) η)) /
        (√(2 * Nat.card H : ℝ) : ℂ)) • A.weilE (lam + γ) := by
  cases nonempty_fintype H
  have heq : vecH A H (-η) (-lam) = (√(Nat.card H) : ℂ)⁻¹ •
      ∑ γ : H, expCircle (-A.toFiniteBilinearModule.pairing (2 • lam + (γ : A)) η) •
        A.weilE (lam + (γ : A)) := by
    rw [vecH_eq_sum]; congr 1
    refine (Fintype.sum_equiv (Equiv.addLeft (⟨2 • lam, hlam⟩ : H)) _ _ fun γ ↦ ?_).symm
    simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, FiniteBilinearModule.pairing_neg_right,
      show -lam + (2 • lam + (γ : A)) = lam + γ by rw [two_nsmul]; abel]
  rw [vecHSign, ite_eq_left (.inr hη), vecH_eq_sum, heq, finsum_eq_sum_of_fintype, smul_add,
    smul_smul, smul_comm ((ε : ℤ) : ℂ), smul_smul, inv_sqrt_two_mul_natCard H,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, ← add_smul, div_eq_mul_inv]; congr 1; ring
/-- Eq. (8), third branch: collapse when `2 • lam ∈ H` and `2 • η ∈ H⊥`. -/
theorem vecHSign_eq_ite_of_mem {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A) (ε : ℤˣ)
    {η lam : A} (hlam : 2 • lam ∈ H)
    (hη : 2 • η ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    vecHSign A H ε η lam =
      @ite (A → ℂ) (expCircle (A.toFiniteBilinearModule.pairing (2 • lam) η) = ((ε : ℤ) : ℂ))
        (Classical.propDecidable _) (vecH A H η lam) 0 := by
  have h1 : vecH A H (-η) (-lam) = vecH A H η (-lam) := vecH_eq_of_sub_mem_orthogonalComplement
    (by simpa [show (-η : A) - η = -(2 • η) by rw [two_nsmul]; abel] using neg_mem hη)
  have h2 : vecH A H η (-lam) =
      expCircle (A.toFiniteBilinearModule.pairing (2 • lam) η) • vecH A H η lam := by
    rw [show -lam = lam + -(2 • lam) by rw [two_nsmul]; abel, vecH_add_mem _ _ (neg_mem hlam),
      FiniteBilinearModule.pairing_neg_left, neg_neg]
  have hsq : expCircle (A.toFiniteBilinearModule.pairing (2 • lam) η) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, A.toFiniteBilinearModule.pairing_comm,
      ← FiniteBilinearModule.pairing_nsmul_left,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H _).mp hη (2 • lam) hlam,
      AddChar.map_zero_eq_one]
  rw [vecHSign, ite_eq_right (not_or.mpr ⟨not_not.mpr hlam, not_not.mpr hη⟩), h1, h2, smul_smul]
  rcases sq_eq_one_iff.mp hsq with hb | hb <;> rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [hb, ite_eq_left (by simp)]; simp only [Units.val_one, Int.cast_one, mul_one, one_smul,
      ← two_smul ℂ, smul_smul]; norm_num
  · rw [hb, ite_eq_right (by norm_num)]; simp [add_neg_cancel]
  · rw [hb, ite_eq_right (by norm_num)]; simp [add_neg_cancel]
  · rw [hb, ite_eq_left (by simp)]; simp only [Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, mul_neg, mul_one, neg_neg, one_smul, ← two_smul ℂ, smul_smul]; norm_num
theorem negOrthogonal_ne_one_of_two_nsmul_notMem {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} {η lam : A}
    (hnot : 2 • lam ∉ H ∨ 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    QuadraticMap.negOrthogonal A.quadratic ≠ 1 := by
  intro h1
  have hx (x : A) : -x = x := by
    have := congrArg (fun g : orthogonalGroup A ↦ (g : A ≃ₗ[ℤ] A) x) h1
    simpa [QuadraticMap.coe_negOrthogonal] using this
  have h2x (x : A) : 2 • x = 0 := by rw [two_nsmul, ← eq_neg_iff_add_eq_zero, hx]
  rcases hnot with h | h <;> exact h (by rw [h2x]; exact zero_mem _)
/-- Identification of `vecHSign` with `vecHAut` for `G = ⟨-id⟩` when `-id ≠ id`. -/
theorem vecHSign_eq_vecHAut {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A) (ε : ℤˣ)
    (hneg : QuadraticMap.negOrthogonal A.quadratic ≠ 1) (η lam : A)
    (hG : ∀ g : Subgroup.zpowers (QuadraticMap.negOrthogonal A.quadratic),
      ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : Subgroup.zpowers (QuadraticMap.negOrthogonal A.quadratic) →* ℂˣ)
    (hψ : ψ ⟨QuadraticMap.negOrthogonal A.quadratic, Subgroup.mem_zpowers _⟩ =
      Units.map (Int.castRingHom ℂ).toMonoidHom ε) :
    vecHSign A H ε η lam =
      vecHAut A H (Subgroup.zpowers (QuadraticMap.negOrthogonal A.quadratic)) hG ψ η lam := by
  classical
  let g₀ : orthogonalGroup A := QuadraticMap.negOrthogonal A.quadratic
  let G := Subgroup.zpowers g₀; let g₀' : G := ⟨g₀, Subgroup.mem_zpowers g₀⟩
  have hg₀2 : g₀ ^ 2 = 1 := by rw [sq]; exact QuadraticMap.negOrthogonal_mul_self A.quadratic
  have hmemG (x : G) : x = 1 ∨ x = g₀' := by
    obtain ⟨k, hk⟩ := x.2
    have hpow : g₀ ^ k = 1 ∨ g₀ ^ k = g₀ := by
      rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul,
        show g₀ ^ (2 : ℤ) = 1 from by simpa using hg₀2, one_zpow, mul_one]
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1 <;> [left; right] <;> simp [*]
    exact hpow.imp (fun h0 ↦ Subtype.ext (hk.symm.trans h0)) fun h1 ↦ Subtype.ext (hk.symm.trans h1)
  have hneG : (1 : G) ≠ g₀' := fun h ↦ hneg (congrArg Subtype.val h).symm
  let e : Fin 2 ≃ G :=
    { toFun := ![1, g₀'], invFun := fun x ↦ if x = 1 then 0 else 1,
      left_inv := fun i ↦ by fin_cases i <;> simp [hneG.symm],
      right_inv := fun x ↦ by rcases hmemG x with rfl | rfl <;> simp [hneG.symm] }
  have hcardG : Nat.card G = 2 := (Nat.card_congr e.symm).trans (Nat.card_fin 2)
  cases nonempty_fintype G
  have hsumG (f : G → (A → ℂ)) : ∑ φ : G, f φ = f 1 + f g₀' := by
    rw [← e.sum_comp, Fin.sum_univ_two]; rfl
  have hg₀_smul (x : A) : g₀ • x = -x := by
    change (g₀ : A ≃ₗ[ℤ] A) x = -x; simp [g₀, QuadraticMap.coe_negOrthogonal]
  have hS : Nat.card (autStab G H hG η lam) =
      @ite ℕ (2 • lam ∉ H ∨ 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H)
        (Classical.propDecidable _) 1 2 := by
    have hg₀_in : g₀' ∈ autStab G H hG η lam ↔
        2 • η ∈ A.toFiniteBilinearModule.orthogonalComplement H ∧ 2 • lam ∈ H := by
      rw [mem_autStab_iff]
      change g₀ • η - η ∈ A.toFiniteBilinearModule.orthogonalComplement H ∧
        g₀ • lam - lam ∈ H ↔ _
      rw [hg₀_smul, hg₀_smul, show -η - η = -(2 • η) by rw [two_nsmul]; abel,
        show -lam - lam = -(2 • lam) by rw [two_nsmul]; abel, neg_mem_iff, neg_mem_iff]
    by_cases hnot : 2 • lam ∉ H ∨ 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H
    · rw [ite_eq_left hnot]
      have hbot : autStab G H hG η lam = ⊥ := eq_bot_iff.mpr fun x hx ↦
        (hmemG x).elim (fun h ↦ Subgroup.mem_bot.mpr h)
          fun h ↦ absurd (hg₀_in.mp (h ▸ hx)) fun ⟨h1, h2⟩ ↦ hnot.elim (· h2) (· h1)
      rw [hbot]; simp
    · rw [ite_eq_right hnot]; have hmem2 := not_or.mp hnot
      have htop : autStab G H hG η lam = ⊤ := eq_top_iff.mpr fun x _ ↦
        (hmemG x).elim (fun h ↦ h ▸ one_mem _)
          fun h ↦ h ▸ hg₀_in.mpr ⟨not_not.mp hmem2.2, not_not.mp hmem2.1⟩
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG]
  have hinv_eps : ((ψ g₀')⁻¹ : ℂ) = ((ε : ℤ) : ℂ) := by
    have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hψ
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp_all [g₀, g₀']
  rw [vecHSign, vecHAut, finsum_eq_sum_of_fintype, hsumG,
    show ((1 : G) : orthogonalGroup A) = 1 from rfl, one_smul, one_smul,
    show ((g₀' : G) : orthogonalGroup A) = g₀ from rfl, hg₀_smul, hg₀_smul]
  simp only [map_one, inv_one, Units.val_one, one_smul, hinv_eps]; rw [hcardG, hS]
  by_cases hnot : 2 • lam ∉ H ∨ 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [ite_eq_left hnot, ite_eq_left hnot]; norm_num
  · rw [ite_eq_right hnot, ite_eq_right hnot, show (√((2 : ℕ) * (2 : ℕ) : ℝ) : ℂ) = 2 by
      rw [Nat.cast_ofNat, Real.sqrt_mul_self (by norm_num), ofReal_ofNat]]
private lemma weilRep_vecHAut_of_eq {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H H' : AddSubgroup A} (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (hGH' : ∀ g : G, ∀ γ ∈ H', (g : orthogonalGroup A) • γ ∈ H')
    (ψ : G →* ℂˣ) {ξ : Mp2Z} {η lam η' lam' : A} {c : ℂ}
    (hact : weilRep hA ξ (vecH A H η lam) = c • vecH A H' η' lam')
    (hstab : autStab G H' hGH' η' lam' = autStab G H hGH η lam) :
    weilRep hA ξ (vecHAut A H G hGH ψ η lam) = c • vecHAut A H' G hGH' ψ η' lam' := by
  cases nonempty_fintype G; rw [vecHAut_eq_smul_autAvg, map_smul, autAvg_apply, map_sum]
  have hterm (φ : G) :
      weilRep hA ξ (((ψ φ)⁻¹ : ℂ) • A.orthogonalAction (φ : orthogonalGroup A) (vecH A H η lam)) =
        c • (((ψ φ)⁻¹ : ℂ) • A.orthogonalAction (φ : orthogonalGroup A) (vecH A H' η' lam')) := by
    rw [map_smul, ← LinearMap.comp_apply, weilRep_comp_orthogonalAction, LinearMap.comp_apply,
      hact, map_smul, smul_comm ((ψ φ : ℂ)⁻¹) c]
  simp_rw [hterm]
  rw [← Finset.smul_sum, ← autAvg_apply, smul_comm (√(Nat.card G * Nat.card _) : ℂ)⁻¹, ← hstab,
    ← vecHAut_eq_smul_autAvg]
private lemma linearizer_aut_sub_mem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    {c : ℤ} {ξ : A} (hξ : ∀ γ ∈ H, c • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ)
    (g : G) :
    (g : orthogonalGroup A) • ξ - ξ ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  have h1 : A.toFiniteBilinearModule.pairing γ ((g : orthogonalGroup A) • ξ) =
      A.toFiniteBilinearModule.pairing (((g⁻¹ : G) : orthogonalGroup A) • γ) ξ := by
    rw [← A.pairing_smul ((g⁻¹ : G) : orthogonalGroup A), Subgroup.coe_inv, inv_smul_smul]
  rw [A.toFiniteBilinearModule.pairing_comm, map_sub]
  change A.toFiniteBilinearModule.pairing γ ((g : orthogonalGroup A) • ξ) -
    A.toFiniteBilinearModule.pairing γ ξ = 0
  rw [h1, ← hξ _ (hGH g⁻¹ γ hγ), A.quadratic_smul, ← hξ γ hγ, sub_self]
/-- **Proposition 2.7 (`\label{propsym}`)**: `mpS`-action on `vecHAut`. -/
theorem weilRep_mpS_vecHAut {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) (η lam : A) :
    weilRep hA mpS (vecHAut A H G hGH ψ η lam) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-A.toFiniteBilinearModule.pairing lam η)) •
        vecHAut A (A.toFiniteBilinearModule.orthogonalComplement H) G
          (fun g _ hx ↦ (smul_mem_orthogonalComplement_iff_of_fixes hGH g).mpr hx) ψ (-lam) η :=
  weilRep_vecHAut_of_eq hA G hGH _ ψ (weilRep_mpS_vecH hA H η lam) <| by
    have hperp := FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      A.toFiniteBilinearModule hA H
    ext g; simp only [mem_autStab_iff, hperp, smul_neg,
      show -((g : orthogonalGroup A) • lam) - -lam = -((g : orthogonalGroup A) • lam - lam) by
        abel, neg_mem_iff]
    exact and_comm
/-- **Proposition 2.7 (`\label{propsym}`)**: `mpT ^ l`-action on `vecHAut`. -/
theorem weilRep_mpT_zpow_vecHAut {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) (η lam : A) {l : ℤ}
    (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0) :
    weilRep hA (mpT ^ l) (vecHAut A H G hGH ψ η lam) =
      expCircle (l • A.quadratic lam) • vecHAut A H G hGH ψ (η + l • lam + xiLH hA hl) lam :=
  weilRep_vecHAut_of_eq hA G hGH hGH ψ (weilRep_mpT_zpow_vecH hA H η lam hl) <| by
    ext g; simp only [mem_autStab_iff]; refine and_congr_left fun hlam ↦ ?_
    have hsm (x : A) : (g : orthogonalGroup A) • (l • x) = l • ((g : orthogonalGroup A) • x) :=
      map_zsmul (g : A ≃ₗ[ℤ] A) l x
    have hl_perp : l • ((g : orthogonalGroup A) • lam - lam) ∈
        A.toFiniteBilinearModule.orthogonalComplement H := by
      rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
      rw [A.toFiniteBilinearModule.pairing_comm, map_zsmul, A.toFiniteBilinearModule.pairing_comm,
        A.toFiniteBilinearModule.pairing_comm _ γ, hl γ hγ _ hlam]
    have hd : ((g : orthogonalGroup A) • (η + l • lam + xiLH hA hl) - (η + l • lam + xiLH hA hl)) -
          ((g : orthogonalGroup A) • η - η) ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
      rw [show (g : orthogonalGroup A) • (η + l • lam + xiLH hA hl) - (η + l • lam + xiLH hA hl) -
          ((g : orthogonalGroup A) • η - η) = l • ((g : orthogonalGroup A) • lam - lam) +
            ((g : orthogonalGroup A) • xiLH hA hl - xiLH hA hl) by
          simp only [smul_add, hsm, smul_sub]; abel]
      exact (A.toFiniteBilinearModule.orthogonalComplement H).add_mem
        hl_perp (linearizer_aut_sub_mem G hGH (xiLH_spec hA hl) g)
    exact ⟨fun h ↦ by simpa using (A.toFiniteBilinearModule.orthogonalComplement H).sub_mem h hd,
      fun h ↦ by simpa using (A.toFiniteBilinearModule.orthogonalComplement H).add_mem hd h⟩
private lemma autStab_sl2zVecAct {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hSelf : IsSelfDual A H) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (M : SL(2, ℤ)) (v : A × A) :
    autStab G H hGH (sl2zVecAct M v).1 (sl2zVecAct M v).2 = autStab G H hGH v.1 v.2 := by
  have hstep (N : SL(2, ℤ)) (u : A × A) {g : G} (hg : g ∈ autStab G H hGH u.1 u.2) :
      g ∈ autStab G H hGH (sl2zVecAct N u).1 (sl2zVecAct N u).2 := by
    have hsm (k : ℤ) (x : A) :
        (g : orthogonalGroup A) • (k • x) = k • ((g : orthogonalGroup A) • x) :=
      map_zsmul (g : A ≃ₗ[ℤ] A) k x
    rcases (mem_autStab_iff G H hGH u.1 u.2 g).mp hg with ⟨h1, h2⟩
    rw [hSelf] at h1; rw [mem_autStab_iff, hSelf]
    refine ⟨?_, ?_⟩
    · rw [sl2zVecAct_fst, smul_add, hsm, hsm,
        show N 0 0 • ((g : orthogonalGroup A) • u.1) + N 0 1 • ((g : orthogonalGroup A) • u.2) -
          (N 0 0 • u.1 + N 0 1 • u.2) = N 0 0 • ((g : orthogonalGroup A) • u.1 - u.1) +
          N 0 1 • ((g : orthogonalGroup A) • u.2 - u.2) by simp only [smul_sub]; abel]
      exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
    · rw [sl2zVecAct_snd, smul_add, hsm, hsm,
        show N 1 0 • ((g : orthogonalGroup A) • u.1) + N 1 1 • ((g : orthogonalGroup A) • u.2) -
          (N 1 0 • u.1 + N 1 1 • u.2) = N 1 0 • ((g : orthogonalGroup A) • u.1 - u.1) +
          N 1 1 • ((g : orthogonalGroup A) • u.2 - u.2) by simp only [smul_sub]; abel]
      exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
  ext g; refine ⟨fun h ↦ ?_, hstep M v⟩; simpa [← sl2zVecAct_mul] using hstep M⁻¹ (sl2zVecAct M v) h
/-- **Proposition 2.7 (`\label{propsym}`)**: `Mp2Z` action on `vecHAut` for self-dual isotropic
`H`. -/
theorem weilRep_selfDual_isIsotropic_vecHAut {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hIso : A.IsIsotropic H) (hSelf : IsSelfDual A H)
    (G : Subgroup (orthogonalGroup A)) (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (ξ : Mp2Z) (v : A × A) :
    weilRep hA ξ (vecHAut A H G hGH ψ v.1 v.2) =
      expCircle (cocycleQ A (toSL2Z ξ) v) •
        vecHAut A H G hGH ψ (mp2zVecAct ξ v).1 (mp2zVecAct ξ v).2 :=
  weilRep_vecHAut_of_eq hA G hGH hGH ψ (weilRep_selfDual_isIsotropic hA hIso hSelf ξ v)
    (autStab_sl2zVecAct hSelf G hGH (toSL2Z ξ) v)
/-- **Proposition 2.7 (`\label{propsym}`)**: `SL(2, ℤ)` action on `vecHAut` for self-dual
isotropic `H`. -/
theorem weilRepSL2Z_selfDual_isIsotropic_vecHAut {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hIso : A.IsIsotropic H)
    (hSelf : IsSelfDual A H) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H)
    (ψ : G →* ℂˣ) (M : SL(2, ℤ)) (v : A × A) :
    weilRepSL2Z hA (gaussSign_eq_zero_of_isSelfDual_isIsotropic H hIso hSelf).2 M
        (vecHAut A H G hGH ψ v.1 v.2) =
      expCircle (cocycleQ A M v) • vecHAut A H G hGH ψ (sl2zVecAct M v).1 (sl2zVecAct M v).2 := by
  obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M; rw [weilRepSL2Z_toSL2Z]
  exact weilRep_selfDual_isIsotropic_vecHAut hA hIso hSelf G hGH ψ ξ v
/-- **Proposition 2.7 (`\label{propsym}`)**: `Mp2Z` action on `vecHAut` for self-dual
quasi-isotropic `H`. -/
theorem weilRep_selfDual_quasiIsotropic_vecHAut {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hSelf : IsSelfDual A H) {ξ₀ : A}
    (hξ₀ : ξ₀ - xiH hA hSelf.isQuasiIsotropic ∈ H) (G : Subgroup (orthogonalGroup A))
    (hGH : ∀ g : G, ∀ γ ∈ H, (g : orthogonalGroup A) • γ ∈ H) (ψ : G →* ℂˣ) (M : Mp2Z)
    (v : A × A) :
    weilRep hA M (vecHAut A H G hGH ψ v.1 v.2) =
      (qisoChar A M * expCircle (twistQ A ξ₀ M v)) •
        vecHAut A H G hGH ψ (twistAct ξ₀ M v).1 (twistAct ξ₀ M v).2 := by
  refine weilRep_vecHAut_of_eq hA G hGH hGH ψ (weilRep_selfDual_quasiIsotropic hA hSelf hξ₀ M v) ?_
  have hxiH_diff (g : G) :
      (g : orthogonalGroup A) • xiH hA hSelf.isQuasiIsotropic - xiH hA hSelf.isQuasiIsotropic ∈ H :=
    (SetLike.ext_iff.mp ((isSelfDual_def A H).mp hSelf) _).mp (linearizer_aut_sub_mem G hGH
      (fun γ hγ ↦ by rw [one_zsmul, xiH_spec hA hSelf.isQuasiIsotropic γ hγ]) g)
  have hξ₀_diff (g : G) : (g : orthogonalGroup A) • ξ₀ - ξ₀ ∈ H := by
    rw [show (g : orthogonalGroup A) • ξ₀ - ξ₀ = (g : orthogonalGroup A) •
        (ξ₀ - xiH hA hSelf.isQuasiIsotropic) +
        ((g : orthogonalGroup A) • xiH hA hSelf.isQuasiIsotropic - xiH hA hSelf.isQuasiIsotropic) -
        (ξ₀ - xiH hA hSelf.isQuasiIsotropic) by rw [smul_sub]; abel]
    exact H.sub_mem (H.add_mem (hGH g _ hξ₀) (hxiH_diff g)) hξ₀
  rw [← autStab_sl2zVecAct hSelf G hGH (toSL2Z M) v]
  have hact_eq (η₁ η₂ lam₁ lam₂ : A)
      (hη : ∀ g : G, ((g : orthogonalGroup A) • η₁ - η₁) -
        ((g : orthogonalGroup A) • η₂ - η₂) ∈ H)
      (hlam : ∀ g : G, ((g : orthogonalGroup A) • lam₁ - lam₁) -
        ((g : orthogonalGroup A) • lam₂ - lam₂) ∈ H) :
      autStab G H hGH η₁ lam₁ = autStab G H hGH η₂ lam₂ := by
    ext g; simp only [mem_autStab_iff]
    refine and_congr ?_ ?_
    · rw [hSelf]; exact ⟨fun h ↦ by simpa using H.sub_mem h (hη g),
        fun h ↦ by simpa using H.add_mem (hη g) h⟩
    · exact ⟨fun h ↦ by simpa using H.sub_mem h (hlam g),
        fun h ↦ by simpa using H.add_mem (hlam g) h⟩
  rcases gammaOdd_coset_trichotomy M with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
  · rw [twistAct_of_mem _ h0, mp2zVecAct_eq]
  · rw [twistAct_of_mpT_inv_mul_mem _ h1, mp2zVecAct_eq]
    refine hact_eq _ _ _ _ (fun g ↦ ?_) (fun g ↦ by simp)
    simpa [Prod.fst_add, smul_add, add_sub_add_comm] using hξ₀_diff g
  · rw [twistAct_of_mpS_mul_mpT_inv_mul_mem _ h2, mp2zVecAct_eq]
    refine hact_eq _ _ _ _ (fun g ↦ by simp) (fun g ↦ ?_)
    simpa [Prod.snd_add, smul_add, add_sub_add_comm] using hξ₀_diff g
end AutomorphismAveraged

end Papers.arxiv_2106_03247
