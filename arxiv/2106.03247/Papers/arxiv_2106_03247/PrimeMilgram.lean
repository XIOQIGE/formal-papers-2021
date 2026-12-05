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
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Subgroup Decompositions and Generalized Milgram Formula

Section 3, Lemmas 3.1–3.2 and Proposition 3.3 of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations* (`arXiv:2106.03247`): Lemma 3.1 (`\label{actTKH}`), Lemma 3.2
(`\label{Milodd}`), and Proposition 3.3 (`\label{actofS}`).
-/

@[expose] public section
namespace Papers.arxiv_2106_03247
open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups
universe u

private abbrev HPerp (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : AddSubgroup A :=
  A.toFiniteBilinearModule.orthogonalComplement H
private abbrev QPerp (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : Type u :=
  HPerp A H ⧸ H.addSubgroupOf (HPerp A H)
private lemma two_mul_zsmul_zero {G : Type*} [AddCommGroup G] {x : G} (hx : 2 • x = 0) (c : ℤ) :
    (2 * c) • x = 0 := by rw [mul_comm, mul_zsmul, two_zsmul, ← two_nsmul, hx, smul_zero]
private lemma two_nsmul_q_qiso {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {γ : A} (hγ : γ ∈ H) : 2 • A.quadratic γ = 0 := by
  rw [← QuadraticMap.polar_self, A.polar_eq_pairing]
  exact A.toFiniteBilinearModule.isIsotropic_def.mp ((isQuasiIsotropic_def A H).mp hH) γ hγ γ hγ
private lemma card_q_nsmul_mem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A} {γ : A}
    (hγ : γ ∈ HPerp A H) : Nat.card (QPerp A H) • γ ∈ H := by
  have hq : (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
      (Nat.card (QPerp A H) • (⟨γ, hγ⟩ : HPerp A H)) = 0 := by rw [map_nsmul, card_nsmul_eq_zero']
  rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    at hq
lemma sub_mem_of_leftRel {A : FiniteQuadraticModule.{u}} {H K : AddSubgroup A} {σ₁ σ₂ : K}
    (h : (QuotientAddGroup.leftRel (H.addSubgroupOf K)) σ₁ σ₂) : (σ₁ : A) - σ₂ ∈ H := by
  have h1 := H.neg_mem (AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.leftRel_apply).mp h))
  rwa [AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add, neg_neg, ← sub_eq_add_neg] at h1
private lemma card_quot_mul_card {A : FiniteQuadraticModule.{u}} {H K : AddSubgroup A}
    (hHK : H ≤ K) : Nat.card (K ⧸ H.addSubgroupOf K) * Nat.card H = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hHK).toEquiv, mul_comm]
  exact (H.addSubgroupOf K).card_mul_index
private lemma b_perp {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A} {σ γ : A}
    (hσ : σ ∈ HPerp A H) (hγ : γ ∈ H) : A.toFiniteBilinearModule.pairing σ γ = 0 :=
  (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H σ).mp hσ γ hγ
lemma exp_shift_of_mod_H {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {l : ℤ} {ξ : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ)
    {σ₁ σ₂ : A.toFiniteBilinearModule.orthogonalComplement H} (hσ : (σ₁ : A) - σ₂ ∈ H) :
    l • A.quadratic (σ₁ : A) - A.toFiniteBilinearModule.pairing (σ₁ : A) ξ =
      l • A.quadratic (σ₂ : A) - A.toFiniteBilinearModule.pairing (σ₂ : A) ξ := by
  rw [(add_sub_cancel (σ₂ : A) (σ₁ : A)).symm, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
    b_perp σ₂.2 hσ, add_zero, smul_add, hξ _ hσ, A.toFiniteBilinearModule.pairing_add_left]
  abel

section SubgroupDecomposition
variable {A : FiniteQuadraticModule.{u}}
/-- Each summand in Lemma 3.1 depends only on the coset of `τ ∈ K` modulo `H`. -/
theorem vecH_sup_summand_eq_of_sub_mem {H K : AddSubgroup A} (η lam : A) {τ₁ τ₂ : K}
    (hτ : (τ₁ : A) - τ₂ ∈ H) :
    expCircle (A.toFiniteBilinearModule.pairing (τ₁ : A) η) • vecH A H η (lam + (τ₁ : A)) =
      expCircle (A.toFiniteBilinearModule.pairing (τ₂ : A) η) • vecH A H η (lam + (τ₂ : A)) := by
  rw [show lam + (τ₁ : A) = (lam + (τ₂ : A)) + ((τ₁ : A) - τ₂) by abel,
    vecH_add_mem η (lam + (τ₂ : A)) hτ, smul_smul, ← AddChar.map_add_eq_mul]; congr 2
  rw [A.toFiniteBilinearModule.pairing_comm ((τ₁ : A) - τ₂), map_sub,
    A.toFiniteBilinearModule.pairing_comm η, A.toFiniteBilinearModule.pairing_comm η]
  abel
private noncomputable def subgroupCosetProdEquiv {G : Type*} [AddCommGroup G] {H K : AddSubgroup G}
    (hHK : H ≤ K) (sKH : (K ⧸ H.addSubgroupOf K) → K)
    (hsKH : ∀ q, QuotientAddGroup.mk (sKH q) = q) : (K ⧸ H.addSubgroupOf K) × H ≃ K where
  toFun p := sKH p.1 + ⟨p.2.1, hHK p.2.2⟩
  invFun k := (QuotientAddGroup.mk k, ⟨(k - sKH (QuotientAddGroup.mk k) : K), by
    rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_iff_sub_mem, hsKH]⟩)
  left_inv p := by
    have h0 : (QuotientAddGroup.mk ⟨p.2.1, hHK p.2.2⟩ : K ⧸ H.addSubgroupOf K) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr p.2.2
    ext <;> simp [QuotientAddGroup.mk_add, hsKH p.1, h0]
  right_inv k := Subtype.ext (add_sub_cancel _ _)
/-- Lemma 3.1 (`\label{actTKH}`), first part: decomposition of `vecH A K η lam` for `H ≤ K`. -/
theorem vecH_sup_decomposition {H K : AddSubgroup A} (hHK : H ≤ K)
    (sKH : (K ⧸ H.addSubgroupOf K) → K) (hsKH : ∀ q, QuotientAddGroup.mk (sKH q) = q) (η lam : A) :
    vecH A K η lam = (√(Nat.card (K ⧸ H.addSubgroupOf K)) : ℂ)⁻¹ •
      ∑ᶠ q : K ⧸ H.addSubgroupOf K,
        expCircle (A.toFiniteBilinearModule.pairing (sKH q : A) η) •
          vecH A H η (lam + (sKH q : A)) := by
  cases nonempty_fintype K; cases nonempty_fintype H; cases nonempty_fintype (K ⧸ H.addSubgroupOf K)
  rw [vecH_eq_sum, finsum_eq_sum_of_fintype]; simp_rw [vecH_eq_sum, smul_comm (expCircle _) _]
  rw [← Finset.smul_sum, smul_smul, ← card_quot_mul_card hHK, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul, mul_inv, mul_comm _ (√(Nat.card H) : ℂ)⁻¹]
  congr 1; simp_rw [Finset.smul_sum, smul_smul]; rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (subgroupCosetProdEquiv hHK sKH hsKH) _ _ fun _ ↦ ?_).symm
  rw [← AddChar.map_add_eq_mul, ← A.toFiniteBilinearModule.pairing_add_left, add_assoc]; rfl
/-- Second summand in Lemma 3.1 is independent of coset representatives modulo `H`. -/
theorem weilRep_mpT_zpow_vecH_sup_summand_eq_of_sub_mem {H K : AddSubgroup A} (η lam : A) {l : ℤ}
    (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0)
    {ξ : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ)
    {τ₁ τ₂ : K} (hτ : (τ₁ : A) - τ₂ ∈ H) :
    expCircle (A.toFiniteBilinearModule.pairing (τ₁ : A) (η + l • lam) +
        l • A.quadratic (τ₁ : A)) • vecH A H (η + l • lam + l • (τ₁ : A) + ξ) (lam + (τ₁ : A)) =
      expCircle (A.toFiniteBilinearModule.pairing (τ₂ : A) (η + l • lam) +
        l • A.quadratic (τ₂ : A)) •
        vecH A H (η + l • lam + l • (τ₂ : A) + ξ) (lam + (τ₂ : A)) := by
  set δ : A := (τ₁ : A) - τ₂; have hτ₁ : (τ₁ : A) = (τ₂ : A) + δ := (add_sub_cancel _ _).symm
  rw [vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := η + l • lam + l • (τ₁ : A) + ξ)
      (η₂ := η + l • lam + l • (τ₂ : A) + ξ) (lam := lam + (τ₁ : A)) (by
        rw [show η + l • lam + l • (τ₁ : A) + ξ - (η + l • lam + l • (τ₂ : A) + ξ) = l • δ by
          rw [hτ₁, smul_add]; abel, A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
        intro γ hγ; rw [A.toFiniteBilinearModule.pairing_comm, map_zsmul]; exact hl γ hγ δ hτ),
    show lam + (τ₁ : A) = (lam + (τ₂ : A)) + δ by rw [hτ₁]; abel, vecH_add_mem _ _ hτ, smul_smul,
    ← AddChar.map_add_eq_mul]; congr 2
  rw [hτ₁, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add, smul_add, hξ δ hτ]
  simp only [A.toFiniteBilinearModule.pairing_add_left, A.toFiniteBilinearModule.pairing_add_right,
    map_zsmul]
  rw [A.toFiniteBilinearModule.pairing_comm (τ₂ : A) δ]; abel
/-- Lemma 3.1 (`\label{actTKH}`), second part using any `l`-linearizing vector `ξ` for `H`. -/
theorem weilRep_mpT_zpow_vecH_sup_of_xi (hA : A.IsNondegenerate) {H K : AddSubgroup A} (hHK : H ≤ K)
    (sKH : (K ⧸ H.addSubgroupOf K) → K) (hsKH : ∀ q, QuotientAddGroup.mk (sKH q) = q)
    (η lam : A) (l : ℤ) {ξ : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ) :
    weilRep hA (mpT ^ l) (vecH A K η lam) =
      ((√(Nat.card (K ⧸ H.addSubgroupOf K)) : ℂ)⁻¹ * expCircle (l • A.quadratic lam)) •
        ∑ᶠ q : K ⧸ H.addSubgroupOf K,
          expCircle (A.toFiniteBilinearModule.pairing (sKH q : A) (η + l • lam) +
              l • A.quadratic (sKH q : A)) •
            vecH A H (η + l • lam + l • (sKH q : A) + ξ) (lam + (sKH q : A)) := by
  cases nonempty_fintype (K ⧸ H.addSubgroupOf K)
  rw [vecH_sup_decomposition hHK sKH hsKH, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_smul, map_sum, Finset.smul_sum, mul_smul, ← Finset.smul_sum]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, weilRep_mpT_zpow_vecH_of_xi hA H η (lam + (sKH q : A)) hξ, smul_smul, smul_smul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 2
  · rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add, smul_add,
      A.toFiniteBilinearModule.pairing_add_right, map_zsmul,
      A.toFiniteBilinearModule.pairing_comm lam (sKH q : A)]; abel
  · rw [smul_add]; abel
/-- Lemma 3.1 (`\label{actTKH}`), second part with `xiLH hA hl`. -/
theorem weilRep_mpT_zpow_vecH_sup (hA : A.IsNondegenerate) {H K : AddSubgroup A} (hHK : H ≤ K)
    (sKH : (K ⧸ H.addSubgroupOf K) → K) (hsKH : ∀ q, QuotientAddGroup.mk (sKH q) = q)
    (η lam : A) {l : ℤ} (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0) :
    weilRep hA (mpT ^ l) (vecH A K η lam) =
      ((√(Nat.card (K ⧸ H.addSubgroupOf K)) : ℂ)⁻¹ * expCircle (l • A.quadratic lam)) •
        ∑ᶠ q : K ⧸ H.addSubgroupOf K,
          expCircle (A.toFiniteBilinearModule.pairing (sKH q : A) (η + l • lam) +
              l • A.quadratic (sKH q : A)) •
            vecH A H (η + l • lam + l • (sKH q : A) + xiLH hA hl) (lam + (sKH q : A)) :=
  weilRep_mpT_zpow_vecH_sup_of_xi hA hHK sKH hsKH η lam l (xiLH_spec hA hl)
/-- Lemma 3.1 (`\label{actTKH}`), `K ≤ H⊥` specialization omitting `l • τ` from first index. -/
theorem weilRep_mpT_zpow_vecH_sup_of_le_orthogonalComplement (hA : A.IsNondegenerate)
    {H K : AddSubgroup A} (hHK : H ≤ K) (hKHp : K ≤ A.toFiniteBilinearModule.orthogonalComplement H)
    (sKH : (K ⧸ H.addSubgroupOf K) → K) (hsKH : ∀ q, QuotientAddGroup.mk (sKH q) = q)
    (η lam : A) (l : ℤ) {ξ : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ) :
    weilRep hA (mpT ^ l) (vecH A K η lam) =
      ((√(Nat.card (K ⧸ H.addSubgroupOf K)) : ℂ)⁻¹ * expCircle (l • A.quadratic lam)) •
        ∑ᶠ q : K ⧸ H.addSubgroupOf K,
          expCircle (A.toFiniteBilinearModule.pairing (sKH q : A) (η + l • lam) +
              l • A.quadratic (sKH q : A)) •
            vecH A H (η + l • lam + ξ) (lam + (sKH q : A)) := by
  cases nonempty_fintype (K ⧸ H.addSubgroupOf K)
  rw [weilRep_mpT_zpow_vecH_sup_of_xi hA hHK sKH hsKH η lam l hξ,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun q _ ↦ congrArg _
    (vecH_eq_of_sub_mem_orthogonalComplement (by
      rw [show η + l • lam + l • (sKH q : A) + ξ - (η + l • lam + ξ) = l • (sKH q : A) by abel]
      exact (HPerp A H).zsmul_mem (hKHp (sKH q).2) l)))
end SubgroupDecomposition

section MilgramQuasiIsotropic
variable {A : FiniteQuadraticModule.{u}}
/-- Copy of `H` inside `(A.restrict H⊥).twist l` for even `l`. -/
def subgroupInTwistOrthogonal (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (l : ℤ) :
    AddSubgroup ((A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).twist l) where
  carrier := {x : A.toFiniteBilinearModule.orthogonalComplement H | (x : A) ∈ H}
  zero_mem' := H.zero_mem; add_mem' hx hy := H.add_mem hx hy; neg_mem' hx := H.neg_mem hx
/-- For quasi-isotropic `H` and even `l`, `H` lies in the quadratic radical on `H⊥(l)`. -/
theorem subgroupInTwistOrthogonal_le_quadraticRadical {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ} (hl : Even l) :
    (subgroupInTwistOrthogonal A H l).toIntSubmodule ≤
      ((A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).twist l).quadratic.radical :=
  fun x hx ↦ by
  let x' : HPerp A H := x; have hxH : x'.1 ∈ H := hx; obtain ⟨m, rfl⟩ := hl
  refine ⟨by change (m + m) • A.quadratic x'.1 = 0; rw [← two_mul]
             exact two_mul_zsmul_zero (two_nsmul_q_qiso hH hxH) m, ?_⟩
  ext y; let y' : HPerp A H := y
  rw [QuadraticMap.polarBilin_apply_apply, ((A.restrict _).twist (m + m)).polar_eq_pairing]
  change (m + m) • A.toFiniteBilinearModule.pairing x'.1 y'.1 = 0
  rw [A.toFiniteBilinearModule.pairing_comm, b_perp y'.2 hxH, smul_zero]
/-- The nondegenerate finite quadratic module `A₀(l)` from Lemma 3.2 (`\label{Milodd}`). -/
noncomputable def quasiIsotropicScaling {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) (l : ℤ) :
    FiniteQuadraticModule.{u} :=
  @dite FiniteQuadraticModule.{u} (A.IsIsotropic H ∨ Odd l) (Classical.propDecidable _)
    (fun _ ↦ (A.orthogonalQuotient (isotropicPart hH) (isIsotropic_isotropicPart hH)).twist l)
    (fun h ↦ ((A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).twist
      l).quotientOfLeQuadraticRadical (subgroupInTwistOrthogonal A H l)
      (subgroupInTwistOrthogonal_le_quadraticRadical hH (Int.not_odd_iff_even.mp (h ∘ Or.inr))))
private lemma card_quot_isoPart_not_iso (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (hnot : ¬ A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient (isotropicPart hH) (isIsotropic_isotropicPart hH)) =
      4 * Nat.card (QPerp A H) := by
  have h1 := IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA (isIsotropic_isotropicPart hH)
  have h2 := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA H
  rw [← card_quot_mul_card ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH),
    index_isotropicPart_of_not_isIsotropic hH hnot] at h2
  apply Nat.mul_right_cancel (pow_pos (Nat.card_pos (α := isotropicPart hH)) 2); rw [h1, ← h2]; ring
private lemma isCoprime_odd_two_mul {l : ℤ} {m : ℕ} (hl : Odd l) (hm : IsCoprime l (m : ℤ)) :
    IsCoprime l ((2 * m : ℕ) : ℤ) := by
  obtain ⟨t, rfl⟩ := hl; rw [Nat.cast_mul, Nat.cast_ofNat]
  exact IsCoprime.mul_right ⟨1, -t, by ring⟩ hm
/-- `quasiIsotropicScaling hH l` is nondegenerate whenever `l` is coprime to `|H⊥ / H|`. -/
theorem isNondegenerate_quasiIsotropicScaling (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (A.toFiniteBilinearModule.orthogonalComplement H ⧸
      H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)) : ℤ)) :
    (quasiIsotropicScaling hH l).IsNondegenerate := by
  classical
  dsimp only [quasiIsotropicScaling]; split_ifs with h
  · refine (hA.isNondegenerate_orthogonalQuotient _
        (isIsotropic_isotropicPart hH)).isNondegenerate_twist_of_isCoprime ?_
    by_cases hiso : A.IsIsotropic H
    · rwa [Nat.card_congr (A.orthogonalQuotientCongr (isIsotropic_isotropicPart hH) hiso
        (isotropicPart_eq_self_of_isIsotropic hH hiso)).toEquiv,
        Nat.card_congr (A.orthogonalQuotientUnderlyingEquiv H hiso).toEquiv,
        A.toFiniteBilinearModule.card_orthogonalQuotient H, AddSubgroup.index_eq_card]
    · rw [card_quot_isoPart_not_iso hA hH hiso, show 4 * _ = 2 * (2 * _) by ring]
      exact isCoprime_odd_two_mul (h.resolve_left hiso)
        (isCoprime_odd_two_mul (h.resolve_left hiso) hl)
  · rw [isNondegenerate_quotientOfLeQuadraticRadical_iff]; intro x hx
    rw [FiniteBilinearModule.mem_radical_iff] at hx; let x' : HPerp A H := x
    have hlx : l • x' ∈ (A.toFiniteBilinearModule.restrict (HPerp A H)).radical := by
      rw [FiniteBilinearModule.mem_radical_iff]; intro y; let y' : HPerp A H := y
      change A.toFiniteBilinearModule.pairing (l • x'.1) y'.1 = 0
      rw [A.toFiniteBilinearModule.pairing_comm, map_zsmul, A.toFiniteBilinearModule.pairing_comm]
      exact hx y
    rw [A.toFiniteBilinearModule.radical_restrict_orthogonalComplement, hA.radical_eq_bot,
      sup_bot_eq, AddSubgroup.mem_addSubgroupOf] at hlx
    have hq0 : l • (QuotientAddGroup.mk x' : QPerp A H) = 0 := by
      rwa [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    obtain ⟨a, b, hab⟩ := hl
    exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp <| by
      rw [← one_smul ℤ (QuotientAddGroup.mk x'), ← hab, add_zsmul, mul_zsmul, mul_zsmul,
        natCast_zsmul, hq0, card_nsmul_eq_zero', smul_zero, smul_zero, add_zero])
/-- Congruence condition on `k : ℤ` from Lemma 3.2 (`\label{Milodd}`). -/
def IsMilgramInverse (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (l : ℤ) (ξ_l : A)
    (k : ℤ) : Prop :=
  @ite Prop (A.IsIsotropic H ∨ Odd l) (Classical.propDecidable _)
    ((∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
        (k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l = 0) ∧
      (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
        (k * l - 1) • A.quadratic γ = 0) ∧ (k * l - 1) • A.quadratic ξ_l = 0)
    (Even k ∧ ∃ j : ℕ,
      (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
          (2 ^ j : ℤ) • ((k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l) = 0) ∧
        (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement H,
          (2 ^ j : ℤ) • ((k * l - 1) • A.quadratic γ) = 0) ∧
        (2 ^ j : ℤ) • ((k * l - 1) • A.quadratic ξ_l) = 0)
private lemma odd_zsmul_eq_self {G : Type*} [AddCommGroup G] {l : ℤ} (hl : Odd l)
    {x : G} (hx : 2 • x = 0) : l • x = x := by
  obtain ⟨t, rfl⟩ := hl; rw [add_zsmul, one_zsmul, two_mul_zsmul_zero hx t, zero_add]
private lemma mem_perp_isoPart {H : AddSubgroup A} {l : ℤ} {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    (hH : IsQuasiIsotropic A H) : ξ_l ∈ HPerp A (isotropicPart hH) :=
  (A.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mpr fun γ hγ ↦ by
    rw [A.toFiniteBilinearModule.pairing_comm, ← hξ γ hγ.1, hγ.2, smul_zero]
private lemma not_isIsotropic_witness {H : AddSubgroup A} (hnot : ¬ A.IsIsotropic H) :
    ∃ γ ∈ H, A.quadratic γ ≠ 0 := by
  by_contra h; push Not at h; exact hnot (A.isIsotropic_def.mpr h)
private lemma mem_perp_of_even_or_iso {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ}
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    (hcase : A.IsIsotropic H ∨ Even l) : ξ_l ∈ HPerp A H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, ← hξ γ hγ]
  rcases hcase with hiso | ⟨t, rfl⟩; · rw [A.isIsotropic_def.mp hiso γ hγ, smul_zero]
  · rw [← two_mul]; exact two_mul_zsmul_zero (two_nsmul_q_qiso hH hγ) t
private lemma odd_quot_of_even_coprime {H : AddSubgroup A} {l : ℤ} (hl_even : Even l)
    (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ)) : Odd (Nat.card (QPerp A H)) := by
  by_contra hnot; obtain ⟨a, b, hab⟩ := hl; obtain ⟨t, rfl⟩ := hl_even
  obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hnot
  exact (by decide : ¬ Even (1 : ℤ))
    (hab ▸ Even.add ⟨a * t, by ring⟩ ⟨b * s, by rw [hs]; push_cast; ring⟩)
private lemma pair_card_q_zero {H : AddSubgroup A} {z : A} (hz : z ∈ HPerp A H)
    {γ : A} (hγ : γ ∈ HPerp A H) :
    Nat.card (QPerp A H) • A.toFiniteBilinearModule.pairing γ z = 0 := by
  rw [← A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm]
  exact b_perp hz (card_q_nsmul_mem hγ)
private lemma two_mul_sq_q {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {γ : A}
    (hγ : γ ∈ HPerp A H) : (2 * Nat.card (QPerp A H) ^ 2) • A.quadratic γ = 0 := by
  have hq := two_nsmul_q_qiso hH (card_q_nsmul_mem hγ)
  have hm := A.quadratic_zsmul_add_zsmul γ 0 (Nat.card (QPerp A H) : ℤ) 0
  simp only [zero_zsmul, add_zero, A.quadratic.map_zero, smul_zero, mul_zero] at hm
  rwa [← Nat.cast_smul_eq_nsmul ℤ (Nat.card (QPerp A H)) γ, hm, ← Nat.cast_mul, ← pow_two,
    Nat.cast_smul_eq_nsmul ℤ (Nat.card (QPerp A H) ^ 2), ← mul_nsmul, mul_comm] at hq
private lemma milgram_kl_cancel {G : Type*} [AddCommGroup G] {k l : ℤ} {x : G}
    (hx : (k * l - 1) • x = 0) : l • (k • x) = x := by
  have h : (k * l) • x - x = 0 := by
    rwa [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul, ← sub_eq_add_neg] at hx
  rw [← mul_zsmul, mul_comm l k]; exact sub_eq_zero.mp h
private lemma mk_milgramInverse_ann {H : AddSubgroup A} {l : ℤ} {ξ_l : A}
    (hc : A.IsIsotropic H ∨ Odd l) {N : ℕ} (hcop : IsCoprime l (N : ℤ))
    (hp : ∀ γ ∈ HPerp A H, N • A.toFiniteBilinearModule.pairing γ ξ_l = 0)
    (hq : ∀ γ ∈ HPerp A H, N • A.quadratic γ = 0) (hqξ : N • A.quadratic ξ_l = 0) :
    ∃ k : ℤ, IsMilgramInverse A H l ξ_l k := by
  obtain ⟨a, b, hab⟩ := hcop; refine ⟨a, ?_⟩; rw [IsMilgramInverse, ite_eq_left hc]
  have hkl : a * l - 1 = -(b * N) := by linarith
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_, ?_⟩
  · rw [hkl, neg_zsmul, mul_zsmul, natCast_zsmul, hp γ hγ, smul_zero, neg_zero]
  · rw [hkl, neg_zsmul, mul_zsmul, natCast_zsmul, hq γ hγ, smul_zero, neg_zero]
  · rw [hkl, neg_zsmul, mul_zsmul, natCast_zsmul, hqξ, smul_zero, neg_zero]
/-- Existence of a Milgram inverse `k : ℤ` satisfying `IsMilgramInverse A H l ξ_l k`. -/
theorem exists_milgramInverse (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (A.toFiniteBilinearModule.orthogonalComplement H ⧸
      H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)) : ℤ))
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l) :
    ∃ k : ℤ, IsMilgramInverse A H l ξ_l k := by
  set m := Nat.card (QPerp A H)
  by_cases hiso : A.IsIsotropic H
  · have hξp := mem_perp_of_even_or_iso hH hξ (Or.inl hiso)
    have hodd_or : Odd l ∨ Odd m :=
      or_iff_not_imp_left.mpr fun hn ↦ odd_quot_of_even_coprime (Int.not_odd_iff_even.mp hn) hl
    by_cases hm_odd : Odd m
    · have hq : ∀ γ ∈ HPerp A H, m • A.quadratic γ = 0 := fun γ hγ ↦ by
        have h := (A.orthogonalQuotient H hiso).nsmul_quadratic_of_odd hm_odd
          (A.orthogonalQuotientMk H hiso ⟨γ, hγ⟩) (by
            rw [← map_nsmul, A.orthogonalQuotientMk_eq_zero_iff]; exact card_q_nsmul_mem hγ)
        simpa only [A.orthogonalQuotient_quadratic_mk] using h
      exact mk_milgramInverse_ann (Or.inl hiso) hl (fun _ ↦ pair_card_q_zero hξp) hq (hq _ hξp)
    · have hq : ∀ γ ∈ HPerp A H, (2 * m) • A.quadratic γ = 0 := fun γ hγ ↦ by
        have h := (A.orthogonalQuotient H hiso).two_mul_natCard_nsmul_quadratic
          (A.orthogonalQuotientMk H hiso ⟨γ, hγ⟩)
        rwa [Nat.card_congr (A.orthogonalQuotientUnderlyingEquiv H hiso).toEquiv,
          A.toFiniteBilinearModule.card_orthogonalQuotient H, AddSubgroup.index_eq_card,
          A.orthogonalQuotient_quadratic_mk] at h
      exact mk_milgramInverse_ann (Or.inl hiso)
        (isCoprime_odd_two_mul (hodd_or.resolve_right hm_odd) hl)
        (fun _ hγ ↦ by rw [mul_comm 2 m, mul_nsmul, pair_card_q_zero hξp hγ, smul_zero]) hq
        (hq _ hξp)
  · by_cases hodd : Odd l
    · have hξp := mem_perp_isoPart hξ hH; let hH0 := isIsotropic_isotropicPart hH
      let A₀ := A.orthogonalQuotient _ hH0
      have hcop : IsCoprime l ((2 * Nat.card A₀ : ℕ) : ℤ) := by
        rw [card_quot_isoPart_not_iso hA hH hiso, show 2 * (4 * m) = 2 * (2 * (2 * m)) by ring]
        iterate 3 apply isCoprime_odd_two_mul hodd
        exact hl
      have hq0 : ∀ γ ∈ HPerp A (isotropicPart hH), (2 * Nat.card A₀) • A.quadratic γ = 0 :=
        fun γ hγ ↦ by
          have h := A₀.two_mul_natCard_nsmul_quadratic (A.orthogonalQuotientMk _ hH0 ⟨γ, hγ⟩)
          rwa [show A₀.quadratic (A.orthogonalQuotientMk (isotropicPart hH) hH0 ⟨γ, hγ⟩) =
            A.quadratic γ from A.orthogonalQuotient_quadratic_mk _ hH0 ⟨γ, hγ⟩] at h
      have hp0 : ∀ γ ∈ HPerp A (isotropicPart hH),
          (2 * Nat.card A₀) • A.toFiniteBilinearModule.pairing γ ξ_l = 0 := fun γ hγ ↦ by
        rw [mul_comm 2 _, mul_nsmul, ← A.orthogonalQuotient_pairing_mk _ hH0 ⟨γ, hγ⟩ ⟨ξ_l, hξp⟩,
          ← map_nsmul, card_nsmul_eq_zero', map_zero, smul_zero]
      have hle := A.toFiniteBilinearModule.orthogonalComplement_anti (isotropicPart_le hH)
      exact mk_milgramInverse_ann (Or.inr hodd) hcop (fun _ hγ ↦ hp0 _ (hle hγ))
        (fun _ hγ ↦ hq0 _ (hle hγ)) (hq0 ξ_l hξp)
    · have hl_even := Int.not_odd_iff_even.mp hodd
      have hm_odd := odd_quot_of_even_coprime hl_even hl
      have hξp := mem_perp_of_even_or_iso hH hξ (Or.inr hl_even)
      obtain ⟨a, b, hab⟩ : IsCoprime l ((m ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow]; exact hl.pow_right (n := 2)
      let k : ℤ := if Even a then a else a + (m ^ 2 : ℕ)
      have hk_even : Even k := by
        dsimp only [k]; split_ifs with ha; · exact ha
        · exact (Int.not_even_iff_odd.mp ha).add_odd (by exact_mod_cast hm_odd.pow (n := 2))
      obtain ⟨c, hc⟩ : ((m ^ 2 : ℕ) : ℤ) ∣ k * l - 1 := by
        dsimp only [k]; split_ifs with ha
        · exact ⟨-b, by push_cast at hab ⊢; linear_combination hab⟩
        · exact ⟨-b + l, by push_cast at hab ⊢; linear_combination hab⟩
      refine ⟨k, ?_⟩; rw [IsMilgramInverse, ite_eq_right (not_or.mpr ⟨hiso, hodd⟩)]
      refine ⟨hk_even, 1, ?_⟩; simp only [pow_one]
      have h2m2 : ∀ {γ : A}, γ ∈ HPerp A H → (2 : ℤ) • (((m ^ 2 : ℕ) : ℤ) • A.quadratic γ) = 0 :=
        fun hγ ↦ by rw [← mul_zsmul, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
          Nat.cast_smul_eq_nsmul]; exact two_mul_sq_q hH hγ
      exact ⟨fun γ hγ ↦ by rw [hc, ← mul_zsmul, show (2 : ℤ) * (↑(m ^ 2) * c) = (2 * c * ↑m) * ↑m
          by push_cast; ring, mul_zsmul, natCast_zsmul, pair_card_q_zero hξp hγ, smul_zero],
        fun γ hγ ↦ by rw [hc, ← mul_zsmul, show (2 : ℤ) * (↑(m ^ 2) * c) = c * (2 * ↑(m ^ 2))
          by ring, mul_zsmul, mul_zsmul, h2m2 hγ, smul_zero],
        by rw [hc, ← mul_zsmul, show (2 : ℤ) * (↑(m ^ 2) * c) = c * (2 * ↑(m ^ 2)) by ring,
          mul_zsmul, mul_zsmul, h2m2 hξp, smul_zero]⟩
private lemma isMilgramInverse_odd_k {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    (hnot : ¬ A.IsIsotropic H) {l : ℤ} (hodd : Odd l) {ξ_l : A} {k : ℤ}
    (hk : IsMilgramInverse A H l ξ_l k) : Odd k := by
  rw [IsMilgramInverse, ite_eq_left (Or.inr hodd)] at hk
  obtain ⟨γ, hγH, hqγ⟩ := not_isIsotropic_witness hnot
  by_contra hk_not; obtain ⟨t, rfl⟩ := Int.not_odd_iff_even.mp hk_not
  have h1 : (1 : ℤ) • A.quadratic γ =
      (2 * (t * l)) • A.quadratic γ - ((t + t) * l - 1) • A.quadratic γ := by module
  rw [hk.2.1 γ ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hγH), sub_zero, one_zsmul,
    two_mul_zsmul_zero (two_nsmul_q_qiso hH hγH)] at h1; exact hqγ h1
private lemma isMilgramInverse_annihilates {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ))
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) :
    (∀ γ ∈ HPerp A H, (k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l = 0) ∧
      (∀ γ ∈ HPerp A H, (k * (k * l - 1)) • A.quadratic γ = 0) ∧
      (k * (k * l - 1)) • A.quadratic ξ_l = 0 ∧
      (∀ σ ∈ HPerp A H, ∀ ρ ∈ HPerp A H,
        (k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ = 0) := by
  set m := Nat.card (QPerp A H)
  by_cases hcase : A.IsIsotropic H ∨ Odd l
  · rw [IsMilgramInverse, ite_eq_left hcase] at hk
    refine ⟨hk.1, fun γ hγ ↦ by rw [mul_zsmul, hk.2.1 γ hγ, smul_zero],
      by rw [mul_zsmul, hk.2.2, smul_zero], fun σ hσ ρ hρ ↦ ?_⟩
    rw [← A.polar_eq_pairing, QuadraticMap.polar, smul_sub, smul_sub,
      hk.2.1 _ ((HPerp A H).add_mem hσ hρ), hk.2.1 σ hσ, hk.2.1 ρ hρ, sub_zero, sub_zero]
  · rw [IsMilgramInverse, ite_eq_right hcase] at hk; obtain ⟨⟨t, rfl⟩, j, hp, hq, hqξ⟩ := hk
    have hm_odd := odd_quot_of_even_coprime (Int.not_odd_iff_even.mp (hcase ∘ Or.inr)) hl
    have hξp := mem_perp_of_even_or_iso hH hξ (Or.inr (Int.not_odd_iff_even.mp (hcase ∘ Or.inr)))
    have kill_odd : ∀ x : AddCircle (1 : ℚ), (2 ^ j : ℤ) • x = 0 → m • x = 0 → x = 0 :=
      fun x h2 hms ↦ (nsmul_eq_zero_iff_of_coprime
        (Nat.Coprime.pow_left j hm_odd.coprime_two_left)).mp
          ⟨by simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using h2, hms⟩
    have hkq : ∀ γ ∈ HPerp A H, (2 ^ j : ℤ) • (((t + t) * l - 1) • A.quadratic γ) = 0 →
        ((t + t) * ((t + t) * l - 1)) • A.quadratic γ = 0 := fun γ hγ h2jq ↦ by
      have hm2 : (m ^ 2) • (2 • (((t + t) * l - 1) • A.quadratic γ)) = 0 := by
        rw [smul_comm (m ^ 2) 2, ← mul_nsmul, mul_comm (m ^ 2) 2, smul_comm (2 * m ^ 2),
          two_mul_sq_q hH hγ, smul_zero]
      have h2j : (2 ^ j) • (2 • (((t + t) * l - 1) • A.quadratic γ)) = 0 := by
        rw [smul_comm (2 ^ j) 2, ← Nat.cast_smul_eq_nsmul ℤ (2 ^ j), Nat.cast_pow, Nat.cast_ofNat,
          h2jq, smul_zero]
      rw [show (t + t) * ((t + t) * l - 1) = (2 * t) * ((t + t) * l - 1) by ring, mul_zsmul]
      exact two_mul_zsmul_zero ((nsmul_eq_zero_iff_of_coprime
        (Nat.Coprime.pow j 2 hm_odd.coprime_two_left)).mp ⟨h2j, hm2⟩) t
    refine ⟨fun γ hγ ↦ kill_odd _ (hp γ hγ)
        (by rw [smul_comm, pair_card_q_zero hξp hγ, smul_zero]),
      fun γ hγ ↦ hkq γ hγ (hq γ hγ), hkq ξ_l hξp hqξ, fun σ hσ ρ hρ ↦ kill_odd _ ?_
        (by rw [smul_comm, pair_card_q_zero hρ hσ, smul_zero])⟩
    rw [← A.polar_eq_pairing, QuadraticMap.polar, smul_sub, smul_sub, smul_sub, smul_sub,
      hq _ ((HPerp A H).add_mem hσ hρ), hq σ hσ, hq ρ hρ, sub_zero, sub_zero]
/-- Well-defined Milgram summand on `H⊥ / H` in Lemma 3.2. -/
noncomputable def milgramQuotientTerm {H : AddSubgroup A} (l : ℤ) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    (q : A.toFiniteBilinearModule.orthogonalComplement H ⧸
      H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)) : ℂ :=
  Quotient.liftOn' q
    (fun σ ↦ expCircle (l • A.quadratic (σ : A) - A.toFiniteBilinearModule.pairing (σ : A) ξ_l))
    fun _ _ hrel ↦ congrArg expCircle (exp_shift_of_mod_H hξ (sub_mem_of_leftRel hrel))
@[simp] theorem milgramQuotientTerm_mk {H : AddSubgroup A} (l : ℤ) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    (σ : A.toFiniteBilinearModule.orthogonalComplement H) :
    milgramQuotientTerm l hξ (QuotientAddGroup.mk σ) =
      expCircle (l • A.quadratic (σ : A) - A.toFiniteBilinearModule.pairing (σ : A) ξ_l) := rfl
private lemma exp_shift_quadratic {k l : ℤ} (σ ρ ξ_l : A)
    (hp : (k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ = 0)
    (hkq : (k * (k * l - 1)) • A.quadratic ρ = 0) :
    l • A.quadratic (σ + k • ρ) - A.toFiniteBilinearModule.pairing (σ + k • ρ) (ξ_l + ρ) =
      (l • A.quadratic σ - A.toFiniteBilinearModule.pairing σ ξ_l) -
        k • A.quadratic ρ - k • A.toFiniteBilinearModule.pairing ρ ξ_l := by
  have hq := A.quadratic_zsmul_add_zsmul σ ρ 1 k; simp only [one_zsmul, one_mul] at hq
  have hc2 : l • ((k * k) • A.quadratic ρ) = k • (2 • A.quadratic ρ) - k • A.quadratic ρ := by
    have h : l • ((k * k) • A.quadratic ρ) - k • (2 • A.quadratic ρ) = -(k • A.quadratic ρ) := by
      rw [two_nsmul, ← two_zsmul, ← mul_zsmul, ← mul_zsmul, sub_eq_add_neg, ← neg_zsmul,
        ← add_zsmul, show l * (k * k) + -(k * 2) = k * (k * l - 1) + -k by ring, add_zsmul, hkq,
        zero_add, neg_zsmul]
    rw [sub_eq_iff_eq_add.mp h]; abel
  rw [hq, smul_add, smul_add, A.toFiniteBilinearModule.pairing_add_left,
    A.toFiniteBilinearModule.pairing_add_right, A.toFiniteBilinearModule.pairing_add_right,
    A.toFiniteBilinearModule.pairing_comm (k • ρ) ξ_l, map_zsmul,
    A.toFiniteBilinearModule.pairing_comm ξ_l ρ, A.toFiniteBilinearModule.pairing_comm (k • ρ) ρ,
    map_zsmul, ← A.polar_eq_pairing ρ ρ, QuadraticMap.polar_self, milgram_kl_cancel hp, hc2]
  abel
private def addQuotEquivSubmodQuot {G : Type*} [AddCommGroup G] (K : AddSubgroup G) :
    (G ⧸ K) ≃+ (G ⧸ K.toIntSubmodule) where
  toFun := QuotientAddGroup.lift K K.toIntSubmodule.mkQ.toAddMonoidHom fun _ hx ↦
    AddMonoidHom.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  invFun := (K.toIntSubmodule.liftQ (QuotientAddGroup.mk' K).toIntLinearMap fun _ hx ↦
    LinearMap.mem_ker.mpr ((QuotientAddGroup.eq_zero_iff _).mpr hx)).toAddMonoidHom
  left_inv q := by obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
  right_inv q := by obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  map_add' q₁ q₂ := by
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective q₂; rfl
private lemma card_Hperp_mod_H0 {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    (hnot : ¬ A.IsIsotropic H) :
    Nat.card (HPerp A H ⧸ (isotropicPart hH).addSubgroupOf (HPerp A H)) =
      2 * Nat.card (QPerp A H) := by
  have h1 := card_quot_mul_card
    ((isotropicPart_le hH).trans ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH))
  have h2 := card_quot_mul_card ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)
  apply Nat.mul_right_cancel (Nat.card_pos (α := isotropicPart hH))
  rw [h1, ← h2, index_isotropicPart_of_not_isIsotropic hH hnot]; ring
private lemma gaussSum_sum_term0_iso {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    (hiso : A.IsIsotropic H) (l : ℤ) [Fintype (QPerp A H)] (term0 : QPerp A H → ℂ)
    (hterm : ∀ σ : HPerp A H, term0 (QuotientAddGroup.mk σ) = expCircle (l • A.quadratic σ.1)) :
    ((A.orthogonalQuotient (isotropicPart hH) (isIsotropic_isotropicPart hH)).twist l).gaussSum =
      ∑ σ : QPerp A H, term0 σ ∧
      Nat.card ((A.orthogonalQuotient (isotropicPart hH) (isIsotropic_isotropicPart hH)).twist l) =
        Nat.card (QPerp A H) := by
  classical
  have heqH := isotropicPart_eq_self_of_isIsotropic hH hiso
  let A₀ := A.orthogonalQuotient (isotropicPart hH) (isIsotropic_isotropicPart hH)
  let e := ((A.orthogonalQuotientCongr (isIsotropic_isotropicPart hH) hiso heqH).toAddEquiv.trans
    (A.orthogonalQuotientUnderlyingEquiv H hiso)).trans
    (addQuotEquivSubmodQuot (H.addSubgroupOf (HPerp A H))).symm
  cases nonempty_fintype A₀; let Q0 := A₀.twist l; let : Fintype Q0 := ‹Fintype A₀›
  refine ⟨?_, Nat.card_congr e.toEquiv⟩
  rw [show Q0.gaussSum = ∑ q : A₀, expCircle (l • A₀.quadratic q) from by
    rw [gaussSum_eq_sum]; rfl]
  refine Fintype.sum_equiv e.toEquiv _ _ fun q ↦ ?_
  induction q using orthogonalQuotient_induction_on with | mk x =>
  have hxH : (x : A) ∈ HPerp A H := by simpa only [heqH] using x.2
  have hx : e.toEquiv (A.orthogonalQuotientMk _ (isIsotropic_isotropicPart hH) x) =
      QuotientAddGroup.mk ⟨x.1, hxH⟩ := by
    change (addQuotEquivSubmodQuot _).symm (A.orthogonalQuotientUnderlyingEquiv H hiso
      (A.orthogonalQuotientCongr _ hiso heqH (A.orthogonalQuotientMk _ _ x))) = _
    rw [A.orthogonalQuotientCongr_orthogonalQuotientMk,
      A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk,
      A.toFiniteBilinearModule.orthogonalQuotientMk_apply]
    exact congrArg _ (Subtype.ext rfl)
  rw [hx, hterm ⟨x.1, hxH⟩, A.orthogonalQuotient_quadratic_mk]
private lemma sum_milgram_not_iso_odd_aux {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
    (hnot : ¬ A.IsIsotropic H) {l k : ℤ} (hodd : Odd l) (hk_odd : Odd k) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    (hkq0 : (k * (k * l - 1)) • A.quadratic ξ_l = 0) :
    (k • ξ_l ∉ HPerp A H) ∧
      (∀ σ : A, (k * l - 1) • A.toFiniteBilinearModule.pairing σ ξ_l = 0 →
        l • A.quadratic (σ - k • ξ_l) =
          k • A.quadratic ξ_l +
            (l • A.quadratic σ - A.toFiniteBilinearModule.pairing σ ξ_l)) := by
  refine ⟨fun hm ↦ hnot <| A.isIsotropic_def.mpr fun γ hγ ↦ ?_, fun σ hp ↦ ?_⟩
  · have h2ξ : 2 • ξ_l ∈ HPerp A H :=
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mpr fun δ hδ ↦ by
        rw [A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm,
          ← hξ δ hδ, ← smul_comm, two_nsmul_q_qiso hH hδ, smul_zero]
    obtain ⟨s, rfl⟩ := hk_odd
    have hξm : ξ_l ∈ HPerp A H := by
      simpa only [show (2 * s + 1) • ξ_l - s • (2 • ξ_l) = ξ_l by rw [two_nsmul]; module] using
        (HPerp A H).sub_mem hm ((HPerp A H).zsmul_mem h2ξ s)
    have hb := b_perp hξm hγ; rw [A.toFiniteBilinearModule.pairing_comm, ← hξ γ hγ] at hb
    rwa [odd_zsmul_eq_self hodd (two_nsmul_q_qiso hH hγ)] at hb
  · have hq_exp : A.quadratic (σ - k • ξ_l) = A.quadratic σ -
        k • A.toFiniteBilinearModule.pairing σ ξ_l + (k * k) • A.quadratic ξ_l := by
      rw [sub_eq_add_neg, ← neg_zsmul]; simpa only [one_zsmul, one_mul, mul_neg, neg_mul, neg_neg,
        neg_zsmul, sub_eq_add_neg] using A.quadratic_zsmul_add_zsmul σ ξ_l 1 (-k)
    have h2 : l • ((k * k) • A.quadratic ξ_l) = k • A.quadratic ξ_l := sub_eq_zero.mp <| by
      rw [← mul_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul,
        show l * (k * k) + -k = k * (k * l - 1) by ring]; exact hkq0
    rw [hq_exp, smul_add, smul_sub, milgram_kl_cancel hp, h2]; abel
private lemma sum_milgram_not_iso_odd (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (hnot : ¬ A.IsIsotropic H) {l : ℤ} (hodd : Odd l) {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l) {k : ℤ}
    (hk : IsMilgramInverse A H l ξ_l k)
    (hp0 : ∀ γ ∈ HPerp A H, (k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l = 0)
    (hkq0 : (k * (k * l - 1)) • A.quadratic ξ_l = 0)
    (hG : ((A.orthogonalQuotient (isotropicPart hH)
        (isIsotropic_isotropicPart hH)).twist l).gaussSum =
      √(Nat.card ((A.orthogonalQuotient (isotropicPart hH)
        (isIsotropic_isotropicPart hH)).twist l)) * expCircle (ZMod.toRatAddCircle 8
          ((A.orthogonalQuotient (isotropicPart hH)
            (isIsotropic_isotropicPart hH)).twist l).gaussSign)) :
    ∑ᶠ q, milgramQuotientTerm l hξ q = expCircle (-(k • A.quadratic ξ_l)) *
      expCircle (ZMod.toRatAddCircle 8 ((A.orthogonalQuotient (isotropicPart hH)
        (isIsotropic_isotropicPart hH)).twist l).gaussSign) * √(Nat.card (QPerp A H)) := by
  classical
  cases nonempty_fintype (QPerp A H); set H0 := isotropicPart hH
  have hH0 := isIsotropic_isotropicPart hH; set A0 := A.orthogonalQuotient H0 hH0
  let Q0 := HPerp A H ⧸ H0.addSubgroupOf (HPerp A H)
  have hξp := mem_perp_isoPart hξ hH
  have hle_p := A.toFiniteBilinearModule.orthogonalComplement_anti (isotropicPart_le hH)
  obtain ⟨hkξ_not, hquad_shift⟩ :=
    sum_milgram_not_iso_odd_aux hH hnot hodd (isMilgramInverse_odd_k hH hnot hodd hk) hξ hkq0
  let mk0 : HPerp A H →+ A0 := ⟨⟨fun x ↦ A.orthogonalQuotientMk H0 hH0 ⟨x.1, hle_p x.2⟩,
    (A.orthogonalQuotientMk H0 hH0).map_zero⟩, fun _ _ ↦ by
      rw [← (A.orthogonalQuotientMk H0 hH0).map_add]; exact congrArg _ (Subtype.ext rfl)⟩
  have hker0 : mk0.ker = H0.addSubgroupOf (HPerp A H) := by
    ext x; exact (A.orthogonalQuotientMk_eq_zero_iff H0 hH0 _).trans Iff.rfl
  let incl : Q0 →+ A0 := QuotientAddGroup.lift _ mk0 fun _ hx ↦ hker0 ▸ hx
  have hincl : Function.Injective incl := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hker0 ▸ AddMonoidHom.mem_ker.mpr hq)
  let ξ0 : A0 := A.orthogonalQuotientMk H0 hH0 ⟨ξ_l, hξp⟩
  let φ : Bool × Q0 → A0 := fun p ↦ if p.1 then incl p.2 - k • ξ0 else incl p.2
  have hdisj : ∀ q₁ q₂, incl q₁ ≠ incl q₂ - k • ξ0 := fun q₁ q₂ heq ↦ hkξ_not <| by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    have hm := (HPerp A H0).add_mem (hle_p ((HPerp A H).sub_mem x₁.2 x₂.2))
      ((HPerp A H0).zsmul_mem hξp k)
    have h0 : A.orthogonalQuotientMk H0 hH0 ⟨x₁.1 - x₂.1 + k • ξ_l, hm⟩ = 0 := by
      rw [show (⟨x₁.1 - x₂.1 + k • ξ_l, hm⟩ : HPerp A H0) =
          ⟨x₁.1, hle_p x₁.2⟩ - ⟨x₂.1, hle_p x₂.2⟩ + k • ⟨ξ_l, hξp⟩ from Subtype.ext rfl,
        map_add, map_sub, map_zsmul]
      exact (show _ = incl (QuotientAddGroup.mk x₁) - incl (QuotientAddGroup.mk x₂) + k • ξ0
        from rfl).trans (by rw [heq]; abel)
    have hH0p := ((isotropicPart_le hH).trans
      ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH))
      ((A.orthogonalQuotientMk_eq_zero_iff _ _ _).mp h0)
    simpa only [show x₁.1 - x₂.1 + k • ξ_l - (x₁.1 - x₂.1) = k • ξ_l by abel] using
      (HPerp A H).sub_mem hH0p ((HPerp A H).sub_mem x₁.2 x₂.2)
  have hφ : Function.Injective φ := by
    rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ heq; cases b₁ <;> cases b₂ <;> simp only [φ] at heq
    exacts [Prod.ext rfl (hincl (by simpa using heq)), absurd heq (hdisj q₁ q₂),
      absurd heq.symm (hdisj q₂ q₁), Prod.ext rfl (hincl (by simpa using heq))]
  cases nonempty_fintype A0; cases nonempty_fintype Q0
  have hcard_eq : Fintype.card (Bool × Q0) = Fintype.card A0 := by
    rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, card_Hperp_mod_H0 hH hnot, card_quot_isoPart_not_iso hA hH hnot]
    ring
  let Q := A0.twist l; let : Fintype Q := ‹Fintype A0›
  have hQ_sqrt : (√(Nat.card Q) : ℂ) = 2 * (√(Nat.card (QPerp A H)) : ℂ) := by
    rw [show Nat.card Q = Nat.card A0 from rfl, card_quot_isoPart_not_iso hA hH hnot, Nat.cast_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)],
      ofReal_mul, ofReal_ofNat]
  have hG_sum : Q.gaussSum = ∑ p : Bool × Q0, expCircle (l • A0.quadratic (φ p)) := by
    rw [gaussSum_eq_sum]; exact (Fintype.sum_equiv
      (Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, hcard_eq⟩))
      _ _ fun _ ↦ rfl).symm
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hG_sum
  have hsum_false : ∑ q, expCircle (l • A0.quadratic (φ (false, q))) = 0 := by
    obtain ⟨γ₀, hγ₀H, hqγ₀⟩ := not_isIsotropic_witness hnot
    have hγ₀_half : A.quadratic γ₀ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
      (AddCircle.eq_zero_or_eq_coe_period_div_two (1 : ℚ) (by norm_num) (by
        simpa [ofNat_zsmul] using two_nsmul_q_qiso hH hγ₀H)).resolve_left hqγ₀
    let qγ₀ : Q0 := QuotientAddGroup.mk ⟨γ₀,
      (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hγ₀H⟩
    have hneg : ∑ q, expCircle (l • A0.quadratic (φ (false, q))) =
        -∑ q, expCircle (l • A0.quadratic (φ (false, q))) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight qγ₀)]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      obtain ⟨σ, rfl⟩ := QuotientAddGroup.mk_surjective q
      simp only [Equiv.coe_addRight, φ, Bool.false_eq_true, ↓reduceIte, qγ₀, incl]
      change expCircle (l • A0.quadratic (A.orthogonalQuotientMk H0 hH0 _)) =
        -expCircle (l • A0.quadratic (A.orthogonalQuotientMk H0 hH0 _))
      rw [A.orthogonalQuotient_quadratic_mk, A.orthogonalQuotient_quadratic_mk, AddSubgroup.coe_add,
        QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, b_perp σ.2 hγ₀H, add_zero, smul_add,
        AddChar.map_add_eq_mul, odd_zsmul_eq_self hodd (two_nsmul_q_qiso hH hγ₀H), hγ₀_half,
        TauCeti.expCircle_one_div_two]; ring
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * ∑ q, expCircle (l • A0.quadratic (φ (false, q))) = 0)).resolve_left (by norm_num)
  let termH0 : Q0 → ℂ := fun q ↦ Quotient.liftOn' q
    (fun σ ↦ expCircle (l • A.quadratic (σ : A) - A.toFiniteBilinearModule.pairing (σ : A) ξ_l))
    fun _ _ hrel ↦ congrArg expCircle (exp_shift_of_mod_H hξ (isotropicPart_le hH
      (sub_mem_of_leftRel hrel)))
  have hsum_true : ∑ q, expCircle (l • A0.quadratic (φ (true, q))) =
      expCircle (k • A.quadratic ξ_l) * ∑ q, termH0 q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨σ, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [φ, ↓reduceIte, incl, ξ0]
    change expCircle (l • A0.quadratic (A.orthogonalQuotientMk H0 hH0 ⟨σ.1, hle_p σ.2⟩ -
      k • A.orthogonalQuotientMk H0 hH0 ⟨ξ_l, hξp⟩)) = _
    rw [← map_zsmul (A.orthogonalQuotientMk H0 hH0), ← map_sub (A.orthogonalQuotientMk H0 hH0),
      show (⟨σ.1, hle_p σ.2⟩ - k • ⟨ξ_l, hξp⟩ : HPerp A H0) =
        ⟨σ.1 - k • ξ_l, (HPerp A H0).sub_mem (hle_p σ.2) ((HPerp A H0).zsmul_mem hξp k)⟩
        from Subtype.ext rfl, A.orthogonalQuotient_quadratic_mk]
    change expCircle (l • A.quadratic (σ.1 - k • ξ_l)) =
      expCircle (k • A.quadratic ξ_l) *
        expCircle (l • A.quadratic σ.1 - A.toFiniteBilinearModule.pairing σ.1 ξ_l)
    rw [← AddChar.map_add_eq_mul, hquad_shift σ.1 (hp0 σ.1 σ.2)]
  let qmap : Q0 →+ QPerp A H := QuotientAddGroup.map _ _
    (AddMonoidHom.id _) (AddSubgroup.addSubgroupOf_mono _ (isotropicPart_le hH))
  have hqmap_surj : Function.Surjective qmap := fun q ↦
    let ⟨σ, hσ⟩ := QuotientAddGroup.mk_surjective q; ⟨QuotientAddGroup.mk σ, hσ⟩
  have hfiber : ∑ q, termH0 q = (2 : ℂ) * ∑ q, milgramQuotientTerm l hξ q := by
    have hmul := AddSubgroup.card_ker_mul_card_range qmap
    rw [AddMonoidHom.range_eq_top.mpr hqmap_surj, AddSubgroup.card_top,
      card_Hperp_mod_H0 hH hnot] at hmul
    have hs := AddMonoidHom.sum_comp_of_surjective qmap hqmap_surj (milgramQuotientTerm l hξ)
    rw [Nat.mul_right_cancel (Nat.card_pos (α := QPerp A H)) hmul, nsmul_eq_mul, Nat.cast_ofNat]
      at hs
    rw [← hs]; exact Finset.sum_congr rfl fun q _ ↦ by
      obtain ⟨σ, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
  change Q.gaussSum = √(Nat.card Q) * expCircle _ at hG
  rw [hsum_false, add_zero, hsum_true, hfiber, hG, hQ_sqrt] at hG_sum; rw [finsum_eq_sum_of_fintype]
  have hene : expCircle (k • A.quadratic ξ_l) ≠ 0 := fun hz ↦ zero_ne_one <| by
    have h := TauCeti.norm_expCircle (k • A.quadratic ξ_l); rwa [hz, norm_zero] at h
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); apply mul_left_cancel₀ hene
  rw [hG_sum.symm, mul_left_comm (2 : ℂ), ← mul_assoc (expCircle _), ← mul_assoc (expCircle _),
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]; ring
/-- Lemma 3.2 (`\label{Milodd}`): generalized Milgram sum over `H⊥ / H`. -/
theorem sum_expCircle_orthogonalQuotient_eq_gaussSum (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (A.toFiniteBilinearModule.orthogonalComplement H ⧸
      H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)) : ℤ))
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) :
    ∑ᶠ q, milgramQuotientTerm l hξ q = expCircle (-(k • A.quadratic ξ_l)) *
      expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign) *
      (√(Nat.card (A.toFiniteBilinearModule.orthogonalComplement H ⧸
        H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))) : ℂ) := by
  classical
  cases nonempty_fintype (QPerp A H)
  obtain ⟨hp0, _, hkq0, _⟩ := isMilgramInverse_annihilates hH hl hξ hk
  have hG := (isNondegenerate_quasiIsotropicScaling hA hH hl).gaussSum_eq
  dsimp only [quasiIsotropicScaling] at hG ⊢
  by_cases hcase : A.IsIsotropic H ∨ Even l
  · have hξp := mem_perp_of_even_or_iso hH hξ hcase
    let term0 : QPerp A H → ℂ := fun σ ↦
      Quotient.liftOn' σ (fun γ ↦ expCircle (l • A.quadratic (γ : A))) fun γ₁ γ₂ hrel ↦ by
        have hd := sub_mem_of_leftRel hrel; congr 1
        rw [(add_sub_cancel (γ₂ : A) (γ₁ : A)).symm, QuadraticMap.map_add A.quadratic,
          A.polar_eq_pairing, b_perp γ₂.2 hd, add_zero, smul_add]
        rcases hcase with hiso | ⟨t, rfl⟩
        · rw [A.isIsotropic_def.mp hiso _ hd, smul_zero, add_zero]
        · rw [← two_mul, two_mul_zsmul_zero (two_nsmul_q_qiso hH hd) t, add_zero]
    have hshift : ∑ q, milgramQuotientTerm l hξ q =
        expCircle (-(k • A.quadratic ξ_l)) * ∑ σ, term0 σ := by
      rw [Finset.mul_sum]; refine (Fintype.sum_equiv
        (Equiv.addRight (QuotientAddGroup.mk (k • (⟨ξ_l, hξp⟩ : HPerp A H)))) _ _ fun q ↦ ?_).symm
      obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q; dsimp only [Equiv.coe_addRight]
      rw [← QuotientAddGroup.mk_add, milgramQuotientTerm_mk]
      change expCircle (-(k • A.quadratic ξ_l)) * expCircle (l • A.quadratic (γ : A)) =
        expCircle (l • A.quadratic ((γ : A) + k • ξ_l) -
          A.toFiniteBilinearModule.pairing ((γ : A) + k • ξ_l) ξ_l)
      rw [← AddChar.map_add_eq_mul]; congr 1
      have h0 := exp_shift_quadratic γ.1 ξ_l 0 (hp0 γ.1 γ.2) hkq0
      simp only [zero_add, FiniteBilinearModule.pairing_zero_right, sub_zero, smul_zero] at h0
      rw [h0]; abel
    rw [finsum_eq_sum_of_fintype, hshift]
    by_cases hiso : A.IsIsotropic H
    · rw [dite_eq_left (Or.inl hiso)] at hG ⊢
      obtain ⟨hgs, hcard⟩ := gaussSum_sum_term0_iso hH hiso l term0 fun _ ↦ rfl
      rw [← hgs, hG, hcard]; ring
    · have hl_even := hcase.resolve_left hiso
      rw [dite_eq_right (not_or.mpr ⟨hiso, Int.not_odd_iff_even.mpr hl_even⟩)] at hG ⊢
      let K := subgroupInTwistOrthogonal A H l
      have hK := subgroupInTwistOrthogonal_le_quadraticRadical hH hl_even
      let Q := ((A.restrict (HPerp A H)).twist l).quotientOfLeQuadraticRadical K hK
      have hgs_eq := gaussSum_eq_card_mul_gaussSum_quotientOfLeQuadraticRadical
        ((A.restrict (HPerp A H)).twist l) K hK
      have hle := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
      have hcard_K : Nat.card K = Nat.card H := Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hcardQ : Nat.card Q = Nat.card (QPerp A H) := by
        have hm := K.card_mul_index
        rw [← card_quotientOfLeQuadraticRadical _ K hK, hcard_K,
          show Nat.card ((A.restrict (HPerp A H)).twist l) = Nat.card (HPerp A H) from rfl,
          ← card_quot_mul_card hle, mul_comm (Nat.card H)] at hm
        exact Nat.mul_right_cancel Nat.card_pos hm
      let : Fintype (HPerp A H) := Fintype.ofFinite _
      let : Fintype ((A.restrict (HPerp A H)).twist l) := ‹Fintype (HPerp A H)›
      have hsum_top : ((A.restrict (HPerp A H)).twist l).gaussSum =
          (Nat.card H : ℂ) * ∑ σ, term0 σ := by
        rw [gaussSum_eq_sum]
        have hs := AddMonoidHom.sum_comp_of_surjective
          (QuotientAddGroup.mk' (H.addSubgroupOf (HPerp A H)))
          (QuotientAddGroup.mk'_surjective (H.addSubgroupOf (HPerp A H))) term0
        rw [QuotientAddGroup.ker_mk',
          Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv, nsmul_eq_mul] at hs
        rw [← hs]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_top, hcard_K, hG, hcardQ] at hgs_eq
      rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hgs_eq]; ring
  · have hnot : ¬ A.IsIsotropic H := hcase ∘ Or.inl
    have hodd : Odd l := Int.not_even_iff_odd.mp (hcase ∘ Or.inr)
    rw [dite_eq_left (Or.inr hodd)] at hG ⊢
    exact sum_milgram_not_iso_odd hA hH hnot hodd hξ hk hp0 hkq0 hG
private lemma neg_k_linearizing {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ} {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) :
    ∀ γ ∈ H, (-k) • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l := fun γ hγ ↦ by
  rw [← hξ γ hγ]; have h2q := two_nsmul_q_qiso hH hγ
  by_cases hiso : A.IsIsotropic H; · simp [A.isIsotropic_def.mp hiso γ hγ]
  · by_cases hodd : Odd l
    · rw [odd_zsmul_eq_self hodd h2q, neg_zsmul, odd_zsmul_eq_self
        (isMilgramInverse_odd_k hH hiso hodd hk) h2q]
      rw [← add_eq_zero_iff_neg_eq, ← two_nsmul, h2q]
    · rw [IsMilgramInverse, ite_eq_right (not_or.mpr ⟨hiso, hodd⟩)] at hk
      obtain ⟨s, rfl⟩ := Int.not_odd_iff_even.mp hodd; obtain ⟨t, rfl⟩ := hk.1
      rw [show -(t + t) = 2 * (-t) by ring, show s + s = 2 * s by ring,
        two_mul_zsmul_zero h2q (-t), two_mul_zsmul_zero h2q s]
private lemma one_sub_k_mem_perp {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {l : ℤ} {ξ_l : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) : (1 - k) • ξ_l ∈ HPerp A H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, map_zsmul, ← hξ γ hγ]
  have h2q := two_nsmul_q_qiso hH hγ
  by_cases hiso : A.IsIsotropic H; · simp [A.isIsotropic_def.mp hiso γ hγ]
  · by_cases hodd : Odd l
    · obtain ⟨t, rfl⟩ := isMilgramInverse_odd_k hH hiso hodd hk
      rw [← mul_zsmul, show (1 - (2 * t + 1)) * l = 2 * (-t * l) by ring]
      exact two_mul_zsmul_zero h2q (-t * l)
    · obtain ⟨s, rfl⟩ := Int.not_odd_iff_even.mp hodd
      rw [← mul_zsmul, show (1 - k) * (s + s) = 2 * ((1 - k) * s) by ring]
      exact two_mul_zsmul_zero h2q ((1 - k) * s)
private lemma actofS_step1 {H : AddSubgroup A} (hle : H ≤ HPerp A H)
    (s : QPerp A H → HPerp A H) (hs : ∀ q, QuotientAddGroup.mk (s q) = q)
    (η lam ξ_l : A) (l : ℤ) (q : QPerp A H) :
    (expCircle (A.toFiniteBilinearModule.pairing (s q : A) (η + l • lam) +
          l • A.quadratic (s q : A)) *
        (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
          expCircle (-A.toFiniteBilinearModule.pairing (lam + (s q : A)) (η + l • lam + ξ_l)))) •
      vecH A (HPerp A H) (-(lam + ↑(s q))) (η + l • lam + ξ_l) =
    (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-(2 • (l • A.quadratic lam)) -
          A.toFiniteBilinearModule.pairing lam (η + ξ_l))) •
      ((√(Nat.card (QPerp A H)) : ℂ)⁻¹ • ∑ᶠ p : QPerp A H,
        (expCircle (l • A.quadratic (s q : A) - A.toFiniteBilinearModule.pairing (s q : A) ξ_l) *
          expCircle (-A.toFiniteBilinearModule.pairing (s p : A) lam -
            A.toFiniteBilinearModule.pairing (s q : A) (s p : A))) •
          vecH A H (-lam) (η + l • lam + ξ_l + (s p : A))) := by
  classical
  cases nonempty_fintype (QPerp A H)
  have hph : expCircle (A.toFiniteBilinearModule.pairing (s q : A) (η + l • lam) +
          l • A.quadratic (s q : A)) *
        (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
          expCircle (-A.toFiniteBilinearModule.pairing (lam + (s q : A)) (η + l • lam + ξ_l))) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-(2 • (l • A.quadratic lam)) -
          A.toFiniteBilinearModule.pairing lam (η + ξ_l))) *
        expCircle (l • A.quadratic (s q : A) - A.toFiniteBilinearModule.pairing (s q : A) ξ_l) := by
    simp_rw [← AddChar.map_add_eq_mul]; congr 1
    simp only [A.toFiniteBilinearModule.pairing_add_left,
      A.toFiniteBilinearModule.pairing_add_right, map_zsmul]
    rw [A.toFiniteBilinearModule.pairing_comm (s q : A) lam, ← A.polar_eq_pairing lam lam,
      QuadraticMap.polar_self, two_nsmul, smul_add]; abel
  rw [hph, mul_smul, vecH_sup_decomposition hle s hs, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, smul_comm (expCircle _), Finset.smul_sum]
  congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsq_mem : -(lam + (s q : A)) - -lam ∈ HPerp A H := by
    simpa only [show -(lam + (s q : A)) - -lam = -(s q : A) by abel] using
      (HPerp A H).neg_mem (s q).2
  rw [vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := -(lam + ↑(s q))) (η₂ := -lam)
      (lam := η + l • lam + ξ_l + (s p : A)) hsq_mem,
    smul_smul, A.toFiniteBilinearModule.pairing_neg_right,
    map_add (A.toFiniteBilinearModule.pairing (s p : A)),
    A.toFiniteBilinearModule.pairing_comm (s p : A) (s q : A)]
  simp_rw [← AddChar.map_add_eq_mul]; congr 2; abel_nf
private lemma actofS_inner (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ} (hl : IsCoprime l (Nat.card (QPerp A H) : ℤ))
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) (s : QPerp A H → HPerp A H)
    (hs : ∀ q, QuotientAddGroup.mk (s q) = q) [Fintype (QPerp A H)]
    (hp0 : ∀ σ ∈ HPerp A H, ∀ ρ ∈ HPerp A H,
      (k * l - 1) • A.toFiniteBilinearModule.pairing σ ρ = 0)
    (hkq0 : ∀ γ ∈ HPerp A H, (k * (k * l - 1)) • A.quadratic γ = 0) (η lam : A) (p : QPerp A H) :
    ∑ q : QPerp A H, (expCircle (l • A.quadratic (s q : A) -
          A.toFiniteBilinearModule.pairing (s q : A) ξ_l) *
        expCircle (-A.toFiniteBilinearModule.pairing (s p : A) lam -
          A.toFiniteBilinearModule.pairing (s q : A) (s p : A))) •
        vecH A H (-lam) (η + l • lam + ξ_l + (s p : A)) =
      (expCircle (-(k • A.quadratic ξ_l)) *
          expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign) *
          (√(Nat.card (QPerp A H)) : ℂ)) •
        (expCircle (-A.toFiniteBilinearModule.pairing (s p : A) lam -
            k • A.quadratic (s p : A) - k • A.toFiniteBilinearModule.pairing (s p : A) ξ_l) •
          vecH A H (-lam) (η + l • lam + ξ_l + (s p : A))) := by
  rw [← Finset.sum_smul, smul_smul, mul_comm (expCircle _ * _ * _)]; congr 1
  have hmil := sum_expCircle_orthogonalQuotient_eq_gaussSum hA hH hl hξ hk
  rw [finsum_eq_sum_of_fintype] at hmil; rw [← hmil, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight (k • p)) _ _ fun q ↦ ?_).symm
  have hsub : (s (q + k • p) : A) - ((s q : A) + k • (s p : A)) ∈ H := by
    have hmk : QuotientAddGroup.mk (s (q + k • p)) =
        (QuotientAddGroup.mk (s q + k • s p) : QPerp A H) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, hs, hs, hs]
    have hmem := AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_iff_sub_mem).mp hmk)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hmem
  dsimp only [Equiv.coe_addRight]
  rw [← hs q, milgramQuotientTerm_mk, hs q, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have hξsp : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ (ξ_l + (s p : A)) :=
    fun γ hγ ↦ by
      rw [A.toFiniteBilinearModule.pairing_add_right,
        A.toFiniteBilinearModule.pairing_comm γ (s p : A), b_perp (s p).2 hγ, add_zero, hξ γ hγ]
  have hsp := exp_shift_of_mod_H hξsp (σ₁ := s (q + k • p)) (σ₂ := ⟨(s q : A) + k • (s p : A),
    (HPerp A H).add_mem (s q).2 ((HPerp A H).zsmul_mem (s p).2 k)⟩) hsub
  rw [show l • A.quadratic (s (q + k • p) : A) -
          A.toFiniteBilinearModule.pairing (s (q + k • p) : A) ξ_l +
        (-A.toFiniteBilinearModule.pairing (s p : A) lam -
          A.toFiniteBilinearModule.pairing (s (q + k • p) : A) (s p : A)) =
      (l • A.quadratic (s (q + k • p) : A) -
          A.toFiniteBilinearModule.pairing (s (q + k • p) : A) (ξ_l + (s p : A))) +
        (-A.toFiniteBilinearModule.pairing (s p : A) lam) by
      rw [A.toFiniteBilinearModule.pairing_add_right]; abel, hsp,
    exp_shift_quadratic (s q : A) (s p : A) ξ_l (hp0 (s q).1 (s q).2 (s p).1 (s p).2)
      (hkq0 (s p).1 (s p).2)]; abel
private lemma actofS_phase (η lam ξ_l : A) (k l : ℤ) (s₀ s₁ : ZMod 8) :
    expCircle (l • A.quadratic lam) * (expCircle (-ZMod.toRatAddCircle 8 s₀) *
          expCircle (-(2 • (l • A.quadratic lam)) -
            A.toFiniteBilinearModule.pairing lam (η + ξ_l))) *
        (expCircle (-(k • A.quadratic ξ_l)) * expCircle (ZMod.toRatAddCircle 8 s₁)) *
        expCircle (k • A.quadratic (η + l • lam + ξ_l)) =
      expCircle (ZMod.toRatAddCircle 8 s₁ - ZMod.toRatAddCircle 8 s₀) *
        expCircle ((k * l - 1) • (l • A.quadratic lam +
            A.toFiniteBilinearModule.pairing lam (η + ξ_l)) +
          k • A.quadratic η + k • A.toFiniteBilinearModule.pairing η ξ_l) := by
  have h1 := A.quadratic_zsmul_add_zsmul (η + ξ_l) lam 1 l
  have h2 := A.quadratic_zsmul_add_zsmul η ξ_l 1 1; simp only [one_zsmul, one_mul, mul_one] at h1 h2
  have hq : A.quadratic (η + l • lam + ξ_l) = A.quadratic η +
      l • A.toFiniteBilinearModule.pairing lam (η + ξ_l) +
      (l * l) • A.quadratic lam + A.toFiniteBilinearModule.pairing η ξ_l + A.quadratic ξ_l := by
    rw [show η + l • lam + ξ_l = (η + ξ_l) + l • lam by abel, h1, h2,
      A.toFiniteBilinearModule.pairing_comm (η + ξ_l) lam]; abel
  rw [show expCircle (l • A.quadratic lam) * (expCircle (-ZMod.toRatAddCircle 8 s₀) *
        expCircle (-(2 • (l • A.quadratic lam)) -
          A.toFiniteBilinearModule.pairing lam (η + ξ_l))) *
        (expCircle (-(k • A.quadratic ξ_l)) * expCircle (ZMod.toRatAddCircle 8 s₁)) *
        expCircle (k • A.quadratic (η + l • lam + ξ_l)) =
      (expCircle (ZMod.toRatAddCircle 8 s₁) * expCircle (-ZMod.toRatAddCircle 8 s₀)) *
        (expCircle (l • A.quadratic lam) *
        expCircle (-(2 • (l • A.quadratic lam)) -
          A.toFiniteBilinearModule.pairing lam (η + ξ_l)) *
        expCircle (-(k • A.quadratic ξ_l)) *
        expCircle (k • A.quadratic (η + l • lam + ξ_l))) by ring]
  simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg]; congr 2
  rw [hq, smul_add, smul_add, smul_add, smul_add, ← mul_zsmul, ← mul_zsmul, smul_add, ← mul_zsmul,
    sub_mul, one_mul, ← mul_assoc k l l, sub_zsmul, sub_zsmul, one_zsmul, two_nsmul]; abel
/-- Proposition 3.3 (`\label{actofS}`): explicit action of `mpS * mpT ^ l` on `vecH A H⊥ η lam`. -/
theorem weilRep_mpS_mul_mpT_zpow_vecH_perp (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {l : ℤ}
    (hl : IsCoprime l (Nat.card (A.toFiniteBilinearModule.orthogonalComplement H ⧸
      H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)) : ℤ))
    {ξ_l : A} (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ_l)
    {k : ℤ} (hk : IsMilgramInverse A H l ξ_l k) (η lam : A) :
    weilRep hA (mpS * mpT ^ l) (vecH A (A.toFiniteBilinearModule.orthogonalComplement H) η lam) =
      (expCircle (ZMod.toRatAddCircle 8 (quasiIsotropicScaling hH l).gaussSign -
          ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle ((k * l - 1) • (l • A.quadratic lam +
          A.toFiniteBilinearModule.pairing lam (η + ξ_l)) +
          k • A.quadratic η + k • A.toFiniteBilinearModule.pairing η ξ_l)) •
        weilRep hA (mpT ^ (-k)) (vecH A (A.toFiniteBilinearModule.orthogonalComplement H)
          ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l)) := by
  classical
  have hle := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
  cases nonempty_fintype (QPerp A H); let s : QPerp A H → HPerp A H := Quotient.out
  have hs : ∀ q, QuotientAddGroup.mk (s q) = q := Quotient.out_eq
  obtain ⟨_, hkq0, _, hpair0⟩ := isMilgramInverse_annihilates hH hl hξ hk
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
    weilRep_mpT_zpow_vecH_sup_of_le_orthogonalComplement hA hle le_rfl s hs η lam l hξ,
    finsum_eq_sum_of_fintype, map_smul, map_sum]; simp_rw [map_smul, weilRep_mpS_vecH, smul_smul]
  simp_rw [actofS_step1 hle s hs, finsum_eq_sum_of_fintype, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [actofS_inner hA hH hl hξ hk s hs hpair0 hkq0 η lam, ← Finset.smul_sum]
  have hRHS := weilRep_mpT_zpow_vecH_sup_of_le_orthogonalComplement hA hle le_rfl s hs
    ((k * l - 1) • lam + k • η) (η + l • lam + ξ_l) (-k) (neg_k_linearizing hH hξ hk)
  have hne : (√(Nat.card (QPerp A H)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))
  have hRHS_sum : ∑ p : QPerp A H, expCircle (-A.toFiniteBilinearModule.pairing (s p : A) lam -
        k • A.quadratic (s p : A) - k • A.toFiniteBilinearModule.pairing (s p : A) ξ_l) •
        vecH A H (-lam) (η + l • lam + ξ_l + (s p : A)) =
      (√(Nat.card (QPerp A H)) : ℂ) • (expCircle (k • A.quadratic (η + l • lam + ξ_l)) •
        weilRep hA (mpT ^ (-k)) (vecH A (HPerp A H) ((k * l - 1) • lam + k • η)
          (η + l • lam + ξ_l))) := by
    have hsc : (√(Nat.card (QPerp A H)) : ℂ) * expCircle (k • A.quadratic (η + l • lam + ξ_l)) *
        ((√(Nat.card (QPerp A H)) : ℂ)⁻¹ * expCircle ((-k) • A.quadratic (η + l • lam + ξ_l))) =
        1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hne, one_mul, ← AddChar.map_add_eq_mul, neg_zsmul,
        add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hRHS, finsum_eq_sum_of_fintype, smul_smul, smul_smul, hsc, one_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hidx : (k * l - 1) • lam + k • η + (-k) • (η + l • lam + ξ_l) = -lam - k • ξ_l := by
      module
    rw [vecH_eq_of_sub_mem_orthogonalComplement (H := H) (η₁ := -lam)
        (η₂ := (k * l - 1) • lam + k • η + (-k) • (η + l • lam + ξ_l) + ξ_l)
        (lam := η + l • lam + ξ_l + (s p : A)) (by
          rw [hidx, show -lam - (-lam - k • ξ_l + ξ_l) = -((1 - k) • ξ_l) by module]
          exact (HPerp A H).neg_mem (one_sub_k_mem_perp hH hξ hk)),
      hidx, map_sub (A.toFiniteBilinearModule.pairing (s p : A)),
      A.toFiniteBilinearModule.pairing_neg_right,
      map_zsmul (A.toFiniteBilinearModule.pairing (s p : A)) k ξ_l, neg_zsmul]; congr 2; abel
  rw [hRHS_sum]; simp only [smul_smul]; congr 1
  calc _ = ((√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card (QPerp A H)) : ℂ)⁻¹ *
          (√(Nat.card (QPerp A H)) : ℂ) * (√(Nat.card (QPerp A H)) : ℂ)) *
        (expCircle (l • A.quadratic lam) * (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
          expCircle (-(2 • (l • A.quadratic lam)) -
            A.toFiniteBilinearModule.pairing lam (η + ξ_l))) *
          (expCircle (-(k • A.quadratic ξ_l)) * expCircle (ZMod.toRatAddCircle 8
            (quasiIsotropicScaling hH l).gaussSign)) *
          expCircle (k • A.quadratic (η + l • lam + ξ_l))) := by ring
    _ = _ := by rw [actofS_phase]; field_simp
end MilgramQuasiIsotropic
end Papers.arxiv_2106_03247
