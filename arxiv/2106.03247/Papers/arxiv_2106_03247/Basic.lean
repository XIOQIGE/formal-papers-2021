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

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Subquotient
public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilRep
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum

/-!
# Weil Representations, Subgroup Vectors, and Isotropic Induction

Section 1 (`\label{Subgp}`) of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations* (`arXiv:2106.03247`): subgroup vectors `vecH` (Eq. (3)), orthogonality and
orthonormal bases `basisVecH` (Lemma 1.1), `H = ⊥` specialization (Remark 1.2), quasi-isotropic
subgroups, `xiH`, `isotropicPart`, `xiLH` (Lemmas 1.3–1.5), generator actions on `vecH` and
`SL(2, ℤ)` index action (Lemma 1.6, Remark 1.7), and `arrowOp` induction and tower composition
(Corollary 1.8, Remark 1.9).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-! ## Subgroup vectors and orthonormal bases -/

section SubgroupVectors

private lemma inv_sqrt_natCard_mul_self {G : Type*} :
    (√(Nat.card G) : ℂ)⁻¹ * (√(Nat.card G) : ℂ)⁻¹ = (Nat.card G : ℂ)⁻¹ := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]

private lemma sqrt_natCard_eq_mul {α β γ : Type*} (h : Nat.card α * Nat.card β = Nat.card γ) :
    (√(Nat.card γ) : ℂ) = (√(Nat.card α) : ℂ) * (√(Nat.card β) : ℂ) := by
  rw [← h, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul]

private lemma weilInner_sum_right {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using Finset.sum_comm

private lemma sum_eq_sum_add_subgroup {A : FiniteQuadraticModule.{u}} [Fintype A]
    (H : AddSubgroup A) [Fintype H] (lam : A) (g : A → ℂ)
    (hg : ∀ x : A, x - lam ∉ H → g x = 0) : ∑ x : A, g x = ∑ γ : H, g (lam + γ) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun γ : H ↦ lam + γ) Finset.univ))
      fun x _ hx ↦ hg x fun hm ↦ hx <| Finset.mem_image.mpr
        ⟨⟨x - lam, hm⟩, Finset.mem_univ _, add_sub_cancel _ _⟩,
    Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (add_left_cancel hab))]

private lemma sum_expCircle_pairing_sub {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    [Fintype H] (x y : A) :
    (∑ γ : H, expCircle (A.toFiniteBilinearModule.pairing γ (y - x))) =
      @ite ℂ (x - y ∈ A.toFiniteBilinearModule.orthogonalComplement H)
        (Classical.propDecidable _) (Nat.card H : ℂ) 0 := by
  classical
  have hker : A.toFiniteBilinearModule.pairingRestrict H (y - x) = 0 ↔
      x - y ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
    rw [← AddMonoidHom.mem_ker, A.toFiniteBilinearModule.pairingRestrict_ker H]
    exact ⟨fun h ↦ by simpa only [neg_sub] using neg_mem h,
      fun h ↦ by simpa only [neg_sub] using neg_mem h⟩
  simpa only [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm,
    Nat.card_eq_fintype_card] using
    (CharacterModule.sum_expCircle (A.toFiniteBilinearModule.pairingRestrict H (y - x))).trans
      (if_congr hker rfl rfl)
/-- Subgroup vector `a_{η, λ}^H = |H|^{-1/2} ∑_{γ ∈ H} e((γ, η)) e_{λ + γ}` in `A → ℂ`. -/
noncomputable def vecH (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (η lam : A) : A → ℂ :=
  (√(Nat.card H) : ℂ)⁻¹ •
    ∑ᶠ γ : H, expCircle (A.toFiniteBilinearModule.pairing γ η) • A.weilE (lam + γ)
/-- Explicit `finsum` formula defining `vecH`. -/
theorem vecH_def (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) (η lam : A) :
    vecH A H η lam = (√(Nat.card H) : ℂ)⁻¹ •
      ∑ᶠ γ : H, expCircle (A.toFiniteBilinearModule.pairing γ η) • A.weilE (lam + γ) := rfl
/-- When `H` carries `[Fintype H]`, `vecH` expands as a finite sum over `H`. -/
theorem vecH_eq_sum (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) [Fintype H] (η lam : A) :
    vecH A H η lam = (√(Nat.card H) : ℂ)⁻¹ •
      ∑ γ : H, expCircle (A.toFiniteBilinearModule.pairing γ η) • A.weilE (lam + γ) := by
  rw [vecH_def, finsum_eq_sum_of_fintype]
/-- Pointwise evaluation of `vecH A H η lam` at `x` when `x - lam ∈ H`. -/
@[simp] theorem vecH_apply_of_sub_mem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {η lam x : A} (hx : x - lam ∈ H) :
    vecH A H η lam x =
      (√(Nat.card H) : ℂ)⁻¹ * expCircle (A.toFiniteBilinearModule.pairing (x - lam) η) := by
  classical
  cases nonempty_fintype H
  rw [vecH_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.sum_eq_single (⟨x - lam, hx⟩ : H)
      (fun γ _ hγ ↦ by rw [Pi.smul_apply, A.weilE_ne fun h ↦
        hγ (Subtype.ext (show (γ : A) = x - lam by rw [h, add_sub_cancel_left])), smul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [add_sub_cancel]
/-- Pointwise evaluation of `vecH A H η lam` at `x` when `x - lam ∉ H`. -/
@[simp] theorem vecH_apply_of_sub_notMem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {η lam x : A} (hx : x - lam ∉ H) : vecH A H η lam x = 0 := by
  classical
  cases nonempty_fintype H
  rw [vecH_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_eq_zero, mul_zero]
  exact fun γ _ ↦ by rw [Pi.smul_apply, A.weilE_ne fun h ↦
    hx (by simpa only [show x - lam = (γ : A) by rw [h, add_sub_cancel_left]] using γ.2), smul_zero]
/-- Pointwise evaluation of `vecH A H η lam` at `lam + γ` for `γ ∈ H`. -/
theorem vecH_mem_apply {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    {η lam γ : A} (hγ : γ ∈ H) :
    vecH A H η lam (lam + γ) =
      (√(Nat.card H) : ℂ)⁻¹ * expCircle (A.toFiniteBilinearModule.pairing γ η) := by
  rw [vecH_apply_of_sub_mem (by simpa only [add_sub_cancel_left] using hγ), add_sub_cancel_left]
/-- The vector `vecH A H η lam` depends only on the coset of `η` modulo `H⊥`. -/
theorem vecH_eq_of_sub_mem_orthogonalComplement {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} {η₁ η₂ lam : A}
    (hη : η₁ - η₂ ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    vecH A H η₁ lam = vecH A H η₂ lam := by
  cases nonempty_fintype H; rw [vecH_eq_sum, vecH_eq_sum]; congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h0 := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H (η₁ - η₂)).mp hη γ γ.2
  rw [A.toFiniteBilinearModule.pairing_comm, map_sub, sub_eq_zero] at h0; rw [h0]
/-- Adding `δ ∈ H` to `lam` multiplies `vecH A H η lam` by `e(-(δ, η))`. -/
theorem vecH_add_mem {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A} (η lam : A) {δ : A}
    (hδ : δ ∈ H) :
    vecH A H η (lam + δ) =
      expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecH A H η lam := by
  ext x; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x - lam ∈ H
  · have hx' : x - (lam + δ) ∈ H := by
      simpa only [show x - (lam + δ) = (x - lam) - δ by abel] using H.sub_mem hx hδ
    rw [vecH_apply_of_sub_mem hx', vecH_apply_of_sub_mem hx,
      show x - (lam + δ) = (x - lam) - δ by abel, A.toFiniteBilinearModule.pairing_comm,
      map_sub, A.toFiniteBilinearModule.pairing_comm η (x - lam),
      A.toFiniteBilinearModule.pairing_comm η δ, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  · have hx' : x - (lam + δ) ∉ H := fun h ↦
      hx (by simpa only [show (x - (lam + δ)) + δ = x - lam by abel] using H.add_mem h hδ)
    rw [vecH_apply_of_sub_notMem hx', vecH_apply_of_sub_notMem hx, mul_zero]
/-- Hermitian inner product of two subgroup vectors `vecH A H η lam` and `vecH A H κ ν`. -/
theorem weilInner_vecH {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A) (η lam κ ν : A) :
    A.weilInner (vecH A H η lam) (vecH A H κ ν) =
      @ite ℂ (ν - lam ∈ H ∧ η - κ ∈ A.toFiniteBilinearModule.orthogonalComplement H)
        (Classical.propDecidable _)
        (expCircle (-A.toFiniteBilinearModule.pairing (ν - lam) κ)) 0 := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype H; rw [weilInner_eq_sum]
  by_cases hlam : ν - lam ∈ H
  · rw [sum_eq_sum_add_subgroup H lam _ fun x hx ↦ by
      rw [vecH_apply_of_sub_notMem hx, map_zero, zero_mul]]
    have hterm : ∀ γ : H, starRingEnd ℂ (vecH A H η lam (lam + γ)) * vecH A H κ ν (lam + γ) =
        expCircle (-A.toFiniteBilinearModule.pairing (ν - lam) κ) * ((Nat.card H : ℂ)⁻¹ *
          expCircle (A.toFiniteBilinearModule.pairing γ (κ - η))) := fun γ ↦ by
      have h2 : lam + (γ : A) - ν ∈ H := by
        simpa only [show lam + (γ : A) - ν = (γ : A) - (ν - lam) by abel] using H.sub_mem γ.2 hlam
      rw [vecH_mem_apply γ.2, vecH_apply_of_sub_mem h2, map_mul, map_inv₀, conj_ofReal,
        ← expCircle_neg, mul_mul_mul_comm, inv_sqrt_natCard_mul_self, ← AddChar.map_add_eq_mul,
        show -A.toFiniteBilinearModule.pairing (γ : A) η +
          A.toFiniteBilinearModule.pairing (lam + γ - ν) κ =
          -A.toFiniteBilinearModule.pairing (ν - lam) κ +
            A.toFiniteBilinearModule.pairing (γ : A) (κ - η) from by
          rw [show lam + (γ : A) - ν = (γ : A) + -(ν - lam) by abel,
            A.toFiniteBilinearModule.pairing_add_left, A.toFiniteBilinearModule.pairing_neg_left,
            map_sub (A.toFiniteBilinearModule.pairing (γ : A))]; abel,
        AddChar.map_add_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_expCircle_pairing_sub]
    have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    by_cases hη : η - κ ∈ A.toFiniteBilinearModule.orthogonalComplement H <;> simp [hlam, hη]
  · rw [Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx : x - lam ∈ H
      · have hx' : x - ν ∉ H := fun h ↦ hlam (by
          simpa only [show (x - lam) - (x - ν) = ν - lam by abel] using H.sub_mem hx h)
        rw [vecH_apply_of_sub_notMem hx', mul_zero]
      · rw [vecH_apply_of_sub_notMem hx, map_zero, zero_mul]]
    simp [hlam]
/-- Every subgroup vector `vecH A H η lam` has unit norm under `A.weilInner`. -/
@[simp] theorem weilInner_vecH_self {A : FiniteQuadraticModule.{u}} (H : AddSubgroup A)
    (η lam : A) : A.weilInner (vecH A H η lam) (vecH A H η lam) = 1 := by
  rw [weilInner_vecH]; simp only [sub_self, AddSubgroup.zero_mem, and_self, ite_true,
    FiniteBilinearModule.pairing_zero_left, neg_zero, AddChar.map_zero_eq_one]

section BasisVecH
variable {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) (H : AddSubgroup A)
  (sEta : (A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) → A)
  (hsEta : ∀ q, QuotientAddGroup.mk (sEta q) = q)
  (sLam : (A ⧸ H) → A) (hsLam : ∀ q, QuotientAddGroup.mk (sLam q) = q)
include hA hsEta hsLam
omit hA in
private lemma basisVecH_orthonormal
    (p q : (A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) :
    A.weilInner (vecH A H (sEta p.1) (sLam p.2)) (vecH A H (sEta q.1) (sLam q.2)) =
      @ite ℂ (p = q) (Classical.propDecidable _) 1 0 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [weilInner_vecH, ite_eq_right (fun h ↦ absurd h hpq), ite_eq_right]; rintro ⟨h1, h2⟩
    have hq1 : p.1 = q.1 := by
      rw [← hsEta p.1, ← hsEta q.1]; exact QuotientAddGroup.eq_iff_sub_mem.mpr h2
    have hq2 : q.2 = p.2 := by
      rw [← hsLam q.2, ← hsLam p.2]; exact QuotientAddGroup.eq_iff_sub_mem.mpr h1
    exact hpq (Prod.ext hq1 hq2.symm)
/-- Orthonormal basis `{vecH A H (sEta p.1) (sLam p.2)}` of `A → ℂ` for nondegenerate `A`. -/
noncomputable def basisVecH :
    Module.Basis ((A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) ℂ (A → ℂ) :=
  let : Fintype ((A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) :=
    Fintype.ofFinite _
  let v : ((A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) → (A → ℂ) :=
    fun p ↦ vecH A H (sEta p.1) (sLam p.2)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have h0 : A.weilInner (v p) (∑ q, c q • v q) = 0 := by rw [hc, weilInner_zero_right]
    simp_rw [weilInner_sum_right, weilInner_smul_right, v,
      basisVecH_orthonormal H sEta hsEta sLam hsLam] at h0
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h0; simpa using h0
  have hcard : Fintype.card ((A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) =
      Module.finrank ℂ (A → ℂ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, A.finrank_fun_eq_natCard]
    have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      A.toFiniteBilinearModule hA H
    have h1 : Nat.card (A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) = Nat.card H :=
      Nat.mul_right_cancel (Nat.card_pos (α := A.toFiniteBilinearModule.orthogonalComplement H))
        ((A.toFiniteBilinearModule.orthogonalComplement H).index_mul_card.trans hmul.symm)
    rw [h1]; exact (mul_comm _ _).trans H.index_mul_card
  basisOfLinearIndependentOfCardEqFinrank hli hcard
/-- Evaluation of the basis vector `basisVecH ... p`. -/
@[simp] theorem basisVecH_apply
    (p : (A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) :
    basisVecH hA H sEta hsEta sLam hsLam p = vecH A H (sEta p.1) (sLam p.2) := by
  let : Fintype ((A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) :=
    Fintype.ofFinite _
  dsimp only [basisVecH]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) p
/-- Orthonormality of `basisVecH` under `A.weilInner`. -/
theorem weilInner_basisVecH
    (p q : (A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) × (A ⧸ H)) :
    A.weilInner (basisVecH hA H sEta hsEta sLam hsLam p)
        (basisVecH hA H sEta hsEta sLam hsLam q) =
      @ite ℂ (p = q) (Classical.propDecidable _) 1 0 := by
  rw [basisVecH_apply, basisVecH_apply]; exact basisVecH_orthonormal H sEta hsEta sLam hsLam p q

end BasisVecH

end SubgroupVectors

/-! ## Trivial-subgroup specialization and Weil generator actions -/

section TrivialSubgroupAndGenerators
/-- For `⊥`, `vecH A ⊥ η γ` equals `A.weilE γ` independently of `η`. -/
@[simp] theorem vecH_bot (A : FiniteQuadraticModule.{u}) (η γ : A) :
    vecH A ⊥ η γ = A.weilE γ := by
  classical
  ext x; by_cases hx : x = γ
  · subst hx; rw [vecH_apply_of_sub_mem (by simp), A.weilE_self, AddSubgroup.card_bot, sub_self,
      FiniteBilinearModule.pairing_zero_left]; simp
  · exact (vecH_apply_of_sub_notMem fun h ↦
      hx (sub_eq_zero.mp (AddSubgroup.mem_bot.mp h))).trans (A.weilE_ne hx).symm
/-- Specialization of `mpT` to `H = ⊥`: `ρ_A(T) a_{η, γ}^{⊥} = e(q(γ)) a_{η + γ, γ}^{⊥}`. -/
theorem weilRep_mpT_vecH_bot {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) (η γ : A) :
    weilRep hA mpT (vecH A ⊥ η γ) = expCircle (A.quadratic γ) • vecH A ⊥ (η + γ) γ := by
  rw [vecH_bot, vecH_bot, weilRep_weilE_mpT]
/-- Specialization of `mpS` to `H = ⊥`: `ρ_A(S) a_{η, γ}^{⊥} = e(-sgn(A)/8) a_{-γ, 0}^{⊤}`. -/
theorem weilRep_mpS_vecH_bot {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) (η γ : A) :
    weilRep hA mpS (vecH A ⊥ η γ) =
      expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • vecH A ⊤ (-γ) 0 := by
  cases nonempty_fintype A; cases nonempty_fintype (⊤ : AddSubgroup A)
  rw [vecH_bot, weilRep_weilE_mpS, vecH_eq_sum, AddSubgroup.card_top, smul_smul]; congr 1
  refine (Fintype.sum_equiv (AddSubgroup.topEquiv).toEquiv _ _ fun δ ↦ ?_).symm
  simp only [zero_add, FiniteBilinearModule.pairing_neg_right,
    A.toFiniteBilinearModule.pairing_comm]; rfl

end TrivialSubgroupAndGenerators

/-! ## Quasi-isotropic subgroups, `xiH`, `isotropicPart`, and `xiLH` -/

section QuasiIsotropic
/-- A subgroup `H ≤ A` is quasi-isotropic if the polar pairing vanishes identically on `H × H`. -/
def IsQuasiIsotropic (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) : Prop :=
  A.toFiniteBilinearModule.IsIsotropic H
/-- Definitional characterization of `IsQuasiIsotropic`. -/
theorem isQuasiIsotropic_def (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A) :
    IsQuasiIsotropic A H ↔ A.toFiniteBilinearModule.IsIsotropic H := Iff.rfl

private lemma isQuasiIsotropic_pairing {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) :
    ∀ x ∈ H, ∀ y ∈ H, A.toFiniteBilinearModule.pairing x y = 0 :=
  (A.toFiniteBilinearModule.isIsotropic_def (H := H)).mp ((isQuasiIsotropic_def A H).mp hH)

private lemma exists_pairing_eq_of_addHom {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (f : A → AddCircle (1 : ℚ)) (hf0 : f 0 = 0)
    (hf : ∀ γ ∈ H, ∀ δ ∈ H, f (γ + δ) = f γ + f δ) :
    ∃ ξ : A, ∀ γ ∈ H, f γ = A.toFiniteBilinearModule.pairing γ ξ := by
  let χ : CharacterModule H :=
    { toFun := fun γ ↦ f γ.1, map_zero' := hf0, map_add' := fun γ δ ↦ hf γ.1 γ.2 δ.1 δ.2 }
  obtain ⟨ξ, hξ⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
    A.toFiniteBilinearModule hA H χ
  exact ⟨ξ, fun γ hγ ↦ by
    have hval := DFunLike.congr_fun hξ ⟨γ, hγ⟩
    rw [FiniteBilinearModule.pairingRestrict_apply, A.toFiniteBilinearModule.pairing_comm] at hval
    exact hval.symm⟩
/-- A subgroup `H ≤ A` is quasi-isotropic if and only if `H ≤ H⊥`. -/
theorem isQuasiIsotropic_iff_le_orthogonalComplement (A : FiniteQuadraticModule.{u})
    (H : AddSubgroup A) :
    IsQuasiIsotropic A H ↔ H ≤ A.toFiniteBilinearModule.orthogonalComplement H :=
  A.toFiniteBilinearModule.isIsotropic_iff_le_orthogonalComplement H
/-- Every quadratically isotropic subgroup is quasi-isotropic. -/
theorem IsIsotropic.isQuasiIsotropic {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : A.IsIsotropic H) : IsQuasiIsotropic A H := hH.toFiniteBilinearModule
/-- Existence of a linearizing vector `ξ ∈ A` characterizes quasi-isotropy for nondegenerate `A`. -/
theorem isQuasiIsotropic_iff_exists_pairing_eq_quadratic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    IsQuasiIsotropic A H ↔
      ∃ ξ : A, ∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ := by
  rw [isQuasiIsotropic_def, A.toFiniteBilinearModule.isIsotropic_def]; constructor
  · intro hH; exact exists_pairing_eq_of_addHom hA A.quadratic A.quadratic.map_zero
      fun γ hγ δ hδ ↦ by rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
        hH γ hγ δ hδ, add_zero]
  · rintro ⟨ξ, hξ⟩ γ hγ δ hδ; rw [← A.polar_eq_pairing, QuadraticMap.polar,
      hξ (γ + δ) (H.add_mem hγ hδ), hξ γ hγ, hξ δ hδ, A.toFiniteBilinearModule.pairing_add_left]
    abel

section XiHSection
variable {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
  {H : AddSubgroup A} (hH : IsQuasiIsotropic A H)
/-- Chosen vector `ξ_H ∈ A` representing `q|_H` via `q(γ) = b(γ, ξ_H)` for quasi-isotropic `H`. -/
noncomputable def xiH : A :=
  Classical.choose ((isQuasiIsotropic_iff_exists_pairing_eq_quadratic hA H).mp hH)
/-- Defining pairing property `q(γ) = b(γ, ξ_H)` for `γ ∈ H`. -/
theorem xiH_spec : ∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ (xiH hA hH) :=
  Classical.choose_spec ((isQuasiIsotropic_iff_exists_pairing_eq_quadratic hA H).mp hH)
/-- Any two representatives of `q|_H` via pairing agree modulo `H⊥`. -/
theorem xiH_unique_mod_orthogonalComplement {ξ' : A}
    (hξ' : ∀ γ ∈ H, A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ') :
    ξ' - xiH hA hH ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, map_sub, ← hξ' γ hγ, ← xiH_spec hA hH γ hγ, sub_self]
/-- Twice `xiH hA hH` lies in `H⊥`. -/
theorem two_nsmul_xiH_mem_orthogonalComplement :
    2 • xiH hA hH ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm,
    ← xiH_spec hA hH γ hγ, ← QuadraticMap.polar_self, A.polar_eq_pairing,
    isQuasiIsotropic_pairing hH γ hγ γ hγ]
/-- `xiH hA hH` lies in `H⊥` if and only if `H` is quadratically isotropic. -/
theorem xiH_mem_orthogonalComplement_iff_isIsotropic :
    xiH hA hH ∈ A.toFiniteBilinearModule.orthogonalComplement H ↔ A.IsIsotropic H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff, A.isIsotropic_def]
  exact forall₂_congr fun γ hγ ↦ by
    rw [A.toFiniteBilinearModule.pairing_comm, ← xiH_spec hA hH γ hγ]
/-- Order of `ξ_H + H⊥` in `A ⧸ H⊥` is `1` if `H` is isotropic and `2` otherwise. -/
theorem addOrderOf_quotientMk_xiH :
    addOrderOf (QuotientAddGroup.mk (xiH hA hH) :
      A ⧸ A.toFiniteBilinearModule.orthogonalComplement H) =
      @ite ℕ (A.IsIsotropic H) (Classical.propDecidable _) 1 2 := by
  let q : A ⧸ A.toFiniteBilinearModule.orthogonalComplement H := QuotientAddGroup.mk (xiH hA hH)
  have hdvd : addOrderOf q ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero <| by
    change QuotientAddGroup.mk (2 • xiH hA hH) = 0
    rw [QuotientAddGroup.eq_zero_iff]; exact two_nsmul_xiH_mem_orthogonalComplement hA hH
  have hq1 : q = 0 ↔ A.IsIsotropic H := by
    change QuotientAddGroup.mk (xiH hA hH) = 0 ↔ A.IsIsotropic H
    rw [QuotientAddGroup.eq_zero_iff]; exact xiH_mem_orthogonalComplement_iff_isIsotropic hA hH
  by_cases hiso : A.IsIsotropic H
  · rw [ite_eq_left hiso, AddMonoid.addOrderOf_eq_one_iff]; exact hq1.mpr hiso
  · rw [ite_eq_right hiso]
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) (mt hq1.mp hiso)
    · exact h2'

end XiHSection
/-- Maximal isotropic subgroup `H₀ = {γ ∈ H | q(γ) = 0}` inside quasi-isotropic `H ≤ A`. -/
def isotropicPart {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) : AddSubgroup A where
  carrier := {γ ∈ H | A.quadratic γ = 0}
  zero_mem' := ⟨H.zero_mem, A.quadratic.map_zero⟩
  add_mem' {x y} hx hy := ⟨H.add_mem hx.1 hy.1, by
    rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
      isQuasiIsotropic_pairing hH x hx.1 y hy.1, hx.2, hy.2, add_zero, add_zero]⟩
  neg_mem' {x} hx := ⟨H.neg_mem hx.1, by rw [QuadraticMap.map_neg, hx.2]⟩
/-- Membership criterion for `isotropicPart hH`. -/
@[simp] theorem mem_isotropicPart_iff {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (γ : A) :
    γ ∈ isotropicPart hH ↔ γ ∈ H ∧ A.quadratic γ = 0 := Iff.rfl
/-- `isotropicPart hH` is contained in `H`. -/
theorem isotropicPart_le {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) : isotropicPart hH ≤ H := fun _ hγ ↦ hγ.1
/-- `isotropicPart hH` is quadratically isotropic. -/
theorem isIsotropic_isotropicPart {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) : A.IsIsotropic (isotropicPart hH) :=
  A.isIsotropic_def.mpr fun _ hγ ↦ hγ.2
/-- When `H` is already isotropic, `isotropicPart hH` equals `H`. -/
theorem isotropicPart_eq_self_of_isIsotropic {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (hiso : A.IsIsotropic H) : isotropicPart hH = H :=
  le_antisymm (isotropicPart_le hH) fun γ hγ ↦ ⟨hγ, A.isIsotropic_def.mp hiso γ hγ⟩
/-- `isotropicPart hH` contains every quadratically isotropic subgroup of `H`. -/
theorem maximal_isotropicPart {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) {K : AddSubgroup A} (hKH : K ≤ H) (hK : A.IsIsotropic K) :
    K ≤ isotropicPart hH := fun γ hγ ↦ ⟨hKH hγ, A.isIsotropic_def.mp hK γ hγ⟩

private lemma addCircle_two_nsmul_eq_zero_iff (x : AddCircle (1 : ℚ)) :
    2 • x = 0 ↔ x = 0 ∨ x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
  ⟨fun hx ↦ AddCircle.eq_zero_or_eq_coe_period_div_two (1 : ℚ) (by norm_num)
      (by simpa [ofNat_zsmul] using hx),
    by rintro (rfl | rfl); · simp
       · exact AddCircle.zsmul_coe_eq_zero (k := 2) (c := 1) (by norm_num)⟩

private lemma two_nsmul_quadratic_of_quasiIsotropic {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) {γ : A} (hγ : γ ∈ H) :
    2 • A.quadratic γ = 0 := by
  rw [← QuadraticMap.polar_self, A.polar_eq_pairing, isQuasiIsotropic_pairing hH γ hγ γ hγ]
/-- If quasi-isotropic `H` is not isotropic, `isotropicPart hH` has index `2` in `H`. -/
theorem index_isotropicPart_of_not_isIsotropic {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (hnot : ¬ A.IsIsotropic H) :
    Nat.card H = 2 * Nat.card (isotropicPart hH) := by
  let qHom : H →+ AddCircle (1 : ℚ) :=
    { toFun := fun γ ↦ A.quadratic γ.1, map_zero' := A.quadratic.map_zero
      map_add' := fun γ δ ↦ by
        rw [AddSubgroup.coe_add, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
          isQuasiIsotropic_pairing hH γ.1 γ.2 δ.1 δ.2, add_zero] }
  have hrange : qHom.range = AddSubgroup.zmultiples ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      rcases (addCircle_two_nsmul_eq_zero_iff (qHom γ)).mp
          (two_nsmul_quadratic_of_quasiIsotropic hH γ.2) with h0 | h12
      · rw [h0]; exact AddSubgroup.zero_mem _
      · rw [h12]; exact AddSubgroup.mem_zmultiples _
    · rw [AddSubgroup.zmultiples_le]
      obtain ⟨γ, hγ⟩ : ∃ γ : H, A.quadratic γ.1 ≠ 0 := by
        by_contra h; push Not at h; exact hnot (A.isIsotropic_def.mpr fun x hx ↦ h ⟨x, hx⟩)
      exact ⟨γ, (addCircle_two_nsmul_eq_zero_iff (qHom γ)).mp
        (two_nsmul_quadratic_of_quasiIsotropic hH γ.2) |>.resolve_left hγ⟩
  have hcardRange : Nat.card qHom.range = 2 := by
    have htor := AddCircle.torsionBy_eq_zmultiples (p := (1 : ℚ)) (n := 2) (by norm_num)
    norm_num at htor; rw [hrange, ← htor]; exact AddCircle.natCard_torsionBy (1 : ℚ) (n := 2)
  have hcardKer : Nat.card qHom.ker = Nat.card (isotropicPart hH) := by
    rw [show qHom.ker = (isotropicPart hH).addSubgroupOf H by
      ext γ; simp [qHom, AddSubgroup.mem_addSubgroupOf]]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (isotropicPart_le hH)).toEquiv
  have hmul := AddSubgroup.card_ker_mul_card_range qHom
  rw [hcardKer, hcardRange, mul_comm] at hmul; exact hmul.symm
/-- The orthogonal complement `(isotropicPart hH)⊥` is `H⊥ ∪ (xiH hA hH + H⊥)`. -/
theorem orthogonalComplement_isotropicPart {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : IsQuasiIsotropic A H) (x : A) :
    x ∈ A.toFiniteBilinearModule.orthogonalComplement (isotropicPart hH) ↔
      x ∈ A.toFiniteBilinearModule.orthogonalComplement H ∨
        x - xiH hA hH ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  constructor
  · intro hx; by_cases hiso : A.IsIsotropic H
    · left; rwa [← isotropicPart_eq_self_of_isIsotropic hH hiso]
    · obtain ⟨γ₀, hγ₀, hq₀⟩ : ∃ γ₀ ∈ H, A.quadratic γ₀ ≠ 0 := by
        by_contra h; push Not at h; exact hiso (A.isIsotropic_def.mpr h)
      have hx_mem := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff _ x).mp hx
      have hq_half : ∀ γ ∈ H, γ ∉ isotropicPart hH →
          A.quadratic γ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := fun γ hγ hn ↦
        (addCircle_two_nsmul_eq_zero_iff _).mp
          (two_nsmul_quadratic_of_quasiIsotropic hH hγ) |>.resolve_left (fun h ↦ hn ⟨hγ, h⟩)
      have h2b : 2 • A.toFiniteBilinearModule.pairing x γ₀ = 0 := by
        have hb := hx_mem (2 • γ₀) ⟨H.nsmul_mem hγ₀ 2, by
          rw [two_nsmul, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
            isQuasiIsotropic_pairing hH γ₀ hγ₀ γ₀ hγ₀, add_zero, ← two_nsmul,
            two_nsmul_quadratic_of_quasiIsotropic hH hγ₀]⟩
        rwa [A.toFiniteBilinearModule.pairing_comm, A.toFiniteBilinearModule.pairing_nsmul_left,
          A.toFiniteBilinearModule.pairing_comm] at hb
      have hdiff : ∀ γ ∈ H, γ ∉ isotropicPart hH → γ - γ₀ ∈ isotropicPart hH := fun γ hγ hn ↦
        ⟨H.sub_mem hγ hγ₀, by
          rw [sub_eq_add_neg, QuadraticMap.map_add A.quadratic, QuadraticMap.map_neg A.quadratic,
            A.polar_eq_pairing, A.toFiniteBilinearModule.pairing_neg_right,
            isQuasiIsotropic_pairing hH γ hγ γ₀ hγ₀, neg_zero, add_zero, hq_half γ hγ hn,
            hq_half γ₀ hγ₀ (fun h ↦ hq₀ h.2), ← AddCircle.coe_add,
            show (1 / 2 : ℚ) + 1 / 2 = (1 : ℚ) by norm_num, AddCircle.coe_period]⟩
      rcases (addCircle_two_nsmul_eq_zero_iff _).mp h2b with hb0 | hb12
      · left; rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
        by_cases hm : γ ∈ isotropicPart hH; · exact hx_mem γ hm
        · have hs := hx_mem (γ - γ₀) (hdiff γ hγ hm); rwa [map_sub, hb0, sub_zero] at hs
      · right; rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
        rw [A.toFiniteBilinearModule.pairing_comm, map_sub, ← xiH_spec hA hH γ hγ,
          A.toFiniteBilinearModule.pairing_comm γ x]
        by_cases hm : γ ∈ isotropicPart hH; · rw [hx_mem γ hm, hm.2, sub_zero]
        · have hs := hx_mem (γ - γ₀) (hdiff γ hγ hm); rw [map_sub, sub_eq_zero] at hs
          rw [hs, hb12, hq_half γ hγ hm, sub_self]
  · rintro (hx | hx)
    · exact A.toFiniteBilinearModule.orthogonalComplement_anti (isotropicPart_le hH) hx
    · rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
      have hsub := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H (x - xiH hA hH)).mp
        hx γ hγ.1
      rwa [A.toFiniteBilinearModule.pairing_comm, map_sub, ← xiH_spec hA hH γ hγ.1,
        A.toFiniteBilinearModule.pairing_comm γ x, hγ.2, sub_zero] at hsub

section XiLHSection
variable {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {H : AddSubgroup A} {l : ℤ}
  (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0)
include hA hl
/-- Existence of an `l`-linearizing vector `ξ` when `l • b` vanishes on `H × H`. -/
theorem exists_pairing_eq_zsmul_quadratic :
    ∃ ξ : A, ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ :=
  exists_pairing_eq_of_addHom hA (fun γ ↦ l • A.quadratic γ) (by simp) fun γ hγ δ hδ ↦ by
    rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add, smul_add,
      hl γ hγ δ hδ, add_zero]
/-- Chosen vector `ξ_{l, H} ∈ A` representing `l • q|_H` via `l • q(γ) = b(γ, ξ_{l, H})`. -/
noncomputable def xiLH : A := Classical.choose (exists_pairing_eq_zsmul_quadratic hA hl)
/-- Defining pairing property `l • q(γ) = b(γ, ξ_{l, H})` for `γ ∈ H`. -/
theorem xiLH_spec : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ (xiLH hA hl) :=
  Classical.choose_spec (exists_pairing_eq_zsmul_quadratic hA hl)
/-- Any two representatives of `l • q|_H` via pairing agree modulo `H⊥`. -/
theorem xiLH_unique_mod_orthogonalComplement {ξ' : A}
    (hξ' : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ') :
    ξ' - xiLH hA hl ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  rw [A.toFiniteBilinearModule.pairing_comm, map_sub, ← hξ' γ hγ, ← xiLH_spec hA hl γ hγ, sub_self]

end XiLHSection

end QuasiIsotropic

/-! ## Weil generator actions on `vecH` and `SL(2, ℤ)` index action -/

section WeilActionOnVecH
/-- Action of `mpS`: `ρ_A(S) a_{η, λ}^H = e(-sgn(A)/8) e(-(λ, η)) a_{-λ, η}^{H⊥}`. -/
theorem weilRep_mpS_vecH {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (η lam : A) :
    weilRep hA mpS (vecH A H η lam) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-A.toFiniteBilinearModule.pairing lam η)) •
        vecH A (A.toFiniteBilinearModule.orthogonalComplement H) (-lam) η := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype H; ext β
  rw [weilRep_mpS, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, A.weilS_apply,
    Pi.smul_apply, smul_eq_mul, finsum_eq_sum_of_fintype,
    sum_eq_sum_add_subgroup H lam _ fun y hy ↦ by rw [vecH_apply_of_sub_notMem hy, mul_zero]]
  have hterm : ∀ γ : H,
      expCircle (-A.toFiniteBilinearModule.pairing β (lam + γ)) * vecH A H η lam (lam + γ) =
        ((√(Nat.card H) : ℂ)⁻¹ * expCircle (-A.toFiniteBilinearModule.pairing lam β)) *
          expCircle (A.toFiniteBilinearModule.pairing γ (η - β)) := fun γ ↦ by
    rw [vecH_mem_apply γ.2, mul_left_comm, ← AddChar.map_add_eq_mul,
      show -A.toFiniteBilinearModule.pairing β (lam + γ) +
          A.toFiniteBilinearModule.pairing (γ : A) η =
          -A.toFiniteBilinearModule.pairing lam β +
            A.toFiniteBilinearModule.pairing (γ : A) (η - β) from by
        rw [A.toFiniteBilinearModule.pairing_add_right, A.toFiniteBilinearModule.pairing_comm β lam,
          A.toFiniteBilinearModule.pairing_comm β (γ : A),
          map_sub (A.toFiniteBilinearModule.pairing (γ : A))]; abel,
      AddChar.map_add_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_expCircle_pairing_sub]
  by_cases hβ : β - η ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [ite_eq_left hβ, vecH_apply_of_sub_mem hβ]
    have hsqrtA := sqrt_natCard_eq_mul
      (FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
        A.toFiniteBilinearModule hA H)
    have hneA : (√(Nat.card A) : ℂ) ≠ 0 := by simp
    have hneH : (√(Nat.card H) : ℂ) ≠ 0 := by simp
    have hneHperp : (√(Nat.card (A.toFiniteBilinearModule.orthogonalComplement H)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
        (Nat.card_pos (α := A.toFiniteBilinearModule.orthogonalComplement H))))
    have hcardH : (Nat.card H : ℂ) = (√(Nat.card H) : ℂ) * (√(Nat.card H) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
    have hexp : expCircle (-A.toFiniteBilinearModule.pairing lam β) =
        expCircle (-A.toFiniteBilinearModule.pairing lam η) *
          expCircle (A.toFiniteBilinearModule.pairing (β - η) (-lam)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1
      rw [A.toFiniteBilinearModule.pairing_neg_right, A.toFiniteBilinearModule.pairing_comm _ lam,
        map_sub (A.toFiniteBilinearModule.pairing lam)]; abel
    rw [hexp, hsqrtA, hcardH]; field_simp
  · rw [ite_eq_right hβ, vecH_apply_of_sub_notMem hβ]; simp
/-- Action of `mpT ^ l` on `vecH A H η lam` using any `l`-linearizing vector `ξ` for `H`. -/
theorem weilRep_mpT_zpow_vecH_of_xi {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (η lam : A) {l : ℤ} {ξ : A}
    (hξ : ∀ γ ∈ H, l • A.quadratic γ = A.toFiniteBilinearModule.pairing γ ξ) :
    weilRep hA (mpT ^ l) (vecH A H η lam) =
      expCircle (l • A.quadratic lam) • vecH A H (η + l • lam + ξ) lam := by
  cases nonempty_fintype H
  rw [vecH_eq_sum, vecH_eq_sum, map_smul, map_sum, smul_comm]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, weilRep_weilE_mpT_zpow, smul_smul, smul_smul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]; congr 2
  rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add, smul_add, hξ γ γ.2,
    A.toFiniteBilinearModule.pairing_comm lam (γ : A),
    ← map_zsmul (A.toFiniteBilinearModule.pairing γ) l lam,
    map_add (A.toFiniteBilinearModule.pairing γ), map_add (A.toFiniteBilinearModule.pairing γ)]
  abel
/-- Action of `mpT ^ l` on `vecH A H η lam` with the canonical vector `xiLH hA hl`. -/
theorem weilRep_mpT_zpow_vecH {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (η lam : A) {l : ℤ}
    (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0) :
    weilRep hA (mpT ^ l) (vecH A H η lam) =
      expCircle (l • A.quadratic lam) • vecH A H (η + l • lam + xiLH hA hl) lam :=
  weilRep_mpT_zpow_vecH_of_xi hA H η lam (xiLH_spec hA hl)
/-- Left action of `SL(2, ℤ)` on `A × A` by `M (η, λ) = (M₀₀ η + M₀₁ λ, M₁₀ η + M₁₁ λ)`. -/
def sl2zVecAct {A : Type*} [AddCommGroup A] (M : SL(2, ℤ)) (v : A × A) : A × A :=
  (M 0 0 • v.1 + M 0 1 • v.2, M 1 0 • v.1 + M 1 1 • v.2)
/-- Definitional expansion of `sl2zVecAct M v`. -/
theorem sl2zVecAct_def {A : Type*} [AddCommGroup A] (M : SL(2, ℤ)) (v : A × A) :
    sl2zVecAct M v = (M 0 0 • v.1 + M 0 1 • v.2, M 1 0 • v.1 + M 1 1 • v.2) := rfl
/-- Left action of `Mp2Z` on `A × A` factoring through `toSL2Z : Mp2Z →* SL(2, ℤ)`. -/
noncomputable def mp2zVecAct {A : Type*} [AddCommGroup A] (ξ : Mp2Z) (v : A × A) : A × A :=
  sl2zVecAct (toSL2Z ξ) v
/-- Definitional equality relating `mp2zVecAct` to `sl2zVecAct (toSL2Z ξ)`. -/
theorem mp2zVecAct_def {A : Type*} [AddCommGroup A] (ξ : Mp2Z) (v : A × A) :
    mp2zVecAct ξ v = sl2zVecAct (toSL2Z ξ) v := rfl
/-- `sl2zVecAct` of the identity matrix is the identity. -/
@[simp] theorem sl2zVecAct_one {A : Type*} [AddCommGroup A] (v : A × A) :
    sl2zVecAct (1 : SL(2, ℤ)) v = v := by simp [sl2zVecAct]
/-- `sl2zVecAct` is a left group action of `SL(2, ℤ)` on `A × A`. -/
theorem sl2zVecAct_mul {A : Type*} [AddCommGroup A] (M N : SL(2, ℤ)) (v : A × A) :
    sl2zVecAct (M * N) v = sl2zVecAct M (sl2zVecAct N v) := by
  simp only [sl2zVecAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    smul_add, add_smul, mul_smul]; ext <;> abel_nf
/-- Action of `ModularGroup.S` on `(η, lam)` is `(-lam, η)`. -/
@[simp] theorem sl2zVecAct_S {A : Type*} [AddCommGroup A] (v : A × A) :
    sl2zVecAct ModularGroup.S v = (-v.2, v.1) := by simp [sl2zVecAct, ModularGroup.coe_S]
/-- Action of `ModularGroup.T ^ l` on `(η, lam)` is `(η + l • lam, lam)`. -/
@[simp] theorem sl2zVecAct_T_zpow {A : Type*} [AddCommGroup A] (l : ℤ) (v : A × A) :
    sl2zVecAct (ModularGroup.T ^ l) v = (v.1 + l • v.2, v.2) := by
  simp [sl2zVecAct, ModularGroup.coe_T_zpow]
/-- Pair-indexed `mpS`-action formula on `vecH`. -/
theorem weilRep_mpS_vecH_pair {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (v : A × A) :
    weilRep hA mpS (vecH A H v.1 v.2) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) *
        expCircle (-A.toFiniteBilinearModule.pairing v.2 v.1)) •
        vecH A (A.toFiniteBilinearModule.orthogonalComplement H)
          (sl2zVecAct ModularGroup.S v).1 (sl2zVecAct ModularGroup.S v).2 := by
  rw [sl2zVecAct_S]; exact weilRep_mpS_vecH hA H v.1 v.2
/-- Pair-indexed `mpT ^ l`-action formula on `vecH`. -/
theorem weilRep_mpT_zpow_vecH_pair {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (H : AddSubgroup A) (v : A × A) {l : ℤ}
    (hl : ∀ γ ∈ H, ∀ δ ∈ H, l • A.toFiniteBilinearModule.pairing γ δ = 0) :
    weilRep hA (mpT ^ l) (vecH A H v.1 v.2) =
      expCircle (l • A.quadratic v.2) •
        vecH A H ((sl2zVecAct (ModularGroup.T ^ l) v).1 + xiLH hA hl)
          (sl2zVecAct (ModularGroup.T ^ l) v).2 := by
  rw [sl2zVecAct_T_zpow]; exact weilRep_mpT_zpow_vecH hA H v.1 v.2 hl

end WeilActionOnVecH

/-! ## Isometric isotropic induction `arrowOp` and tower composition -/

section ArrowOperator
/-- Isometric induction `↑_H : (H⊥ / H → ℂ) →ₗ[ℂ] (A → ℂ)`, normalized by `|H|^{-1/2}`. -/
noncomputable def arrowOp (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) : (A.orthogonalQuotient H hH → ℂ) →ₗ[ℂ] (A → ℂ) :=
  (√(Nat.card H) : ℂ)⁻¹ • A.isotropicInd hH
/-- Definitional scalar-multiple formula expressing `arrowOp` via `A.isotropicInd`. -/
theorem arrowOp_def (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    arrowOp A hH = (√(Nat.card H) : ℂ)⁻¹ • A.isotropicInd hH := rfl
/-- Evaluation of `arrowOp` on `e_μ` of `H⊥ / H`, producing `vecH A H η lam`. -/
theorem arrowOp_weilE {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : A.IsIsotropic H) {η lam : A}
    (hη : η ∈ A.toFiniteBilinearModule.orthogonalComplement H)
    (hlam : lam ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    arrowOp A hH ((A.orthogonalQuotient H hH).weilE
      (A.orthogonalQuotientMk H hH ⟨lam, hlam⟩)) = vecH A H η lam := by
  classical
  ext x; rw [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [A.isotropicInd_apply_of_mem hH _ hx, weilE_apply, A.orthogonalQuotientMk_eq_iff H hH]
    by_cases hsub : x - lam ∈ H
    · rw [ite_eq_left hsub, mul_one, vecH_apply_of_sub_mem hsub,
        A.toFiniteBilinearModule.pairing_comm,
        (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H η).mp hη (x - lam) hsub,
        AddChar.map_zero_eq_one, mul_one]
    · rw [ite_eq_right hsub, mul_zero, vecH_apply_of_sub_notMem hsub]
  · rw [A.isotropicInd_apply_of_notMem hH _ hx, mul_zero]
    exact (vecH_apply_of_sub_notMem fun hmem ↦ hx <| by
      simpa only [show lam + (x - lam) = x by abel] using
        (A.toFiniteBilinearModule.orthogonalComplement H).add_mem
          hlam (hH.le_orthogonalComplement A hmem)).symm
/-- `arrowOp A hH` is an isometric linear embedding for `weilInner`. -/
@[simp] theorem weilInner_arrowOp {A : FiniteQuadraticModule.{u}} {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (φ ψ : A.orthogonalQuotient H hH → ℂ) :
    A.weilInner (arrowOp A hH φ) (arrowOp A hH ψ) =
      (A.orthogonalQuotient H hH).weilInner φ ψ := by
  rw [arrowOp_def]; simp only [LinearMap.smul_apply]
  rw [weilInner_smul_left, weilInner_smul_right, A.weilInner_isotropicInd hH]
  have hres := DFunLike.congr_fun (A.isotropicRes_comp_isotropicInd hH) ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hres
  rw [hres, weilInner_smul_right, map_inv₀, conj_ofReal, ← mul_assoc (√(Nat.card H) : ℂ)⁻¹,
    inv_sqrt_natCard_mul_self, ← mul_assoc (Nat.card H : ℂ)⁻¹,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
/-- `arrowOp A hH` intertwines the metaplectic Weil representations of `H⊥ / H` and `A`. -/
theorem weilRep_comp_arrowOp {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) (ξ : Mp2Z) :
    weilRep hA ξ ∘ₗ arrowOp A hH =
      arrowOp A hH ∘ₗ weilRep (hA.isNondegenerate_orthogonalQuotient A hH) ξ := by
  rw [arrowOp_def, LinearMap.comp_smul, LinearMap.smul_comp, weilRep_comp_isotropicInd]

private lemma natCard_map_orthogonalQuotientMk {A : FiniteQuadraticModule.{u}} {J H : AddSubgroup A}
    (hJ : A.IsIsotropic J) (hJH : J ≤ H)
    (hHJ : H ≤ A.toFiniteBilinearModule.orthogonalComplement J) :
    Nat.card J * Nat.card ((H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)).map
      (A.orthogonalQuotientMk J hJ)) = Nat.card H := by
  let S := H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)
  let f : S →+ A.orthogonalQuotient J hJ := (A.orthogonalQuotientMk J hJ).comp S.subtype
  have hrange : f.range = S.map (A.orthogonalQuotientMk J hJ) := by ext q; simp [f, S]
  have hS : Nat.card S = Nat.card H :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hHJ).toEquiv
  have hker : Nat.card f.ker = Nat.card J := Nat.card_congr
    { toFun := fun x ↦ ⟨(x.1 : A), (A.orthogonalQuotientMk_eq_zero_iff J hJ x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1, hHJ (hJH y.2)⟩, hJH y.2⟩,
        (A.orthogonalQuotientMk_eq_zero_iff J hJ _).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmul := AddSubgroup.card_ker_mul_card_range f; rwa [hrange, hker, hS] at hmul
/-- Compatibility of `arrowOp` with `vecH`: for `J ≤ H ≤ J⊥`, `↑_J` maps `vecH` of `H/J`. -/
theorem arrowOp_vecH {A : FiniteQuadraticModule.{u}} {J H : AddSubgroup A}
    (hJ : A.IsIsotropic J) (hJH : J ≤ H)
    (hHJ : H ≤ A.toFiniteBilinearModule.orthogonalComplement J) {η lam : A}
    (hη : η ∈ A.toFiniteBilinearModule.orthogonalComplement J)
    (hlam : lam ∈ A.toFiniteBilinearModule.orthogonalComplement J) :
    arrowOp A hJ (vecH (A.orthogonalQuotient J hJ)
      ((H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)).map
        (A.orthogonalQuotientMk J hJ))
      (A.orthogonalQuotientMk J hJ ⟨η, hη⟩)
      (A.orthogonalQuotientMk J hJ ⟨lam, hlam⟩)) = vecH A H η lam := by
  let Kbar := (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)).map
    (A.orthogonalQuotientMk J hJ)
  ext x; rw [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement J
  · rw [A.isotropicInd_apply_of_mem hJ _ hx]
    have hmk := orthogonalQuotientMk_mem_map_addSubgroupOf_iff hJ hJH
      ⟨x - lam, (A.toFiniteBilinearModule.orthogonalComplement J).sub_mem hx hlam⟩
    have hdiff_eq := (map_sub (A.orthogonalQuotientMk J hJ) ⟨x, hx⟩ ⟨lam, hlam⟩).symm
    by_cases hsub : x - lam ∈ H
    · have hsub' : A.orthogonalQuotientMk J hJ ⟨x, hx⟩ -
          A.orthogonalQuotientMk J hJ ⟨lam, hlam⟩ ∈ Kbar := hdiff_eq ▸ hmk.mpr hsub
      rw [vecH_apply_of_sub_mem hsub', vecH_apply_of_sub_mem hsub, hdiff_eq,
        A.orthogonalQuotient_pairing_mk, AddSubgroup.coe_sub,
        sqrt_natCard_eq_mul (natCard_map_orthogonalQuotientMk hJ hJH hHJ), mul_inv]; ring
    · have hsub' : A.orthogonalQuotientMk J hJ ⟨x, hx⟩ -
          A.orthogonalQuotientMk J hJ ⟨lam, hlam⟩ ∉ Kbar := fun hm ↦ hsub (hmk.mp (hdiff_eq ▸ hm))
      rw [vecH_apply_of_sub_notMem hsub', vecH_apply_of_sub_notMem hsub, mul_zero]
  · rw [A.isotropicInd_apply_of_notMem hJ _ hx, mul_zero]
    exact (vecH_apply_of_sub_notMem fun hm ↦ hx <| by
      simpa only [show lam + (x - lam) = x by abel] using
        (A.toFiniteBilinearModule.orthogonalComplement J).add_mem hlam (hHJ hm)).symm
/-- Composition law `↑_H = ↑_J ∘ ↑_{H/J}` for nested isotropic subgroups `J ≤ H`. -/
theorem arrowOp_comp_arrowOp {A : FiniteQuadraticModule.{u}} {J H : AddSubgroup A}
    (hJ : A.IsIsotropic J) (hH : A.IsIsotropic H) (hJH : J ≤ H) :
    arrowOp A hH ∘ₗ (isometryLinearEquiv
      (orthogonalQuotientTowerIsometry hJ hH hJH)).toLinearMap =
      arrowOp A hJ ∘ₗ arrowOp (A.orthogonalQuotient J hJ)
        (IsIsotropic.map_orthogonalQuotientMk hH hJ) := by
  let Kbar := (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)).map
    (A.orthogonalQuotientMk J hJ)
  have hHJ := IsIsotropic.le_orthogonalComplement_of_le hH hJH
  have hsqrt := sqrt_natCard_eq_mul (natCard_map_orthogonalQuotientMk hJ hJH hHJ)
  refine LinearMap.ext fun φ ↦ funext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, arrowOp_def, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hxH : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · have hxJ := A.toFiniteBilinearModule.orthogonalComplement_anti hJH hxH
    have hxbar := orthogonalQuotientMk_mem_orthogonalComplement_map hJ (x := ⟨x, hxJ⟩) hxH
    rw [A.isotropicInd_apply_of_mem hH _ hxH, A.isotropicInd_apply_of_mem hJ _ hxJ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [(A.orthogonalQuotient J hJ).isotropicInd_apply_of_mem _ _ hxbar,
      isometryLinearEquiv_apply, ← orthogonalQuotientTowerIsometry_apply hJ hH hJH ⟨x, hxH⟩,
      (orthogonalQuotientTowerIsometry hJ hH hJH).symm_apply_apply, hsqrt, mul_inv]; ring
  · rw [A.isotropicInd_apply_of_notMem hH _ hxH, mul_zero]
    by_cases hxJ : x ∈ A.toFiniteBilinearModule.orthogonalComplement J
    · rw [A.isotropicInd_apply_of_mem hJ _ hxJ]; simp only [Pi.smul_apply, smul_eq_mul]
      have hxbar : A.orthogonalQuotientMk J hJ ⟨x, hxJ⟩ ∉
          (A.orthogonalQuotient J hJ).toFiniteBilinearModule.orthogonalComplement Kbar := by
        rw [orthogonalComplement_map_orthogonalQuotientMk hJ hHJ,
          orthogonalQuotientMk_mem_map_addSubgroupOf_iff hJ
            (hJH.trans (IsIsotropic.le_orthogonalComplement A hH))]
        exact hxH
      rw [(A.orthogonalQuotient J hJ).isotropicInd_apply_of_notMem _ _ hxbar, mul_zero, mul_zero]
    · rw [A.isotropicInd_apply_of_notMem hJ _ hxJ, mul_zero]

end ArrowOperator

end Papers.arxiv_2106_03247
