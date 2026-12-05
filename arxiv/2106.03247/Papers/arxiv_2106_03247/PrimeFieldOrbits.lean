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

public import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilCongruence
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2106_03247.InvariantVectorsCore
public import Papers.arxiv_2106_03247.PrimeQuotientBasis

import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-Field Descent, Monomial Complement Action, and Orbit Decomposition

Section 5 (`\label{InvVect}`, Theorem 5.6 `\label{Fpvs}`, Equation (10) `\label{dimwithO}`)
of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*
(`arXiv:2106.03247`):
- `fpWeilRep`: descent of `weilRep` to a representation of `SL(2, ZMod p)` for a nondegenerate
  finite quadratic module `D` of prime exponent `p` (and index `II` when `p = 2`).
- `perpWeilRep`, `finrank_weilInvariantSubspace_eq_add_perp`: orthogonal subrepresentation splitting
  `ℂ[D] = ↑_J ℂ[J⊥/J] ⊕ (↑_J ℂ[J⊥/J])⊥` for isotropic `J ≤ H` of cardinality `p`.
- `perpMulAction`, `perpCoeff`, `perpCoeff_conj`: monomial `SL(2, ZMod p)` action on
  `VecBHJPerpIdx D H J` with conjugation-invariant stabilizer phases.
- `finrank_perpWeilRep_invariants_eq_sum_orbits`: Equation (10) (`\label{dimwithO}`).
- `pairQ`, `pairQ_smul`: equivariant projection from `VecBHJPerpIdx D H J` to `(D/H⊥) × (D/H⊥)`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex CongruenceSubgroup ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-! ## Descent of `weilRep` to `SL(2, ZMod p)` -/

section PrimeFieldDescent

private lemma odd_natCard_of_odd_prime_nsmul {D : Type u} [AddCommGroup D] [Finite D] {p : ℕ}
    (hp_odd : Odd p) (hexp : ∀ x : D, p • x = 0) : Odd (Nat.card D) := by
  classical
  cases nonempty_fintype D
  by_contra hev
  have h2 : 2 ∣ Fintype.card (Multiplicative D) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd]
    exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hxp : x ^ p = 1 := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = 1
    rw [hexp _, ofAdd_zero]
  have h2p : 2 ∣ p := hx ▸ orderOf_dvd_of_pow_eq_one hxp
  exact Nat.not_even_iff_odd.mpr hp_odd (even_iff_two_dvd.mpr h2p)

/-- Under prime exponent `p` and index `II` when `p = 2`, `4 • D.gaussSign = 0`. -/
theorem fpGaussSignCond {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) : (4 : ℕ) • D.gaussSign = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact four_nsmul_gaussSign_eq_zero_of_two_nsmul_quadratic_eq_zero hD (hII rfl)
  · exact four_nsmul_gaussSign_eq_zero_of_odd hD (odd_natCard_of_odd_prime_nsmul hp_odd hexp)

/-- Under prime exponent `p` and index `II` when `p = 2`, `Gamma p` acts trivially via
`weilRepSL2Z`. -/
theorem gamma_le_ker_weilRepSL2Z_prime_field {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) {M : SL(2, ℤ)} (hM : M ∈ Gamma p) :
    weilRepSL2Z hD (fpGaussSignCond hD hp hexp hII) M = LinearMap.id := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact weilRepSL2Z_eq_id_of_mem_gamma_two_of_two_nsmul_quadratic_eq_zero hD (hII rfl) hM
  · exact weilRepSL2Z_eq_id_of_mem_gamma_of_odd hD
      (odd_natCard_of_odd_prime_nsmul hp_odd hexp) p hexp hM

/-- Descended representation of `SL(2, ZMod p)` on `D → ℂ` for a nondegenerate module `D` of
prime exponent `p` (with index `II` when `p = 2`). -/
noncomputable def fpWeilRep (D : FiniteQuadraticModule.{u}) (hD : D.IsNondegenerate)
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) :
    Representation ℂ SL(2, ZMod p) (D → ℂ) :=
  (QuotientGroup.lift (Gamma p) (weilRepSL2Z hD (fpGaussSignCond hD hp hexp hII))
    fun _ hM ↦ gamma_le_ker_weilRepSL2Z_prime_field hD hp hexp hII hM).comp
      (quotientGammaMulEquiv p).symm.toMonoidHom

theorem fpWeilRep_map {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (M : SL(2, ℤ)) :
    fpWeilRep D hD hp hexp hII (M.map (Int.castRingHom (ZMod p))) =
      weilRepSL2Z hD (fpGaussSignCond hD hp hexp hII) M := by
  rw [fpWeilRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← quotientGammaMulEquiv_mk,
    (quotientGammaMulEquiv p).symm_apply_apply]
  rfl

theorem fpWeilRep_toSL2Z {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (ξ : Mp2Z) :
    fpWeilRep D hD hp hexp hII ((toSL2Z ξ).map (Int.castRingHom (ZMod p))) = weilRep hD ξ := by
  rw [fpWeilRep_map, weilRepSL2Z_toSL2Z]

theorem invariants_fpWeilRep {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) :
    (fpWeilRep D hD hp hexp hII).invariants = weilInvariantSubspace D hD := by
  rw [weilInvariantSubspace_eq_invariants_weilRepSL2Z hD (fpGaussSignCond hD hp hexp hII)]
  ext f
  simp only [Representation.mem_invariants]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · rw [← fpWeilRep_map]; exact h _
  · obtain ⟨M₀, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective M
    rw [fpWeilRep_map]; exact h M₀

theorem exists_mp2z_lift_fpWeilRep {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (M : SL(2, ZMod p)) :
    ∃ ξ : Mp2Z, (toSL2Z ξ).map (Int.castRingHom (ZMod p)) = M ∧
      fpWeilRep D hD hp hexp hII M = weilRep hD ξ := by
  obtain ⟨M₀, hM₀⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective M
  obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M₀
  exact ⟨ξ, hM₀, by rw [← hM₀, fpWeilRep_toSL2Z]⟩

end PrimeFieldDescent

/-! ## Orthogonal Subrepresentation Splitting for Isotropic `J ≤ H` -/

section SubrepSplitting

/-- When `H` is isotropic, `H⊥` itself is an `IsQuasiIsotropicComplement` for `H`. -/
theorem isotropicComplement {D : FiniteQuadraticModule.{u}} {H : AddSubgroup D}
    (hH_iso : D.IsIsotropic H) :
    IsQuasiIsotropicComplement (IsIsotropic.isQuasiIsotropic hH_iso) (HPerp D H) where
  isotropicPart_le := (isotropicPart_eq_self_of_isIsotropic _ hH_iso).symm ▸
    ((isQuasiIsotropic_iff_le_orthogonalComplement D H).mp (IsIsotropic.isQuasiIsotropic hH_iso))
  le_orthogonalComplement := le_rfl
  inf_eq := (inf_of_le_left ((isQuasiIsotropic_iff_le_orthogonalComplement D H).mp
    (IsIsotropic.isQuasiIsotropic hH_iso))).trans
      (isotropicPart_eq_self_of_isIsotropic _ hH_iso).symm
  sup_eq := sup_of_le_right ((isQuasiIsotropic_iff_le_orthogonalComplement D H).mp
    (IsIsotropic.isQuasiIsotropic hH_iso))

theorem xiHComp_mem_of_isIsotropic {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H : AddSubgroup D} (hH_iso : D.IsIsotropic H) :
    xiHComp hD (isotropicComplement hH_iso) ∈ H := by
  let hc := isotropicComplement hH_iso
  suffices hpp : xiHComp hD hc ∈
      D.toFiniteBilinearModule.orthogonalComplement
        (D.toFiniteBilinearModule.orthogonalComplement H) by
    rwa [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
      D.toFiniteBilinearModule hD H] at hpp
  rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro x hx
  change x ∈ D.toFiniteBilinearModule.orthogonalComplement H at hx
  rw [← hc.sup_eq] at hx
  obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [D.toFiniteBilinearModule.pairing_comm, D.toFiniteBilinearModule.pairing_add_left,
    xiHComp_pairing_complement hD hc τ hτT, add_zero, ← xiHComp_pairing_sub hD hc γ hγH,
    D.isIsotropic_def.mp hH_iso γ hγH]

private lemma cond_or_two_nsmul_perp {D : FiniteQuadraticModule.{u}} {H : AddSubgroup D}
    {p : ℕ} (hp : p.Prime) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) :
    Odd p ∨ ∀ τ ∈ HPerp D H, 2 • D.quadratic τ = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact Or.inr fun τ _ ↦ hII rfl τ
  · exact Or.inl hodd

private lemma exp_perp_of_all {D : FiniteQuadraticModule.{u}} (H : AddSubgroup D)
    {p : ℕ} (hexp : ∀ x : D, p • x = 0) : ∀ x ∈ HPerp D H, p • x ∈ H := fun x _ ↦ by
  rw [hexp x]; exact H.zero_mem

theorem fpWeilRep_vecBHJPerpBasis_monomial {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    ∃ (ζ : ℂ) (j : VecBHJPerpIdx D H J), IsIntegral ℤ ζ ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i) =
        ζ • vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ j := by
  obtain ⟨ξ, _, hM⟩ := exists_mp2z_lift_fpWeilRep hD hp hexp hII M
  rw [hM]
  exact weilRep_vecBHJPerpBasis_monomial hD (isotropicComplement hH_iso) hp hJ hJH
    (hH_iso.mono D hJH) (exp_perp_of_all H hexp) ξ i

theorem vecBHJPerpSubmodule_le_comap_fpWeilRep {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) :
    vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ ≤
      (vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ).comap
        (fpWeilRep D hD hp hexp hII M) := by
  rw [vecBHJPerpSubmodule_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  obtain ⟨ζ, j, _, _, hact⟩ :=
    fpWeilRep_vecBHJPerpBasis_monomial hD hH_iso hp hexp hII hJ hJH M i
  rw [hact]
  exact Submodule.smul_mem _ ζ (Submodule.subset_span ⟨j, rfl⟩)

theorem range_arrowOp_le_comap_fpWeilRep {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {J : AddSubgroup D} (hJ_iso : D.IsIsotropic J) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (M : SL(2, ZMod p)) :
    LinearMap.range (arrowOp D hJ_iso) ≤
      (LinearMap.range (arrowOp D hJ_iso)).comap (fpWeilRep D hD hp hexp hII M) := by
  rintro _ ⟨φ, rfl⟩
  obtain ⟨ξ, _, hM⟩ := exists_mp2z_lift_fpWeilRep hD hp hexp hII M
  rw [Submodule.mem_comap, hM]
  have hcomp := DFunLike.congr_fun (weilRep_comp_arrowOp hD hJ_iso ξ) φ
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomp
  exact ⟨_, hcomp.symm⟩

/-- Restricted `SL(2, ZMod p)`-representation `perpWeilRep` on the orthogonal complement
`vecBHJPerpSubmodule`. -/
noncomputable def perpWeilRep (D : FiniteQuadraticModule.{u}) (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) :
    Representation ℂ SL(2, ZMod p) (vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ) :=
  (fpWeilRep D hD hp hexp hII).subrepresentation
    (vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ)
    (vecBHJPerpSubmodule_le_comap_fpWeilRep hD hH_iso hp hexp hII hJ hJH)

/-- Dimension splitting: `dim ℂ[D]^{inv} = dim ℂ[J⊥/J]^{inv} + dim [(↑_J ℂ[J⊥/J])⊥]^{inv}`
for an isotropic subgroup `J ≤ H` of cardinality `p`. -/
theorem finrank_weilInvariantSubspace_eq_add_perp {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) :
    Module.finrank ℂ (weilInvariantSubspace D hD) =
      Module.finrank ℂ (weilInvariantSubspace (D.orthogonalQuotient J (hH_iso.mono D hJH))
        (hD.isNondegenerate_orthogonalQuotient D (hH_iso.mono D hJH))) +
      Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants := by
  let hJ_iso := hH_iso.mono D hJH
  let B := D.orthogonalQuotient J hJ_iso
  let hB := hD.isNondegenerate_orthogonalQuotient D hJ_iso
  let ρ := fpWeilRep D hD hp hexp hII
  let W₁ := LinearMap.range (arrowOp D hJ_iso)
  let W₂ := vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ
  have hcpl : IsCompl W₁ W₂ :=
    isCompl_range_arrowOp_vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ hJH hJ_iso
  have hdisj : Disjoint (W₁ ⊓ ρ.invariants) (W₂ ⊓ ρ.invariants) :=
    hcpl.disjoint.mono inf_le_left inf_le_left
  have hsup : (W₁ ⊓ ρ.invariants) ⊔ (W₂ ⊓ ρ.invariants) = ρ.invariants := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) fun v hv ↦ ?_
    have hv_sup : v ∈ W₁ ⊔ W₂ := hcpl.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hv_sup
    have hinv₁ : w₁ ∈ ρ.invariants := fun M ↦ by
      have hfix := (Representation.mem_invariants ρ (w₁ + w₂)).mp hv M
      rw [map_add] at hfix
      have hw₁' : ρ M w₁ ∈ W₁ := range_arrowOp_le_comap_fpWeilRep hD hJ_iso hp hexp hII M hw₁
      have hw₂' : ρ M w₂ ∈ W₂ :=
        vecBHJPerpSubmodule_le_comap_fpWeilRep hD hH_iso hp hexp hII hJ hJH M hw₂
      have hsub : ρ M w₁ - w₁ = w₂ - ρ M w₂ :=
        sub_eq_sub_iff_add_eq_add.mpr (hfix.trans (add_comm w₁ w₂))
      have hm : ρ M w₁ - w₁ ∈ W₁ ⊓ W₂ :=
        Submodule.mem_inf.mpr ⟨W₁.sub_mem hw₁' hw₁, hsub ▸ W₂.sub_mem hw₂ hw₂'⟩
      have hzero : ρ M w₁ - w₁ = 0 := by rwa [hcpl.disjoint.eq_bot, Submodule.mem_bot] at hm
      exact sub_eq_zero.mp hzero
    have hinv₂ : w₂ ∈ ρ.invariants := fun M ↦ by
      have hfix := (Representation.mem_invariants ρ (w₁ + w₂)).mp hv M
      rw [map_add, hinv₁ M] at hfix
      exact add_left_cancel hfix
    exact Submodule.mem_sup.mpr ⟨w₁, ⟨hw₁, hinv₁⟩, w₂, ⟨hw₂, hinv₂⟩, rfl⟩
  have hsplit : Module.finrank ℂ ρ.invariants =
      Module.finrank ℂ ↥(W₁ ⊓ ρ.invariants) + Module.finrank ℂ ↥(W₂ ⊓ ρ.invariants) := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊓ ρ.invariants) (W₂ ⊓ ρ.invariants)
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hs
    exact hs
  have hinj : Function.Injective (arrowOp D hJ_iso) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    rw [← B.weilInner_self_eq_zero_iff, ← weilInner_arrowOp hJ_iso φ φ, hφ, D.weilInner_zero_left]
  let f₁ : weilInvariantSubspace B hB →ₗ[ℂ] ↥(W₁ ⊓ ρ.invariants) :=
    { toFun := fun f ↦ ⟨arrowOp D hJ_iso f.1, ⟨⟨f.1, rfl⟩, by
        rw [invariants_fpWeilRep]; intro ξ
        have hcomp := DFunLike.congr_fun (weilRep_comp_arrowOp hD hJ_iso ξ) f.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          (mem_weilInvariantSubspace_iff hB f.1).mp f.2 ξ] at hcomp
        exact hcomp⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hf₁_bij : Function.Bijective f₁ := by
    refine ⟨fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨y, ⟨φ, rfl⟩, hy⟩
    refine ⟨⟨φ, fun ξ ↦ hinj ?_⟩, Subtype.ext rfl⟩
    have hinv : arrowOp D hJ_iso φ ∈ weilInvariantSubspace D hD :=
      invariants_fpWeilRep hD hp hexp hII ▸ hy
    have hfix := (mem_weilInvariantSubspace_iff hD (arrowOp D hJ_iso φ)).mp hinv ξ
    have hcomp := DFunLike.congr_fun (weilRep_comp_arrowOp hD hJ_iso ξ) φ
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomp
    exact hcomp.symm.trans hfix
  let e₁ : weilInvariantSubspace B hB ≃ₗ[ℂ] ↥(W₁ ⊓ ρ.invariants) :=
    LinearEquiv.ofBijective f₁ hf₁_bij
  have e₂ : (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants ≃ₗ[ℂ]
      ↥(W₂ ⊓ ρ.invariants) :=
    { toFun := fun f ↦ ⟨f.1.1, ⟨f.1.2, fun M ↦ congrArg Subtype.val (f.2 M)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, fun M ↦ Subtype.ext (g.2.2 M)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← invariants_fpWeilRep (D := D) hD hp hexp hII]
  exact hsplit.trans (congrArg₂ (· + ·) e₁.finrank_eq.symm e₂.finrank_eq.symm)

end SubrepSplitting

/-! ## Monomial Action, Stabilizer Conjugation, and Equation (10) (`\label{dimwithO}`) -/

section MonomialOrbits

/-- Auxiliary packaging of `fpWeilRep_vecBHJPerpBasis_monomial` placing the target index first. -/
theorem vecBHJPerpBasis_monomial_exists {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (hJ : Nat.card J = p) (hJH : J ≤ H)
    (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    ∃ (j : VecBHJPerpIdx D H J) (ζ : ℂ), (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i) =
        ζ • vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ j := by
  obtain ⟨ζ, j, _, hroot, hact⟩ :=
    fpWeilRep_vecBHJPerpBasis_monomial hD hH_iso hp hexp hII hJ hJH M i
  exact ⟨j, ζ, hroot, hact⟩

/-- Monomial permutation action `M • i` on `VecBHJPerpIdx D H J` induced by `fpWeilRep`. -/
noncomputable def perpAct {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    VecBHJPerpIdx D H J :=
  Classical.choose (vecBHJPerpBasis_monomial_exists hD hH_iso hp hexp hII hJ hJH M i)

/-- Monomial phase coefficient `perpCoeff M i : ℂ` satisfying
`fpWeilRep M (b i) = perpCoeff M i • b (perpAct M i)`. -/
noncomputable def perpCoeff {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) : ℂ :=
  D.weilInner (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ
      (perpAct hD hH_iso hp hexp hII hJ hJH M i))
    (fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i))

theorem fpWeilRep_vecBHJPerpBasis {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i) =
      perpCoeff hD hH_iso hp hexp hII hJ hJH M i •
        vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ
          (perpAct hD hH_iso hp hexp hII hJ hJH M i) := by
  obtain ⟨ζ, _, hact⟩ :=
    Classical.choose_spec (vecBHJPerpBasis_monomial_exists hD hH_iso hp hexp hII hJ hJH M i)
  have hcoef : perpCoeff hD hH_iso hp hexp hII hJ hJH M i = ζ := by
    rw [perpCoeff, hact, weilInner_smul_right,
      weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, perpAct,
      ite_eq_left rfl, mul_one]
  rw [hcoef]
  exact hact

theorem perpCoeff_rootOfUnity {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    ∃ n : ℕ, 0 < n ∧ perpCoeff hD hH_iso hp hexp hII hJ hJH M i ^ n = 1 := by
  obtain ⟨ζ, hroot, hact⟩ :=
    Classical.choose_spec (vecBHJPerpBasis_monomial_exists hD hH_iso hp hexp hII hJ hJH M i)
  have hcoef : perpCoeff hD hH_iso hp hexp hII hJ hJH M i = ζ := by
    rw [perpCoeff, hact, weilInner_smul_right,
      weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, perpAct,
      ite_eq_left rfl, mul_one]
  rwa [hcoef]

theorem perpCoeff_ne_zero {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    perpCoeff hD hH_iso hp hexp hII hJ hJH M i ≠ 0 := by
  obtain ⟨n, hn, hpow⟩ := perpCoeff_rootOfUnity hD hH_iso hp hexp hII hJ hJH M i
  intro h0
  rw [h0, zero_pow hn.ne'] at hpow
  exact zero_ne_one hpow

theorem perpAct_eq_and_perpCoeff_eq_of_fpWeilRep {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (hJ : Nat.card J = p) (hJH : J ≤ H)
    (M : SL(2, ZMod p)) (i j : VecBHJPerpIdx D H J) (ζ : ℂ) (hζ : ζ ≠ 0)
    (heq : fpWeilRep D hD hp hexp hII M
        (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i) =
      ζ • vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ j) :
    perpAct hD hH_iso hp hexp hII hJ hJH M i = j ∧
      perpCoeff hD hH_iso hp hexp hII hJ hJH M i = ζ := by
  have hinner := congrArg
    (D.weilInner (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ j))
    ((fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M i).symm.trans heq)
  rw [weilInner_smul_right, weilInner_smul_right,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH,
    ite_eq_left rfl, mul_one] at hinner
  have hij : j = perpAct hD hH_iso hp hexp hII hJ hJH M i := by
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at hinner
    exact hζ hinner.symm
  rw [← hij, ite_eq_left rfl, mul_one] at hinner
  exact ⟨hij.symm, hinner⟩

theorem perpAct_one {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {H J : AddSubgroup D}
    (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (hJ : Nat.card J = p) (hJH : J ≤ H)
    (i : VecBHJPerpIdx D H J) :
    perpAct hD hH_iso hp hexp hII hJ hJH 1 i = i := by
  by_contra hne
  have hc := perpCoeff_ne_zero hD hH_iso hp hexp hII hJ hJH 1 i
  rw [perpCoeff, map_one, Module.End.one_eq_id, LinearMap.id_apply,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, ite_eq_right hne] at hc
  exact hc rfl

theorem perpCoeff_one {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (i : VecBHJPerpIdx D H J) :
    perpCoeff hD hH_iso hp hexp hII hJ hJH 1 i = 1 := by
  rw [perpCoeff, map_one, Module.End.one_eq_id, LinearMap.id_apply,
    perpAct_one hD hH_iso hp hexp hII hJ hJH i,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, ite_eq_left rfl]

theorem perpAct_mul {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) {H J : AddSubgroup D}
    (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime) (hexp : ∀ x : D, p • x = 0)
    (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0) (hJ : Nat.card J = p) (hJH : J ≤ H)
    (M₁ M₂ : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    perpAct hD hH_iso hp hexp hII hJ hJH (M₁ * M₂) i =
      perpAct hD hH_iso hp hexp hII hJ hJH M₁
        (perpAct hD hH_iso hp hexp hII hJ hJH M₂ i) := by
  by_contra hne
  have hc := perpCoeff_ne_zero hD hH_iso hp hexp hII hJ hJH (M₁ * M₂) i
  rw [perpCoeff, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
    fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M₂ i, map_smul,
    fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M₁ _, smul_smul,
    weilInner_smul_right,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, ite_eq_right hne,
    mul_zero] at hc
  exact hc rfl

theorem perpCoeff_mul {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M₁ M₂ : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    perpCoeff hD hH_iso hp hexp hII hJ hJH (M₁ * M₂) i =
      perpCoeff hD hH_iso hp hexp hII hJ hJH M₁
          (perpAct hD hH_iso hp hexp hII hJ hJH M₂ i) *
        perpCoeff hD hH_iso hp hexp hII hJ hJH M₂ i := by
  rw [perpCoeff, perpAct_mul, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
    fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M₂ i, map_smul,
    fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M₁ _, smul_smul,
    weilInner_smul_right,
    weilInner_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH, ite_eq_left rfl, mul_one,
    mul_comm]

/-- Left `MulAction` of `SL(2, ZMod p)` on `VecBHJPerpIdx D H J` via `perpAct`. -/
@[instance_reducible]
noncomputable def perpMulAction {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) : MulAction SL(2, ZMod p) (VecBHJPerpIdx D H J) where
  smul := perpAct hD hH_iso hp hexp hII hJ hJH
  one_smul := perpAct_one hD hH_iso hp hexp hII hJ hJH
  mul_smul := perpAct_mul hD hH_iso hp hexp hII hJ hJH

/-- Conjugation invariance of stabilizer phases: if `M` stabilizes `i`, then `N * M * N⁻¹`
stabilizes `N • i` with the identical phase `perpCoeff`. -/
theorem perpCoeff_conj {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (N M : SL(2, ZMod p)) {i : VecBHJPerpIdx D H J}
    (hstab : perpAct hD hH_iso hp hexp hII hJ hJH M i = i) :
    perpCoeff hD hH_iso hp hexp hII hJ hJH (N * M * N⁻¹)
        (perpAct hD hH_iso hp hexp hII hJ hJH N i) =
      perpCoeff hD hH_iso hp hexp hII hJ hJH M i := by
  have hinv : perpCoeff hD hH_iso hp hexp hII hJ hJH N⁻¹
        (perpAct hD hH_iso hp hexp hII hJ hJH N i) *
      perpCoeff hD hH_iso hp hexp hII hJ hJH N i = 1 := by
    rw [← perpCoeff_mul, inv_mul_cancel, perpCoeff_one]
  have h1 : perpAct hD hH_iso hp hexp hII hJ hJH N⁻¹
      (perpAct hD hH_iso hp hexp hII hJ hJH N i) = i := by
    rw [← perpAct_mul, inv_mul_cancel, perpAct_one]
  have h2 : perpAct hD hH_iso hp hexp hII hJ hJH (M * N⁻¹)
      (perpAct hD hH_iso hp hexp hII hJ hJH N i) = i := by
    rw [perpAct_mul, h1, hstab]
  rw [perpCoeff_mul hD hH_iso hp hexp hII hJ hJH (N * M) N⁻¹ _,
    perpCoeff_mul hD hH_iso hp hexp hII hJ hJH N M _, h1, hstab]
  calc perpCoeff hD hH_iso hp hexp hII hJ hJH N i *
        perpCoeff hD hH_iso hp hexp hII hJ hJH M i *
        perpCoeff hD hH_iso hp hexp hII hJ hJH N⁻¹
          (perpAct hD hH_iso hp hexp hII hJ hJH N i)
      = perpCoeff hD hH_iso hp hexp hII hJ hJH M i *
          (perpCoeff hD hH_iso hp hexp hII hJ hJH N⁻¹
              (perpAct hD hH_iso hp hexp hII hJ hJH N i) *
            perpCoeff hD hH_iso hp hexp hII hJ hJH N i) := by ring
    _ = perpCoeff hD hH_iso hp hexp hII hJ hJH M i := by rw [hinv, mul_one]

/-- Canonical basis of `vecBHJPerpSubmodule` indexed by `VecBHJPerpIdx D H J`. -/
noncomputable def vecBHJPerpSubmoduleBasis {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hJ : Nat.card J = p) (hJH : J ≤ H) :
    Module.Basis (VecBHJPerpIdx D H J) ℂ
      (vecBHJPerpSubmodule hD (isotropicComplement hH_iso) hp hJ) :=
  Module.Basis.span (linearIndependent_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH)

@[simp] theorem vecBHJPerpSubmoduleBasis_apply {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hJ : Nat.card J = p) (hJH : J ≤ H) (i : VecBHJPerpIdx D H J) :
    (vecBHJPerpSubmoduleBasis hD hH_iso hp hJ hJH i : D → ℂ) =
      vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ i :=
  congrArg Subtype.val
    (Module.Basis.span_apply
      (linearIndependent_vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ hJH) i)

theorem perpWeilRep_character_eq {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) [Fintype (VecBHJPerpIdx D H J)] (M : SL(2, ZMod p)) :
    (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).character M =
      ∑ i : VecBHJPerpIdx D H J,
        @ite ℂ (perpAct hD hH_iso hp hexp hII hJ hJH M i = i) (Classical.propDecidable _)
          (perpCoeff hD hH_iso hp hexp hII hJ hJH M i) 0 := by
  classical
  let b := vecBHJPerpSubmoduleBasis hD hH_iso hp hJ hJH
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  change ∑ i : VecBHJPerpIdx D H J, LinearMap.toMatrix b b
    (perpWeilRep D hD hH_iso hp hexp hII hJ hJH M) i i = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply]
  have hact : perpWeilRep D hD hH_iso hp hexp hII hJ hJH M (b i) =
      perpCoeff hD hH_iso hp hexp hII hJ hJH M i •
        b (perpAct hD hH_iso hp hexp hII hJ hJH M i) := by
    apply Subtype.ext
    change fpWeilRep D hD hp hexp hII M (b i : D → ℂ) = _
    rw [Submodule.coe_smul, vecBHJPerpSubmoduleBasis_apply, vecBHJPerpSubmoduleBasis_apply,
      fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH]
  rw [hact, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply,
    eq_comm]
  by_cases hfix : perpAct hD hH_iso hp hexp hII hJ hJH M i = i
  · rw [ite_eq_left hfix, ite_eq_left hfix, mul_one]
  · rw [ite_eq_right hfix, ite_eq_right hfix, mul_zero]

/-- **Equation (10) (`\label{dimwithO}`)**: dimension of `[(↑_J ℂ[J⊥/J])⊥]^{inv}` expressed
as a sum over `SL(2, ZMod p)`-orbits `o` of averaged stabilizer phases on any orbit section
`rep`. -/
theorem finrank_perpWeilRep_invariants_eq_sum_orbits {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) :
    let _ := perpMulAction hD hH_iso hp hexp hII hJ hJH
    ∀ rep : MulAction.orbitRel.Quotient SL(2, ZMod p) (VecBHJPerpIdx D H J) →
        VecBHJPerpIdx D H J,
      (∀ o, Quotient.mk (MulAction.orbitRel SL(2, ZMod p) (VecBHJPerpIdx D H J)) (rep o) = o) →
      (Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants : ℂ) =
        ∑ᶠ o : MulAction.orbitRel.Quotient SL(2, ZMod p) (VecBHJPerpIdx D H J),
          (Nat.card (MulAction.stabilizer SL(2, ZMod p) (rep o)) : ℂ)⁻¹ *
            ∑ᶠ M : MulAction.stabilizer SL(2, ZMod p) (rep o),
              perpCoeff hD hH_iso hp hexp hII hJ hJH M.1 (rep o) := by
  classical
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ := perpMulAction hD hH_iso hp hexp hII hJ hJH
  let G := SL(2, ZMod p)
  let X := VecBHJPerpIdx D H J
  let Ω := MulAction.orbitRel.Quotient G X
  cases nonempty_fintype G
  cases nonempty_fintype X
  cases nonempty_fintype Ω
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  intro rep hrep
  let stabFin : X → Finset G := fun i ↦
    Finset.univ.filter fun M : G ↦ M ∈ MulAction.stabilizer G i
  have hmem_stab : ∀ (i : X) (M : G),
      M ∈ stabFin i ↔ perpAct hD hH_iso hp hexp hII hJ hJH M i = i := fun i M ↦ by
    simp [stabFin, MulAction.mem_stabilizer_iff]; rfl
  have hfin_stab : ∀ i : X,
      (∑ᶠ M : MulAction.stabilizer G i, perpCoeff hD hH_iso hp hexp hII hJ hJH M.1 i) =
        ∑ M ∈ stabFin i, perpCoeff hD hH_iso hp hexp hII hJ hJH M i := fun i ↦ by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (stabFin i)
      (fun M ↦ by simp [stabFin])
      (fun M ↦ perpCoeff hD hH_iso hp hexp hII hJ hJH M i)).symm
  have hfin_orb :
      (∑ᶠ o : Ω, (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ *
          ∑ᶠ M : MulAction.stabilizer G (rep o),
            perpCoeff hD hH_iso hp hexp hII hJ hJH M.1 (rep o)) =
        ∑ o : Ω, (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ *
          ∑ M ∈ stabFin (rep o), perpCoeff hD hH_iso hp hexp hII hJ hJH M (rep o) := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun o _ ↦ by rw [hfin_stab (rep o)]
  change _ =
    ∑ᶠ o : Ω, (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ *
      ∑ᶠ M : MulAction.stabilizer G (rep o),
        perpCoeff hD hH_iso hp hexp hII hJ hJH M.1 (rep o)
  rw [hfin_orb]
  have hchar := (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).card_inv_mul_sum_char_eq_finrank
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG_mul : (Nat.card G : ℂ) *
      (Module.finrank ℂ (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).invariants : ℂ) =
      ∑ M : G, (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).character M := by
    rw [← hchar, ← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul]
  let f : X → ℂ := fun i ↦
    ∑ M ∈ stabFin i, perpCoeff hD hH_iso hp hexp hII hJ hJH M i
  have hsum_f : ∑ M : G, (perpWeilRep D hD hH_iso hp hexp hII hJ hJH).character M =
      ∑ i : X, f i := by
    simp_rw [perpWeilRep_character_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f, stabFin]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hm : M ∈ MulAction.stabilizer G i ↔ perpAct hD hH_iso hp hexp hII hJ hJH M i = i :=
      Iff.rfl
    by_cases hM : perpAct hD hH_iso hp hexp hII hJ hJH M i = i
    · rw [ite_eq_left (hm.mpr hM), ite_eq_left hM]
    · rw [ite_eq_right (mt hm.mp hM), ite_eq_right hM]
  have hconst : ∀ (o : Ω) (i : X),
      Quotient.mk (MulAction.orbitRel G X) i = o → f i = f (rep o) := by
    intro o i ho
    have hrel : MulAction.orbitRel G X i (rep o) := Quotient.exact (ho.trans (hrep o).symm)
    obtain ⟨N, hN⟩ := hrel
    have hNi : perpAct hD hH_iso hp hexp hII hJ hJH N (rep o) = i := hN
    dsimp only [f]
    refine Finset.sum_bij (fun M _ ↦ N⁻¹ * M * N) ?_ ?_ ?_ ?_
    · intro M hM
      rw [hmem_stab] at hM ⊢
      rw [perpAct_mul, perpAct_mul, hNi, hM, ← hNi, ← perpAct_mul, inv_mul_cancel, perpAct_one]
    · intro M₁ _ M₂ _ h
      have := congrArg (fun X ↦ N * X * N⁻¹) h
      simpa [mul_assoc] using this
    · intro M hM
      rw [hmem_stab] at hM
      refine ⟨N * M * N⁻¹, (hmem_stab i _).mpr ?_, by group⟩
      rw [← hNi, mul_assoc, perpAct_mul, ← perpAct_mul (M₁ := M * N⁻¹) (M₂ := N),
        mul_assoc M N⁻¹ N, inv_mul_cancel, mul_one, hM]
    · intro M hM
      rw [hmem_stab] at hM
      have hM' : perpAct hD hH_iso hp hexp hII hJ hJH (N⁻¹ * M * N) (rep o) = rep o := by
        rw [perpAct_mul, perpAct_mul, hNi, hM, ← hNi, ← perpAct_mul, inv_mul_cancel, perpAct_one]
      have hconj := perpCoeff_conj hD hH_iso hp hexp hII hJ hJH N (N⁻¹ * M * N) hM'
      have hMN : N * (N⁻¹ * M * N) * N⁻¹ = M := by group
      rw [hMN, hNi] at hconj
      exact hconj
  have hpart : ∑ i : X, f i = ∑ o : Ω,
      (Nat.card (MulAction.orbit G (rep o)) : ℂ) * f (rep o) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Quotient.mk (MulAction.orbitRel G X)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ hconst o i (Finset.mem_filter.mp hi).2, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    cases nonempty_fintype (MulAction.orbit G (rep o))
    have hcard_eq : (Finset.univ.filter fun i : X ↦
        Quotient.mk (MulAction.orbitRel G X) i = o).card =
        Fintype.card (MulAction.orbit G (rep o)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by
            have hrel : MulAction.orbitRel G X i (rep o) :=
              Quotient.exact ((Finset.mem_filter.mp hi).2.trans (hrep o).symm)
            exact hrel⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Quotient.sound hi).trans (hrep o)⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq, Nat.card_eq_fintype_card]
  have hRHS : (Nat.card G : ℂ) * ∑ o : Ω,
      (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ * f (rep o) =
      ∑ o : Ω, (Nat.card (MulAction.orbit G (rep o)) : ℂ) * f (rep o) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    cases nonempty_fintype (MulAction.orbit G (rep o))
    cases nonempty_fintype (MulAction.stabilizer G (rep o))
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (rep o)
    have hG_eq : (Nat.card G : ℂ) =
        (Nat.card (MulAction.orbit G (rep o)) : ℂ) *
          (Nat.card (MulAction.stabilizer G (rep o)) : ℂ) := by
      rw [Nat.card_eq_fintype_card, ← hos, Nat.cast_mul, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
    have hstab_ne : (Nat.card (MulAction.stabilizer G (rep o)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hG_eq]
    calc ((Nat.card (MulAction.orbit G (rep o)) : ℂ) *
            (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)) *
          ((Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹ * f (rep o))
        = (Nat.card (MulAction.orbit G (rep o)) : ℂ) *
            ((Nat.card (MulAction.stabilizer G (rep o)) : ℂ) *
              (Nat.card (MulAction.stabilizer G (rep o)) : ℂ)⁻¹) * f (rep o) := by ring
      _ = (Nat.card (MulAction.orbit G (rep o)) : ℂ) * f (rep o) := by
          rw [mul_inv_cancel₀ hstab_ne, mul_one]
  exact mul_left_cancel₀ hG_ne (hG_mul.trans (hsum_f.trans (hpart.trans hRHS.symm)))

end MonomialOrbits

/-! ## Equivariant Projection `pairQ : VecBHJPerpIdx D H J → (D/H⊥) × (D/H⊥)` -/

section PairProjection

/-- Canonical quotient homomorphism `(D ⧸ H) →+ (D ⧸ H⊥)` when `H ≤ H⊥`. -/
def projHPerp (D : FiniteQuadraticModule.{u}) (H : AddSubgroup D) (hH_le : H ≤ HPerp D H) :
    (D ⧸ H) →+ (D ⧸ HPerp D H) :=
  QuotientAddGroup.map H (HPerp D H) (AddMonoidHom.id D) hH_le

@[simp] theorem projHPerp_mk (D : FiniteQuadraticModule.{u}) (H : AddSubgroup D)
    (hH_le : H ≤ HPerp D H) (x : D) :
    projHPerp D H hH_le (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := rfl

/-- Equivariant projection from `VecBHJPerpIdx D H J` to `(D/H⊥) × (D/H⊥)`. -/
def pairQ {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D} (hH_le : H ≤ HPerp D H)
    (i : VecBHJPerpIdx D H J) : (D ⧸ HPerp D H) × (D ⧸ HPerp D H) :=
  match i with
  | Sum.inl (qη, qlam) => (qη.1, projHPerp D H hH_le qlam.1)
  | Sum.inr (qlam, qη) => (projHPerp D H hH_le qη, qlam.1)

@[simp] theorem pairQ_inl {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D}
    (hH_le : H ≤ HPerp D H)
    (qη : {q : D ⧸ HPerp D H // (Quotient.out q : D) ∉ HPerp D J})
    (qlam : {q : D ⧸ H // (Quotient.out q : D) ∈ HPerp D J}) :
    pairQ hH_le (Sum.inl (qη, qlam)) = (qη.1, projHPerp D H hH_le qlam.1) := rfl

@[simp] theorem pairQ_inr {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D}
    (hH_le : H ≤ HPerp D H)
    (qlam : {q : D ⧸ HPerp D H // (Quotient.out q : D) ∉ HPerp D J})
    (qη : D ⧸ H) :
    pairQ hH_le (Sum.inr (qlam, qη)) = (projHPerp D H hH_le qη, qlam.1) := rfl

theorem pairQ_eq_mk_vecBHJPerpRep {D : FiniteQuadraticModule.{u}} {H J : AddSubgroup D}
    (hH_le : H ≤ HPerp D H) (i : VecBHJPerpIdx D H J) :
    pairQ hH_le i =
      (QuotientAddGroup.mk (vecBHJPerpRep i).1, QuotientAddGroup.mk (vecBHJPerpRep i).2) := by
  rcases i with ⟨qη, qlam⟩ | ⟨qlam, qη⟩
  · dsimp only [pairQ]
    rw [vecBHJPerpRep_inl]
    have hη : (QuotientAddGroup.mk (Quotient.out qη.1) : D ⧸ HPerp D H) = qη.1 :=
      Quotient.out_eq qη.1
    have hlam : projHPerp D H hH_le qlam.1 = QuotientAddGroup.mk (Quotient.out qlam.1) := by
      have ho : (QuotientAddGroup.mk (Quotient.out qlam.1) : D ⧸ H) = qlam.1 :=
        Quotient.out_eq qlam.1
      calc projHPerp D H hH_le qlam.1
          = projHPerp D H hH_le (QuotientAddGroup.mk (Quotient.out qlam.1)) := congrArg _ ho.symm
        _ = QuotientAddGroup.mk (Quotient.out qlam.1) := projHPerp_mk D H hH_le _
    exact Prod.ext hη.symm hlam
  · dsimp only [pairQ]
    rw [vecBHJPerpRep_inr]
    have hlam : (QuotientAddGroup.mk (Quotient.out qlam.1) : D ⧸ HPerp D H) = qlam.1 :=
      Quotient.out_eq qlam.1
    have hη : projHPerp D H hH_le qη = QuotientAddGroup.mk (Quotient.out qη) := by
      have ho : (QuotientAddGroup.mk (Quotient.out qη) : D ⧸ H) = qη := Quotient.out_eq qη
      calc projHPerp D H hH_le qη
          = projHPerp D H hH_le (QuotientAddGroup.mk (Quotient.out qη)) := congrArg _ ho.symm
        _ = QuotientAddGroup.mk (Quotient.out qη) := projHPerp_mk D H hH_le _
    exact Prod.ext hη hlam.symm

private lemma pairQ_eq_of_weilInner_vecBHJ_ne_zero {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ}
    (hp : p.Prime) (hJ : Nat.card J = p) (hJH : J ≤ H) {w : D × D} {j : VecBHJPerpIdx D H J}
    (hne : D.weilInner (vecBHJ hD (isotropicComplement hH_iso) hp hJ w.1 w.2)
        (vecBHJPerpBasis hD (isotropicComplement hH_iso) hp hJ j) ≠ 0) :
    pairQ ((isQuasiIsotropic_iff_le_orthogonalComplement D H).mp
        (IsIsotropic.isQuasiIsotropic hH_iso)) j =
      (QuotientAddGroup.mk w.1, QuotientAddGroup.mk w.2) := by
  let hH_le :=
    (isQuasiIsotropic_iff_le_orthogonalComplement D H).mp (IsIsotropic.isQuasiIsotropic hH_iso)
  rw [pairQ_eq_mk_vecBHJPerpRep hH_le j]
  rw [vecBHJPerpBasis_def, weilInner_vecBHJ hD (isotropicComplement hH_iso) hp hJ hJH] at hne
  by_cases hw2 : w.2 ∈ HPerp D J <;> by_cases hj2 : (vecBHJPerpRep j).2 ∈ HPerp D J
  · rw [ite_eq_left hw2, ite_eq_left hj2, weilInner_vecH] at hne
    by_cases hc : (vecBHJPerpRep j).2 - w.2 ∈ H ∧ w.1 - (vecBHJPerpRep j).1 ∈ HPerp D H
    · exact Prod.ext (QuotientAddGroup.eq_iff_sub_mem.mpr hc.2).symm
        (QuotientAddGroup.eq_iff_sub_mem.mpr (hH_le hc.1))
    · rw [ite_eq_right hc] at hne; exact absurd rfl hne
  · rw [ite_eq_left hw2, ite_eq_right hj2] at hne; exact absurd rfl hne
  · rw [ite_eq_right hw2, ite_eq_left hj2] at hne; exact absurd rfl hne
  · rw [ite_eq_right hw2, ite_eq_right hj2] at hne
    by_cases hc : w.2 - (vecBHJPerpRep j).2 ∈ HPerp D H ∧
        w.1 - bParam hD hp hJ w.1 w.2 • (w.2 - (vecBHJPerpRep j).2) -
          (vecBHJPerpRep j).1 ∈ H
    · refine Prod.ext (QuotientAddGroup.eq_iff_sub_mem.mpr ?_).symm
        (QuotientAddGroup.eq_iff_sub_mem.mpr hc.1).symm
      have hη : w.1 - (vecBHJPerpRep j).1 =
          (w.1 - bParam hD hp hJ w.1 w.2 • (w.2 - (vecBHJPerpRep j).2) -
            (vecBHJPerpRep j).1) +
          bParam hD hp hJ w.1 w.2 • (w.2 - (vecBHJPerpRep j).2) := by abel
      rw [hη]
      exact (HPerp D H).add_mem (hH_le hc.2) ((HPerp D H).zsmul_mem hc.1 _)
    · rw [ite_eq_right hc] at hne; exact absurd rfl hne

/-- Equivariance of `pairQ` under `perpAct` and `slZModVecAct p`. -/
theorem pairQ_smul {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {H J : AddSubgroup D} (hH_iso : D.IsIsotropic H) {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : D, p • x = 0) (hII : p = 2 → ∀ γ : D, 2 • D.quadratic γ = 0)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (M : SL(2, ZMod p)) (i : VecBHJPerpIdx D H J) :
    let hH_le :=
      (isQuasiIsotropic_iff_le_orthogonalComplement D H).mp (IsIsotropic.isQuasiIsotropic hH_iso)
    pairQ hH_le (perpAct hD hH_iso hp hexp hII hJ hJH M i) =
      slZModVecAct p M (pairQ hH_le i) := by
  intro hH_le
  obtain ⟨ξ, hξM, hM⟩ := exists_mp2z_lift_fpWeilRep hD hp hexp hII M
  let hc := isotropicComplement hH_iso
  obtain ⟨ε, _, hact⟩ := weilRep_vecBHJ_of_isIsotropic_J hD hc hp hJ hJH (hH_iso.mono D hJH)
    (exp_perp_of_all H hexp) (cond_or_two_nsmul_perp hp hII) ξ
    (vecBHJPerpRep_notBothPerp i)
  let j := perpAct hD hH_iso hp hexp hII hJ hJH M i
  let w := twistAct (xiHComp hD hc) ξ (vecBHJPerpRep i)
  have hinner : D.weilInner (vecBHJ hD hc hp hJ w.1 w.2) (vecBHJPerpBasis hD hc hp hJ j) ≠ 0 := by
    intro h0
    have h2 : D.weilInner (fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD hc hp hJ i))
        (vecBHJPerpBasis hD hc hp hJ j) =
        starRingEnd ℂ (perpCoeff hD hH_iso hp hexp hII hJ hJH M i) := by
      rw [fpWeilRep_vecBHJPerpBasis hD hH_iso hp hexp hII hJ hJH M i, weilInner_smul_left,
        weilInner_vecBHJPerpBasis hD hc hp hJ hJH, ite_eq_left (rfl : j = j), mul_one]
    have h3 : D.weilInner (fpWeilRep D hD hp hexp hII M (vecBHJPerpBasis hD hc hp hJ i))
        (vecBHJPerpBasis hD hc hp hJ j) = 0 := by
      rw [hM, vecBHJPerpBasis_def, hact, weilInner_smul_left, h0, mul_zero]
    rw [h3] at h2
    exact perpCoeff_ne_zero hD hH_iso hp hexp hII hJ hJH M i (star_eq_zero.mp h2.symm)
  have hpair := pairQ_eq_of_weilInner_vecBHJ_ne_zero hD hH_iso hp hJ hJH hinner
  rw [hpair]
  have hξ_mem : xiHComp hD hc ∈ HPerp D H := hH_le (xiHComp_mem_of_isIsotropic hD hH_iso)
  let mkQ := QuotientAddGroup.mk' (HPerp D H)
  have hw_mk : (mkQ w.1, mkQ w.2) =
      (mkQ (sl2zVecAct (toSL2Z ξ) (vecBHJPerpRep i)).1,
        mkQ (sl2zVecAct (toSL2Z ξ) (vecBHJPerpRep i)).2) := by
    dsimp only [w, mkQ]
    rcases gammaOdd_coset_trichotomy ξ with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · rw [twistAct_of_mem _ h0, mp2zVecAct_def]
    · rw [twistAct_of_mpT_inv_mul_mem _ h1, mp2zVecAct_def]
      refine Prod.ext (QuotientAddGroup.eq_iff_sub_mem.mpr ?_) (by simp)
      simpa using hξ_mem
    · rw [twistAct_of_mpS_mul_mpT_inv_mul_mem _ h2, mp2zVecAct_def]
      refine Prod.ext (by simp) (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)
      simpa using hξ_mem
  have hexpQ : ∀ q : D ⧸ HPerp D H, p • q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, hexp x, QuotientAddGroup.mk_zero]
  have hmap : ∀ (N : SL(2, ℤ)) (v : D × D),
      (mkQ (sl2zVecAct N v).1, mkQ (sl2zVecAct N v).2) = sl2zVecAct N (mkQ v.1, mkQ v.2) :=
    fun N v ↦ by simp [sl2zVecAct_def, map_add, map_zsmul]
  change (mkQ w.1, mkQ w.2) = slZModVecAct p M (pairQ hH_le i)
  rw [hw_mk, hmap, pairQ_eq_mk_vecBHJPerpRep hH_le i, ← hξM,
    slZModVecAct_map_intCast hexpQ (toSL2Z ξ)]
  rfl

end PairProjection

end Papers.arxiv_2106_03247
