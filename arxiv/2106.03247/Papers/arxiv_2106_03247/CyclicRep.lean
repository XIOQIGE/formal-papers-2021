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

public import Papers.arxiv_2106_03247.CyclicRepScaling

/-!
# Irreducible Decomposition of Cyclic Weil Representations (Theorem 2.8)

Complete formalization of Theorem 2.8 (`\label{cycdecom}`) of Shaul Zemel, *Integral Bases and
Invariant Vectors for Weil Representations* (`arXiv:2106.03247`), combining the prime-power and
tensor-product arguments for `M = 1` with `arrowOp`-transfer for general `M` to establish
non-vanishing (`cyclicIrredSubrep_ne_bot`), irreducibility
(`eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep`, `isIrreducible_cyclicIrredSubrepresentation`),
and the full orthogonal irreducible decomposition `cyclic_weilRep_decomp`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra InnerProductSpace

universe u

/-! ## Composite `M = 1` irreducibility by induction on prime factors -/

section CompositeIrred

private lemma closure_mpT_conj_mpS :
    Subgroup.closure ({mpT, mpS * mpT * mpS⁻¹} : Set Mp2Z) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← closure_mpS_mpT, Subgroup.closure_le]
  let K := Subgroup.closure ({mpT, mpS * mpT * mpS⁻¹} : Set Mp2Z)
  have hT : mpT ∈ K := Subgroup.subset_closure (by simp)
  have hSTS : mpS * mpT * mpS⁻¹ ∈ K := Subgroup.subset_closure (by simp)
  have hSinv : mpS⁻¹ ∈ K := by
    have heq := braid3ToMp2Z_halfTwist
    rw [BraidGroup.halfTwist_three, map_mul, map_mul, braid3ToMp2Z_sigma_zero,
      braid3ToMp2Z_sigma_one] at heq
    exact heq ▸ K.mul_mem (K.mul_mem hT hSTS) hT
  have hS : mpS ∈ K := by rw [← inv_inv mpS]; exact K.inv_mem hSinv
  rintro _ (rfl | rfl) <;> assumption

private noncomputable def sliceLeft {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ℓ : V₂ →ₗ[ℂ] ℂ) : (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] V₁ :=
  (TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ℓ

@[simp] private lemma sliceLeft_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ℓ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂) :
    sliceLeft ℓ (v₁ ⊗ₜ[ℂ] v₂) = ℓ v₂ • v₁ := by
  simp [sliceLeft]

private lemma sliceLeft_comp_map_left {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (T : V₁ →ₗ[ℂ] V₁) (ℓ : V₂ →ₗ[ℂ] ℂ) :
    sliceLeft ℓ ∘ₗ TensorProduct.map T LinearMap.id = T ∘ₗ sliceLeft ℓ := by
  apply TensorProduct.ext'; intro v₁ v₂; simp

private lemma prodTensorEquiv_eq_sliceLeft {D₁ D₂ : FiniteQuadraticModule.{u}}
    (z : (D₁ → ℂ) ⊗[ℂ] (D₂ → ℂ)) (x : D₁) (y : D₂) :
    prodTensorEquiv D₁ D₂ z (x, y) = sliceLeft (LinearMap.proj y) z x := by
  induction z using TensorProduct.inductionOn with
  | tmul f₁ f₂ =>
    rw [prodTensorEquiv_tmul, sliceLeft_tmul, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  | add a b ha hb => simp [ha, hb]

private lemma eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_one_aux :
    ∀ (n : ℕ) {D : FiniteQuadraticModule.{u}} [IsAddCyclic D] (hD : D.IsNondegenerate),
      (Nat.card D).primeFactors.card ≤ n →
      ∀ (ψ : orthogonalGroup D →* ℂˣ) (U : Submodule ℂ (D → ℂ)),
        U ≠ ⊥ → U ≤ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ →
        (∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U) →
        U = cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ hD hcard_le ψ U hUne hUV hUinv
    by_cases h0 : (Nat.card D).primeFactors.card = 0
    · have hc1 : Nat.card D = 1 := by
        have hpe := Finset.card_eq_zero.mp h0
        exact (Nat.primeFactors_eq_empty.mp hpe).resolve_left Nat.card_pos.ne'
      have hsub : Subsingleton D := (Nat.card_eq_one_iff_unique.mp hc1).1
      obtain ⟨f, hfU, hfnz⟩ : ∃ f ∈ U, f ≠ 0 := by
        by_contra hc; push Not at hc; exact hUne ((Submodule.eq_bot_iff U).mpr hc)
      have hf0 : f 0 ≠ 0 := fun h0' ↦ hfnz (funext fun x ↦ by
        rw [Subsingleton.elim x 0, h0', Pi.zero_apply])
      have he0 : D.weilE 0 ∈ U := by
        have hfe : f = f 0 • D.weilE 0 := funext fun x ↦ by
          rw [Subsingleton.elim x 0, Pi.smul_apply, smul_eq_mul, D.weilE_self, mul_one]
        have h1 : (f 0)⁻¹ • (f 0 • D.weilE 0) ∈ U := by
          have := U.smul_mem (f 0)⁻¹ hfU
          nth_rw 2 [hfe] at this
          exact this
        rwa [smul_smul, inv_mul_cancel₀ hf0, one_smul] at h1
      refine le_antisymm hUV fun g _ ↦ ?_
      have hge : g = g 0 • D.weilE 0 := funext fun x ↦ by
        rw [Subsingleton.elim x 0, Pi.smul_apply, smul_eq_mul, D.weilE_self, mul_one]
      rw [hge]; exact U.smul_mem _ he0
    · by_cases h1 : (Nat.card D).primeFactors.card = 1
      · obtain ⟨p, e, hp, he, hcard⟩ := (isPrimePow_nat_iff (Nat.card D)).mp
          (isPrimePow_iff_card_primeFactors_eq_one.mpr h1)
        exact eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_prime_pow hD hp he hcard.symm
          ψ hUne hUV hUinv
      · have hge2 : 2 ≤ (Nat.card D).primeFactors.card := by omega
        obtain ⟨p, hp_mem, hp2⟩ : ∃ p ∈ (Nat.card D).primeFactors, p ≠ 2 := by
          by_contra hc; push Not at hc
          have hsub : (Nat.card D).primeFactors ⊆ {2} :=
            fun q hq ↦ Finset.mem_singleton.mpr (hc q hq)
          have hle : (Nat.card D).primeFactors.card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          omega
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        let m₁ := p ^ (Nat.card D).factorization p
        let m₂ := Nat.card D / m₁
        have hm : m₁ * m₂ = Nat.card D := Nat.ordProj_mul_ordCompl_eq_self (Nat.card D) p
        have hcop : Nat.Coprime m₁ m₂ := (Nat.coprime_ordCompl hp Nat.card_pos.ne').pow_left _
        have hodd₁ : Odd m₁ := (hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr).pow
        have he_pos : 0 < (Nat.card D).factorization p :=
          hp.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
        have hm₂_lt : m₂.primeFactors.card < n := by
          have hpf : m₂.primeFactors = (Nat.card D).primeFactors.erase p := by
            rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase]
            rfl
          rw [hpf]
          exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hp_mem) hcard_le
        let D₁ := D.restrict (cyclicSubgroup D m₁)
        let D₂ := D.restrict (cyclicSubgroup D m₂)
        let eIso := isometryProdCyclicSubgroup D hD hm hcop
        let : IsAddCyclic D₁ := isAddCyclic_restrict D _
        let : IsAddCyclic D₂ := isAddCyclic_restrict D _
        have hD₁ : D₁.IsNondegenerate :=
          ((D₁.isNondegenerate_prod D₂).mp (eIso.isNondegenerate_iff.mpr hD)).1
        have hD₂ : D₂.IsNondegenerate :=
          ((D₁.isNondegenerate_prod D₂).mp (eIso.isNondegenerate_iff.mpr hD)).2
        have hcD₁ : Nat.card D₁ = m₁ := card_cyclicSubgroup D ⟨m₂, hm.symm⟩
        have hcD₂ : Nat.card D₂ = m₂ := card_cyclicSubgroup D ⟨m₁, hm.symm.trans (mul_comm m₁ m₂)⟩
        have hcop₁₂ : Nat.Coprime (Nat.card D₁) (Nat.card D₂) := by
          rw [hcD₁, hcD₂]; exact hcop
        let eO : orthogonalGroup D₁ × orthogonalGroup D₂ ≃* orthogonalGroup D :=
          (orthoGroupProdEquiv hcop₁₂).symm.trans (orthoConjIso eIso)
        let ψ₁ : orthogonalGroup D₁ →* ℂˣ :=
          { toFun := fun g₁ ↦ ψ (eO (g₁, 1)),
            map_one' := by change ψ (eO 1) = 1; rw [map_one, map_one],
            map_mul' := fun a b ↦ by
              rw [show (a * b, (1 : orthogonalGroup D₂)) = (a, 1) * (b, 1) from
                Prod.ext rfl (one_mul 1).symm, map_mul, map_mul] }
        let ψ₂ : orthogonalGroup D₂ →* ℂˣ :=
          { toFun := fun g₂ ↦ ψ (eO (1, g₂)),
            map_one' := by change ψ (eO 1) = 1; rw [map_one, map_one],
            map_mul' := fun a b ↦ by
              rw [show ((1 : orthogonalGroup D₁), a * b) = (1, a) * (1, b) from
                Prod.ext (one_mul 1).symm rfl, map_mul, map_mul] }
        let Ψ := (prodTensorEquiv D₁ D₂).trans (isometryLinearEquiv eIso)
        let V₁ := cyclicIrredSubrep hD₁ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₁) ψ₁
        let V₂ := cyclicIrredSubrep hD₂ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₂) ψ₂
        have hV_eq := cyclicIrredSubrep_one_eq_tensorSpan hD hm hcop ψ
        change cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ =
          Submodule.map Ψ.toLinearMap (tensorSub V₁ V₂) at hV_eq
        let U₀ : Submodule ℂ ((D₁ → ℂ) ⊗[ℂ] (D₂ → ℂ)) := U.comap Ψ.toLinearMap
        have hU₀_le : U₀ ≤ tensorSub V₁ V₂ := fun z hz ↦ by
          have hzV := hUV hz
          rw [hV_eq, Submodule.mem_map] at hzV
          obtain ⟨w, hw, hweq⟩ := hzV
          exact Ψ.injective hweq ▸ hw
        have hU₀_ne : U₀ ≠ ⊥ := fun h0' ↦ hUne <| by
          rw [Submodule.eq_bot_iff]; intro v hv
          have hv0 : Ψ.symm v ∈ U₀ := by simpa [U₀] using hv
          rw [h0', Submodule.mem_bot ℂ] at hv0
          simpa using congrArg Ψ hv0
        have hΨ_rep : ∀ η : Mp2Z,
            weilRep hD η ∘ₗ Ψ.toLinearMap =
              Ψ.toLinearMap ∘ₗ TensorProduct.map (weilRep hD₁ η) (weilRep hD₂ η) := fun η ↦ by
          have h1 := DFunLike.congr_fun (weilRep_comp_isometryLinearEquiv
            ((D₁.isNondegenerate_prod D₂).mpr ⟨hD₁, hD₂⟩) eIso η)
          have h2 := DFunLike.congr_fun (weilRep_prod_intertwine hD₁ hD₂ η)
          refine LinearMap.ext fun z ↦ ?_
          simpa [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe] using
            (h1 (prodTensorEquiv D₁ D₂ z)).trans (congrArg (isometryLinearEquiv eIso) (h2 z))
        have hU₀_diag : ∀ η : Mp2Z, ∀ z ∈ U₀,
            TensorProduct.map (weilRep hD₁ η) (weilRep hD₂ η) z ∈ U₀ := fun η z hz ↦ by
          rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← hΨ_rep η, LinearMap.comp_apply]
          exact hUinv η (Ψ z) hz
        obtain ⟨r, k, hrk⟩ := ((Nat.coprime_two_right.mpr hodd₁).mul_right hcop).isCoprime
        have hrk' : (m₁ : ℤ) * r + (2 * (m₂ : ℤ)) * k = 1 := by
          push_cast at hrk; linarith
        let ξ₁ : Mp2Z := mpT ^ ((2 * (m₂ : ℤ)) * k)
        let ξ₂ : Mp2Z := mpS * ξ₁ * mpS⁻¹
        have hξ₁_D₂ : weilRep hD₂ ξ₁ = LinearMap.id := by
          cases nonempty_fintype D₂; apply LinearMap.ext; intro f
          rw [D₂.fun_eq_sum_weilE f, map_sum, LinearMap.id_apply]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [map_smul, weilRep_weilE_mpT_zpow]
          have hq0 : ((2 * (m₂ : ℤ)) * k) • D₂.quadratic y = 0 := by
            rw [mul_comm, mul_smul, show (2 * (m₂ : ℤ)) = ((2 * Nat.card D₂ : ℕ) : ℤ) by
              rw [hcD₂]; push_cast; rfl, natCast_zsmul, D₂.two_mul_natCard_nsmul_quadratic,
              smul_zero]
          rw [hq0, AddChar.map_zero_eq_one, one_smul]
        have hξ₁_D₁ : weilRep hD₁ ξ₁ = weilRep hD₁ mpT := by
          cases nonempty_fintype D₁; apply LinearMap.ext; intro f
          rw [D₁.fun_eq_sum_weilE f, map_sum, map_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul, map_smul, weilRep_weilE_mpT_zpow, weilRep_weilE_mpT]
          have hq1 : ((2 * (m₂ : ℤ)) * k) • D₁.quadratic x = D₁.quadratic x := by
            have heq : (2 * (m₂ : ℤ)) * k = 1 - (m₁ : ℤ) * r := by linarith
            rw [heq, sub_zsmul, one_zsmul, mul_comm, mul_zsmul, ← hcD₁, natCast_zsmul,
              D₁.natCard_nsmul_quadratic_of_odd (hcD₁ ▸ hodd₁), smul_zero]
            simp
          rw [hq1]
        have hξ₂_D₂ : weilRep hD₂ ξ₂ = LinearMap.id := by
          dsimp [ξ₂]; rw [map_mul, map_mul, hξ₁_D₂, Module.End.mul_eq_comp,
            Module.End.mul_eq_comp, LinearMap.comp_id, ← Module.End.mul_eq_comp, ← map_mul,
            mul_inv_cancel, map_one, Module.End.one_eq_id]
        have hξ₂_D₁ : weilRep hD₁ ξ₂ = weilRep hD₁ (mpS * mpT * mpS⁻¹) := by
          dsimp [ξ₂]; rw [map_mul, map_mul, hξ₁_D₁, ← map_mul, ← map_mul]
        have hU₀_left : ∀ η : Mp2Z, ∀ z ∈ U₀,
            TensorProduct.map (weilRep hD₁ η) LinearMap.id z ∈ U₀ := by
          intro η z hz
          have hcl : ∀ σ ∈ Subgroup.closure ({mpT, mpS * mpT * mpS⁻¹} : Set Mp2Z),
              ∀ w ∈ U₀, TensorProduct.map (weilRep hD₁ σ) LinearMap.id w ∈ U₀ := by
            intro σ hσ
            induction hσ using Subgroup.closure_induction with
            | mem x hx =>
              rcases hx with rfl | rfl
              · intro w hw; rw [← hξ₁_D₁, ← hξ₁_D₂]; exact hU₀_diag ξ₁ w hw
              · intro w hw; rw [← hξ₂_D₁, ← hξ₂_D₂]; exact hU₀_diag ξ₂ w hw
            | one =>
              intro w hw
              rwa [map_one, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
            | mul a b _ _ iha ihb =>
              intro w hw
              rw [map_mul, Module.End.mul_eq_comp, show (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _) =
                LinearMap.id ∘ₗ LinearMap.id from rfl, TensorProduct.map_comp, LinearMap.comp_apply]
              exact iha _ (ihb w hw)
            | inv x _ ih =>
              intro w hw
              cases nonempty_fintype D₁; cases nonempty_fintype D₂
              let T := TensorProduct.map (weilRep hD₁ x) (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _)
              let Tinv := TensorProduct.map (weilRep hD₁ x⁻¹) (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _)
              have hTTinv : T ∘ₗ Tinv = LinearMap.id := by
                rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
                  map_one, Module.End.one_eq_id, LinearMap.id_comp, TensorProduct.map_id]
              have hTinvT : Tinv ∘ₗ T = LinearMap.id := by
                rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
                  map_one, Module.End.one_eq_id, LinearMap.id_comp, TensorProduct.map_id]
              let eT : ((D₁ → ℂ) ⊗[ℂ] (D₂ → ℂ)) ≃ₗ[ℂ] ((D₁ → ℂ) ⊗[ℂ] (D₂ → ℂ)) :=
                { toLinearMap := T,
                  invFun := Tinv,
                  left_inv := fun u ↦ by
                    change (Tinv ∘ₗ T) u = u; rw [hTinvT, LinearMap.id_apply],
                  right_inv := fun u ↦ by
                    change (T ∘ₗ Tinv) u = u; rw [hTTinv, LinearMap.id_apply] }
              have hmap_eq : U₀.map eT.toLinearMap = U₀ :=
                Submodule.eq_of_le_of_finrank_eq
                  (Submodule.map_le_iff_le_comap.mpr ih) (eT.finrank_map_eq U₀)
              have hmem : w ∈ U₀.map eT.toLinearMap := hmap_eq.symm ▸ hw
              obtain ⟨u, hu, huw⟩ := hmem
              have hinv : Tinv w = u := by
                rw [← huw]; change (Tinv ∘ₗ T) u = u; rw [hTinvT, LinearMap.id_apply]
              exact hinv ▸ hu
          exact hcl η (closure_mpT_conj_mpS ▸ Subgroup.mem_top η) z hz
        have hU₀_right : ∀ η : Mp2Z, ∀ z ∈ U₀,
            TensorProduct.map LinearMap.id (weilRep hD₂ η) z ∈ U₀ := fun η z hz ↦ by
          have h1 := hU₀_left η⁻¹ _ (hU₀_diag η z hz)
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← Module.End.mul_eq_comp,
            ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, LinearMap.id_comp] at h1
          exact h1
        obtain ⟨t, htU₀, htnz⟩ : ∃ t ∈ U₀, t ≠ 0 := by
          by_contra hc; push Not at hc; exact hU₀_ne ((Submodule.eq_bot_iff U₀).mpr hc)
        have hprod_nz : prodTensorEquiv D₁ D₂ t ≠ 0 := fun h0' ↦ htnz <| by
          apply (prodTensorEquiv D₁ D₂).injective; simpa using h0'
        obtain ⟨x₀, y₀, hxy₀⟩ : ∃ (x₀ : D₁) (y₀ : D₂), prodTensorEquiv D₁ D₂ t (x₀, y₀) ≠ 0 := by
          by_contra hc; push Not at hc; apply hprod_nz; ext ⟨x, y⟩; exact hc x y
        let ℓ : (D₂ → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj y₀
        let S₁ : Submodule ℂ (D₁ → ℂ) := Submodule.map (sliceLeft ℓ) U₀
        have hS₁_ne : S₁ ≠ ⊥ := fun h0' ↦ hxy₀ <| by
          rw [prodTensorEquiv_eq_sliceLeft]
          have hm : sliceLeft ℓ t ∈ S₁ := Submodule.mem_map_of_mem htU₀
          rw [h0', Submodule.mem_bot ℂ] at hm
          rw [hm, Pi.zero_apply]
        have hS₁_le : S₁ ≤ V₁ := by
          rw [Submodule.map_le_iff_le_comap]
          refine hU₀_le.trans (Submodule.span_le.mpr ?_)
          rintro _ ⟨v₁, hv₁, v₂, _, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, sliceLeft_tmul]
          exact V₁.smul_mem _ hv₁
        have hS₁_inv : ∀ η : Mp2Z, ∀ v ∈ S₁, weilRep hD₁ η v ∈ S₁ := by
          rintro η _ ⟨z, hz, rfl⟩
          rw [← LinearMap.comp_apply, ← sliceLeft_comp_map_left]
          exact Submodule.mem_map_of_mem (hU₀_left η z hz)
        have hS₁_eq : S₁ = V₁ := eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_prime_pow
          hD₁ hp he_pos hcD₁ ψ₁ hS₁_ne hS₁_le hS₁_inv
        obtain ⟨γ₁, hγ₁⟩ :=
          isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D₁)
        let w₁ := cyclicBaseVec D₁ ψ₁ γ₁
        have hw₁_V₁ : w₁ ∈ V₁ := cyclicBaseVec_mem_cyclicIrredSubrep hD₁ ψ₁ hγ₁
        obtain ⟨z₀, hz₀_U₀, hz₀_eq⟩ : ∃ z₀ ∈ U₀, sliceLeft ℓ z₀ = w₁ := by
          rw [← hS₁_eq] at hw₁_V₁; exact hw₁_V₁
        let P₁ := specProj hD₁ γ₁
        have hP₁_mem : TensorProduct.map P₁ (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _) z₀ ∈ U₀ := by
          have hsum : TensorProduct.map P₁ (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _) =
              ((addOrderOf (D₁.quadratic γ₁) : ℂ)⁻¹) •
                ∑ j : Fin (addOrderOf (D₁.quadratic γ₁)),
                  expCircle (-((j : ℤ) • D₁.quadratic γ₁)) •
                    TensorProduct.map (weilRep hD₁ (mpT ^ (j : ℤ)))
                      (LinearMap.id : (D₂ → ℂ) →ₗ[ℂ] _) := by
            apply TensorProduct.ext'; intro a b
            simp only [LinearMap.smul_apply, LinearMap.sum_apply, TensorProduct.map_tmul,
              LinearMap.id_apply, P₁, specProj_def]
            rw [← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
            simp_rw [← TensorProduct.smul_tmul']
          rw [hsum, LinearMap.smul_apply, LinearMap.sum_apply]
          exact U₀.smul_mem _ (U₀.sum_mem fun j _ ↦ by
            rw [LinearMap.smul_apply]; exact U₀.smul_mem _ (hU₀_left _ z₀ hz₀_U₀))
        let R : Submodule ℂ ((D₁ → ℂ) ⊗[ℂ] (D₂ → ℂ)) :=
          { carrier := { z | ∃ b ∈ V₂, TensorProduct.map P₁ LinearMap.id z = w₁ ⊗ₜ[ℂ] b },
            zero_mem' := ⟨0, V₂.zero_mem, by simp⟩,
            add_mem' := fun ⟨b₁, hb₁, h1'⟩ ⟨b₂, hb₂, h2'⟩ ↦
              ⟨b₁ + b₂, V₂.add_mem hb₁ hb₂, by rw [map_add, h1', h2', TensorProduct.tmul_add]⟩,
            smul_mem' := fun c _ ⟨b, hb, h1'⟩ ↦
              ⟨c • b, V₂.smul_mem c hb, by rw [map_smul, h1', TensorProduct.tmul_smul]⟩ }
        have hR_le : tensorSub V₁ V₂ ≤ R := Submodule.span_le.mpr <| by
          rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          refine ⟨v₁ γ₁ • v₂, V₂.smul_mem _ hv₂, ?_⟩
          rw [TensorProduct.map_tmul, LinearMap.id_apply,
            specProj_eq_smul_cyclicBaseVec hD₁ hp he_pos hcD₁ hγ₁ ψ₁ hv₁.1,
            TensorProduct.smul_tmul]
        obtain ⟨b, hbV₂, hb_eq⟩ := hR_le (hU₀_le hz₀_U₀)
        have hwb_U₀ : w₁ ⊗ₜ[ℂ] b ∈ U₀ := hb_eq ▸ hP₁_mem
        have hb_nz : b ≠ 0 := fun hb0 ↦ by
          have hsl := congrArg (sliceLeft ℓ) hb_eq
          have hwg : w₁ γ₁ = 1 := cyclicBaseVec_apply_gen D₁ ψ₁ hγ₁
          rw [← LinearMap.comp_apply, sliceLeft_comp_map_left, LinearMap.comp_apply, hz₀_eq,
            specProj_eq_smul_cyclicBaseVec hD₁ hp he_pos hcD₁ hγ₁ ψ₁ hw₁_V₁.1,
            hwg, one_smul, hb0, TensorProduct.tmul_zero, map_zero] at hsl
          exact cyclicBaseVec_ne_zero D₁ ψ₁ hγ₁ hsl
        let S₂ : Submodule ℂ (D₂ → ℂ) :=
          { carrier := { u₂ ∈ V₂ | w₁ ⊗ₜ[ℂ] u₂ ∈ U₀ },
            zero_mem' := ⟨V₂.zero_mem, by simp⟩,
            add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
              ⟨V₂.add_mem ha1 hb1, by rw [TensorProduct.tmul_add]; exact U₀.add_mem ha2 hb2⟩,
            smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦
              ⟨V₂.smul_mem c ha1, by rw [TensorProduct.tmul_smul]; exact U₀.smul_mem c ha2⟩ }
        have hS₂_ne : S₂ ≠ ⊥ := fun h0' ↦ hb_nz <| by
          have hb_mem : b ∈ S₂ := ⟨hbV₂, hwb_U₀⟩
          rwa [h0', Submodule.mem_bot ℂ] at hb_mem
        have hS₂_le : S₂ ≤ V₂ := fun _ hu ↦ hu.1
        have hS₂_inv : ∀ η : Mp2Z, ∀ u₂ ∈ S₂, weilRep hD₂ η u₂ ∈ S₂ := fun η u₂ hu₂ ↦
          ⟨weilRep_mem_cyclicIrredSubrep hD₂ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₂) ψ₂ η
              hu₂.1,
           by have h := hU₀_right η (w₁ ⊗ₜ[ℂ] u₂) hu₂.2
              rwa [TensorProduct.map_tmul, LinearMap.id_apply] at h⟩
        have hS₂_eq : S₂ = V₂ := ih m₂.primeFactors.card hm₂_lt hD₂ (by rw [hcD₂]) ψ₂ S₂
          hS₂_ne hS₂_le hS₂_inv
        have hspan_le : tensorSub V₁ V₂ ≤ U₀ := Submodule.span_le.mpr <| by
          rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          have hv₂_S₂ : v₂ ∈ S₂ := hS₂_eq.symm ▸ hv₂
          let T₁ : Submodule ℂ (D₁ → ℂ) :=
            { carrier := { u₁ ∈ V₁ | u₁ ⊗ₜ[ℂ] v₂ ∈ U₀ },
              zero_mem' := ⟨V₁.zero_mem, by simp⟩,
              add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
                ⟨V₁.add_mem ha1 hb1, by rw [TensorProduct.add_tmul]; exact U₀.add_mem ha2 hb2⟩,
              smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦
                ⟨V₁.smul_mem c ha1, by rw [← TensorProduct.smul_tmul']; exact U₀.smul_mem c ha2⟩ }
          have hT₁_ne : T₁ ≠ ⊥ := fun h0' ↦ cyclicBaseVec_ne_zero D₁ ψ₁ hγ₁ <| by
            have hw1 : w₁ ∈ T₁ := ⟨hw₁_V₁, hv₂_S₂.2⟩
            rwa [h0', Submodule.mem_bot ℂ] at hw1
          have hT₁_le : T₁ ≤ V₁ := fun _ hu ↦ hu.1
          have hT₁_inv : ∀ η : Mp2Z, ∀ u₁ ∈ T₁, weilRep hD₁ η u₁ ∈ T₁ := fun η u₁ hu₁ ↦
            ⟨weilRep_mem_cyclicIrredSubrep hD₁ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₁) ψ₁ η
                hu₁.1,
             by have h := hU₀_left η (u₁ ⊗ₜ[ℂ] v₂) hu₁.2
                rwa [TensorProduct.map_tmul, LinearMap.id_apply] at h⟩
          have hT₁_eq : T₁ = V₁ := eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_prime_pow
            hD₁ hp he_pos hcD₁ ψ₁ hT₁_ne hT₁_le hT₁_inv
          exact (hT₁_eq.symm ▸ hv₁).2
        refine le_antisymm hUV fun v hv ↦ ?_
        rw [hV_eq, Submodule.mem_map] at hv
        obtain ⟨z, hz, rfl⟩ := hv
        exact hspan_le hz

private lemma eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_one {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (hD : D.IsNondegenerate) (ψ : orthogonalGroup D →* ℂˣ)
    {U : Submodule ℂ (D → ℂ)} (hUne : U ≠ ⊥)
    (hUV : U ≤ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ)
    (hUinv : ∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U) :
    U = cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ :=
  eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_one_aux (Nat.card D).primeFactors.card hD le_rfl
    ψ U hUne hUV hUinv

end CompositeIrred

/-! ## General `M` transfer, irreducibility, and Theorem 2.8 summary -/

section GeneralM

private lemma range_arrowOp_congr {A : FiniteQuadraticModule.{u}} {H₁ H₂ : AddSubgroup A}
    (heq : H₁ = H₂) (h₁ : A.IsIsotropic H₁) (h₂ : A.IsIsotropic H₂) :
    LinearMap.range (arrowOp A h₁) = LinearMap.range (arrowOp A h₂) := by
  subst heq; rfl

private lemma range_arrowOp_tower {A : FiniteQuadraticModule.{u}} {J H : AddSubgroup A}
    (hJ : A.IsIsotropic J) (hH : A.IsIsotropic H) (hJH : J ≤ H)
    {K : AddSubgroup (A.orthogonalQuotient J hJ)}
    (hKeq : K = (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement J)).map
      (A.orthogonalQuotientMk J hJ)) (hK : (A.orthogonalQuotient J hJ).IsIsotropic K) :
    LinearMap.range (arrowOp A hH) =
      Submodule.map (arrowOp A hJ) (LinearMap.range (arrowOp _ hK)) := by
  have hcomp := arrowOp_comp_arrowOp hJ hH hJH
  have hr1 : LinearMap.range (arrowOp A hH ∘ₗ
      (isometryLinearEquiv (orthogonalQuotientTowerIsometry hJ hH hJH)).toLinearMap) =
      LinearMap.range (arrowOp A hH) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have hr2 : LinearMap.range (arrowOp A hJ ∘ₗ arrowOp (A.orthogonalQuotient J hJ)
      (hH.map_orthogonalQuotientMk hJ)) =
      Submodule.map (arrowOp A hJ)
        (LinearMap.range (arrowOp _ (hH.map_orthogonalQuotientMk hJ))) :=
    LinearMap.range_comp _ _
  rw [← hr1, hcomp, hr2, range_arrowOp_congr hKeq.symm (hH.map_orthogonalQuotientMk hJ) hK]

/-- Transfer identification `V_{M, ψ}(D) = ↑_{H_M}(V_{1, ψ_M}(H_M⊥ / H_M))` for admissible
`(M, ψ)`. -/
theorem cyclicIrredSubrep_eq_map_arrowOp {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) {ψ : orthogonalGroup D →* ℂˣ}
    (hadm : IsCyclicAdmissible M ψ) :
    let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
    have : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
    cyclicIrredSubrep hD hM hM_iso ψ = Submodule.map (arrowOp D hM_iso)
      (cyclicIrredSubrep (hD.isNondegenerate_orthogonalQuotient D hM_iso)
        (one_dvd _) (isIsotropic_cyclicSubgroup_one Q) (orthoQuotientChar hD hM hadm)) := by
  intro Q hQcyc
  let hQ := hD.isNondegenerate_orthogonalQuotient D hM_iso
  let ψQ := orthoQuotientChar hD hM hadm
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM Nat.card_pos
  have hQcard : Nat.card Q = Nat.card D / M ^ 2 := by
    have hmul := hD.card_orthogonalQuotient_mul_card_sq D hM_iso
    rw [card_cyclicSubgroup D hM] at hmul
    exact Nat.eq_div_of_mul_eq_left (pow_pos hMpos 2).ne' hmul
  refine le_antisymm ?_ ?_
  · rintro v hv
    obtain ⟨φ, rfl⟩ := hv.2.1
    refine Submodule.mem_map_of_mem ?_
    rw [mem_cyclicIrredSubrep_iff]
    refine ⟨fun q ↦ ?_, (mem_range_arrowOp_iff Q _ _).mpr
        ⟨fun x hx ↦ absurd (by rw [cyclicSubgroup_one]; simp) hx,
         fun x γ hγ ↦ by rw [cyclicSubgroup_one, AddSubgroup.mem_bot] at hγ; rw [hγ, add_zero]⟩,
      fun L' hL' hL'_iso _ hL'1 w' hw' ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := orthoQuotientHom_surjective hD hM hM_iso q
      apply arrowOp_injective D hM_iso
      rw [← orthogonalAction_arrowOp hM_iso g φ, hv.1 g, map_smul]
      congr 1; exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) (orthoQuotientChar_apply hD hM hadm g).symm
    · let L := M * L'
      have hML' : M ^ 2 * L' ∣ Nat.card D := by
        rw [hQcard] at hL'
        have hM2 : M ^ 2 ∣ Nat.card D := (isIsotropic_cyclicSubgroup_iff D hD hM).mp hM_iso |>.1
        obtain ⟨k, hk⟩ := hL'
        exact ⟨k, by rw [mul_assoc, ← hk, Nat.mul_div_cancel' hM2]⟩
      have hL : L ∣ Nat.card D := (show L ∣ M ^ 2 * L' from by
        rw [sq, mul_assoc]; exact dvd_mul_left L M).trans hML'
      have hML : M ∣ L := ⟨L', rfl⟩
      have hLM : L ≠ M := fun heq ↦ hL'1 (mul_left_cancel₀ hMpos.ne' (heq.trans (mul_one M).symm))
      have hLdiv : L / M = L' := Nat.mul_div_cancel_left L' hMpos
      have hpull :
          (orthogonalQuotientSubgroupOrderIso hM_iso (cyclicSubgroup Q L') : AddSubgroup D) =
          cyclicSubgroup D L := by
        simpa [hLdiv] using cyclicSubgroup_orthogonalQuotient_pullback D hM hML hM_iso
          (by simpa [hLdiv] using hL')
      have hL_iso : D.IsIsotropic (cyclicSubgroup D L) := by
        rw [← hpull]
        exact (TauCeti.FiniteQuadraticModule.isIsotropic_orthogonalQuotientSubgroupOrderIso_iff
          hM_iso _).mpr hL'_iso
      have hKeq : cyclicSubgroup Q L' =
          ((cyclicSubgroup D L).addSubgroupOf
            (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M))).map
            (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso) := by
        have hs := (TauCeti.FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso
          hM_iso).symm_apply_apply (cyclicSubgroup Q L')
        rw [TauCeti.FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso_symm_apply] at hs
        rw [← hs, hpull]
      have hrange_eq := range_arrowOp_tower hM_iso hL_iso
        ((cyclicSubgroup_le_iff D hM hL).mpr hML) hKeq hL'_iso
      have hw_range : arrowOp D hM_iso w' ∈ LinearMap.range (arrowOp D hL_iso) := by
        rw [hrange_eq]; exact Submodule.mem_map_of_mem hw'
      rw [← weilInner_arrowOp hM_iso w' φ]
      exact hv.2.2 L hL hL_iso hML hLM _ hw_range
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [mem_cyclicIrredSubrep_iff]
    refine ⟨fun g ↦ ?_, ⟨φ, rfl⟩, fun L hL hL_iso hML hLM w hw ↦ ?_⟩
    · rw [orthogonalAction_arrowOp hM_iso g φ, hφ.1 (orthoQuotientHom hM_iso g),
        orthoQuotientChar_apply hD hM hadm g, map_smul]
    · let L' := L / M
      have hL2 : L ^ 2 ∣ Nat.card D := (isIsotropic_cyclicSubgroup_iff D hD hL).mp hL_iso |>.1
      have hM2L' : M ^ 2 * L' ∣ Nat.card D := by
        have h1 : M ^ 2 * L' = M * L := by rw [sq, mul_assoc, Nat.mul_div_cancel' hML]
        have h2 : M * L ∣ L ^ 2 := by rw [sq]; exact Nat.mul_dvd_mul_right hML L
        exact (h1 ▸ h2).trans hL2
      have hL' : L' ∣ Nat.card Q := by
        rw [hQcard]
        have hM2_pos : 0 < M ^ 2 := pow_pos hMpos 2
        obtain ⟨k, hk⟩ := hM2L'
        exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hM2_pos]⟩
      have hL'1 : L' ≠ 1 := fun h1 ↦
        hLM (by rw [← Nat.mul_div_cancel' hML, show L / M = L' from rfl, h1, mul_one])
      have hpull :
          (orthogonalQuotientSubgroupOrderIso hM_iso (cyclicSubgroup Q L') : AddSubgroup D) =
          cyclicSubgroup D L :=
        cyclicSubgroup_orthogonalQuotient_pullback D hM hML hM_iso hL'
      have hL'_iso : Q.IsIsotropic (cyclicSubgroup Q L') :=
        (TauCeti.FiniteQuadraticModule.isIsotropic_orthogonalQuotientSubgroupOrderIso_iff
          hM_iso _).mp (hpull ▸ hL_iso)
      have hKeq : cyclicSubgroup Q L' =
          ((cyclicSubgroup D L).addSubgroupOf
            (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M))).map
            (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso) := by
        have hs := (TauCeti.FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso
          hM_iso).symm_apply_apply (cyclicSubgroup Q L')
        rw [TauCeti.FiniteQuadraticModule.orthogonalQuotientSubgroupOrderIso_symm_apply] at hs
        rw [← hs, hpull]
      have hrange_eq := range_arrowOp_tower hM_iso hL_iso
        ((cyclicSubgroup_le_iff D hM hL).mpr hML) hKeq hL'_iso
      rw [hrange_eq, Submodule.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rw [weilInner_arrowOp hM_iso w' φ]
      exact hφ.2.2 L' hL' hL'_iso (one_dvd L') hL'1 w' hw'

/-- Every admissible `cyclicIrredSubrep` is nonzero (Theorem 2.8, `\label{cycdecom}`). -/
theorem cyclicIrredSubrep_ne_bot {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) {ψ : orthogonalGroup D →* ℂˣ}
    (hadm : IsCyclicAdmissible M ψ) :
    cyclicIrredSubrep hD hM hM_iso ψ ≠ ⊥ := by
  let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
  have : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
  obtain ⟨γQ, hγQ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic Q)
  have hwQ := cyclicBaseVec_mem_cyclicIrredSubrep (hD.isNondegenerate_orthogonalQuotient D hM_iso)
    (orthoQuotientChar hD hM hadm) hγQ
  have hv_mem : arrowOp D hM_iso (cyclicBaseVec Q (orthoQuotientChar hD hM hadm) γQ) ∈
      cyclicIrredSubrep hD hM hM_iso ψ := by
    rw [cyclicIrredSubrep_eq_map_arrowOp hD hM hM_iso hadm]
    exact Submodule.mem_map_of_mem hwQ
  intro hbot; rw [hbot, Submodule.mem_bot ℂ] at hv_mem
  exact cyclicBaseVec_ne_zero Q _ hγQ (arrowOp_injective D hM_iso (by simpa using hv_mem))

/-- Every nonzero `Mp2Z`-invariant subspace of an admissible `cyclicIrredSubrep` equals the whole
component (Theorem 2.8, `\label{cycdecom}`). -/
theorem eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) {ψ : orthogonalGroup D →* ℂˣ}
    (hadm : IsCyclicAdmissible M ψ) {U : Submodule ℂ (D → ℂ)}
    (hUne : U ≠ ⊥) (hUV : U ≤ cyclicIrredSubrep hD hM hM_iso ψ)
    (hUinv : ∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U) :
    U = cyclicIrredSubrep hD hM hM_iso ψ := by
  let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
  let : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
  have hQ := hD.isNondegenerate_orthogonalQuotient D hM_iso
  have hV_eq := cyclicIrredSubrep_eq_map_arrowOp hD hM hM_iso hadm
  let UQ : Submodule ℂ (Q → ℂ) := U.comap (arrowOp D hM_iso)
  have hUQ_le : UQ ≤ cyclicIrredSubrep hQ (one_dvd _) (isIsotropic_cyclicSubgroup_one Q)
      (orthoQuotientChar hD hM hadm) := fun φ hφ ↦ by
    have hv := hUV hφ
    rw [hV_eq, Submodule.mem_map] at hv
    obtain ⟨φ', hφ', heq⟩ := hv
    exact arrowOp_injective D hM_iso heq ▸ hφ'
  have hUQ_ne : UQ ≠ ⊥ := fun h0 ↦ hUne <| by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hvV := hUV hv
    rw [hV_eq, Submodule.mem_map] at hvV
    obtain ⟨φ, _, rfl⟩ := hvV
    have hφ0 : φ ∈ UQ := hv
    rw [h0, Submodule.mem_bot ℂ] at hφ0
    rw [hφ0, map_zero]
  have hUQ_inv : ∀ ξ : Mp2Z, ∀ φ ∈ UQ, weilRep hQ ξ φ ∈ UQ := fun ξ φ hφ ↦ by
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← weilRep_comp_arrowOp hD hM_iso ξ,
      LinearMap.comp_apply]
    exact hUinv ξ _ hφ
  have hUQ_eq := eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_one hQ
    (orthoQuotientChar hD hM hadm) hUQ_ne hUQ_le hUQ_inv
  refine le_antisymm hUV ?_
  rw [hV_eq, ← hUQ_eq, Submodule.map_le_iff_le_comap]

/-- Every admissible `cyclicIrredSubrepresentation` is an irreducible `Mp2Z`-representation
(Theorem 2.8, `\label{cycdecom}`). -/
theorem isIrreducible_cyclicIrredSubrepresentation {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) {ψ : orthogonalGroup D →* ℂˣ}
    (hadm : IsCyclicAdmissible M ψ) :
    Representation.IsIrreducible
      (cyclicIrredSubrepresentation hD hM hM_iso ψ).toRepresentation := by
  let V := cyclicIrredSubrepresentation hD hM hM_iso ψ
  change IsSimpleOrder (Subrepresentation V.toRepresentation)
  have hVne : cyclicIrredSubrep hD hM hM_iso ψ ≠ ⊥ :=
    cyclicIrredSubrep_ne_bot hD hM hM_iso hadm
  have hnt : Nontrivial (Subrepresentation V.toRepresentation) := by
    obtain ⟨v, hv, hvnz⟩ : ∃ v ∈ cyclicIrredSubrep hD hM hM_iso ψ, v ≠ 0 := by
      by_contra hc; push Not at hc; exact hVne ((Submodule.eq_bot_iff _).mpr hc)
    refine ⟨⟨⊥, ⊤, fun h ↦ hvnz ?_⟩⟩
    have hm : (⟨v, hv⟩ : V.toSubmodule) ∈ (⊤ : Subrepresentation V.toRepresentation) :=
      Submodule.mem_top
    rw [← h, ← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot,
      Submodule.mem_bot ℂ] at hm
    exact congrArg Subtype.val hm
  refine ⟨fun S ↦ ?_⟩
  let U : Submodule ℂ (D → ℂ) := S.toSubmodule.map V.toSubmodule.subtype
  have hUV : U ≤ cyclicIrredSubrep hD hM hM_iso ψ :=
    Submodule.map_subtype_le _ _
  have hUinv : ∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U := by
    rintro ξ _ ⟨x, hx, rfl⟩
    exact ⟨⟨weilRep hD ξ x.1, V.apply_mem_toSubmodule ξ x.2⟩, S.apply_mem_toSubmodule ξ hx, rfl⟩
  by_cases hU0 : U = ⊥
  · left; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxU : (x : D → ℂ) ∈ U := Submodule.mem_map_of_mem hx
    rw [hU0, Submodule.mem_bot ℂ] at hxU
    exact Subtype.ext hxU
  · right
    have hUeq := eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep hD hM hM_iso hadm hU0 hUV hUinv
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro x _
    have hxU : (x : D → ℂ) ∈ U := hUeq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hxU
    exact (Subtype.ext hyx) ▸ hy

/-- **Theorem 2.8 (`\label{cycdecom}`)**: complete irreducible orthogonal decomposition of the
Weil representation `weilRep hD` of any nondegenerate cyclic discriminant form `D` into the
admissible subrepresentations `cyclicIrredSubrep hD hM hM_iso ψ`. -/
theorem cyclic_weilRep_decomp {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) :
    (∀ (M : ℕ) (hM : M ∣ Nat.card D) (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
        (ψ : orthogonalGroup D →* ℂˣ),
      (∀ ξ : Mp2Z, ∀ v ∈ cyclicIrredSubrep hD hM hM_iso ψ,
        weilRep hD ξ v ∈ cyclicIrredSubrep hD hM hM_iso ψ) ∧
      (¬ IsCyclicAdmissible M ψ → cyclicIrredSubrep hD hM hM_iso ψ = ⊥) ∧
      (IsCyclicAdmissible M ψ →
        cyclicIrredSubrep hD hM hM_iso ψ ≠ ⊥ ∧
        Representation.IsIrreducible
          (cyclicIrredSubrepresentation hD hM hM_iso ψ).toRepresentation)) ∧
    (∀ (M₁ M₂ : ℕ) (hM₁ : M₁ ∣ Nat.card D) (hM₂ : M₂ ∣ Nat.card D)
        (hM₁_iso : D.IsIsotropic (cyclicSubgroup D M₁))
        (hM₂_iso : D.IsIsotropic (cyclicSubgroup D M₂))
        (ψ₁ ψ₂ : orthogonalGroup D →* ℂˣ), (M₁ ≠ M₂ ∨ ψ₁ ≠ ψ₂) →
        ∀ v₁ ∈ cyclicIrredSubrep hD hM₁ hM₁_iso ψ₁,
        ∀ v₂ ∈ cyclicIrredSubrep hD hM₂ hM₂_iso ψ₂, D.weilInner v₁ v₂ = 0) ∧
    ((⨆ (M : ℕ) (hM : M ∣ Nat.card D) (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
        (ψ : orthogonalGroup D →* ℂˣ) (_ : IsCyclicAdmissible M ψ),
        cyclicIrredSubrep hD hM hM_iso ψ) = ⊤) :=
  ⟨fun _ hM hM_iso ψ ↦
    ⟨fun ξ _ hv ↦ weilRep_mem_cyclicIrredSubrep hD hM hM_iso ψ ξ hv,
     cyclicIrredSubrep_eq_bot_of_not_isCyclicAdmissible hD hM hM_iso ψ,
     fun hadm ↦ ⟨cyclicIrredSubrep_ne_bot hD hM hM_iso hadm,
       isIrreducible_cyclicIrredSubrepresentation hD hM hM_iso hadm⟩⟩,
   fun _ _ hM₁ hM₂ hM₁_iso hM₂_iso _ _ hne _ hv₁ _ hv₂ ↦
     cyclicIrredSubrep_orthogonal hD hM₁ hM₂ hM₁_iso hM₂_iso hne hv₁ hv₂,
   iSup_cyclicIrredSubrep_eq_top hD⟩

end GeneralM

end Papers.arxiv_2106_03247
