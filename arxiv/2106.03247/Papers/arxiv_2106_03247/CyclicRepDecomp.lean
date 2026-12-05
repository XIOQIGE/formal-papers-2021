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

public import Papers.arxiv_2106_03247.CyclicRepProj

/-!
# Cyclic Subrepresentations: Invariance, Orthogonality, and Completeness

Definition of the subrepresentations `cyclicIrredSubrep`, `Mp2Z`-invariance, vanishing for
non-admissible pairs `(M, ψ)`, pairwise orthogonality, and orthogonal completeness
`iSup_cyclicIrredSubrep_eq_top` (Theorem 2.8 `\label{cycdecom}` of Shaul Zemel, *Integral Bases
and Invariant Vectors for Weil Representations*, `arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra InnerProductSpace

universe u

/-! ## `cyclicIrredSubrep`, invariance, non-admissible vanishing, and orthogonality -/

section CyclicIrredDef

/-- The subrepresentation `V_{M, ψ} ≤ (D → ℂ)` associated with a divisor `M ∣ Nat.card D` with
isotropic `cyclicSubgroup D M` and character `ψ : orthogonalGroup D →* ℂˣ` (Theorem 2.8,
`\label{cycdecom}`). -/
noncomputable def cyclicIrredSubrep {D : FiniteQuadraticModule.{u}} [_inst : IsAddCyclic D]
    (_hD : D.IsNondegenerate) {M : ℕ} (_hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (ψ : orthogonalGroup D →* ℂˣ) :
    Submodule ℂ (D → ℂ) where
  carrier := {v : D → ℂ |
    (∀ g : orthogonalGroup D, D.orthogonalAction g v = (ψ g : ℂ) • v) ∧
    v ∈ LinearMap.range (arrowOp D hM_iso) ∧
    ∀ (L : ℕ) (_hL : L ∣ Nat.card D) (hL_iso : D.IsIsotropic (cyclicSubgroup D L)),
      M ∣ L → L ≠ M → ∀ w ∈ LinearMap.range (arrowOp D hL_iso), D.weilInner w v = 0}
  zero_mem' := ⟨fun _ ↦ by simp, Submodule.zero_mem _, fun _ _ _ _ _ w _ ↦ D.weilInner_zero_right w⟩
  add_mem' {u v} hu hv := ⟨fun g ↦ by
    rw [map_add, hu.1 g, hv.1 g, smul_add], Submodule.add_mem _ hu.2.1 hv.2.1,
    fun L hL hL_iso hML hLM w hw ↦ by
      rw [D.weilInner_add_right, hu.2.2 L hL hL_iso hML hLM w hw,
        hv.2.2 L hL hL_iso hML hLM w hw, add_zero]⟩
  smul_mem' c {v} hv := ⟨fun g ↦ by
    rw [map_smul, hv.1 g, smul_comm], Submodule.smul_mem _ c hv.2.1,
    fun L hL hL_iso hML hLM w hw ↦ by
      rw [D.weilInner_smul_right, hv.2.2 L hL hL_iso hML hLM w hw, mul_zero]⟩

/-- Membership criterion for `cyclicIrredSubrep`. -/
theorem mem_cyclicIrredSubrep_iff {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (ψ : orthogonalGroup D →* ℂˣ) (v : D → ℂ) :
    v ∈ cyclicIrredSubrep hD hM hM_iso ψ ↔
      (∀ g : orthogonalGroup D, D.orthogonalAction g v = (ψ g : ℂ) • v) ∧
      v ∈ LinearMap.range (arrowOp D hM_iso) ∧
      ∀ (L : ℕ) (_hL : L ∣ Nat.card D) (hL_iso : D.IsIsotropic (cyclicSubgroup D L)),
        M ∣ L → L ≠ M → ∀ w ∈ LinearMap.range (arrowOp D hL_iso), D.weilInner w v = 0 :=
  Iff.rfl

/-- `cyclicIrredSubrep hD hM hM_iso ψ` is invariant under `weilRep hD ξ` for every `ξ : Mp2Z`. -/
theorem weilRep_mem_cyclicIrredSubrep {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (ψ : orthogonalGroup D →* ℂˣ)
    (ξ : Mp2Z) {v : D → ℂ} (hv : v ∈ cyclicIrredSubrep hD hM hM_iso ψ) :
    weilRep hD ξ v ∈ cyclicIrredSubrep hD hM hM_iso ψ := by
  rw [mem_cyclicIrredSubrep_iff] at hv ⊢
  refine ⟨fun g ↦ ?_, ?_, fun L hL hL_iso hML hLM w hw ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← weilRep_comp_orthogonalAction hD g ξ, LinearMap.comp_apply,
      hv.1 g, map_smul]
  · obtain ⟨φ, rfl⟩ := hv.2.1
    refine ⟨weilRep (hD.isNondegenerate_orthogonalQuotient D hM_iso) ξ φ, ?_⟩
    exact (DFunLike.congr_fun (weilRep_comp_arrowOp hD hM_iso ξ) φ).symm
  · obtain ⟨φ, rfl⟩ := hw
    have hw' : arrowOp D hL_iso (weilRep (hD.isNondegenerate_orthogonalQuotient D hL_iso) ξ⁻¹ φ) ∈
        LinearMap.range (arrowOp D hL_iso) := ⟨_, rfl⟩
    have hw_eq : weilRep hD ξ⁻¹ (arrowOp D hL_iso φ) =
        arrowOp D hL_iso (weilRep (hD.isNondegenerate_orthogonalQuotient D hL_iso) ξ⁻¹ φ) :=
      DFunLike.congr_fun (weilRep_comp_arrowOp hD hL_iso ξ⁻¹) φ
    have hinv : weilRep hD ξ⁻¹ (weilRep hD ξ v) = v := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_eq_id, LinearMap.id_apply]
    rw [← weilInner_weilRep hD ξ⁻¹ (arrowOp D hL_iso φ) (weilRep hD ξ v), hinv, hw_eq]
    exact hv.2.2 L hL hL_iso hML hLM _ hw'

/-- `cyclicIrredSubrep hD hM hM_iso ψ` bundled as a `Subrepresentation` of `weilRep hD`. -/
noncomputable def cyclicIrredSubrepresentation {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (ψ : orthogonalGroup D →* ℂˣ) :
    Subrepresentation (weilRep hD) where
  toSubmodule := cyclicIrredSubrep hD hM hM_iso ψ
  apply_mem_toSubmodule := fun ξ _ hv ↦ weilRep_mem_cyclicIrredSubrep hD hM hM_iso ψ ξ hv

/-- If `¬ IsCyclicAdmissible M ψ`, then `cyclicIrredSubrep hD hM hM_iso ψ = ⊥`. -/
theorem cyclicIrredSubrep_eq_bot_of_not_isCyclicAdmissible {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (ψ : orthogonalGroup D →* ℂˣ)
    (hnot : ¬ IsCyclicAdmissible M ψ) :
    cyclicIrredSubrep hD hM hM_iso ψ = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  have hnotker : ¬ (orthoQuotientHom hM_iso).ker ≤ ψ.ker := fun hle ↦ hnot ⟨hM_iso, hle⟩
  obtain ⟨g, hgker, hgψ⟩ : ∃ g ∈ (orthoQuotientHom hM_iso).ker, ψ g ≠ 1 := by
    by_contra hc; push Not at hc; exact hnotker fun g hg ↦ MonoidHom.mem_ker.mpr (hc g hg)
  obtain ⟨φ, rfl⟩ := hv.2.1
  have hact : D.orthogonalAction g (arrowOp D hM_iso φ) = arrowOp D hM_iso φ := by
    rw [orthogonalAction_arrowOp hM_iso g φ, MonoidHom.mem_ker.mp hgker, map_one,
      Module.End.one_eq_id, LinearMap.id_apply]
  have hpsi := hv.1 g
  rw [hact] at hpsi
  have hsub : ((ψ g : ℂ) - 1) • arrowOp D hM_iso φ = 0 := by
    rw [sub_smul, one_smul, ← hpsi, sub_self]
  have hne : (ψ g : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hgψ (Units.ext h)
  exact (smul_eq_zero.mp hsub).resolve_left hne

/-- `M = 1` is always admissible for every character `ψ`. -/
theorem isCyclicAdmissible_one {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (ψ : orthogonalGroup D →* ℂˣ) :
    IsCyclicAdmissible (D := D) 1 ψ := by
  rw [isCyclicAdmissible_iff_prime_criterion hD (one_dvd _) ψ]
  refine ⟨isIsotropic_cyclicSubgroup_one D, fun p hpD hcond ↦ ?_⟩
  rw [one_pow, Nat.div_one] at hcond
  exfalso
  rcases hcond with hnd | ⟨_, h4, h4nd⟩
  · exact hnd hpD
  · exact h4nd h4

private lemma cyclicSubgroup_le_orthoComp_of_isotropic_lcm {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] {A B L : ℕ} (hA : A ∣ Nat.card D) (hB : B ∣ Nat.card D)
    (hL : L ∣ Nat.card D) (hL_iso : D.IsIsotropic (cyclicSubgroup D L))
    (hAL : A ∣ L) (hBL : B ∣ L) :
    cyclicSubgroup D A ≤ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D B) :=
  ((cyclicSubgroup_le_iff D hA hL).mpr hAL).trans <|
    (hL_iso.le_orthogonalComplement D).trans <|
    D.toFiniteBilinearModule.orthogonalComplement_anti ((cyclicSubgroup_le_iff D hB hL).mpr hBL)

/-- Orthogonality of distinct `cyclicIrredSubrep` components (Theorem 2.8, `\label{cycdecom}`). -/
theorem cyclicIrredSubrep_orthogonal {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M₁ M₂ : ℕ} (hM₁ : M₁ ∣ Nat.card D) (hM₂ : M₂ ∣ Nat.card D)
    (hM₁_iso : D.IsIsotropic (cyclicSubgroup D M₁))
    (hM₂_iso : D.IsIsotropic (cyclicSubgroup D M₂))
    {ψ₁ ψ₂ : orthogonalGroup D →* ℂˣ} (hne : M₁ ≠ M₂ ∨ ψ₁ ≠ ψ₂)
    {v₁ v₂ : D → ℂ} (hv₁ : v₁ ∈ cyclicIrredSubrep hD hM₁ hM₁_iso ψ₁)
    (hv₂ : v₂ ∈ cyclicIrredSubrep hD hM₂ hM₂_iso ψ₂) :
    D.weilInner v₁ v₂ = 0 := by
  by_cases hψ : ψ₁ ≠ ψ₂
  · exact weilInner_eq_zero_of_orthoChar_ne hD hψ hv₁.1 hv₂.1
  · have hMne : M₁ ≠ M₂ := hne.resolve_right hψ
    by_cases hM12 : M₁ ∣ M₂
    · have h0 := hv₁.2.2 M₂ hM₂ hM₂_iso hM12 hMne.symm v₂ hv₂.2.1
      simpa using congrArg (starRingEnd ℂ) h0
    · set L := Nat.lcm M₁ M₂
      have hL : L ∣ Nat.card D := Nat.lcm_dvd hM₁ hM₂
      have hL_iso : D.IsIsotropic (cyclicSubgroup D L) :=
        isIsotropic_cyclicSubgroup_lcm D hD hM₁ hM₂ hM₁_iso hM₂_iso
      have hML₁ : M₁ ∣ L := Nat.dvd_lcm_left M₁ M₂
      have hML₂ : M₂ ∣ L := Nat.dvd_lcm_right M₁ M₂
      have hLM₂ : L ≠ M₂ := fun heq ↦ hM12 (heq ▸ hML₁)
      set u := arrowProj D hM₂_iso v₁
      have hu_range : u ∈ LinearMap.range (arrowOp D hL_iso) := by
        rw [mem_range_arrowOp_iff]
        have hv₁_mem := (mem_range_arrowOp_iff D hM₁_iso v₁).mp hv₁.2.1
        have hu_mem := (mem_range_arrowOp_iff D hM₂_iso u).mp ⟨_, rfl⟩
        have hsup : cyclicSubgroup D M₁ ⊔ cyclicSubgroup D M₂ = cyclicSubgroup D L :=
          cyclicSubgroup_sup D hM₁ hM₂
        have hH₂_perp₁ := cyclicSubgroup_le_orthoComp_of_isotropic_lcm hM₂ hM₁ hL hL_iso hML₂ hML₁
        have hH₁_perp₂ := cyclicSubgroup_le_orthoComp_of_isotropic_lcm hM₁ hM₂ hL hL_iso hML₁ hML₂
        refine ⟨fun x hx ↦ ?_, fun x γ hγ ↦ ?_⟩
        · rw [← hsup, D.toFiniteBilinearModule.orthogonalComplement_sup, AddSubgroup.mem_inf] at hx
          by_cases hx₂ : x ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂)
          · have hx₁ : x ∉ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₁) :=
              fun hm ↦ hx ⟨hm, hx₂⟩
            cases nonempty_fintype (cyclicSubgroup D M₂)
            dsimp [u]
            rw [arrowProj_apply_of_mem D hM₂_iso v₁ hx₂, Finset.sum_eq_zero, mul_zero]
            intro γ _
            refine hv₁_mem.1 (x + γ.1) fun hm ↦ hx₁ ?_
            simpa only [add_sub_cancel_right] using
              (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₁)).sub_mem
                hm (hH₂_perp₁ γ.2)
          · exact hu_mem.1 x hx₂
        · rw [← hsup, AddSubgroup.mem_sup] at hγ
          obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := hγ
          rw [← add_assoc, hu_mem.2 (x + γ₁) γ₂ hγ₂]
          by_cases hx₂ : x ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂)
          · have hx₁₂ : x + γ₁ ∈
                D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂) :=
              (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂)).add_mem
                hx₂ (hH₁_perp₂ hγ₁)
            cases nonempty_fintype (cyclicSubgroup D M₂)
            dsimp [u]
            rw [arrowProj_apply_of_mem D hM₂_iso v₁ hx₁₂,
              arrowProj_apply_of_mem D hM₂_iso v₁ hx₂]
            congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [show x + γ₁ + (γ : D) = (x + (γ : D)) + γ₁ by abel]
            exact hv₁_mem.2 (x + γ.1) γ₁ hγ₁
          · have hx₁₂ : x + γ₁ ∉
                D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂) :=
              fun hm ↦ hx₂ <| by
                simpa only [add_sub_cancel_right] using
                  (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M₂)).sub_mem
                    hm (hH₁_perp₂ hγ₁)
            rw [hu_mem.1 _ hx₁₂, hu_mem.1 _ hx₂]
      have hu_perp := hv₂.2.2 L hL hL_iso hML₂ hLM₂ u hu_range
      dsimp [u] at hu_perp
      rwa [weilInner_arrowProj_left D hM₂_iso,
        (arrowProj_eq_self_iff D hM₂_iso v₂).mpr hv₂.2.1] at hu_perp

end CyclicIrredDef

/-! ## Completeness (`iSup_cyclicIrredSubrep_eq_top`) -/

section Completeness

private noncomputable def orthoSignChar {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (S : Finset (orthoSignPrimes (Nat.card D))) :
    orthogonalGroup D →* ℂˣ where
  toFun g := ∏ p : orthoSignPrimes (Nat.card D),
    if p ∈ S then Units.map (Int.castRingHom ℂ).toMonoidHom (orthogonalGroupEquivPiUnits D hD g p)
    else 1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ S <;> simp [hp, map_mul]

private lemma orthoSignChar_apply {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (S : Finset (orthoSignPrimes (Nat.card D)))
    (g : orthogonalGroup D) :
    (orthoSignChar hD S g : ℂ) = ∏ p : orthoSignPrimes (Nat.card D),
      if p ∈ S then ((orthogonalGroupEquivPiUnits D hD g p : ℤ) : ℂ) else 1 := by
  change ((∏ p : orthoSignPrimes (Nat.card D),
    if p ∈ S then Units.map (Int.castRingHom ℂ).toMonoidHom (orthogonalGroupEquivPiUnits D hD g p)
    else 1 : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

private noncomputable def orthoSignProj {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) [Fintype (orthogonalGroup D)]
    (S : Finset (orthoSignPrimes (Nat.card D))) : (D → ℂ) →ₗ[ℂ] (D → ℂ) :=
  ∑ g : orthogonalGroup D, ((orthoSignChar hD S g)⁻¹ : ℂ) • D.orthogonalAction g

private lemma orthoSignProj_apply {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) [Fintype (orthogonalGroup D)]
    (S : Finset (orthoSignPrimes (Nat.card D))) (v : D → ℂ) :
    orthoSignProj hD S v =
      ∑ g : orthogonalGroup D, ((orthoSignChar hD S g)⁻¹ : ℂ) • D.orthogonalAction g v := by
  dsimp [orthoSignProj]; rw [LinearMap.sum_apply]; rfl

private lemma orthogonalAction_orthoSignProj {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) [Fintype (orthogonalGroup D)]
    (S : Finset (orthoSignPrimes (Nat.card D))) (g₀ : orthogonalGroup D) (v : D → ℂ) :
    D.orthogonalAction g₀ (orthoSignProj hD S v) =
      (orthoSignChar hD S g₀ : ℂ) • orthoSignProj hD S v := by
  rw [orthoSignProj_apply, map_sum, Finset.smul_sum,
    ← Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
    Equiv.coe_mulLeft, mul_inv_cancel_left, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, smul_smul,
    mul_comm ((orthoSignChar hD S g : ℂ)⁻¹)]

private lemma sum_orthoSignChar_eq {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (g : orthogonalGroup D) :
    ∑ S ∈ (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).powerset,
        ((orthoSignChar hD S g)⁻¹ : ℂ) =
      @ite ℂ (g = 1) (Classical.propDecidable _)
        ((2 : ℂ) ^ (orthoSignPrimes (Nat.card D)).card) 0 := by
  have hsq : ∀ S, ((orthoSignChar hD S g)⁻¹ : ℂ) = (orthoSignChar hD S g : ℂ) := fun S ↦ by
    have h2 : orthoSignChar hD S g ^ 2 = 1 := orthogonalGroup_char_sq_eq_one hD _ g
    have hinv : (orthoSignChar hD S g)⁻¹ = orthoSignChar hD S g :=
      inv_eq_of_mul_eq_one_left (by simpa [sq] using h2)
    rw [← Units.val_inv_eq_inv_val, hinv]
  simp_rw [hsq, orthoSignChar_apply]
  have hprod : ∀ S ∈ (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).powerset,
      (∏ p : orthoSignPrimes (Nat.card D),
        if p ∈ S then ((orthogonalGroupEquivPiUnits D hD g p : ℤ) : ℂ) else 1) =
        ∏ p ∈ S, ((orthogonalGroupEquivPiUnits D hD g p : ℤ) : ℂ) := fun S _ ↦ by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl hprod, ← Finset.prod_one_add]
  by_cases hg : g = 1
  · subst hg; rw [ite_eq_left rfl]; simp; norm_num
  · rw [ite_eq_right hg]
    obtain ⟨p₀, hp₀⟩ : ∃ p : orthoSignPrimes (Nat.card D),
        orthogonalGroupEquivPiUnits D hD g p ≠ 1 := by
      by_contra h; push Not at h
      exact hg ((orthogonalGroupEquivPiUnits D hD).injective (by
        rw [map_one]; funext p; exact h p))
    have hm1 : ((orthogonalGroupEquivPiUnits D hD g p₀ : ℤ) : ℂ) = -1 := by
      rcases Int.units_eq_one_or (orthogonalGroupEquivPiUnits D hD g p₀) with h | h
      · exact absurd h hp₀
      · simp [h]
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by rw [hm1, add_neg_cancel])

/-- Orthogonal completeness of all admissible `cyclicIrredSubrep` components in `D → ℂ`
(Theorem 2.8, `\label{cycdecom}`). -/
theorem iSup_cyclicIrredSubrep_eq_top {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) :
    (⨆ (M : ℕ) (hM : M ∣ Nat.card D) (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
      (ψ : orthogonalGroup D →* ℂˣ) (_ : IsCyclicAdmissible M ψ),
      cyclicIrredSubrep hD hM hM_iso ψ) = ⊤ := by
  classical
  cases nonempty_fintype D
  let W : Submodule ℂ (D → ℂ) :=
    ⨆ (M : ℕ) (hM : M ∣ Nat.card D) (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
      (ψ : orthogonalGroup D →* ℂˣ) (_ : IsCyclicAdmissible M ψ),
      cyclicIrredSubrep hD hM hM_iso ψ
  change W = ⊤
  rw [← sup_weilInnerOrth_eq D (le_top : W ≤ ⊤)]
  suffices hzero : weilInnerOrth D W ⊤ = ⊥ by rw [hzero, sup_bot_eq]
  rw [eq_bot_iff]; intro v hv
  have hv_all : ∀ (M : ℕ) (hM : M ∣ Nat.card D) (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
      (ψ : orthogonalGroup D →* ℂˣ) (w : D → ℂ),
      w ∈ cyclicIrredSubrep hD hM hM_iso ψ → D.weilInner w v = 0 := by
    intro M hM hM_iso ψ w hw
    by_cases hadm : IsCyclicAdmissible M ψ
    · have hwW : w ∈ W := Submodule.mem_iSup_of_mem M (Submodule.mem_iSup_of_mem hM
        (Submodule.mem_iSup_of_mem hM_iso (Submodule.mem_iSup_of_mem ψ
          (Submodule.mem_iSup_of_mem hadm hw))))
      exact ((mem_weilInnerOrth_iff D W ⊤ v).mp hv).2 w hwW
    · rw [cyclicIrredSubrep_eq_bot_of_not_isCyclicAdmissible hD hM hM_iso ψ hadm] at hw
      rw [(Submodule.mem_bot ℂ).mp hw, D.weilInner_zero_left]
  cases nonempty_fintype (orthogonalGroup D)
  have hS_zero : ∀ S : Finset (orthoSignPrimes (Nat.card D)), orthoSignProj hD S v = 0 := by
    intro S
    set vS := orthoSignProj hD S v
    have hvS_orth : ∀ (M : ℕ) (hM : M ∣ Nat.card D)
        (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
        (ψ : orthogonalGroup D →* ℂˣ) (w : D → ℂ),
        w ∈ cyclicIrredSubrep hD hM hM_iso ψ → D.weilInner w vS = 0 := by
      intro M hM hM_iso ψ w hw
      dsimp [vS]
      rw [orthoSignProj_apply, weilInner_sum_right]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hwg : D.orthogonalAction g⁻¹ w ∈ cyclicIrredSubrep hD hM hM_iso ψ := by
        rw [hw.1 g⁻¹]; exact Submodule.smul_mem _ _ hw
      rw [D.weilInner_smul_right, weilInner_orthogonalAction_right,
        hv_all M hM hM_iso ψ _ hwg, mul_zero]
    by_contra hvS_ne
    let divs := (Nat.card D).divisors.filter fun M ↦
      ∃ hM_iso : D.IsIsotropic (cyclicSubgroup D M), arrowProj D hM_iso vS ≠ 0
    have h1_mem : 1 ∈ divs := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, Nat.card_pos.ne'⟩,
        isIsotropic_cyclicSubgroup_one D, ?_⟩
      rw [(arrowProj_eq_self_iff D _ vS).mpr ((mem_range_arrowOp_iff D _ vS).mpr
        ⟨fun x hx ↦ absurd (by rw [cyclicSubgroup_one]; simp) hx,
         fun x γ hγ ↦ by rw [cyclicSubgroup_one, AddSubgroup.mem_bot] at hγ; rw [hγ, add_zero]⟩)]
      exact hvS_ne
    set M := divs.max' ⟨1, h1_mem⟩
    have hM_mem := Finset.mem_filter.mp (divs.max'_mem ⟨1, h1_mem⟩)
    have hM : M ∣ Nat.card D := (Nat.mem_divisors.mp hM_mem.1).1
    obtain ⟨hM_iso, hu_ne⟩ := hM_mem.2
    set u := arrowProj D hM_iso vS
    have hu_in : u ∈ cyclicIrredSubrep hD hM hM_iso (orthoSignChar hD S) := by
      rw [mem_cyclicIrredSubrep_iff]
      refine ⟨fun g ↦ ?_, ⟨_, rfl⟩, fun L hL hL_iso hML hLM w hw ↦ ?_⟩
      · dsimp [u]
        rw [← LinearMap.comp_apply, orthogonalAction_comp_arrowProj hM_iso g, LinearMap.comp_apply,
          orthogonalAction_orthoSignProj hD S g v, map_smul]
      · have hL_gt : M < L :=
          lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hL Nat.card_pos) hML) hLM.symm
        have hL_zero : arrowProj D hL_iso vS = 0 := by
          by_contra hnz
          exact not_lt_of_ge (divs.le_max' L (Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hL, Nat.card_pos.ne'⟩, hL_iso, hnz⟩)) hL_gt
        have hw_M : w ∈ LinearMap.range (arrowOp D hM_iso) :=
          range_arrowOp_mono D hM_iso hL_iso ((cyclicSubgroup_le_iff D hM hL).mpr hML) hw
        dsimp [u]
        rw [← weilInner_arrowProj_left D hM_iso, (arrowProj_eq_self_iff D hM_iso w).mpr hw_M,
          ← (arrowProj_eq_self_iff D hL_iso w).mpr hw, weilInner_arrowProj_left D hL_iso,
          hL_zero, D.weilInner_zero_right]
    have hu_self : D.weilInner u u = 0 := by
      calc D.weilInner u u = D.weilInner u (arrowProj D hM_iso vS) := rfl
        _ = D.weilInner (arrowProj D hM_iso u) vS := (weilInner_arrowProj_left D hM_iso u vS).symm
        _ = D.weilInner u vS := by rw [(arrowProj_eq_self_iff D hM_iso u).mpr ⟨_, rfl⟩]
        _ = 0 := hvS_orth M hM hM_iso (orthoSignChar hD S) u hu_in
    exact hu_ne (D.weilInner_self_eq_zero_iff.mp hu_self)
  have hsum_v : ∑ S ∈ (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).powerset,
      orthoSignProj hD S v = ((2 : ℂ) ^ (orthoSignPrimes (Nat.card D)).card) • v := by
    simp_rw [orthoSignProj_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, sum_orthoSignChar_eq hD]
    rw [Finset.sum_eq_single (1 : orthogonalGroup D)
      (fun g _ hg ↦ by rw [ite_eq_right hg, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left rfl, map_one, Module.End.one_eq_id, LinearMap.id_apply]
  have hpow0 : ((2 : ℂ) ^ (orthoSignPrimes (Nat.card D)).card) • v = 0 := by
    rw [← hsum_v]; exact Finset.sum_eq_zero fun S _ ↦ hS_zero S
  exact (smul_eq_zero.mp hpow0).resolve_left (pow_ne_zero _ (by norm_num))

/-- Tensor-product splitting of the `M = 1` component along coprime divisors `m₁ * m₂ = |D|`. -/
theorem cyclicIrredSubrep_one_eq_tensorSpan {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {m₁ m₂ : ℕ} (hm : m₁ * m₂ = Nat.card D) (hcop : Nat.Coprime m₁ m₂)
    (ψ : orthogonalGroup D →* ℂˣ) :
    let D₁ := D.restrict (cyclicSubgroup D m₁)
    let D₂ := D.restrict (cyclicSubgroup D m₂)
    let eIso := isometryProdCyclicSubgroup D hD hm hcop
    let hD₁ : D₁.IsNondegenerate :=
      ((D₁.isNondegenerate_prod D₂).mp (eIso.isNondegenerate_iff.mpr hD)).1
    let hD₂ : D₂.IsNondegenerate :=
      ((D₁.isNondegenerate_prod D₂).mp (eIso.isNondegenerate_iff.mpr hD)).2
    have hcop₁₂ : Nat.Coprime (Nat.card D₁) (Nat.card D₂) := by
      change (Nat.card (cyclicSubgroup D m₁)).Coprime (Nat.card (cyclicSubgroup D m₂))
      rw [card_cyclicSubgroup D ⟨m₂, hm.symm⟩,
        card_cyclicSubgroup D ⟨m₁, hm.symm.trans (mul_comm m₁ m₂)⟩]
      exact hcop
    let : IsAddCyclic D₁ := isAddCyclic_restrict D _
    let : IsAddCyclic D₂ := isAddCyclic_restrict D _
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
    cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ =
      Submodule.map Ψ.toLinearMap (tensorSub
        (cyclicIrredSubrep hD₁ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₁) ψ₁)
        (cyclicIrredSubrep hD₂ (one_dvd _) (isIsotropic_cyclicSubgroup_one D₂) ψ₂)) := by
  intro D₁ D₂ eIso hD₁ hD₂ hcop₁₂ _ _ eO ψ₁ ψ₂ Ψ
  have hm₁ : m₁ ∣ Nat.card D := ⟨m₂, hm.symm⟩
  have hm₂ : m₂ ∣ Nat.card D := ⟨m₁, hm.symm.trans (mul_comm m₁ m₂)⟩
  have hcD₁ : Nat.card D₁ = m₁ := card_cyclicSubgroup D hm₁
  have hcD₂ : Nat.card D₂ = m₂ := card_cyclicSubgroup D hm₂
  let W (M₁ : ℕ) (hM₁ : M₁ ∣ Nat.card D₁) (hM₁_iso : D₁.IsIsotropic (cyclicSubgroup D₁ M₁))
      (φ₁ : orthogonalGroup D₁ →* ℂˣ)
      (M₂ : ℕ) (hM₂ : M₂ ∣ Nat.card D₂) (hM₂_iso : D₂.IsIsotropic (cyclicSubgroup D₂ M₂))
      (φ₂ : orthogonalGroup D₂ →* ℂˣ) : Submodule ℂ (D → ℂ) :=
    Submodule.map Ψ.toLinearMap (tensorSub
      (cyclicIrredSubrep hD₁ hM₁ hM₁_iso φ₁) (cyclicIrredSubrep hD₂ hM₂ hM₂_iso φ₂))
  have hΨ_act : ∀ (g : orthogonalGroup D) (u₁ : D₁ → ℂ) (u₂ : D₂ → ℂ),
      D.orthogonalAction g (Ψ (u₁ ⊗ₜ[ℂ] u₂)) =
        Ψ ((D₁.orthogonalAction (eO.symm g).1 u₁) ⊗ₜ[ℂ]
          (D₂.orthogonalAction (eO.symm g).2 u₂)) := fun g u₁ u₂ ↦ by
    have hg : g = orthoConjIso eIso ((orthoGroupProdEquiv hcop₁₂).symm (eO.symm g)) :=
      (eO.apply_symm_apply g).symm
    conv_lhs => rw [hg]
    dsimp [Ψ]
    rw [orthogonalAction_isometryLinearEquiv, orthogonalAction_prodTensorEquiv]
  have hW_sub : W 1 (one_dvd _) (isIsotropic_cyclicSubgroup_one D₁) ψ₁
      1 (one_dvd _) (isIsotropic_cyclicSubgroup_one D₂) ψ₂ ≤
      cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ := by
    rw [Submodule.map_le_iff_le_comap, tensorSub_def, Submodule.span_le]
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, mem_cyclicIrredSubrep_iff]
    refine ⟨fun g ↦ ?_, (mem_range_arrowOp_iff D _ _).mpr
      ⟨fun x hx ↦ absurd (by rw [cyclicSubgroup_one]; simp) hx,
       fun x γ hγ ↦ by rw [cyclicSubgroup_one, AddSubgroup.mem_bot] at hγ; rw [hγ, add_zero]⟩,
      fun L hL hL_iso _ hL1 w hw ↦ ?_⟩
    · rw [hΨ_act g u₁ u₂, hu₁.1, hu₂.1, TensorProduct.smul_tmul_smul, map_smul]
      congr 1
      have hp : ((eO.symm g).1, (1 : orthogonalGroup D₂)) * (1, (eO.symm g).2) = eO.symm g := by
        ext <;> simp
      calc (ψ₁ (eO.symm g).1 : ℂ) * (ψ₂ (eO.symm g).2 : ℂ)
          = ((ψ (eO ((eO.symm g).1, 1)) * ψ (eO (1, (eO.symm g).2)) : ℂˣ) : ℂ) := rfl
        _ = (ψ (eO (eO.symm g)) : ℂ) := by rw [← map_mul, ← map_mul, hp]
        _ = (ψ g : ℂ) := by rw [eO.apply_symm_apply]
    · let L₁ := L.gcd m₁; let L₂ := L.gcd m₂
      have hL_eq : L₁ * L₂ = L := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (hm ▸ hL)
      have hL₁_m₁ : L₁ ∣ m₁ := Nat.gcd_dvd_right L m₁
      have hL₂_m₂ : L₂ ∣ m₂ := Nat.gcd_dvd_right L m₂
      have hL_iso' : D.IsIsotropic (cyclicSubgroup D (L₁ * L₂)) := hL_eq ▸ hL_iso
      obtain ⟨hL₁_iso, hL₂_iso⟩ :=
        (isIsotropic_prod_cyclicSubgroup_iff hD hm hcop hL₁_m₁ hL₂_m₂).mpr hL_iso'
      have hmem_HL : ∀ x₁ : D₁, ∀ x₂ : D₂,
          eIso (x₁, x₂) ∈ cyclicSubgroup D L ↔
            x₁ ∈ cyclicSubgroup D₁ L₁ ∧ x₂ ∈ cyclicSubgroup D₂ L₂ := fun x₁ x₂ ↦ by
        simpa only [hL_eq] using mem_isometryProd_cyclicSubgroup_iff hD hm hcop hL₁_m₁ hL₂_m₂ x₁ x₂
      let w' : D₁.prod D₂ → ℂ := (isometryLinearEquiv eIso).symm w
      have hw'_app : ∀ x₁ x₂, w' (x₁, x₂) = w (eIso (x₁, x₂)) := fun x₁ x₂ ↦ by
        change ((isometryLinearEquiv eIso).symm w) (x₁, x₂) = _
        have h1 := isometryLinearEquiv_apply eIso
          ((isometryLinearEquiv eIso).symm w) (eIso (x₁, x₂))
        rw [LinearEquiv.apply_symm_apply, eIso.symm_apply_apply] at h1
        exact h1.symm
      have hw'_in : D.weilInner w (Ψ (u₁ ⊗ₜ[ℂ] u₂)) =
          (D₁.prod D₂).weilInner w' (prodTensorEquiv D₁ D₂ (u₁ ⊗ₜ[ℂ] u₂)) := by
        dsimp [Ψ]; rw [← weilInner_isometryLinearEquiv eIso]; simp [w']
      have hw_mem := (mem_range_arrowOp_iff D hL_iso w).mp hw
      have hw'_inv : ∀ x₁ x₂ γ₁ γ₂,
          γ₁ ∈ cyclicSubgroup D₁ L₁ → γ₂ ∈ cyclicSubgroup D₂ L₂ →
            w' (x₁ + γ₁, x₂ + γ₂) = w' (x₁, x₂) := fun x₁ x₂ γ₁ γ₂ hγ₁ hγ₂ ↦ by
        rw [hw'_app, hw'_app, show (x₁ + γ₁, x₂ + γ₂) = (x₁, x₂) + (γ₁, γ₂) from rfl, map_add]
        exact hw_mem.2 _ _ ((hmem_HL γ₁ γ₂).mpr ⟨hγ₁, hγ₂⟩)
      have hw'_supp : ∀ x₁ x₂,
          (x₁ ∉ D₁.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D₁ L₁) ∨
            x₂ ∉ D₂.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D₂ L₂)) →
          w' (x₁, x₂) = 0 := fun x₁ x₂ hnot ↦ by
        rw [hw'_app]; apply hw_mem.1; intro hperp; apply hnot.elim
        · intro hx₁; apply hx₁; rw [D₁.toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro γ₁ hγ₁
          have hp0 := (D.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp hperp
            (eIso (γ₁, 0)) ((hmem_HL γ₁ 0).mpr ⟨hγ₁, zero_mem _⟩)
          have hpair : D.toFiniteBilinearModule.pairing (eIso (x₁, x₂)) (eIso (γ₁, 0)) =
              D₁.toFiniteBilinearModule.pairing x₁ γ₁ := by
            rw [← D.polar_eq_pairing, ← D₁.polar_eq_pairing, QuadraticMap.polar, QuadraticMap.polar,
              ← map_add, eIso.map_app, eIso.map_app, eIso.map_app]
            dsimp only [D₁]; simp
          rwa [hpair] at hp0
        · intro hx₂; apply hx₂; rw [D₂.toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro γ₂ hγ₂
          have hp0 := (D.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp hperp
            (eIso (0, γ₂)) ((hmem_HL 0 γ₂).mpr ⟨zero_mem _, hγ₂⟩)
          have hpair : D.toFiniteBilinearModule.pairing (eIso (x₁, x₂)) (eIso (0, γ₂)) =
              D₂.toFiniteBilinearModule.pairing x₂ γ₂ := by
            rw [← D.polar_eq_pairing, ← D₂.polar_eq_pairing, QuadraticMap.polar, QuadraticMap.polar,
              ← map_add, eIso.map_app, eIso.map_app, eIso.map_app]
            dsimp only [D₂]; simp
          rwa [hpair] at hp0
      rw [hw'_in]
      cases nonempty_fintype D₁; cases nonempty_fintype D₂
      rw [(D₁.prod D₂).weilInner_eq_sum, Fintype.sum_prod_type]
      have hL12_ne : L₁ ≠ 1 ∨ L₂ ≠ 1 := by
        by_contra hc; push Not at hc; exact hL1 (by rw [← hL_eq, hc.1, hc.2, mul_one])
      rcases hL12_ne with hL1_ne | hL2_ne
      · rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
        let f₁ : D₁ → ℂ := fun x₁ ↦ w' (x₁, x₂)
        have hf₁_range : f₁ ∈ LinearMap.range (arrowOp D₁ hL₁_iso) :=
          (mem_range_arrowOp_iff D₁ hL₁_iso f₁).mpr
            ⟨fun x₁ hx₁ ↦ hw'_supp x₁ x₂ (Or.inl hx₁),
             fun x₁ γ₁ hγ₁ ↦ by simpa [f₁] using hw'_inv x₁ x₂ γ₁ 0 hγ₁ (zero_mem _)⟩
        have h0 := hu₁.2.2 L₁ (hcD₁ ▸ hL₁_m₁) hL₁_iso (one_dvd L₁) hL1_ne f₁ hf₁_range
        rw [D₁.weilInner_eq_sum] at h0
        calc ∑ x₁ : D₁, starRingEnd ℂ (w' (x₁, x₂)) * prodTensorEquiv D₁ D₂ (u₁ ⊗ₜ[ℂ] u₂) (x₁, x₂)
            = ∑ x₁ : D₁, starRingEnd ℂ (w' (x₁, x₂)) * u₁ x₁ * u₂ x₂ :=
                Finset.sum_congr rfl fun x₁ _ ↦ by rw [prodTensorEquiv_tmul, mul_assoc]
          _ = (∑ x₁ : D₁, starRingEnd ℂ (f₁ x₁) * u₁ x₁) * u₂ x₂ := by rw [Finset.sum_mul]
          _ = 0 := by rw [h0, zero_mul]
      · refine Finset.sum_eq_zero fun x₁ _ ↦ ?_
        let f₂ : D₂ → ℂ := fun x₂ ↦ w' (x₁, x₂)
        have hf₂_range : f₂ ∈ LinearMap.range (arrowOp D₂ hL₂_iso) :=
          (mem_range_arrowOp_iff D₂ hL₂_iso f₂).mpr
            ⟨fun x₂ hx₂ ↦ hw'_supp x₁ x₂ (Or.inr hx₂),
             fun x₂ γ₂ hγ₂ ↦ by simpa [f₂] using hw'_inv x₁ x₂ 0 γ₂ (zero_mem _) hγ₂⟩
        have h0 := hu₂.2.2 L₂ (hcD₂ ▸ hL₂_m₂) hL₂_iso (one_dvd L₂) hL2_ne f₂ hf₂_range
        rw [D₂.weilInner_eq_sum] at h0
        calc ∑ x₂ : D₂, starRingEnd ℂ (w' (x₁, x₂)) * prodTensorEquiv D₁ D₂ (u₁ ⊗ₜ[ℂ] u₂) (x₁, x₂)
            = ∑ x₂ : D₂, starRingEnd ℂ (w' (x₁, x₂)) * u₁ x₁ * u₂ x₂ :=
                Finset.sum_congr rfl fun x₂ _ ↦ by rw [prodTensorEquiv_tmul, mul_assoc]
          _ = u₁ x₁ * ∑ x₂ : D₂, starRingEnd ℂ (f₂ x₂) * u₂ x₂ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ by ring
          _ = 0 := by rw [h0, mul_zero]
  let S : Submodule ℂ (D → ℂ) :=
    ⨆ (M₁ : ℕ) (hM₁ : M₁ ∣ Nat.card D₁) (hM₁_iso : D₁.IsIsotropic (cyclicSubgroup D₁ M₁))
      (φ₁ : orthogonalGroup D₁ →* ℂˣ)
      (M₂ : ℕ) (hM₂ : M₂ ∣ Nat.card D₂) (hM₂_iso : D₂.IsIsotropic (cyclicSubgroup D₂ M₂))
      (φ₂ : orthogonalGroup D₂ →* ℂˣ), W M₁ hM₁ hM₁_iso φ₁ M₂ hM₂ hM₂_iso φ₂
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]; intro f _; rw [← Ψ.apply_symm_apply f]
    induction Ψ.symm f using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | tmul x y =>
      have hxy : ∀ {M₂ : ℕ} {hM₂ : M₂ ∣ Nat.card D₂}
          {hM₂_iso : D₂.IsIsotropic (cyclicSubgroup D₂ M₂)} {φ₂ : orthogonalGroup D₂ →* ℂˣ}
          {u₂ : D₂ → ℂ},
          u₂ ∈ cyclicIrredSubrep hD₂ hM₂ hM₂_iso φ₂ → Ψ (x ⊗ₜ[ℂ] u₂) ∈ S := by
        intro M₂ hM₂ hM₂_iso φ₂ u₂ hu₂
        let R₁ : Submodule ℂ (D₁ → ℂ) :=
          { carrier := { z | Ψ (z ⊗ₜ[ℂ] u₂) ∈ S },
            zero_mem' := by simp,
            add_mem' := fun ha hb ↦ by
              change Ψ ((_ + _) ⊗ₜ[ℂ] u₂) ∈ S
              rw [TensorProduct.add_tmul, map_add]; exact S.add_mem ha hb,
            smul_mem' := fun c _ hz ↦ by
              change Ψ ((c • _) ⊗ₜ[ℂ] u₂) ∈ S
              rw [← TensorProduct.smul_tmul', map_smul]; exact S.smul_mem c hz }
        have hR₁_top : R₁ = ⊤ := by
          rw [eq_top_iff, ← iSup_cyclicIrredSubrep_eq_top hD₁]
          refine iSup_le fun M₁ ↦ iSup_le fun hM₁ ↦ iSup_le fun hM₁_iso ↦
            iSup_le fun φ₁ ↦ iSup_le fun _ u₁ hu₁ ↦ ?_
          change Ψ (u₁ ⊗ₜ[ℂ] u₂) ∈ S
          exact Submodule.mem_iSup_of_mem M₁ (Submodule.mem_iSup_of_mem hM₁
            (Submodule.mem_iSup_of_mem hM₁_iso (Submodule.mem_iSup_of_mem φ₁
              (Submodule.mem_iSup_of_mem M₂ (Submodule.mem_iSup_of_mem hM₂
                (Submodule.mem_iSup_of_mem hM₂_iso (Submodule.mem_iSup_of_mem φ₂
                  (Submodule.mem_map_of_mem (Submodule.subset_span ⟨u₁, hu₁, u₂, hu₂, rfl⟩)))))))))
        exact show x ∈ R₁ from hR₁_top ▸ Submodule.mem_top
      let R₂ : Submodule ℂ (D₂ → ℂ) :=
        { carrier := { z | Ψ (x ⊗ₜ[ℂ] z) ∈ S },
          zero_mem' := by simp,
          add_mem' := fun ha hb ↦ by
            change Ψ (x ⊗ₜ[ℂ] (_ + _)) ∈ S
            rw [TensorProduct.tmul_add, map_add]; exact S.add_mem ha hb,
          smul_mem' := fun c _ hz ↦ by
            change Ψ (x ⊗ₜ[ℂ] (c • _)) ∈ S
            rw [TensorProduct.tmul_smul, map_smul]; exact S.smul_mem c hz }
      have hR₂_top : R₂ = ⊤ := by
        rw [eq_top_iff, ← iSup_cyclicIrredSubrep_eq_top hD₂]
        refine iSup_le fun M₂ ↦ iSup_le fun hM₂ ↦ iSup_le fun hM₂_iso ↦
          iSup_le fun φ₂ ↦ iSup_le fun _ u₂ hu₂ ↦ hxy hu₂
      exact show y ∈ R₂ from hR₂_top ▸ Submodule.mem_top
  have hW_orth_V : ∀ {M₁ hM₁ hM₁_iso φ₁ M₂ hM₂ hM₂_iso φ₂},
      (M₁ ≠ 1 ∨ φ₁ ≠ ψ₁ ∨ M₂ ≠ 1 ∨ φ₂ ≠ ψ₂) →
      ∀ w ∈ W M₁ hM₁ hM₁_iso φ₁ M₂ hM₂ hM₂_iso φ₂,
      ∀ v ∈ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ,
      D.weilInner w v = 0 := by
    intro M₁ hM₁ hM₁_iso φ₁ M₂ hM₂ hM₂_iso φ₂ hne w hw v hv
    let K := weilInnerLeftNull D v
    change w ∈ K
    have hWK : W M₁ hM₁ hM₁_iso φ₁ M₂ hM₂ hM₂_iso φ₂ ≤ K := by
      rw [Submodule.map_le_iff_le_comap, tensorSub_def, Submodule.span_le]
      rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, mem_weilInnerLeftNull_iff]
      by_cases hφ : φ₁ ≠ ψ₁ ∨ φ₂ ≠ ψ₂
      · let φ : orthogonalGroup D →* ℂˣ :=
          { toFun := fun g ↦ φ₁ (eO.symm g).1 * φ₂ (eO.symm g).2,
            map_one' := by simp,
            map_mul' := fun a b ↦ by
              rw [map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_mul_mul_comm] }
        have hφ_ne : φ ≠ ψ := fun heq ↦ by
          rcases hφ with h1 | h2
          · apply h1; ext1 g₁
            simpa [φ, ψ₁] using DFunLike.congr_fun heq (eO (g₁, 1))
          · apply h2; ext1 g₂
            simpa [φ, ψ₂] using DFunLike.congr_fun heq (eO (1, g₂))
        have hact1 : ∀ g, D.orthogonalAction g (Ψ (u₁ ⊗ₜ[ℂ] u₂)) =
            (φ g : ℂ) • Ψ (u₁ ⊗ₜ[ℂ] u₂) := fun g ↦ by
          rw [hΨ_act g u₁ u₂, hu₁.1, hu₂.1, TensorProduct.smul_tmul_smul, map_smul]; rfl
        exact weilInner_eq_zero_of_orthoChar_ne hD hφ_ne hact1 hv.1
      · have hM_ne : M₁ ≠ 1 ∨ M₂ ≠ 1 := by tauto
        let L := M₁ * M₂
        have hM₁_m₁ : M₁ ∣ m₁ := hcD₁ ▸ hM₁
        have hM₂_m₂ : M₂ ∣ m₂ := hcD₂ ▸ hM₂
        have hL_dvd : L ∣ Nat.card D := hm ▸ Nat.mul_dvd_mul hM₁_m₁ hM₂_m₂
        have hL_ne : L ≠ 1 := fun h1 ↦ by
          rcases mul_eq_one.mp h1 with ⟨rfl, rfl⟩; tauto
        have hL_iso : D.IsIsotropic (cyclicSubgroup D L) :=
          (isIsotropic_prod_cyclicSubgroup_iff hD hm hcop hM₁_m₁ hM₂_m₂).mp ⟨hM₁_iso, hM₂_iso⟩
        have hmem_HL : ∀ x₁ : D₁, ∀ x₂ : D₂,
            eIso (x₁, x₂) ∈ cyclicSubgroup D L ↔
              x₁ ∈ cyclicSubgroup D₁ M₁ ∧ x₂ ∈ cyclicSubgroup D₂ M₂ :=
          mem_isometryProd_cyclicSubgroup_iff hD hm hcop hM₁_m₁ hM₂_m₂
        have hrange : Ψ (u₁ ⊗ₜ[ℂ] u₂) ∈ LinearMap.range (arrowOp D hL_iso) := by
          rw [mem_range_arrowOp_iff]
          have hu₁_m := (mem_range_arrowOp_iff D₁ hM₁_iso u₁).mp hu₁.2.1
          have hu₂_m := (mem_range_arrowOp_iff D₂ hM₂_iso u₂).mp hu₂.2.1
          have hval : ∀ x₁ x₂, Ψ (u₁ ⊗ₜ[ℂ] u₂) (eIso (x₁, x₂)) = u₁ x₁ * u₂ x₂ := fun x₁ x₂ ↦ by
            dsimp [Ψ]
            have h1 := isometryLinearEquiv_apply eIso
              (prodTensorEquiv D₁ D₂ (u₁ ⊗ₜ[ℂ] u₂)) (eIso (x₁, x₂))
            rw [eIso.symm_apply_apply] at h1; rw [h1, prodTensorEquiv_tmul]
          refine ⟨fun x hx ↦ ?_, fun x γ hγ ↦ ?_⟩
          · obtain ⟨⟨x₁, x₂⟩, hxz⟩ := eIso.surjective x
            change eIso (x₁, x₂) = x at hxz; subst hxz
            rw [hval]
            by_cases hx₁ :
                x₁ ∈ D₁.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D₁ M₁)
            · have hx₂ : x₂ ∉ D₂.toFiniteBilinearModule.orthogonalComplement
                  (cyclicSubgroup D₂ M₂) := fun hm₂ ↦ hx <| by
                rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff]
                intro γ hγ
                obtain ⟨⟨γ₁, γ₂⟩, hγz⟩ := eIso.surjective γ
                change eIso (γ₁, γ₂) = γ at hγz; subst hγz
                obtain ⟨hγ₁, hγ₂⟩ := (hmem_HL γ₁ γ₂).mp hγ
                have hpair : D.toFiniteBilinearModule.pairing (eIso (x₁, x₂)) (eIso (γ₁, γ₂)) =
                    D₁.toFiniteBilinearModule.pairing x₁ γ₁ +
                      D₂.toFiniteBilinearModule.pairing x₂ γ₂ := by
                  rw [← D.polar_eq_pairing, ← D₁.polar_eq_pairing, ← D₂.polar_eq_pairing,
                    QuadraticMap.polar, QuadraticMap.polar, QuadraticMap.polar, ← map_add,
                    eIso.map_app, eIso.map_app, eIso.map_app]
                  change (D₁.quadratic (x₁ + γ₁) + D₂.quadratic (x₂ + γ₂)) -
                      (D₁.quadratic x₁ + D₂.quadratic x₂) -
                      (D₁.quadratic γ₁ + D₂.quadratic γ₂) = _
                  abel
                rw [hpair,
                  (D₁.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp hx₁ _ hγ₁,
                  (D₂.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp hm₂ _ hγ₂,
                  add_zero]
              rw [hu₂_m.1 x₂ hx₂, mul_zero]
            · rw [hu₁_m.1 x₁ hx₁, zero_mul]
          · obtain ⟨⟨x₁, x₂⟩, hxz⟩ := eIso.surjective x
            change eIso (x₁, x₂) = x at hxz; subst hxz
            obtain ⟨⟨γ₁, γ₂⟩, hγz⟩ := eIso.surjective γ
            change eIso (γ₁, γ₂) = γ at hγz; subst hγz
            obtain ⟨hγ₁, hγ₂⟩ := (hmem_HL γ₁ γ₂).mp hγ
            rw [← map_add, show (x₁, x₂) + (γ₁, γ₂) = (x₁ + γ₁, x₂ + γ₂) from rfl, hval, hval,
              hu₁_m.2 x₁ γ₁ hγ₁, hu₂_m.2 x₂ γ₂ hγ₂]
        have h0 := hv.2.2 L hL_dvd hL_iso (one_dvd L) hL_ne _ hrange
        exact (D.conj_weilInner v _).symm ▸ (by simp [h0])
    exact hWK hw
  let W₀ := W 1 (one_dvd _) (isIsotropic_cyclicSubgroup_one D₁) ψ₁
    1 (one_dvd _) (isIsotropic_cyclicSubgroup_one D₂) ψ₂
  let W_perp := weilInnerOrth D W₀
    (cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ)
  have hW_perp_bot : W_perp = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    let K := weilInnerLeftNull D v
    have hSK : S ≤ K := by
      refine iSup_le fun M₁ ↦ iSup_le fun hM₁ ↦ iSup_le fun hM₁_iso ↦
        iSup_le fun φ₁ ↦ iSup_le fun M₂ ↦ iSup_le fun hM₂ ↦ iSup_le fun hM₂_iso ↦
          iSup_le fun φ₂ w hw ↦ ?_
      by_cases hcond : M₁ = 1 ∧ φ₁ = ψ₁ ∧ M₂ = 1 ∧ φ₂ = ψ₂
      · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩; exact hv.2 w hw
      · exact hW_orth_V (by tauto) w hw v hv.1
    exact D.weilInner_self_eq_zero_iff.mp ((mem_weilInnerLeftNull_iff D v v).mp
      (hSK (hS_top ▸ Submodule.mem_top)))
  have hsup : W₀ ⊔ W_perp =
      cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ :=
    sup_weilInnerOrth_eq D hW_sub
  rw [hW_perp_bot, sup_bot_eq] at hsup
  exact hsup.symm

end Completeness

end Papers.arxiv_2106_03247
