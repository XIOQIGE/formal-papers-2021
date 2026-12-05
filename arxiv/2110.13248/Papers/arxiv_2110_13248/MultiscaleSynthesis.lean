module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Interpolant
public import Papers.arxiv_2110_13248.DyadicPartition2D
public import Papers.arxiv_2110_13248.MultiscaleCEMStability

/-!
# End-to-End 2D Multiscale Fractional Diffusion-Reaction Synthesis

This module provides a joint non-vacuous instantiation of all analytical, multiscale, and
nonlinear PDE components of `arXiv:2110.13248v1` on the concrete 2D unit square `unitSquare2D`,
equipped with the high-contrast (`10⁶` vs `1`) channel permeability `highContrastChannelKappa`,
auxiliary weight `highContrastAuxKappaTilde`, and 2×2 dyadic coarse partition `dyadicPartition2D`:

1. Explicit nonzero 1-step solutions of the partially explicit `(V_cem, V_{H,2})` scheme
   (`IsPartiallyExplicitCaputoScheme`), the implicit `V_cem` scheme, and the implicit
   `V_cem ⊔ V_{H,2}` scheme, satisfying the contrast-free Section 3.3 / 4.1.2 stability conditions
   and energy monotonicity (`cem_partially_explicit_energy_stability`,
   `cem_partially_explicit_weightedDirichlet_mesh_scaling_stability`,
   `cem_implicit_energy_stability`, `cem_plus_aux2_implicit_energy_stability`), together with the
   piecewise-linear L1 Caputo derivative identity `caputoDeriv_caputoL1Interp_eq_caputoL1Diff`.
2. Explicit 8-dimensional smooth-bump fine subspace `dyadicFineSpace` witnessing uniform `L^∞`
   bounds, the regularized quartic diffusion potential (a variational counterpart to Section 4.3's
   non-variational operator `f(u) = -∇·(κ (1 + u²) ∇u)`), regularized Langmuir and cubic bistable
   reaction laws, and the singular step-jump source `indicatorSourceLp`.

## Main declarations

- `dyadicVcem`, `dyadicVH2`, `dyadicFineSpace`: concrete 2×2 dyadic multiscale subspaces and
  8-dimensional smooth-bump fine subspace on `unitSquare2D`.
- `exists_dyadicFine_Linfty_bound`: uniform `L^∞` bound on `dyadicFineSpace`.
- `joint_multiscale_fractional_diffusion_synthesis`: simultaneous non-vacuous theorem assembling
  all Section 2, 3, and 4 schemes, multiscale splitting properties, and nonlinear PDE models.

## Source correspondence

- Sections 2, 3.1–3.3, 4.1–4.3 (`paper1.tex`, lines 185–703,
  887–983): joint instantiation of the Caputo L1 discretization, CEM and `V_{H,2}` spaces,
  implicit/explicit/partially-explicit stability theorems, and nonlinear diffusion/reaction laws.

## Formalization notes

See `README.md#formalization-notes` and `Papers.arxiv_2110_13248.SchemeCounterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory NumericalAnalysis.CaputoL1 Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Concrete dyadic CEM subspaces and `dyadicFineSpace` -/

section ConcreteSubspaces

/-- Concrete CEM subspace `V_cem` on `unitSquare2D` with `dyadicPartition2D`, `L_i = 1`, and
high-contrast permeability `highContrastChannelKappa`. -/
def dyadicVcem : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa) :=
  cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
    dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)

theorem dyadicVcem_def :
    dyadicVcem =
      cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) := by
  unfold dyadicVcem
  rfl

/-- Concrete second multiscale subspace `V_{H,2}` on `unitSquare2D` with `dyadicPartition2D`,
`L_i = J_i = 1`, and high-contrast permeability `highContrastChannelKappa`. -/
def dyadicVH2 : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa) :=
  multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
    dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)

theorem dyadicVH2_def :
    dyadicVH2 =
      multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1) := by
  unfold dyadicVH2
  rfl

instance instFiniteDimensionalDyadicVcem : FiniteDimensional ℝ dyadicVcem := by
  rw [dyadicVcem_def]
  infer_instance

instance instFiniteDimensionalDyadicVH2 : FiniteDimensional ℝ dyadicVH2 := by
  rw [dyadicVH2_def]
  infer_instance

/-- Concrete 8-dimensional smooth-bump fine subspace spanned by zero-extensions of the local
Galerkin spaces `dyadicLocalSpace i` over all 4 coarse blocks `i : Fin 2 × Fin 2`. -/
def dyadicFineSpace : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa) :=
  ⨆ i : Fin 2 × Fin 2,
    (dyadicLocalSpace i).map
      (embedLocalToGlobal (dyadicPartition2D.K_subset i) highContrastChannelKappa).toLinearMap

theorem dyadicFineSpace_def :
    dyadicFineSpace =
      ⨆ i : Fin 2 × Fin 2,
        (dyadicLocalSpace i).map
          (embedLocalToGlobal (dyadicPartition2D.K_subset i)
            highContrastChannelKappa).toLinearMap := by
  unfold dyadicFineSpace
  rfl

private lemma finiteDimensional_iSup_finProd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Fin 2 × Fin 2 → Submodule ℝ E) (hW : ∀ i, FiniteDimensional ℝ (W i)) :
    FiniteDimensional ℝ (⨆ i : Fin 2 × Fin 2, W i : Submodule ℝ E) := by
  classical
  have hsup : ∀ s : Finset (Fin 2 × Fin 2), FiniteDimensional ℝ (s.sup W : Submodule ℝ E) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      have : FiniteDimensional ℝ (W a) := hW a
      have : FiniteDimensional ℝ (s.sup W : Submodule ℝ E) := ih
      exact Submodule.finiteDimensional_sup (W a) (s.sup W)
  have heq : (Finset.univ.sup W : Submodule ℝ E) = (⨆ i : Fin 2 × Fin 2, W i : Submodule ℝ E) :=
    le_antisymm (Finset.sup_le fun i _ ↦ le_iSup W i)
      (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))
  rw [← heq]
  exact hsup Finset.univ

instance instFiniteDimensionalDyadicFineSpace : FiniteDimensional ℝ dyadicFineSpace := by
  rw [dyadicFineSpace_def]
  refine finiteDimensional_iSup_finProd _ fun i ↦ ?_
  exact Module.Finite.map _ _

private def dyadicFineGen (q : (Fin 2 × Fin 2) × Fin 2) :
    WeightedH10 unitSquare2D highContrastChannelKappa :=
  embedLocalToGlobal (dyadicPartition2D.K_subset q.1) highContrastChannelKappa
    (dyadicLocalBasisFun q.1 q.2)

private lemma dyadicFineGen_mem (q : (Fin 2 × Fin 2) × Fin 2) :
    dyadicFineGen q ∈ dyadicFineSpace := by
  rw [dyadicFineSpace_def]
  exact Submodule.mem_iSup_of_mem q.1
    (Submodule.mem_map_of_mem (dyadicLocalBasisFun_mem_dyadicLocalSpace q.1 q.2))

private def dyadicFineIndexEquiv : (Fin 2 × Fin 2) × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv

private def dyadicFineGenSub (j : Fin 8) : dyadicFineSpace :=
  ⟨dyadicFineGen (dyadicFineIndexEquiv.symm j), dyadicFineGen_mem (dyadicFineIndexEquiv.symm j)⟩

private lemma dyadicFineGenSub_span_eq_top :
    Submodule.span ℝ (Set.range dyadicFineGenSub) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw_mem : w.1 ∈ dyadicFineSpace := w.2
  have hle : dyadicFineSpace ≤ Submodule.span ℝ (Set.range dyadicFineGen) := by
    rw [dyadicFineSpace_def]
    refine iSup_le fun i ↦ ?_
    rw [dyadicLocalSpace_def, Submodule.map_span, ← Set.range_comp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(i, k), rfl⟩
  have hw_span : w.1 ∈ Submodule.span ℝ (Set.range dyadicFineGen) := hle hw_mem
  have hrange : (Set.range fun j : Fin 8 ↦ (dyadicFineGenSub j).1) = Set.range dyadicFineGen := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨dyadicFineIndexEquiv.symm j, rfl⟩
    · rintro ⟨q, rfl⟩
      refine ⟨dyadicFineIndexEquiv q, ?_⟩
      dsimp only [dyadicFineGenSub]
      rw [Equiv.symm_apply_apply]
  have hmap : (Submodule.span ℝ (Set.range dyadicFineGenSub)).map dyadicFineSpace.subtype =
      Submodule.span ℝ (Set.range dyadicFineGen) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℝ) hrange
  rw [← hmap] at hw_span
  obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hw_span
  have heq : y = w := Subtype.ext hyw
  exact heq ▸ hy

/-- Uniform `L^∞(unitSquare2D)` estimate on `dyadicFineSpace`. -/
theorem exists_dyadicFine_Linfty_bound :
    ∃ M_u : ℝ, 0 ≤ M_u ∧
      ∀ w : dyadicFineSpace,
        ∀ᵐ x ∂volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))),
          |(weightedValueL unitSquare2D highContrastChannelKappa w.1 :
            EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ M_u * ‖w‖ := by
  refine exists_ae_abs_le_of_finiteDimensional_memLp_top dyadicFineSpace
    (weightedValueL unitSquare2D highContrastChannelKappa) dyadicFineGenSub
    dyadicFineGenSub_span_eq_top fun j ↦ ?_
  exact memLp_top_weightedValueL_embed_dyadicLocalBasisFun
    (dyadicFineIndexEquiv.symm j).1 (dyadicFineIndexEquiv.symm j).2

theorem dyadicFineSpace_ne_bot : dyadicFineSpace ≠ ⊥ := by
  have hmem : dyadicFineGen ((0, 0), 0) ∈ dyadicFineSpace := dyadicFineGen_mem _
  have hne : dyadicFineGen ((0, 0), 0) ≠ 0 := by
    intro h0
    have hfin := finrank_dyadicLocalSpace (0, 0)
    have hbas_ne : dyadicLocalBasisFun (0, 0) 0 ≠ 0 := by
      intro hb0
      have hsub : Submodule.span ℝ (Set.range (dyadicLocalBasisFun (0, 0))) =
          Submodule.span ℝ {dyadicLocalBasisFun (0, 0) 1} := by
        have hr : Set.range (dyadicLocalBasisFun (0, 0)) =
            {0, dyadicLocalBasisFun (0, 0) 1} := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_two, hb0, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          tauto
        rw [hr, Submodule.span_insert_zero]
      have hle : Module.finrank ℝ (dyadicLocalSpace (0, 0)) ≤ 1 := by
        rw [dyadicLocalSpace_def, hsub]
        exact (finrank_span_le_card _).trans (by simp)
      omega
    exact hbas_ne (embedLocalToGlobal_injective (dyadicPartition2D.K_subset (0, 0))
      highContrastChannelKappa (h0.trans (map_zero _).symm))
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

end ConcreteSubspaces

/-! ### 2. Riesz source construction and joint multiscale synthesis -/

section Synthesis

private lemma exists_g0_pairing_eq_of_finiteDimensional
    (W_H : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa))
    [FiniteDimensional ℝ W_H]
    (ψ : WeightedH10 unitSquare2D highContrastChannelKappa →ₗ[ℝ] ℝ) :
    ∃ g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))),
      ∀ v ∈ W_H, ⟪g₀, weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ = ψ v := by
  let ι := weightedValueL unitSquare2D highContrastChannelKappa
  let L₂W :
      Submodule ℝ (Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))) :=
    W_H.map ι.toLinearMap
  have : FiniteDimensional ℝ L₂W := Module.Finite.map W_H ι.toLinearMap
  have : CompleteSpace L₂W := FiniteDimensional.completeSpace ℝ L₂W
  let e : W_H ≃ₗ[ℝ] L₂W :=
    Submodule.equivMapOfInjective ι.toLinearMap
      (weightedValueL_injective unitSquare2D highContrastChannelKappa) W_H
  let ℓ : L₂W →ₗ[ℝ] ℝ := ψ.comp (W_H.subtype.comp e.symm.toLinearMap)
  let y₀ : L₂W := (InnerProductSpace.toDual ℝ L₂W).symm (LinearMap.toContinuousLinearMap ℓ)
  refine ⟨y₀.1, fun v hv ↦ ?_⟩
  let w : L₂W := e ⟨v, hv⟩
  have hw_val : w.1 = ι v := rfl
  have hinner : ⟪y₀.1, w.1⟫_ℝ = ⟪y₀, w⟫_ℝ := (Submodule.coe_inner L₂W y₀ w).symm
  rw [← hw_val, hinner]
  have hdual :=
    (InnerProductSpace.toDual ℝ L₂W).apply_symm_apply (LinearMap.toContinuousLinearMap ℓ)
  have hev := ContinuousLinearMap.ext_iff.mp hdual w
  simp only [InnerProductSpace.toDual_apply_apply, LinearMap.coe_toContinuousLinearMap'] at hev
  have hsub : (e.symm w).1 = v := congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)
  rw [← hsub]
  exact hev

private def stepRhsLinear
    (u_step v_diff : WeightedH10 unitSquare2D highContrastChannelKappa) (α dt : ℝ) :
    WeightedH10 unitSquare2D highContrastChannelKappa →ₗ[ℝ] ℝ where
  toFun v :=
    (caputoL1Scale α dt)⁻¹ *
      ⟪weightedValueL unitSquare2D highContrastChannelKappa u_step,
        weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ +
      ⟪v_diff, v⟫_ℝ
  map_add' a b := by
    rw [map_add, inner_add_right, inner_add_right]
    ring
  map_smul' r a := by
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, RingHom.id_apply]
    ring

private lemma stepRhsLinear_apply
    (u_step v_diff : WeightedH10 unitSquare2D highContrastChannelKappa) (α dt : ℝ)
    (v : WeightedH10 unitSquare2D highContrastChannelKappa) :
    stepRhsLinear u_step v_diff α dt v =
      (caputoL1Scale α dt)⁻¹ *
        ⟪weightedValueL unitSquare2D highContrastChannelKappa u_step,
          weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ +
        ⟪v_diff, v⟫_ℝ :=
  rfl

private lemma isPartiallyExplicit_oneStep
    {V₁ V₂ : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa)}
    {w₁ w₂ : WeightedH10 unitSquare2D highContrastChannelKappa}
    (hw₁ : w₁ ∈ V₁) (hw₂ : w₂ ∈ V₂) {dt : ℝ}
    {g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))}
    (hg₀ : ∀ v ∈ V₁ ⊔ V₂,
      ⟪g₀, weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ =
        stepRhsLinear (w₁ + w₂) w₁ (4 / 5 : ℝ) dt v) :
    IsPartiallyExplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
      V₁ V₂ (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (4 / 5 : ℝ) dt 1 (fun k ↦ if k = 0 then 0 else w₁) (fun k ↦ if k = 0 then 0 else w₂) := by
  have hα1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hstep : ∀ v ∈ V₁ ⊔ V₂,
      ⟪caputoL1Diff (4 / 5 : ℝ) dt
          (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa
            ((if j = 0 then 0 else w₁) + (if j = 0 then 0 else w₂))) 0,
        weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ +
        fderiv ℝ (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
          ((if (0 + 1 : ℕ) = 0 then 0 else w₁) + (if (0 : ℕ) = 0 then 0 else w₂)) v +
        ⟪(0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa
            ((if (0 : ℕ) = 0 then 0 else w₁) + (if (0 : ℕ) = 0 then 0 else w₂)) - g₀,
          weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ = 0 := by
    intro v hv
    have hcd : caputoL1Diff (4 / 5 : ℝ) dt
        (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa
          ((if j = 0 then 0 else w₁) + (if j = 0 then 0 else w₂))) 0 =
        (caputoL1Scale (4 / 5 : ℝ) dt)⁻¹ •
          weightedValueL unitSquare2D highContrastChannelKappa (w₁ + w₂) := by
      rw [caputoL1Diff_step_zero hα1 dt]
      simp only [↓reduceIte, Nat.one_ne_zero, add_zero, map_zero, sub_zero]
    have hfd : fderiv ℝ (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        ((if (0 + 1 : ℕ) = 0 then 0 else w₁) + (if (0 : ℕ) = 0 then 0 else w₂)) v =
        ⟪w₁, v⟫_ℝ := by
      simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, add_zero]
      exact (fderiv_weightedDirichletEnergy_apply unitSquare2D highContrastChannelKappa w₁ v).trans
        (WeightedH10.inner_apply w₁ v)
    have hg : ⟪(0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa
          ((if (0 : ℕ) = 0 then 0 else w₁) + (if (0 : ℕ) = 0 then 0 else w₂)) - g₀,
        weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ =
        -⟪g₀, weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ := by
      rw [zero_smul, zero_sub, inner_neg_left]
    rw [hcd, hfd, hg, real_inner_smul_left, hg₀ v hv, stepRhsLinear_apply]
    ring
  rw [isPartiallyExplicitCaputoScheme_def]
  refine ⟨fun k _ ↦ ?_, fun k hk v₁ hv₁ ↦ ?_, fun k hk v₂ hv₂ ↦ ?_⟩
  · by_cases hk0 : k = 0 <;> simp [hk0, hw₁, hw₂]
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hstep v₁ (Submodule.mem_sup_left hv₁)
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hstep v₂ (Submodule.mem_sup_right hv₂)

private lemma isImplicit_oneStep
    {W : Submodule ℝ (WeightedH10 unitSquare2D highContrastChannelKappa)}
    {w : WeightedH10 unitSquare2D highContrastChannelKappa} (hw : w ∈ W) {dt : ℝ}
    {g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))}
    (hg₀ : ∀ v ∈ W,
      ⟪g₀, weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ =
        stepRhsLinear w w (4 / 5 : ℝ) dt v) :
    IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
      W (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (4 / 5 : ℝ) dt 1 (fun k ↦ if k = 0 then 0 else w) := by
  have hα1 : (4 / 5 : ℝ) < 1 := by norm_num
  rw [isImplicitCaputoScheme_def]
  refine ⟨fun k _ ↦ ?_, fun k hk v hv ↦ ?_⟩
  · by_cases hk0 : k = 0 <;> simp [hk0, hw]
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    have hcd : caputoL1Diff (4 / 5 : ℝ) dt
        (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa
          (if j = 0 then 0 else w)) 0 =
        (caputoL1Scale (4 / 5 : ℝ) dt)⁻¹ •
          weightedValueL unitSquare2D highContrastChannelKappa w := by
      rw [caputoL1Diff_step_zero hα1 dt]
      simp only [↓reduceIte, Nat.one_ne_zero, map_zero, sub_zero]
    have hfd : fderiv ℝ (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (if (0 + 1 : ℕ) = 0 then 0 else w) v = ⟪w, v⟫_ℝ := by
      simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
      exact (fderiv_weightedDirichletEnergy_apply unitSquare2D highContrastChannelKappa w v).trans
        (WeightedH10.inner_apply w v)
    have hg : ⟪(0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa
          (if (0 + 1 : ℕ) = 0 then 0 else w) - g₀,
        weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ =
        -⟪g₀, weightedValueL unitSquare2D highContrastChannelKappa v⟫_ℝ := by
      rw [zero_smul, zero_sub, inner_neg_left]
    rw [hcd, hfd, hg, real_inner_smul_left, hg₀ v hv, stepRhsLinear_apply]
    ring

private lemma dyadicVcem_ne_bot_sub : dyadicVcem ≠ ⊥ := by
  rw [dyadicVcem_def]
  exact dyadicVcem_ne_bot

private lemma dyadicVH2_ne_bot_sub : dyadicVH2 ≠ ⊥ := by
  rw [dyadicVH2_def]
  exact dyadicVH2_ne_bot

private lemma disjoint_dyadicVcem_dyadicVH2 : Disjoint dyadicVcem dyadicVH2 := by
  rw [dyadicVcem_def, dyadicVH2_def]
  exact disjoint_cemSubspaceVcem_multiscaleAuxSubspaceVH2 dyadicPartition2D
    highContrastChannelKappa highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace
    (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)

private lemma subspaceCosine_dyadic_lt_one :
    subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
      dyadicVcem dyadicVH2 < 1 := by
  rw [dyadicVcem_def, dyadicVH2_def]
  exact subspaceCosine_cem_lt_one dyadicPartition2D highContrastChannelKappa
    highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ 1)

private lemma isReactionPotential_quadratic_zero
    (g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    IsReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa)
      (quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (fun _ ↦ 0) 1 1 := by
  simpa only [← quadraticReactionPotential_def] using
    isReactionPotential_quadratic (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀
      one_pos (by norm_num) one_pos (by norm_num)

private lemma exists_nonzero_dyadic_pair :
    ∃ w₁ w₂ : WeightedH10 unitSquare2D highContrastChannelKappa,
      w₁ ∈ dyadicVcem ∧ w₂ ∈ dyadicVH2 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₁ + w₂ ≠ 0 := by
  obtain ⟨w₁, hw₁_mem, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot dyadicVcem_ne_bot_sub
  obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot dyadicVH2_ne_bot_sub
  have hw12_ne : w₁ + w₂ ≠ 0 := by
    intro h0
    have hmem1 : w₁ ∈ dyadicVcem ⊓ dyadicVH2 := by
      refine ⟨hw₁_mem, ?_⟩
      have heq : w₁ = -w₂ := eq_neg_of_add_eq_zero_left h0
      rw [heq]
      exact dyadicVH2.neg_mem hw₂_mem
    rw [disjoint_dyadicVcem_dyadicVH2.eq_bot, Submodule.mem_bot] at hmem1
    exact hw₁_ne hmem1
  exact ⟨w₁, w₂, hw₁_mem, hw₂_mem, hw₁_ne, hw₂_ne, hw12_ne⟩

private theorem exists_pe_cem_witness :
    ∃ (dt D : ℝ)
      (g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (u₁ u₂ : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa),
      0 < dt ∧
      u₁ 0 = 0 ∧ u₂ 0 = 0 ∧ u₁ 1 ≠ 0 ∧ u₂ 1 ≠ 0 ∧ u₁ 1 + u₂ 1 ≠ 0 ∧
      subspaceRayleighSup (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVH2 ≤
        D * (1 / 2 : ℝ) ^ (-2 : ℤ) ∧
      caputoL1Scale (4 / 5 : ℝ) dt *
          (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
            1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
              dyadicVcem dyadicVH2)) ≤
        1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
          dyadicVcem dyadicVH2 ∧
      IsPartiallyExplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2 (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
        (4 / 5 : ℝ) dt 1 u₁ u₂ ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u₁ 1 + u₂ 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀
            (u₁ 1 + u₂ 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u₁ 0 + u₂ 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀
            (u₁ 0 + u₂ 0) ∧
      MeasureTheory.caputoDeriv (4 / 5 : ℝ) 0
          (caputoL1Interp dt fun j ↦
            weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j))
          (((0 : ℝ) + 1) * dt) =
        caputoL1Diff (4 / 5 : ℝ) dt
          (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j)) 0 := by
  have hγ_lt :
      subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem dyadicVH2 <
        1 :=
    subspaceCosine_dyadic_lt_one
  have hγ_nn :
      0 ≤ subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2 :=
    subspaceCosine_nonneg
      (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem dyadicVH2
  have hα0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hα1 : (4 / 5 : ℝ) < 1 := by norm_num
  let Λ₂ : ℝ :=
    subspaceRayleighSup (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVH2
  have hΛ₂_nn : 0 ≤ Λ₂ :=
    subspaceRayleighSup_nonneg (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVH2
  let D : ℝ := Λ₂ * (1 / 4 : ℝ)
  have hray_eq : D * (1 / 2 : ℝ) ^ (-2 : ℤ) = Λ₂ := by
    dsimp only [D]
    norm_num
    ring
  have hray :
      subspaceRayleighSup (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVH2 ≤
        D * (1 / 2 : ℝ) ^ (-2 : ℤ) :=
    hray_eq.symm.le
  let denom : ℝ :=
    (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
      1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2)) + 1
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    linarith [hray_eq, hΛ₂_nn, hγ_nn]
  let rhs : ℝ :=
    (1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
      dyadicVcem dyadicVH2) / denom
  have hrhs_pos : 0 < rhs := div_pos (sub_pos.mpr hγ_lt) hdenom_pos
  let Γval : ℝ := Real.Gamma (2 - (4 / 5 : ℝ))
  have hΓ_pos : 0 < Γval := by
    have hs := caputoL1Scale_pos (α := (4 / 5 : ℝ)) (dt := 1) (by norm_num) one_pos
    simpa [caputoL1Scale_def, Γval] using hs
  let dt : ℝ := (rhs / Γval) ^ (4 / 5 : ℝ)⁻¹
  have hdt_pos : 0 < dt := Real.rpow_pos_of_pos (div_pos hrhs_pos hΓ_pos) _
  have hscale_eq : caputoL1Scale (4 / 5 : ℝ) dt = rhs := by
    rw [caputoL1Scale_def]
    dsimp only [dt, Γval]
    rw [Real.rpow_inv_rpow (div_pos hrhs_pos hΓ_pos).le hα0.ne', mul_div_cancel₀ _ hΓ_pos.ne']
  have hcfl : caputoL1Scale (4 / 5 : ℝ) dt * (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
      1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2)) ≤
      1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2 := by
    rw [hscale_eq]
    dsimp only [rhs]
    have hle_den :
        D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
          1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
            dyadicVcem dyadicVH2) ≤ denom := by
      dsimp only [denom]
      linarith
    calc ((1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
            dyadicVcem dyadicVH2) / denom) *
          (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
            1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
              dyadicVcem dyadicVH2))
        ≤ ((1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
              dyadicVcem dyadicVH2) / denom) * denom :=
          mul_le_mul_of_nonneg_left hle_den (div_nonneg (sub_nonneg.mpr hγ_lt.le) hdenom_pos.le)
      _ = 1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
            dyadicVcem dyadicVH2 := div_mul_cancel₀ _ hdenom_pos.ne'
  obtain ⟨w₁, w₂, hw₁_mem, hw₂_mem, hw₁_ne, hw₂_ne, hw12_ne⟩ := exists_nonzero_dyadic_pair
  let u₁ : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa := fun k ↦ if k = 0 then 0 else w₁
  let u₂ : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa := fun k ↦ if k = 0 then 0 else w₂
  obtain ⟨g₀, hg₀⟩ := exists_g0_pairing_eq_of_finiteDimensional (dyadicVcem ⊔ dyadicVH2)
    (stepRhsLinear (w₁ + w₂) w₁ (4 / 5 : ℝ) dt)
  have hscheme_pe : IsPartiallyExplicitCaputoScheme
      (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem dyadicVH2
      (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (4 / 5 : ℝ) dt 1 u₁ u₂ :=
    isPartiallyExplicit_oneStep hw₁_mem hw₂_mem hg₀
  have : IsReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa)
      (quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (fun _ ↦ 0) 1 1 :=
    isReactionPotential_quadratic_zero g₀
  have hscheme_pe' : IsPartiallyExplicitCaputoScheme
      (weightedValueL unitSquare2D highContrastChannelKappa)
      (cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1))
      (multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1))
      (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
      (4 / 5 : ℝ) dt 1 u₁ u₂ := by
    simpa only [← dyadicVcem_def, ← dyadicVH2_def] using hscheme_pe
  have hray' :
      subspaceRayleighSup (weightedValueL unitSquare2D highContrastChannelKappa)
        (multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa
          highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace
          (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)) ≤ D * (1 / 2 : ℝ) ^ (-2 : ℤ) := by
    simpa only [← dyadicVH2_def] using hray
  have hcfl' : caputoL1Scale (4 / 5 : ℝ) dt * (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
      1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        (cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
          dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1))
        (multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa
          highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace
          (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)))) ≤
      1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
        (cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
          dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1))
        (multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa
          highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace
          (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)) := by
    simpa only [← dyadicVcem_def, ← dyadicVH2_def] using hcfl
  have hstab_pe := cem_partially_explicit_weightedDirichlet_mesh_scaling_stability
    dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde dyadicLocalSpace
    finrank_dyadicLocalSpace (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1)
    (G := quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀)
    (b := fun _ ↦ 0) (b_low := 1) (B := 1) hα0 hα1 hdt_pos hscheme_pe' (N := 0) one_pos
    hray' hcfl'
  have hcap_pe : MeasureTheory.caputoDeriv (4 / 5 : ℝ) 0
      (caputoL1Interp dt fun j ↦
        weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j))
      (((0 : ℝ) + 1) * dt) =
      caputoL1Diff (4 / 5 : ℝ) dt
        (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j)) 0 := by
    simpa only [Nat.cast_zero] using
      caputoDeriv_caputoL1Interp_eq_caputoL1Diff hα0 hα1 hdt_pos
        (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j)) 0
  refine ⟨dt, D, g₀, u₁, u₂, hdt_pos, rfl, rfl, hw₁_ne, hw₂_ne, hw12_ne, hray, hcfl, hscheme_pe,
    hstab_pe.2, hcap_pe⟩

private theorem exists_imp_cem_witness :
    ∃ (dt : ℝ)
      (g_c g_f : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (u_c u_f : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa),
      0 < dt ∧
      caputoL1Scale (4 / 5 : ℝ) dt ≤ 1 / 1 ∧
      u_c 0 = 0 ∧ u_c 1 ≠ 0 ∧ u_f 0 = 0 ∧ u_f 1 ≠ 0 ∧
      IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_c)
        (4 / 5 : ℝ) dt 1 u_c ∧
      IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        (dyadicVcem ⊔ dyadicVH2)
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_f)
        (4 / 5 : ℝ) dt 1 u_f ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
            (u_c 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
            (u_c 0) ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
            (u_f 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
            (u_f 0) := by
  have hα0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hα1 : (4 / 5 : ℝ) < 1 := by norm_num
  let Γval : ℝ := Real.Gamma (2 - (4 / 5 : ℝ))
  have hΓ_pos : 0 < Γval := by
    have hs := caputoL1Scale_pos (α := (4 / 5 : ℝ)) (dt := 1) (by norm_num) one_pos
    simpa [caputoL1Scale_def, Γval] using hs
  let dt : ℝ := (1 / Γval) ^ (4 / 5 : ℝ)⁻¹
  have hdt_pos : 0 < dt := Real.rpow_pos_of_pos (one_div_pos.mpr hΓ_pos) _
  have hstep1 : caputoL1Scale (4 / 5 : ℝ) dt ≤ 1 / 1 := by
    rw [caputoL1Scale_def]
    dsimp only [dt, Γval]
    rw [Real.rpow_inv_rpow (one_div_pos.mpr hΓ_pos).le hα0.ne', mul_one_div_cancel hΓ_pos.ne',
      div_one]
  obtain ⟨w₁, w₂, hw₁_mem, hw₂_mem, hw₁_ne, _, hw12_ne⟩ := exists_nonzero_dyadic_pair
  let u_c : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa := fun k ↦ if k = 0 then 0 else w₁
  let u_f : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa :=
    fun k ↦ if k = 0 then 0 else w₁ + w₂
  obtain ⟨g_c, hg_c⟩ := exists_g0_pairing_eq_of_finiteDimensional dyadicVcem
    (stepRhsLinear w₁ w₁ (4 / 5 : ℝ) dt)
  have hscheme_c : IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
      dyadicVcem (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_c)
      (4 / 5 : ℝ) dt 1 u_c :=
    isImplicit_oneStep hw₁_mem hg_c
  have hstab_c : weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 1) +
        quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
          (u_c 1) ≤
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 0) +
        quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
          (u_c 0) := by
    have : IsReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa)
        (quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_c)
        (fun _ ↦ 0) 1 1 :=
      isReactionPotential_quadratic_zero g_c
    have hscheme_c' : IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        (cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
          dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1))
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_c)
        (4 / 5 : ℝ) dt 1 u_c := by
      simpa only [← dyadicVcem_def] using hscheme_c
    exact cem_implicit_energy_stability dyadicPartition2D highContrastChannelKappa
      highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
      (c := fun _ ↦ 1) (C := fun _ ↦ 1)
      (G := quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c)
      (b := fun _ ↦ 0) (b_low := 1) (B := 1) hα0 hα1 hdt_pos hscheme_c' (N := 0) one_pos hstep1
  obtain ⟨g_f, hg_f⟩ := exists_g0_pairing_eq_of_finiteDimensional (dyadicVcem ⊔ dyadicVH2)
    (stepRhsLinear (w₁ + w₂) (w₁ + w₂) (4 / 5 : ℝ) dt)
  have hw12_mem : w₁ + w₂ ∈ dyadicVcem ⊔ dyadicVH2 :=
    (dyadicVcem ⊔ dyadicVH2).add_mem
      (Submodule.mem_sup_left hw₁_mem) (Submodule.mem_sup_right hw₂_mem)
  have hscheme_f : IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
      (dyadicVcem ⊔ dyadicVH2) (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
      (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_f)
      (4 / 5 : ℝ) dt 1 u_f :=
    isImplicit_oneStep hw12_mem hg_f
  have hstab_f : weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 1) +
        quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
          (u_f 1) ≤
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 0) +
        quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
          (u_f 0) := by
    have : IsReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa)
        (quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_f)
        (fun _ ↦ 0) 1 1 :=
      isReactionPotential_quadratic_zero g_f
    have hscheme_f' : IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        (cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
          dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) ⊔
         multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa
           highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
           (fun _ ↦ rfl) (fun _ ↦ 1))
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_f)
        (4 / 5 : ℝ) dt 1 u_f := by
      simpa only [← dyadicVcem_def, ← dyadicVH2_def] using hscheme_f
    exact cem_plus_aux2_implicit_energy_stability dyadicPartition2D highContrastChannelKappa
      highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
      (fun _ ↦ rfl) (fun _ ↦ 1) (c := fun _ ↦ 1) (C := fun _ ↦ 1)
      (G := quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f)
      (b := fun _ ↦ 0) (b_low := 1) (B := 1) hα0 hα1 hdt_pos hscheme_f' (N := 0) one_pos hstep1
  exact ⟨dt, g_c, g_f, u_c, u_f, hdt_pos, hstep1, rfl, hw₁_ne, rfl, hw12_ne, hscheme_c,
    hscheme_f, hstab_c, hstab_f⟩

private theorem exists_nl_dyadicFine_witness :
    ∃ (M_u R_nl : ℝ), 0 ≤ M_u ∧ 0 < R_nl ∧
      0 < 1 - 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2 ∧
      IsDiffusionPotential
        (fun w : dyadicFineSpace ↦
          regularizedNonlinearDiffusionEnergy unitSquare2D highContrastChannelKappa R_nl w.1)
        (fun _ : dyadicFineSpace ↦ 1 - 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2)
        (fun _ : dyadicFineSpace ↦ 1 + 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2) ∧
      let g₀_sing : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
        indicatorSourceLp (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          measurableSet_channelSquare2D 1
      IsReactionPotential
        ((weightedValueL unitSquare2D highContrastChannelKappa).comp dyadicFineSpace.subtypeL)
        (fun u : dyadicFineSpace ↦ nemytskiiPotential
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          langmuirDensity g₀_sing (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun u : dyadicFineSpace ↦ nemytskiiReaction
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          langmuirDensity g₀_sing (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun _ : dyadicFineSpace ↦ -(1 : ℝ)) 1 5 ∧
      IsReactionPotential
        ((weightedValueL unitSquare2D highContrastChannelKappa).comp dyadicFineSpace.subtypeL)
        (fun u : dyadicFineSpace ↦ nemytskiiPotential
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          (cubicReactionDensity 1) g₀_sing
          (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun u : dyadicFineSpace ↦ nemytskiiReaction
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          (cubicReactionDensity 1) g₀_sing
          (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun _ : dyadicFineSpace ↦ -(30 * (1 : ℝ) ^ 2 + 1)) (30 * (1 : ℝ) ^ 2 + 1)
        (30 * (1 : ℝ) ^ 2 + 10) := by
  let κ₀ := highContrastChannelKappa
  obtain ⟨M_u, hM_u0, hW_u⟩ := exists_dyadicFine_Linfty_bound
  let denom_nl : ℝ := 1024 * ((10 : ℝ) ^ 6 * M_u ^ 2 + 1)
  have hdenom_nl_pos : 0 < denom_nl := by positivity
  let R_nl : ℝ := 1 / √denom_nl
  have hR_nl_pos : 0 < R_nl := one_div_pos.mpr (Real.sqrt_pos.mpr hdenom_nl_pos)
  have hR_nl_sq : R_nl ^ 2 = 1 / denom_nl := by
    dsimp only [R_nl]
    rw [div_pow, one_pow, Real.sq_sqrt hdenom_nl_pos.le]
  have hR_nl_small : 0 < 1 - 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2 := by
    rw [hR_nl_sq, div_one]
    have hlt : 512 * ((10 : ℝ) ^ 6 * M_u ^ 2) / denom_nl ≤ 1 / 2 := by
      rw [div_le_iff₀ hdenom_nl_pos]
      dsimp only [denom_nl]
      linarith
    have hlt' : 512 * ((10 : ℝ) ^ 6 * M_u ^ 2) * (1 / denom_nl) ≤ 1 / 2 := by
      simpa only [mul_one_div] using hlt
    linarith
  have hnl_diff := isDiffusionPotential_regularizedNonlinearDiffusionEnergy
    unitSquare2D κ₀ isPermeabilityField_highContrastChannelKappa dyadicFineSpace
    hM_u0 hW_u hR_nl_pos hR_nl_small
  let g₀_sing : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    indicatorSourceLp (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
      measurableSet_channelSquare2D 1
  have hfin : IsFiniteMeasure
      (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin (1 + 1))))) :=
    instIsFiniteMeasureRestrictUnitSquare2D
  have hlang := @isReactionPotential_pullbackLangmuir_of_finiteDimensional 1 unitSquare2D κ₀
    _ _ hfin dyadicFineSpace _ _ dyadicFineGenSub dyadicFineGenSub_span_eq_top
    (fun j ↦ memLp_top_weightedValueL_embed_dyadicLocalBasisFun
      (dyadicFineIndexEquiv.symm j).1 (dyadicFineIndexEquiv.symm j).2) g₀_sing
  have hcubic := @isReactionPotential_pullbackCubic_of_finiteDimensional 1 unitSquare2D κ₀
    _ _ hfin dyadicFineSpace _ _ dyadicFineGenSub dyadicFineGenSub_span_eq_top
    (fun j ↦ memLp_top_weightedValueL_embed_dyadicLocalBasisFun
      (dyadicFineIndexEquiv.symm j).1 (dyadicFineIndexEquiv.symm j).2) 1 zero_lt_one g₀_sing
  exact ⟨M_u, R_nl, hM_u0, hR_nl_pos, hR_nl_small, hnl_diff, hlang, hcubic⟩

/-- **Joint Multiscale Fractional Diffusion-Reaction Synthesis Theorem (`arXiv:2110.13248v1`)**:
on the concrete 2D unit square `unitSquare2D` with high-contrast permeability `κ = 10⁶` vs `1`
(`highContrastChannelKappa`), auxiliary weight `highContrastAuxKappaTilde`, and 2×2 dyadic
coarse partition `dyadicPartition2D` (`H = 1 / 2`, `α = 4 / 5`):

1. **Concrete CEM splitting `(V_cem, V_{H,2})`**: both spaces are nontrivial (`≠ ⊥`),
   `dyadicLocalSpace i` has dimension `2`, `localGalerkinKernelSubspace` has dimension `≥ 1`,
   `V_cem ⊓ V_{H,2} = ⊥`, `IsCompl V_cem kernelSpaceVtilde`, and `γ = subspaceCosine ... V_cem
   V_{H,2} < 1`.
2. **Nonzero partially explicit 1-step solution and stability**: there exist `dt > 0`, `D ≥ 0`,
   source `g₀ ∈ L²`, and nonzero 1-step trajectories `(u₁, u₂)` solving the coupled partially
   explicit scheme (`IsPartiallyExplicitCaputoScheme`) with `u₁ 0 = u₂ 0 = 0`, `u₁ 1 ≠ 0`,
   `u₂ 1 ≠ 0`, `u₁ 1 + u₂ 1 ≠ 0`, satisfying the Section 3.3 / 4.1.2 contrast-free CFL condition,
   energy monotonicity (`cem_partially_explicit_energy_stability` and
   `cem_partially_explicit_weightedDirichlet_mesh_scaling_stability`), and the piecewise-linear L1
   Caputo derivative identity `caputoDeriv_caputoL1Interp_eq_caputoL1Diff`.
3. **Nonzero implicit CEM and CEM + `V_{H,2}` solutions and stability**: explicit nonzero 1-step
   solutions for both `IsImplicitCaputoScheme` on `V_cem` and `V_cem ⊔ V_{H,2}` with energy
   monotonicity (`cem_implicit_energy_stability`, `cem_plus_aux2_implicit_energy_stability`).
4. **Section 4 nonlinear diffusion, Langmuir, cubic reaction, and singular step-jump models**: on
   the 8-dimensional smooth-bump fine subspace `dyadicFineSpace`,
   `regularizedNonlinearDiffusionEnergy` satisfies `IsDiffusionPotential`, `langmuirDensity` and
   `cubicReactionDensity 1` with singular step-jump source
   `indicatorSourceLp ... measurableSet_channelSquare2D 1` satisfy `IsReactionPotential`. -/
theorem joint_multiscale_fractional_diffusion_synthesis :
    (∀ i : Fin 2 × Fin 2, Module.finrank ℝ (dyadicLocalSpace i) = 2) ∧
    (∀ i : Fin 2 × Fin 2,
      1 ≤ Module.finrank ℝ (localGalerkinKernelSubspace dyadicPartition2D
        highContrastChannelKappa highContrastAuxKappaTilde dyadicLocalSpace
        finrank_dyadicLocalSpace (fun _ ↦ 1) i)) ∧
    dyadicVcem ≠ ⊥ ∧
    dyadicVH2 ≠ ⊥ ∧
    Disjoint dyadicVcem dyadicVH2 ∧
    IsCompl dyadicVcem
      (kernelSpaceVtilde dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)) ∧
    subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem dyadicVH2 < 1 ∧
    (∃ (dt D : ℝ) (g₀ : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))))
        (u₁ u₂ : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa),
      0 < dt ∧
      u₁ 0 = 0 ∧ u₂ 0 = 0 ∧ u₁ 1 ≠ 0 ∧ u₂ 1 ≠ 0 ∧ u₁ 1 + u₂ 1 ≠ 0 ∧
      subspaceRayleighSup (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVH2 ≤
        D * (1 / 2 : ℝ) ^ (-2 : ℤ) ∧
      caputoL1Scale (4 / 5 : ℝ) dt *
          (D * (1 / 2 : ℝ) ^ (-2 : ℤ) +
            1 * (1 + subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
              dyadicVcem dyadicVH2)) ≤
        1 - subspaceCosine (weightedValueL unitSquare2D highContrastChannelKappa)
          dyadicVcem dyadicVH2 ∧
      IsPartiallyExplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        dyadicVcem dyadicVH2 (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g₀)
        (4 / 5 : ℝ) dt 1 u₁ u₂ ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u₁ 1 + u₂ 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀
            (u₁ 1 + u₂ 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u₁ 0 + u₂ 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g₀
            (u₁ 0 + u₂ 0) ∧
      MeasureTheory.caputoDeriv (4 / 5 : ℝ) 0
          (caputoL1Interp dt fun j ↦
            weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j))
          (((0 : ℝ) + 1) * dt) =
        caputoL1Diff (4 / 5 : ℝ) dt
          (fun j ↦ weightedValueL unitSquare2D highContrastChannelKappa (u₁ j + u₂ j)) 0) ∧
    (∃ (dt : ℝ) (g_c g_f : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))))
        (u_c u_f : ℕ → WeightedH10 unitSquare2D highContrastChannelKappa),
      0 < dt ∧
      caputoL1Scale (4 / 5 : ℝ) dt ≤ 1 / 1 ∧
      u_c 0 = 0 ∧ u_c 1 ≠ 0 ∧ u_f 0 = 0 ∧ u_f 1 ≠ 0 ∧
      IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa) dyadicVcem
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_c)
        (4 / 5 : ℝ) dt 1 u_c ∧
      IsImplicitCaputoScheme (weightedValueL unitSquare2D highContrastChannelKappa)
        (dyadicVcem ⊔ dyadicVH2)
        (weightedDirichletEnergy unitSquare2D highContrastChannelKappa)
        (fun u ↦ (0 : ℝ) • weightedValueL unitSquare2D highContrastChannelKappa u - g_f)
        (4 / 5 : ℝ) dt 1 u_f ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
            (u_c 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_c 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_c
            (u_c 0) ∧
      weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 1) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
            (u_f 1) ≤
        weightedDirichletEnergy unitSquare2D highContrastChannelKappa (u_f 0) +
          quadraticReactionPotential (weightedValueL unitSquare2D highContrastChannelKappa) 0 g_f
            (u_f 0)) ∧
    (∃ (M_u R_nl : ℝ), 0 ≤ M_u ∧ 0 < R_nl ∧
      0 < 1 - 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2 ∧
      IsDiffusionPotential
        (fun w : dyadicFineSpace ↦
          regularizedNonlinearDiffusionEnergy unitSquare2D highContrastChannelKappa R_nl w.1)
        (fun _ : dyadicFineSpace ↦ 1 - 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2)
        (fun _ : dyadicFineSpace ↦ 1 + 512 * ((10 : ℝ) ^ 6 * M_u ^ 2 / 1) * R_nl ^ 2) ∧
      let g₀_sing : Lp ℝ 2 (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
        indicatorSourceLp (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          measurableSet_channelSquare2D 1
      IsReactionPotential
        ((weightedValueL unitSquare2D highContrastChannelKappa).comp dyadicFineSpace.subtypeL)
        (fun u : dyadicFineSpace ↦ nemytskiiPotential
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          langmuirDensity g₀_sing (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun u : dyadicFineSpace ↦ nemytskiiReaction
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          langmuirDensity g₀_sing (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun _ : dyadicFineSpace ↦ -(1 : ℝ)) 1 5 ∧
      IsReactionPotential
        ((weightedValueL unitSquare2D highContrastChannelKappa).comp dyadicFineSpace.subtypeL)
        (fun u : dyadicFineSpace ↦ nemytskiiPotential
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          (cubicReactionDensity 1) g₀_sing
          (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun u : dyadicFineSpace ↦ nemytskiiReaction
          (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))))
          (cubicReactionDensity 1) g₀_sing
          (weightedValueL unitSquare2D highContrastChannelKappa u.1))
        (fun _ : dyadicFineSpace ↦ -(30 * (1 : ℝ) ^ 2 + 1)) (30 * (1 : ℝ) ^ 2 + 1)
        (30 * (1 : ℝ) ^ 2 + 10)) := by
  have hcompl : IsCompl dyadicVcem
      (kernelSpaceVtilde dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
        dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)) := by
    rw [dyadicVcem_def]
    exact isCompl_cemSubspaceVcem_kernelSpaceVtilde dyadicPartition2D highContrastChannelKappa
      highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
  exact ⟨finrank_dyadicLocalSpace, one_le_dyadicKernelDim, dyadicVcem_ne_bot_sub,
    dyadicVH2_ne_bot_sub, disjoint_dyadicVcem_dyadicVH2, hcompl, subspaceCosine_dyadic_lt_one,
    exists_pe_cem_witness, exists_imp_cem_witness, exists_nl_dyadicFine_witness⟩

end Synthesis

end Papers.arxiv_2110_13248
