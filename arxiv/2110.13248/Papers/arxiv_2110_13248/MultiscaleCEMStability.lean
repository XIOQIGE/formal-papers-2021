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

public import Papers.arxiv_2110_13248.MultiscaleCEM2
public import Papers.arxiv_2110_13248.PartiallyExplicitStability
public import Papers.arxiv_2110_13248.SobolevModels

/-!
# CEM Partially Explicit Energy Stability and Mesh Scaling (Sections 3.3 and 4.1.2)

This module establishes the strengthened Cauchy–Schwarz bound and contrast-independent partially
explicit energy stability theorems on the CEM multiscale splitting
`(cemSubspaceVcem, multiscaleAuxSubspaceVH2)` (`arXiv:2110.13248v1`).

## Main declarations

- `subspaceCosine_cem_lt_one`: proves `subspaceCosine (weightedValueL Ω κ) V_cem V_{H,2} < 1`
  under `IsCoarseOversampling P`.
- `cem_partially_explicit_energy_stability`: specializes Section 3.3
  (`partially_explicit_energy_stability`) to `(V_cem, V_{H,2})`.
- `cem_partially_explicit_weightedDirichlet_mesh_scaling_stability`: proves the contrast-free
  $O(H^2)$ mesh-scaling theorem for `weightedDirichletEnergy Ω κ` (`c = C = 1`).

## Source correspondence

- Section 3.3 (`paper1.tex`, lines 403–422, 531–534):
  strengthened Cauchy–Schwarz inequality $\gamma < 1$, partially explicit stability condition, and
  contrast-free mesh-scaling remark `D H⁻²`.
- Section 4.1.2 (`paper1.tex`, lines 669–678): CEM multiscale
  splitting `(V_cem, V_{H,2})`.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory NumericalAnalysis.CaputoL1 Set TopologicalSpace
open scoped ENNReal InnerProductSpace

section CEMStability

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)
  {n₂ : ι_idx → ℕ}
  (hn₂ : ∀ i : ι_idx, Module.finrank ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) = n₂ i)
  (J : ι_idx → ℕ)

/-- **Strengthened Cauchy–Schwarz inequality on `(V_cem, V_{H,2})`** (`paper1.tex`, lines 403–404,
628–677): under `IsCoarseOversampling P`, the subspace cosine between `cemSubspaceVcem` and
`multiscaleAuxSubspaceVH2` in `L²(Ω)` is strictly less than `1`. -/
theorem subspaceCosine_cem_lt_one [IsCoarseOversampling P] :
    subspaceCosine (weightedValueL Ω κ)
        (cemSubspaceVcem P κ κ_tilde V_h hn L)
        (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) < 1 :=
  subspaceCosine_lt_one (weightedValueL_injective Ω κ)
    (disjoint_cemSubspaceVcem_multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)

/-- **CEM Partially Explicit Energy Stability Theorem** (`paper1.tex`, Sections 3.3 and 4.1):
for the CEM multiscale splitting `V₁ = cemSubspaceVcem`, `V₂ = multiscaleAuxSubspaceVH2`,
`V_H = V₁ ⊔ V₂`, we have `γ = subspaceCosine (weightedValueL Ω κ) V₁ V₂ < 1` and stability under
the Section 3.3 time-step condition. -/
theorem cem_partially_explicit_energy_stability [IsCoarseOversampling P]
    {F : WeightedH10 Ω κ → ℝ} {c C : WeightedH10 Ω κ → ℝ} [IsDiffusionPotential F c C]
    {G : WeightedH10 Ω κ → ℝ} {g : WeightedH10 Ω κ → Lp ℝ 2 (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))}
    {b : WeightedH10 Ω κ → ℝ} {b_low B : ℝ}
    [IsReactionPotential (weightedValueL Ω κ) G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → WeightedH10 Ω κ}
    (hscheme : IsPartiallyExplicitCaputoScheme (weightedValueL Ω κ)
      (cemSubspaceVcem P κ κ_tilde V_h hn L)
      (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) F g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    (hc_bar_pos : 0 < subspaceCoercivityInf c
      (cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
        multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J))
    (hC_bdd : BddAbove ((crossVariationConst F
      (cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
        multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)
      (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)) ''
      ((cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
        multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J : Submodule ℝ _) :
        Set (WeightedH10 Ω κ))))
    (hstab :
      (subspaceCrossBound F
          (cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
            multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)
          (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) ^ 2 /
          subspaceCoercivityInf c
            (cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
              multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)) *
          subspaceRayleighSup (weightedValueL Ω κ)
            (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) ≤
        (1 - subspaceCosine (weightedValueL Ω κ)
            (cemSubspaceVcem P κ κ_tilde V_h hn L)
            (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)) /
            caputoL1Scale α dt -
          B * (1 + subspaceCosine (weightedValueL Ω κ)
            (cemSubspaceVcem P κ κ_tilde V_h hn L)
            (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J))) :
    subspaceCosine (weightedValueL Ω κ)
        (cemSubspaceVcem P κ κ_tilde V_h hn L)
        (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) < 1 ∧
      F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
        F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) :=
  ⟨subspaceCosine_cem_lt_one P κ κ_tilde V_h hn L hn₂ J,
    partially_explicit_energy_stability (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
      le_sup_left le_sup_right (weightedValueL_injective Ω κ) hα0 hα1 hdt hscheme hNK
      hc_bar_pos hC_bdd hstab⟩

private lemma subspaceCoercivityInf_one_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Submodule ℝ V) :
    subspaceCoercivityInf (fun _ ↦ (1 : ℝ)) W = 1 := by
  have himg : (fun _ : V ↦ (1 : ℝ)) '' (W : Set V) = {1} := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, W.zero_mem, hx.symm⟩⟩
  rw [subspaceCoercivityInf_def, himg, csInf_singleton]

private lemma bddAbove_crossVariationConst_weightedDirichlet
    (W V₂ : Submodule ℝ (WeightedH10 Ω κ)) :
    BddAbove ((crossVariationConst (weightedDirichletEnergy Ω κ) W V₂) '' (W : Set _)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨ξ, -, rfl⟩
  exact crossVariationConst_le_upper (F := weightedDirichletEnergy Ω κ) (C := fun _ ↦ (1 : ℝ))
    (fun _ ↦ (1 : ℝ)) W V₂ ξ

/-- **Quadratic Dirichlet Specialization on `(V_cem, V_{H,2})`** (`paper1.tex`, lines 244–252,
531–534): for `F = weightedDirichletEnergy Ω κ` (`c = C = 1`), we have `C̄₂ ≤ 1` and `c̄ = 1`, so
the mesh-scaling condition `α₀ * (D * H⁻² + B * (1 + γ)) ≤ 1 - γ` (`Λ₂ ≤ D * H⁻²`) gives
contrast-independent energy stability without an extra factor. -/
theorem cem_partially_explicit_weightedDirichlet_mesh_scaling_stability
    [IsCoarseOversampling P]
    {G : WeightedH10 Ω κ → ℝ} {g : WeightedH10 Ω κ → Lp ℝ 2 (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))}
    {b : WeightedH10 Ω κ → ℝ} {b_low B : ℝ}
    [IsReactionPotential (weightedValueL Ω κ) G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → WeightedH10 Ω κ}
    (hscheme : IsPartiallyExplicitCaputoScheme (weightedValueL Ω κ)
      (cemSubspaceVcem P κ κ_tilde V_h hn L)
      (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)
      (weightedDirichletEnergy Ω κ) g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    {D H_mesh : ℝ}
    (hray : subspaceRayleighSup (weightedValueL Ω κ)
        (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) ≤
      D * H_mesh ^ (-2 : ℤ))
    (hcfl : caputoL1Scale α dt * (D * H_mesh ^ (-2 : ℤ) +
        B * (1 + subspaceCosine (weightedValueL Ω κ)
          (cemSubspaceVcem P κ κ_tilde V_h hn L)
          (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J))) ≤
      1 - subspaceCosine (weightedValueL Ω κ)
        (cemSubspaceVcem P κ κ_tilde V_h hn L)
        (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)) :
    subspaceCosine (weightedValueL Ω κ)
        (cemSubspaceVcem P κ κ_tilde V_h hn L)
        (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) < 1 ∧
      weightedDirichletEnergy Ω κ (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
        weightedDirichletEnergy Ω κ (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  set V₁ := cemSubspaceVcem P κ κ_tilde V_h hn L
  set V₂ := multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J
  set V_H := V₁ ⊔ V₂
  have hc_bar : subspaceCoercivityInf (fun _ ↦ (1 : ℝ)) V_H = 1 :=
    subspaceCoercivityInf_one_eq_one V_H
  have hC2_le : subspaceCrossBound (weightedDirichletEnergy Ω κ) V_H V₂ ≤ 1 :=
    subspaceCrossBound_le (F := weightedDirichletEnergy Ω κ) (c := fun _ ↦ (1 : ℝ))
      (C := fun _ ↦ (1 : ℝ)) V_H V₂ zero_le_one fun _ _ ↦ le_rfl
  have hC2_nn : 0 ≤ subspaceCrossBound (weightedDirichletEnergy Ω κ) V_H V₂ :=
    subspaceCrossBound_nonneg (weightedDirichletEnergy Ω κ) V_H V₂
  have hsq_le : subspaceCrossBound (weightedDirichletEnergy Ω κ) V_H V₂ ^ 2 ≤ 1 := by nlinarith
  have hscale_pos : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  have hray_nn : 0 ≤ subspaceRayleighSup (weightedValueL Ω κ) V₂ :=
    subspaceRayleighSup_nonneg (weightedValueL Ω κ) V₂
  have hD_nn : 0 ≤ D * H_mesh ^ (-2 : ℤ) := hray_nn.trans hray
  have hdiv : D * H_mesh ^ (-2 : ℤ) ≤
      (1 - subspaceCosine (weightedValueL Ω κ) V₁ V₂) / caputoL1Scale α dt -
        B * (1 + subspaceCosine (weightedValueL Ω κ) V₁ V₂) := by
    have hcfl' : (D * H_mesh ^ (-2 : ℤ) + B * (1 + subspaceCosine (weightedValueL Ω κ) V₁ V₂)) *
        caputoL1Scale α dt ≤ 1 - subspaceCosine (weightedValueL Ω κ) V₁ V₂ := by
      simpa only [mul_comm (caputoL1Scale α dt) _] using hcfl
    linarith [(le_div_iff₀ hscale_pos).mpr hcfl']
  have hstab :
      (subspaceCrossBound (weightedDirichletEnergy Ω κ) V_H V₂ ^ 2 /
          subspaceCoercivityInf (fun _ ↦ (1 : ℝ)) V_H) *
          subspaceRayleighSup (weightedValueL Ω κ) V₂ ≤
        (1 - subspaceCosine (weightedValueL Ω κ) V₁ V₂) / caputoL1Scale α dt -
          B * (1 + subspaceCosine (weightedValueL Ω κ) V₁ V₂) := by
    rw [hc_bar, div_one]
    calc subspaceCrossBound (weightedDirichletEnergy Ω κ) V_H V₂ ^ 2 *
          subspaceRayleighSup (weightedValueL Ω κ) V₂
        ≤ 1 * subspaceRayleighSup (weightedValueL Ω κ) V₂ :=
          mul_le_mul_of_nonneg_right hsq_le hray_nn
      _ = subspaceRayleighSup (weightedValueL Ω κ) V₂ := one_mul _
      _ ≤ D * H_mesh ^ (-2 : ℤ) := hray
      _ ≤ _ := hdiv
  exact cem_partially_explicit_energy_stability P κ κ_tilde V_h hn L hn₂ J
    (c := fun _ ↦ (1 : ℝ)) (C := fun _ ↦ (1 : ℝ)) (G := G) (b := b) (b_low := b_low) (B := B)
    hα0 hα1 hdt hscheme hNK (by rw [hc_bar]; exact zero_lt_one)
    (bddAbove_crossVariationConst_weightedDirichlet κ V_H V₂) hstab

omit [IsAlmostEverywherePartition P] in
/-- **Implicit CEM Energy Stability (`paper1.tex`, lines 552, 620–626)**:
specialization of `implicit_energy_stability` to the CEM finite element space `cemSubspaceVcem`.
-/
theorem cem_implicit_energy_stability
    {F : WeightedH10 Ω κ → ℝ} {c C : WeightedH10 Ω κ → ℝ} [IsDiffusionPotential F c C]
    {G : WeightedH10 Ω κ → ℝ} {g : WeightedH10 Ω κ → Lp ℝ 2 (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))}
    {b : WeightedH10 Ω κ → ℝ} {b_low B : ℝ}
    [IsReactionPotential (weightedValueL Ω κ) G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u : ℕ → WeightedH10 Ω κ}
    (hscheme : IsImplicitCaputoScheme (weightedValueL Ω κ)
      (cemSubspaceVcem P κ κ_tilde V_h hn L) F g α dt K u)
    {N : ℕ} (hNK : N < K)
    (hstep : caputoL1Scale α dt ≤ 1 / b_low) :
    F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0) :=
  implicit_energy_stability (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
    hα0 hα1 hdt hscheme hNK hstep

/-- **Implicit CEM + `V_{H,2}` Energy Stability (`paper1.tex`, line 553)**:
specialization of `implicit_energy_stability` to the enriched space
`cemSubspaceVcem ⊔ multiscaleAuxSubspaceVH2`. -/
theorem cem_plus_aux2_implicit_energy_stability
    {F : WeightedH10 Ω κ → ℝ} {c C : WeightedH10 Ω κ → ℝ} [IsDiffusionPotential F c C]
    {G : WeightedH10 Ω κ → ℝ} {g : WeightedH10 Ω κ → Lp ℝ 2 (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))}
    {b : WeightedH10 Ω κ → ℝ} {b_low B : ℝ}
    [IsReactionPotential (weightedValueL Ω κ) G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u : ℕ → WeightedH10 Ω κ}
    (hscheme : IsImplicitCaputoScheme (weightedValueL Ω κ)
      (cemSubspaceVcem P κ κ_tilde V_h hn L ⊔
        multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J)
      F g α dt K u)
    {N : ℕ} (hNK : N < K)
    (hstep : caputoL1Scale α dt ≤ 1 / b_low) :
    F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0) :=
  implicit_energy_stability (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
    hα0 hα1 hdt hscheme hNK hstep

end CEMStability

end Papers.arxiv_2110_13248
