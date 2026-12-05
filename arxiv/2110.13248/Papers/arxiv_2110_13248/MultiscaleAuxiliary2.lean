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

public import Papers.arxiv_2110_13248.MultiscaleCEM

/-!
# Second Auxiliary Multiscale Spaces `V_{aux,2}` and `V_{aux,2}(K_i^+)` (Section 4.1.2)

This module constructs the local kernel spectral eigenproblem (`eq:spectralCEM2`) and the second
auxiliary finite element spaces `V_{aux,2}` and `V_{aux,2}(K_i^+)` from Section 4.1.2 of
`arXiv:2110.13248v1`:

1. **Local kernel spectral eigenproblem (`eq:spectralCEM2`)**: defines
   $V(K_i) \cap \tilde{V}$ (`localKernelSubspace`), proves it is closed and complete in
   `WeightedH10 (P.K i) κ`, constructs the compact self-adjoint inverse spectral operator
   `local2SpectralOp`, and establishes its orthonormal Hilbert eigenbasis
   (`exists_local2Eigenbasis`).
2. **Galerkin auxiliary space $V_{\mathrm{aux},2}$**: defines the finite-dimensional Galerkin
   eigenproblem on $V_h(K_i) \cap \tilde{V}$ (`galerkinLocal2SpectralOp`), local spaces
   $V_{\mathrm{aux},2}^{(i)}$ (`localAux2Subspace`), and global sum
   $V_{\mathrm{aux},2} \le \tilde{V}$ (`globalAux2Subspace`).
3. **Oversampling auxiliary space $V_{\mathrm{aux},2}(K_i^+)$**: defines
   `oversamplingAux2Subspace` by zero-extending $V_{\mathrm{aux},2}^{(m)}$ for coarse blocks
   $K_m \le K_i^+$, and proves its embedding into `globalAux2Subspace`.

## Source correspondence

- Section 4.1.2 (`paper1.tex`, lines 658–672): continuous and
  discrete spectral eigenproblems `(\ref{eq:spectralCEM2})`, local kernel spaces
  $V(K_i) \cap \tilde{V}$, and second auxiliary spaces $V_{\mathrm{aux},2}^{(i)}$ and
  $V_{\mathrm{aux},2}$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Local kernel space `V(K_i) ∩ Ṽ` and spectral eigenproblem (`eq:spectralCEM2`) -/

section LocalKernelAndSpectral

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]

/-- On any open subdomain `S`, `weightedL2Form S (fun _ ↦ 1)` coincides with the unweighted `L²(S)`
inner product. -/
theorem weightedL2Form_one_eq_inner (S : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (u v : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form S (fun _ ↦ (1 : ℝ)) u v = ⟪u, v⟫_ℝ := by
  rw [weightedL2Form_apply S (fun _ ↦ (1 : ℝ)), L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

variable (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)

/-- The kernel subspace `kernelSpaceVtilde` is closed in `WeightedH10 Ω κ`. -/
theorem isClosed_kernelSpaceVtilde :
    IsClosed (kernelSpaceVtilde P κ κ_tilde V_h hn L : Set (WeightedH10 Ω κ)) := by
  have heq : (kernelSpaceVtilde P κ κ_tilde V_h hn L : Set (WeightedH10 Ω κ)) =
      ((auxProjectorLp P κ κ_tilde V_h hn L).comp (weightedValueL Ω κ)) ⁻¹' {0} := by
    ext v
    simp [SetLike.mem_coe, mem_kernelSpaceVtilde_iff]
  rw [heq]
  exact isClosed_singleton.preimage
    ((auxProjectorLp P κ κ_tilde V_h hn L).comp (weightedValueL Ω κ)).continuous

/-- Local kernel subspace `V(K_i) ∩ Ṽ` realized inside `WeightedH10 (P.K i) κ` as the comap of
`kernelSpaceVtilde` along zero extension `embedLocalToGlobal (P.K_subset i) κ`. -/
def localKernelSubspace (i : ι_idx) : Submodule ℝ (WeightedH10 (P.K i) κ) :=
  (kernelSpaceVtilde P κ κ_tilde V_h hn L).comap
    (embedLocalToGlobal (P.K_subset i) κ).toLinearMap

@[simp, grind =]
theorem mem_localKernelSubspace_iff (i : ι_idx) (u : WeightedH10 (P.K i) κ) :
    u ∈ localKernelSubspace P κ κ_tilde V_h hn L i ↔
      embedLocalToGlobal (P.K_subset i) κ u ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L := by
  unfold localKernelSubspace
  rfl

/-- Zero-extending any element of `localKernelSubspace ... i` to `Ω` lands in `kernelSpaceVtilde`.
-/
theorem embedLocalToGlobal_mem_kernelSpaceVtilde (i : ι_idx) {u : WeightedH10 (P.K i) κ}
    (hu : u ∈ localKernelSubspace P κ κ_tilde V_h hn L i) :
    embedLocalToGlobal (P.K_subset i) κ u ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L :=
  (mem_localKernelSubspace_iff P κ κ_tilde V_h hn L i u).mp hu

/-- `localKernelSubspace ... i` is closed in `WeightedH10 (P.K i) κ`. -/
theorem isClosed_localKernelSubspace (i : ι_idx) :
    IsClosed (localKernelSubspace P κ κ_tilde V_h hn L i : Set (WeightedH10 (P.K i) κ)) := by
  have heq : (localKernelSubspace P κ κ_tilde V_h hn L i : Set (WeightedH10 (P.K i) κ)) =
      (embedLocalToGlobal (P.K_subset i) κ) ⁻¹'
        (kernelSpaceVtilde P κ κ_tilde V_h hn L : Set (WeightedH10 Ω κ)) := by
    ext u
    simp [SetLike.mem_coe, mem_localKernelSubspace_iff]
  rw [heq]
  exact (isClosed_kernelSpaceVtilde P κ κ_tilde V_h hn L).preimage
    (embedLocalToGlobal (P.K_subset i) κ).continuous

/-- `localKernelSubspace ... i` is a complete Hilbert subspace of `WeightedH10 (P.K i) κ`. -/
instance instCompleteSpaceLocalKernelSubspace (i : ι_idx) :
    CompleteSpace (localKernelSubspace P κ κ_tilde V_h hn L i) :=
  (isClosed_localKernelSubspace P κ κ_tilde V_h hn L i).completeSpace_coe

/-- Compact self-adjoint inverse spectral operator for `(\ref{eq:spectralCEM2})` on
`localKernelSubspace P κ κ_tilde V_h hn L i` (`V(K_i) ∩ Ṽ`), characterized by
`⟪T u, v⟫ = ∫_{K_i} u v`. -/
def local2SpectralOp (i : ι_idx) :
    localKernelSubspace P κ κ_tilde V_h hn L i →L[ℝ]
      localKernelSubspace P κ κ_tilde V_h hn L i :=
  let K₀ := localKernelSubspace P κ κ_tilde V_h hn L i
  K₀.orthogonalProjectionOnto.comp
    ((localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ))).comp K₀.subtypeL)

/-- Inner-product characterization of `local2SpectralOp` against `L²(K_i)` inner product. -/
theorem inner_local2SpectralOp_left (i : ι_idx)
    (u v : localKernelSubspace P κ κ_tilde V_h hn L i) :
    ⟪local2SpectralOp P κ κ_tilde V_h hn L i u, v⟫_ℝ =
      ⟪weightedValueL (P.K i) κ u.1, weightedValueL (P.K i) κ v.1⟫_ℝ := by
  let K₀ := localKernelSubspace P κ κ_tilde V_h hn L i
  change ⟪(K₀.orthogonalProjectionOnto
      (localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ)) u.1) : WeightedH10 (P.K i) κ),
      v.1⟫_ℝ = _
  rw [← Submodule.starProjection_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr v.2, inner_localSpectralOp_left,
    weightedL2Form_one_eq_inner]

/-- Self-adjointness of `local2SpectralOp` on `V(K_i) ∩ Ṽ`. -/
theorem local2SpectralOp_symm (i : ι_idx) :
    (local2SpectralOp P κ κ_tilde V_h hn L i :
      localKernelSubspace P κ κ_tilde V_h hn L i →ₗ[ℝ]
        localKernelSubspace P κ κ_tilde V_h hn L i).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  exact (inner_local2SpectralOp_left P κ κ_tilde V_h hn L i u v).trans
    ((real_inner_comm _ _).trans
      ((inner_local2SpectralOp_left P κ κ_tilde V_h hn L i v u).symm.trans
        (real_inner_comm _ _)))

/-- Compactness of `local2SpectralOp` on bounded coarse elements `K_i`. -/
theorem local2SpectralOp_isCompactOperator (i : ι_idx)
    (hK : Bornology.IsBounded (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    IsCompactOperator (local2SpectralOp P κ κ_tilde V_h hn L i) := by
  let K₀ := localKernelSubspace P κ κ_tilde V_h hn L i
  have hcomp : IsCompactOperator
      ((localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ))).comp K₀.subtypeL) :=
    (localSpectralOp_isCompactOperator (P.K i) κ (fun _ ↦ (1 : ℝ)) hK).comp_clm K₀.subtypeL
  exact hcomp.clm_comp K₀.orthogonalProjectionOnto

/-- Injectivity (`ker = ⊥`) of `local2SpectralOp`. -/
theorem local2SpectralOp_ker_eq_bot (i : ι_idx) :
    LinearMap.ker (local2SpectralOp P κ κ_tilde V_h hn L i :
      localKernelSubspace P κ κ_tilde V_h hn L i →ₗ[ℝ]
        localKernelSubspace P κ κ_tilde V_h hn L i) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ⟪weightedValueL (P.K i) κ u.1, weightedValueL (P.K i) κ u.1⟫_ℝ = 0 := by
    have hT : local2SpectralOp P κ κ_tilde V_h hn L i u = 0 := hu
    rw [← inner_local2SpectralOp_left P κ κ_tilde V_h hn L i u u, hT, inner_zero_left]
  rw [inner_self_eq_zero] at h0
  exact Subtype.ext (weightedValueL_injective (P.K i) κ (h0.trans (map_zero _).symm))

/-- Strict positivity `0 < ⟪local2SpectralOp ... i u, u⟫_ℝ` for nonzero `u ∈ V(K_i) ∩ Ṽ`. -/
theorem inner_local2SpectralOp_self_pos (i : ι_idx)
    {u : localKernelSubspace P κ κ_tilde V_h hn L i} (hu : u ≠ 0) :
    0 < ⟪local2SpectralOp P κ κ_tilde V_h hn L i u, u⟫_ℝ := by
  rw [inner_local2SpectralOp_left, real_inner_self_eq_norm_sq]
  have hval : weightedValueL (P.K i) κ u.1 ≠ 0 := fun h ↦
    hu (Subtype.ext (weightedValueL_injective (P.K i) κ (h.trans (map_zero _).symm)))
  exact sq_pos_of_pos (norm_pos_iff.mpr hval)

private theorem pos_of_inner_smul_unit_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} {u : E} {ν : ℝ}
    (heig : T u = ν • u) (hnorm : ‖u‖ = 1) (hpos : 0 < ⟪T u, u⟫_ℝ) : 0 < ν := by
  have hcalc : ⟪T u, u⟫_ℝ = ν := by
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  exact hcalc ▸ hpos

private theorem inv_eigenvalue_inner_eq_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} {u v : E} {ν : ℝ}
    (hν : ν ≠ 0) (heig : T u = ν • u) : ⟪u, v⟫_ℝ = ν⁻¹ * ⟪T u, v⟫_ℝ := by
  rw [heig, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hν, one_mul]

private theorem exists_positive_hilbertEigenbasis_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hker : LinearMap.ker (T : E →ₗ[ℝ] E) = ⊥)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪T u, u⟫_ℝ) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E) (μ : s → ℝ),
      ⇑b = ((↑) : s → E) ∧
      (∀ k : s, 0 < μ k) ∧
      ∀ (k : s) (v : E), ⟪b k, v⟫_ℝ = (μ k)⁻¹ * ⟪T (b k), v⟫_ℝ := by
  obtain ⟨s, b, μ, hb, hμ_ne, heig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hT hsym hker
  have happly : ∀ k : s, (T : E →ₗ[ℝ] E) (b k) = μ k • b k := by
    intro k
    have hk := (heig k).apply_eq_smul
    rw [← hb] at hk
    exact hk
  have hμ_pos : ∀ k : s, 0 < μ k := fun k ↦
    pos_of_inner_smul_unit_aux (happly k) (b.orthonormal.1 k)
      (hpos (b k) (norm_pos_iff.mp (by rw [b.orthonormal.1 k]; norm_num)))
  exact ⟨s, b, μ, hb, hμ_pos, fun k v ↦ inv_eigenvalue_inner_eq_aux (hμ_ne k) (happly k)⟩

/-- **Continuous eigenvalue problem `(\ref{eq:spectralCEM2})`** (`paper1.tex`, line 665):
on any bounded coarse element `P.K i`, there exists an orthonormal Hilbert basis `b` of
`V(K_i) ∩ Ṽ` (`localKernelSubspace ... i`) and positive inverse eigenvalues `μ k > 0` satisfying
`∫_{K_i} κ ∇(b k) · ∇v = (μ k)⁻¹ ∫_{K_i} (b k) v` for all `v ∈ V(K_i) ∩ Ṽ`. -/
theorem exists_local2Eigenbasis (i : ι_idx)
    (hK : Bornology.IsBounded (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ (s : Set (localKernelSubspace P κ κ_tilde V_h hn L i))
      (b : HilbertBasis s ℝ (localKernelSubspace P κ κ_tilde V_h hn L i)) (μ : s → ℝ),
      ⇑b = ((↑) : s → localKernelSubspace P κ κ_tilde V_h hn L i) ∧
      (∀ k : s, 0 < μ k) ∧
      ∀ (k : s) (v : localKernelSubspace P κ κ_tilde V_h hn L i),
        weightedDirichletForm (P.K i) κ (b k).1.toW1p0 v.1.toW1p0 =
          (μ k)⁻¹ * ⟪weightedValueL (P.K i) κ (b k).1, weightedValueL (P.K i) κ v.1⟫_ℝ := by
  have hex := exists_positive_hilbertEigenbasis_aux
    (local2SpectralOp_isCompactOperator P κ κ_tilde V_h hn L i hK)
    (local2SpectralOp_symm P κ κ_tilde V_h hn L i)
    (local2SpectralOp_ker_eq_bot P κ κ_tilde V_h hn L i)
    (fun _ hu ↦ inner_local2SpectralOp_self_pos P κ κ_tilde V_h hn L i hu)
  rcases hex with ⟨s, b, μ, hb, hμ_pos, hrel⟩
  exact ⟨s, b, μ, hb, hμ_pos, fun k v ↦
    (WeightedH10.inner_apply (b k).1 v.1).symm.trans <|
      (Submodule.coe_inner _ (b k) v).symm.trans <|
        (hrel k v).trans <| congrArg ((μ k)⁻¹ * ·)
          (inner_local2SpectralOp_left P κ κ_tilde V_h hn L i (b k) v)⟩

end LocalKernelAndSpectral

/-! ### 2. Finite-dimensional Galerkin eigenproblem and `V_{aux,2}` -/

section GalerkinAux2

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

/-- Discrete local kernel subspace `V_h(K_i) ∩ Ṽ` inside `WeightedH10 (P.K i) κ`. -/
def localGalerkinKernelSubspace (i : ι_idx) : Submodule ℝ (WeightedH10 (P.K i) κ) :=
  V_h i ⊓ localKernelSubspace P κ κ_tilde V_h hn L i

@[simp, grind =]
theorem mem_localGalerkinKernelSubspace_iff (i : ι_idx) (u : WeightedH10 (P.K i) κ) :
    u ∈ localGalerkinKernelSubspace P κ κ_tilde V_h hn L i ↔
      u ∈ V_h i ∧ u ∈ localKernelSubspace P κ κ_tilde V_h hn L i := by
  unfold localGalerkinKernelSubspace
  exact Submodule.mem_inf

theorem localGalerkinKernelSubspace_le_V_h (i : ι_idx) :
    localGalerkinKernelSubspace P κ κ_tilde V_h hn L i ≤ V_h i :=
  inf_le_left

theorem localGalerkinKernelSubspace_le_localKernelSubspace (i : ι_idx) :
    localGalerkinKernelSubspace P κ κ_tilde V_h hn L i ≤
      localKernelSubspace P κ κ_tilde V_h hn L i :=
  inf_le_right

instance instFiniteDimensionalLocalGalerkinKernelSubspace (i : ι_idx) :
    FiniteDimensional ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (localGalerkinKernelSubspace_le_V_h P κ κ_tilde V_h hn L i))
    (Submodule.inclusion_injective _)

/-- Galerkin restriction of `localSpectralOp (P.K i) κ (fun _ ↦ 1)` to `V_h(K_i) ∩ Ṽ`. -/
def galerkinLocal2SpectralOp (i : ι_idx) :
    localGalerkinKernelSubspace P κ κ_tilde V_h hn L i →ₗ[ℝ]
      localGalerkinKernelSubspace P κ κ_tilde V_h hn L i :=
  let W := localGalerkinKernelSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  (W.orthogonalProjectionOnto.toLinearMap).comp
    ((localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ))).toLinearMap.comp W.subtype)

/-- Inner-product characterization of `galerkinLocal2SpectralOp` against `L²(K_i)`. -/
theorem inner_galerkinLocal2SpectralOp (i : ι_idx)
    (u v : localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) :
    ⟪galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i u, v⟫_ℝ =
      ⟪weightedValueL (P.K i) κ u.1, weightedValueL (P.K i) κ v.1⟫_ℝ := by
  let W := localGalerkinKernelSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  change ⟪(W.orthogonalProjectionOnto
      (localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ)) u.1) : WeightedH10 (P.K i) κ),
      v.1⟫_ℝ = _
  rw [← Submodule.starProjection_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr v.2, inner_localSpectralOp_left,
    weightedL2Form_one_eq_inner]

/-- Self-adjointness of `galerkinLocal2SpectralOp` on `V_h(K_i) ∩ Ṽ`. -/
theorem galerkinLocal2SpectralOp_symm (i : ι_idx) :
    (galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i).IsSymmetric := by
  intro u v
  exact (inner_galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i u v).trans
    ((real_inner_comm _ _).trans
      ((inner_galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i v u).symm.trans
        (real_inner_comm _ _)))

variable {n₂ : ι_idx → ℕ}
  (hn₂ : ∀ i : ι_idx, Module.finrank ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) = n₂ i)

/-- Orthonormal eigenbasis $\{\xi_k^{(i)}\}$ of `galerkinLocal2SpectralOp` ordered by
nonincreasing inverse eigenvalues $\mu_0^{(i)} \ge \mu_1^{(i)} \ge \cdots > 0$. -/
def galerkinLocal2Eigenbasis (i : ι_idx) :
    OrthonormalBasis (Fin (n₂ i)) ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) :=
  (galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).eigenvectorBasis (hn₂ i)

/-- Inverse eigenvalues $\mu_k^{(i)} = (\gamma_k^{(i)})^{-1}$ of `galerkinLocal2SpectralOp`. -/
def galerkinLocal2Eigenvalues (i : ι_idx) : Fin (n₂ i) → ℝ :=
  (galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).eigenvalues (hn₂ i)

/-- Strict positivity `0 < galerkinLocal2Eigenvalues ... i k`. -/
theorem galerkinLocal2Eigenvalues_pos (i : ι_idx) (k : Fin (n₂ i)) :
    0 < galerkinLocal2Eigenvalues P κ κ_tilde V_h hn L hn₂ i k := by
  let b := galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i
  have hbk_ne : (b k : WeightedH10 (P.K i) κ) ≠ 0 := by
    refine norm_pos_iff.mp ?_
    rw [Submodule.norm_coe, b.orthonormal.1 k]
    exact zero_lt_one
  have heq : ⟪galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i (b k), b k⟫_ℝ =
      ⟪localSpectralOp (P.K i) κ (fun _ ↦ (1 : ℝ)) (b k).1, (b k).1⟫_ℝ :=
    (inner_galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i (b k) (b k)).trans <|
      (weightedL2Form_one_eq_inner (P.K i) _ _).symm.trans
        (inner_localSpectralOp_left (P.K i) κ (fun _ ↦ (1 : ℝ)) _ _).symm
  have hpos : 0 < ⟪galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i (b k), b k⟫_ℝ :=
    heq.symm ▸ inner_localSpectralOp_self_pos (P.K i) κ (fun _ ↦ (1 : ℝ)) hbk_ne
  exact pos_of_inner_smul_unit_aux
    ((galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).apply_eigenvectorBasis (hn₂ i) k)
    (b.orthonormal.1 k) hpos

/-- Discrete generalized eigenvalue identity `(\ref{eq:spectralCEM2})`:
`∫_{K_i} κ ∇(ξ_k^{(i)}) · ∇v = (μ_k^{(i)})⁻¹ ∫_{K_i} ξ_k^{(i)} v` for all
`v ∈ V_h(K_i) ∩ Ṽ`. -/
theorem galerkinLocal2Eigenbasis_spec (i : ι_idx) (k : Fin (n₂ i))
    (v : localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) :
    weightedDirichletForm (P.K i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ).toW1p0
        (v : WeightedH10 (P.K i) κ).toW1p0 =
      (galerkinLocal2Eigenvalues P κ κ_tilde V_h hn L hn₂ i k)⁻¹ *
        ⟪weightedValueL (P.K i) κ
            (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ),
          weightedValueL (P.K i) κ (v : WeightedH10 (P.K i) κ)⟫_ℝ :=
  let b := galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i
  let hμ := (galerkinLocal2Eigenvalues_pos P κ κ_tilde V_h hn L hn₂ i k).ne'
  (WeightedH10.inner_apply (b k).1 v.1).symm.trans <|
    (Submodule.coe_inner _ (b k) v).symm.trans <|
      (inv_eigenvalue_inner_eq_aux hμ
        ((galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).apply_eigenvectorBasis
          (hn₂ i) k)).trans <|
        congrArg (_⁻¹ * ·) (inner_galerkinLocal2SpectralOp P κ κ_tilde V_h hn L i (b k) v)

/-- Distinct eigenfunctions `ξ_{k₁}^{(i)}`, `ξ_{k₂}^{(i)}` are `L²(K_i)`-orthogonal. -/
theorem inner_val_galerkinLocal2Eigenbasis_eq_zero (i : ι_idx)
    {k₁ k₂ : Fin (n₂ i)} (hne : k₁ ≠ k₂) :
    ⟪weightedValueL (P.K i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k₁ : WeightedH10 (P.K i) κ),
      weightedValueL (P.K i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k₂ :
          WeightedH10 (P.K i) κ)⟫_ℝ = 0 := by
  let b := galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i
  have hspec := galerkinLocal2Eigenbasis_spec P κ κ_tilde V_h hn L hn₂ i k₁ (b k₂)
  have ha0 : weightedDirichletForm (P.K i) κ (b k₁ : WeightedH10 (P.K i) κ).toW1p0
      (b k₂ : WeightedH10 (P.K i) κ).toW1p0 = 0 :=
    (WeightedH10.inner_apply (b k₁).1 (b k₂).1).symm.trans <|
      (Submodule.coe_inner _ (b k₁) (b k₂)).symm.trans (b.orthonormal.2 hne)
  have hμ_inv : (galerkinLocal2Eigenvalues P κ κ_tilde V_h hn L hn₂ i k₁)⁻¹ ≠ 0 :=
    inv_ne_zero (galerkinLocal2Eigenvalues_pos P κ κ_tilde V_h hn L hn₂ i k₁).ne'
  exact (mul_eq_zero.mp (hspec.symm.trans ha0)).resolve_left hμ_inv

/-- Every eigenfunction `ξ_k^{(i)}` has strictly positive `L²(K_i)` squared norm. -/
theorem inner_val_galerkinLocal2Eigenbasis_self_pos (i : ι_idx) (k : Fin (n₂ i)) :
    0 < ⟪weightedValueL (P.K i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ),
      weightedValueL (P.K i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)⟫_ℝ := by
  let b := galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i
  have hbk_ne : (b k : WeightedH10 (P.K i) κ) ≠ 0 := by
    refine norm_pos_iff.mp ?_
    rw [Submodule.norm_coe, b.orthonormal.1 k]
    exact zero_lt_one
  have hval_ne : weightedValueL (P.K i) κ (b k : WeightedH10 (P.K i) κ) ≠ 0 := fun h0 ↦
    hbk_ne (weightedValueL_injective (P.K i) κ (h0.trans (map_zero _).symm))
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hval_ne)

variable (J : ι_idx → ℕ)

/-- Local second auxiliary space $V_{\mathrm{aux},2}^{(i)} = \mathrm{span}\{\xi_j^{(i)} :
j < J_i\} \le V_h(K_i) \cap \tilde{V} \le H^1_0(K_i)$. -/
def localAux2Subspace (i : ι_idx) : Submodule ℝ (WeightedH10 (P.K i) κ) :=
  ((galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).eigenvectorSpan (hn₂ i)
    {k : Fin (n₂ i) | (k : ℕ) < J i}).map
      (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i).subtype

theorem localAux2Subspace_def (i : ι_idx) :
    localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i =
      ((galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).eigenvectorSpan (hn₂ i)
        {k : Fin (n₂ i) | (k : ℕ) < J i}).map
          (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i).subtype := by
  unfold localAux2Subspace
  rfl

theorem localAux2Subspace_le_localGalerkinKernelSubspace (i : ι_idx) :
    localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i ≤
      localGalerkinKernelSubspace P κ κ_tilde V_h hn L i :=
  Submodule.map_subtype_le _ _

theorem localAux2Subspace_le_localKernelSubspace (i : ι_idx) :
    localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i ≤
      localKernelSubspace P κ κ_tilde V_h hn L i :=
  (localAux2Subspace_le_localGalerkinKernelSubspace P κ κ_tilde V_h hn L hn₂ J i).trans
    (localGalerkinKernelSubspace_le_localKernelSubspace P κ κ_tilde V_h hn L i)

theorem localAux2Subspace_le_V_h (i : ι_idx) :
    localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i ≤ V_h i :=
  (localAux2Subspace_le_localGalerkinKernelSubspace P κ κ_tilde V_h hn L hn₂ J i).trans
    (localGalerkinKernelSubspace_le_V_h P κ κ_tilde V_h hn L i)

instance instFiniteDimensionalLocalAux2Subspace (i : ι_idx) :
    FiniteDimensional ℝ (localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (localAux2Subspace_le_V_h P κ κ_tilde V_h hn L hn₂ J i))
    (Submodule.inclusion_injective _)

/-- Every eigenfunction `ξ_k^{(i)}` with `(k : ℕ) < J i` belongs to `localAux2Subspace ... i`. -/
theorem galerkinLocal2Eigenbasis_mem_localAux2Subspace (i : ι_idx)
    (k : Fin (n₂ i)) (hk : (k : ℕ) < J i) :
    (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ) ∈
      localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i := by
  refine Submodule.mem_map_of_mem ?_
  unfold galerkinLocal2Eigenbasis
  let Tsymm := galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i
  exact (Tsymm.eigenvectorBasis_mem_eigenvectorSpan_iff (hn₂ i) k).mpr hk

/-- `localAux2Subspace ... i` equals the span of the first `J i` Galerkin kernel eigenfunctions.
-/
theorem localAux2Subspace_eq_span_galerkinLocal2Eigenbasis (i : ι_idx) :
    localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i =
      Submodule.span ℝ (Set.range fun j : {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i j.1 : WeightedH10 (P.K i) κ)) := by
  let e : {k : Fin (n₂ i) // (k : ℕ) < J i} ↪ Fin (n₂ i) := ⟨Subtype.val, Subtype.val_injective⟩
  have hrange : Set.range e = {k : Fin (n₂ i) | (k : ℕ) < J i} := by
    ext k; simp [e]
  have heq :
      (galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i).eigenvectorSpan (hn₂ i)
          {k : Fin (n₂ i) | (k : ℕ) < J i} =
        Submodule.span ℝ (Set.range fun j : {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
          galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i j.1) := by
    rw [← hrange]
    unfold galerkinLocal2Eigenbasis
    let Tsymm := galerkinLocal2SpectralOp_symm P κ κ_tilde V_h hn L i
    exact (Tsymm.span_range_eigenvectorBasis_apply_eq_eigenvectorSpan (hn₂ i) e).symm
  rw [localAux2Subspace_def, heq, Submodule.map_span, ← Set.range_comp]
  rfl

private lemma finiteDimensional_iSup_aux {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (W : ι → Submodule ℝ E) (hW : ∀ i, FiniteDimensional ℝ (W i)) :
    FiniteDimensional ℝ (⨆ i : ι, W i : Submodule ℝ E) := by
  classical
  cases nonempty_fintype ι
  have hsup : ∀ s : Finset ι, FiniteDimensional ℝ (s.sup W : Submodule ℝ E) := by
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
  have heq : (Finset.univ.sup W : Submodule ℝ E) = (⨆ i : ι, W i : Submodule ℝ E) :=
    le_antisymm (Finset.sup_le fun i _ ↦ le_iSup W i)
      (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))
  rw [← heq]
  exact hsup Finset.univ

/-- Global second auxiliary space $V_{\mathrm{aux},2} = \mathrm{span}\{\xi_j^{(i)} :
i \in \iota, j < J_i\} \le \tilde{V} \le H^1_0(\Omega)$ (`paper1.tex`, line 669). -/
def globalAux2Subspace : Submodule ℝ (WeightedH10 Ω κ) :=
  ⨆ i : ι_idx,
    (localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i).map
      (embedLocalToGlobal (P.K_subset i) κ).toLinearMap

theorem globalAux2Subspace_def :
    globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J =
      ⨆ i : ι_idx,
        (localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i).map
          (embedLocalToGlobal (P.K_subset i) κ).toLinearMap := by
  unfold globalAux2Subspace; rfl

instance instFiniteDimensionalGlobalAux2Subspace :
    FiniteDimensional ℝ (globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J) := by
  unfold globalAux2Subspace
  refine finiteDimensional_iSup_aux _ fun i ↦ ?_
  exact Module.Finite.map _ _

/-- Zero-extending any `w ∈ localAux2Subspace ... i` to `Ω` lands in `globalAux2Subspace`. -/
theorem embedLocalToGlobal_mem_globalAux2Subspace (i : ι_idx)
    {w : WeightedH10 (P.K i) κ}
    (hw : w ∈ localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) :
    embedLocalToGlobal (P.K_subset i) κ w ∈
      globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J := by
  rw [globalAux2Subspace_def]
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hw)

/-- `globalAux2Subspace` is contained in `kernelSpaceVtilde` ($V_{\mathrm{aux},2} \le \tilde{V}$).
-/
theorem globalAux2Subspace_le_kernelSpaceVtilde :
    globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J ≤ kernelSpaceVtilde P κ κ_tilde V_h hn L := by
  rw [globalAux2Subspace_def]
  refine iSup_le fun i _ hy ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
  exact embedLocalToGlobal_mem_kernelSpaceVtilde P κ κ_tilde V_h hn L i
    (localAux2Subspace_le_localKernelSubspace P κ κ_tilde V_h hn L hn₂ J i hw)

/-- `globalAux2Subspace` equals the span of all zero-extended eigenfunctions $\xi_j^{(i)}$
for $i \in \iota$ and $j < J_i$. -/
theorem globalAux2Subspace_eq_span_aux2Basis :
    globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J =
      Submodule.span ℝ (Set.range fun q : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
        embedLocalToGlobal (P.K_subset q.1) κ
          (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ q.1 q.2.1 :
            WeightedH10 (P.K q.1) κ)) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [globalAux2Subspace_def]
    refine iSup_le fun i ↦ ?_
    rw [localAux2Subspace_eq_span_galerkinLocal2Eigenbasis, Submodule.map_span, ← Set.range_comp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨i, j⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact embedLocalToGlobal_mem_globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
      (galerkinLocal2Eigenbasis_mem_localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i j.1 j.2)

/-! ### 3. Local oversampling second auxiliary space `V_{aux,2}(K_i^+)` -/

/-- Local oversampling second auxiliary space $V_{\mathrm{aux},2}(K_i^+) \le H^1_0(K_i^+)$ spanned
by the zero-extensions of $V_{\mathrm{aux},2}^{(m)}$ for all $K_m \le K_i^+$. -/
def oversamplingAux2Subspace (i : ι_idx) :
    Submodule ℝ (WeightedH10 (P.K_plus i) κ) :=
  ⨆ (m : ι_idx) (hm : P.K m ≤ P.K_plus i),
    (localAux2Subspace P κ κ_tilde V_h hn L hn₂ J m).map
      (embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ).toLinearMap

theorem oversamplingAux2Subspace_def (i : ι_idx) :
    oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i =
      ⨆ (m : ι_idx) (hm : P.K m ≤ P.K_plus i),
        (localAux2Subspace P κ κ_tilde V_h hn L hn₂ J m).map
          (embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ).toLinearMap := by
  unfold oversamplingAux2Subspace
  rfl

instance instFiniteDimensionalOversamplingAux2Subspace (i : ι_idx) :
    FiniteDimensional ℝ (oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) := by
  unfold oversamplingAux2Subspace
  refine finiteDimensional_iSup_aux _ fun m ↦ ?_
  by_cases hm : P.K m ≤ P.K_plus i
  · rw [iSup_pos hm]
    exact Module.Finite.map _ _
  · rw [iSup_neg hm]
    infer_instance

/-- Every `w ∈ localAux2Subspace ... m` with `P.K m ≤ P.K_plus i` embeds into
`oversamplingAux2Subspace ... i`. -/
theorem embedLocalToGlobal_mem_oversamplingAux2Subspace
    (i m : ι_idx) (hm : P.K m ≤ P.K_plus i) {w : WeightedH10 (P.K m) κ}
    (hw : w ∈ localAux2Subspace P κ κ_tilde V_h hn L hn₂ J m) :
    embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w ∈
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i :=
  Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm (Submodule.mem_map_of_mem hw))

/-- Zero-extending any element of `oversamplingAux2Subspace ... i` to `Ω` lands in
`globalAux2Subspace`. -/
theorem embedLocalToGlobal_oversamplingAux2_mem_globalAux2
    (i : ι_idx) {ν : WeightedH10 (P.K_plus i) κ}
    (hν : ν ∈ oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) :
    embedLocalToGlobal (P.K_plus_subset i) κ ν ∈
      globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J := by
  have hle : oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i ≤
      (globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J).comap
        (embedLocalToGlobal (P.K_plus_subset i) κ).toLinearMap := by
    rw [oversamplingAux2Subspace_def]
    refine iSup₂_le fun m hm y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    change embedLocalToGlobal (P.K_plus_subset i) κ
        (embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w) ∈
      globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J
    rw [embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr hm) (P.K_plus_subset i) κ w]
    exact embedLocalToGlobal_mem_globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J m hw
  exact hle hν

end GalerkinAux2

end Papers.arxiv_2110_13248
