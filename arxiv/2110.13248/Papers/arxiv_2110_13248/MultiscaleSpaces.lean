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

public import Papers.arxiv_2110_13248.WeightedSobolev
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Multiscale Auxiliary Spaces, Local Spectral Eigenproblems, and Kernel Splitting

This module formalizes the coarse mesh partition with oversampling domains and subordinate
partition of unity, the local and global weighted $L^2$ auxiliary bilinear forms $s_i$ and $s$,
the compact self-adjoint local generalized-eigenvalue operator $T_S$ and its finite-dimensional
Galerkin spectral subspace $V_{\mathrm{aux}}$, the $s$-orthogonal auxiliary projection $\Pi$,
and the kernel subspace $\tilde{V} = \{v \in V : \Pi(v) = 0\}$ (`arXiv:2110.13248v1`).

## Main declarations

- `CoarseMultiscalePartition`, `IsAlmostEverywherePartition`: coarse open partition
  $\mathcal{T}_H = \{K_i\}$, oversampling domains $K_i^+$, and subordinate continuous partition
  of unity $\{\chi_i\}$.
- `localH10`, `localWeightedH10`, `embedLocalToGlobal`: local zero-trace spaces $V(S) = H^1_0(S)$
  and isometric zero-extension embeddings into $V = H^1_0(\Omega)$.
- `localAuxWeight`, `l2SubdomainRestrict`, `localAuxForm`, `globalAuxForm`,
  `isCoercive_globalAuxForm`: auxiliary weight $\tilde{\kappa} = \kappa H^{-2}$ and local/global
  weighted $L^2$ bilinear forms $s_i$ and $s$.
- `localSpectralOp`, `exists_localEigenbasis`, `galerkinLocalSpectralOp`,
  `localAuxSubspace`, `globalAuxSubspace`: compact self-adjoint inverse spectral operator on
  $H^1_0(S)$, orthonormal eigenbasis with $\lambda_j = \nu_j^{-1}$, and finite-dimensional
  Galerkin auxiliary spaces $V_{\mathrm{aux}}^{(i)}$ and $V_{\mathrm{aux}}$.
- `AuxWeightedL2`, `auxProjector`, `auxProjectorLp`, `kernelSpaceVtilde`,
  `isCompl_globalAuxSubspace_kernelSpaceVtilde`: $s$-Hilbert structure, $s$-orthogonal
  projection $\Pi$, and direct-sum splitting $V = V_{\mathrm{aux}} \oplus \tilde{V}$.

## Source correspondence

- Section 4.1 (`paper1.tex`, lines 558–678): coarse partition
  $\mathcal{T}_H$, oversampling domains $K_i^+$, partition of unity $\{\chi_i\}$, local spectral
  eigenproblem $a_i(\psi_j^{(i)}, v) = \lambda_j^{(i)} s_i(\psi_j^{(i)}, v)$ with
  $\tilde{\kappa} = \kappa H^{-2}$, auxiliary spaces $V_{\mathrm{aux}}^{(i)}$ and
  $V_{\mathrm{aux}}$, $s$-orthogonal projector $\Pi$, and kernel space $\tilde{V}$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Coarse partition, oversampling domains, local spaces, and auxiliary forms -/

section CoarsePartitionAndForms

variable {d : ℕ}

/-- Coarse open mesh partition $\{K_i\}_{i \in \iota}$ of $\Omega$ paired with oversampling
open domains $K_i \subseteq K_i^+ \subseteq \Omega$ and a subordinate continuous partition of
unity $\{\chi_i\}_{i \in \iota}$ on $\Omega$. -/
structure CoarseMultiscalePartition (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (ι_idx : Type*) [Fintype ι_idx] where
  /-- Coarse open mesh elements `K_i`. -/
  K : ι_idx → Opens (EuclideanSpace ℝ (Fin (d + 1)))
  /-- Each coarse element `K_i` is contained in `Ω`. -/
  K_le : ∀ i, K i ≤ Ω
  /-- Coarse elements are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  /-- Each coarse element is nonempty. -/
  nonempty_K : ∀ i, (K i : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty
  /-- Oversampling open domains `K_i^+`. -/
  K_plus : ι_idx → Opens (EuclideanSpace ℝ (Fin (d + 1)))
  /-- Each coarse element is contained in its oversampling domain `K_i ≤ K_i^+`. -/
  K_le_K_plus : ∀ i, K i ≤ K_plus i
  /-- Each oversampling domain is contained in `Ω`. -/
  K_plus_le : ∀ i, K_plus i ≤ Ω
  /-- Continuous partition of unity `χ` on `Ω`. -/
  χ : PartitionOfUnity ι_idx (↥(Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) Set.univ
  /-- The partition of unity `χ` is subordinate to the oversampling cover `{K_i^+}`. -/
  isSubordinate_χ :
    χ.IsSubordinate (fun i ↦ Subtype.val ⁻¹' (K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1)))))

/-- Set inclusion `(P.K i : Set _) ⊆ (Ω : Set _)` for each coarse element. -/
theorem CoarseMultiscalePartition.K_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx) (i : ι_idx) :
    (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  SetLike.coe_subset_coe.mpr (P.K_le i)

/-- Set inclusion `(P.K_plus i : Set _) ⊆ (Ω : Set _)` for each oversampling domain. -/
theorem CoarseMultiscalePartition.K_plus_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx) (i : ι_idx) :
    (P.K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  SetLike.coe_subset_coe.mpr (P.K_plus_le i)

/-- Every coarse cell `P.K i` of a slab-bounded domain `Ω` is slab-bounded. -/
instance CoarseMultiscalePartition.instIsSlabBoundedDomainK
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx) [IsSlabBoundedDomain Ω] (i : ι_idx) :
    IsSlabBoundedDomain (P.K i) :=
  IsSlabBoundedDomain.mono_domain (P.K_subset i)

/-- Every oversampling domain `P.K_plus i` of a slab-bounded domain `Ω` is slab-bounded. -/
instance CoarseMultiscalePartition.instIsSlabBoundedDomainKPlus
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx) [IsSlabBoundedDomain Ω] (i : ι_idx) :
    IsSlabBoundedDomain (P.K_plus i) :=
  IsSlabBoundedDomain.mono_domain (P.K_plus_subset i)

/-- Any uniformly elliptic permeability on `Ω` restricts to each coarse cell `P.K i`. -/
instance CoarseMultiscalePartition.instIsUniformlyEllipticOnK
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] (i : ι_idx) :
    IsUniformlyEllipticOn (P.K i) κ :=
  IsUniformlyEllipticOn.mono_domain (P.K_subset i)

/-- Any uniformly elliptic permeability on `Ω` restricts to each oversampling domain `P.K_plus i`.
-/
instance CoarseMultiscalePartition.instIsUniformlyEllipticOnKPlus
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] (i : ι_idx) :
    IsUniformlyEllipticOn (P.K_plus i) κ :=
  IsUniformlyEllipticOn.mono_domain (P.K_plus_subset i)

/-- Coverage hypothesis asserting that `⋃ i, K_i` covers `Ω` up to a Lebesgue-null set. -/
class IsAlmostEverywherePartition {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ι_idx : Type*} [Fintype ι_idx] (P : CoarseMultiscalePartition Ω ι_idx) : Prop where
  /-- Almost every point of `Ω` lies in `⋃ i, K_i`. -/
  ae_mem_iUnion_K :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      x ∈ ⋃ i, (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))

/-- Local zero-trace Sobolev space `V(S) = H¹₀(S)` on an open subdomain `S`. -/
@[expose]
def localH10 (S : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :=
  TauCeti.W1p0 volume S 2

/-- Local permeability-weighted energy Hilbert space `WeightedH10 S κ`. -/
@[expose]
def localWeightedH10 (S : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
  WeightedH10 S κ

section LocalEmbed

variable {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
    (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]
  [IsSlabBoundedDomain S] [IsUniformlyEllipticOn S κ]

/-- Isometric continuous linear zero-extension `WeightedH10 S κ →L[ℝ] WeightedH10 Ω κ` for an open
subdomain `S ⊆ Ω`. -/
def embedLocalToGlobal : WeightedH10 S κ →L[ℝ] WeightedH10 Ω κ :=
  (toW1p0CLE Ω κ).symm.toContinuousLinearMap.comp
    ((subdomainEmbed hS).comp (toW1p0CLE S κ).toContinuousLinearMap)

@[simp, grind =]
theorem toW1p0_embedLocalToGlobal (u : WeightedH10 S κ) :
    (embedLocalToGlobal hS κ u).toW1p0 = subdomainEmbed hS u.toW1p0 := by
  unfold embedLocalToGlobal
  simp

/-- Zero-extension `embedLocalToGlobal` preserves the weighted Dirichlet inner product. -/
theorem embedLocalToGlobal_isometry (u v : WeightedH10 S κ) :
    ⟪embedLocalToGlobal hS κ u, embedLocalToGlobal hS κ v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (WeightedH10.inner_apply (embedLocalToGlobal hS κ u) (embedLocalToGlobal hS κ v)).trans <|
    (congrArg₂ (fun a b ↦ weightedDirichletForm Ω κ a b)
      (toW1p0_embedLocalToGlobal hS κ u) (toW1p0_embedLocalToGlobal hS κ v)).trans <|
      (weightedDirichletForm_subdomainEmbed hS κ u.toW1p0 v.toW1p0).trans
        (WeightedH10.inner_apply u v).symm

/-- Zero-extension `embedLocalToGlobal` is injective. -/
theorem embedLocalToGlobal_injective : Function.Injective (embedLocalToGlobal hS κ) := by
  intro u v huv
  have hsub : subdomainEmbed hS u.toW1p0 = subdomainEmbed hS v.toW1p0 :=
    (toW1p0_embedLocalToGlobal hS κ u).symm.trans
      ((congrArg WeightedH10.toW1p0 huv).trans (toW1p0_embedLocalToGlobal hS κ v))
  exact WeightedH10.ext (subdomainEmbed_injective hS hsub)

/-- Compatibility of `weightedValueL` with `embedLocalToGlobal` and `l2SubdomainEmbed`. -/
theorem weightedValueL_embedLocalToGlobal (u : WeightedH10 S κ) :
    weightedValueL Ω κ (embedLocalToGlobal hS κ u) =
      l2SubdomainEmbed hS (weightedValueL S κ u) :=
  let hΩ := DFunLike.congr_fun (weightedValueL_def Ω κ) (embedLocalToGlobal hS κ u)
  let hS' := DFunLike.congr_fun (weightedValueL_def S κ) u
  hΩ.trans <|
    (congrArg TauCeti.W1p0.valueL
      ((toW1p0CLE_apply Ω κ _).trans (toW1p0_embedLocalToGlobal hS κ u))).trans <|
      (valueL_subdomainEmbed hS u.toW1p0).trans <|
        congrArg (l2SubdomainEmbed hS)
          ((congrArg TauCeti.W1p0.valueL (toW1p0CLE_apply S κ u).symm).trans hS'.symm)

/-- Compatibility of `weightedL2Form` with `embedLocalToGlobal` along `weightedValueL`. -/
theorem weightedL2Form_value_embedLocalToGlobal
    (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsUniformlyEllipticOn Ω κ_tilde] [IsUniformlyEllipticOn S κ_tilde]
    (u v : WeightedH10 S κ) :
    weightedL2Form Ω κ_tilde (weightedValueL Ω κ (embedLocalToGlobal hS κ u))
        (weightedValueL Ω κ (embedLocalToGlobal hS κ v)) =
      weightedL2Form S κ_tilde (weightedValueL S κ u) (weightedValueL S κ v) :=
  (congrArg₂ (fun a b ↦ weightedL2Form Ω κ_tilde a b)
    (weightedValueL_embedLocalToGlobal hS κ u) (weightedValueL_embedLocalToGlobal hS κ v)).trans
    (weightedL2Form_l2SubdomainEmbed hS κ_tilde (weightedValueL S κ u) (weightedValueL S κ v))

end LocalEmbed

/-- Auxiliary weight $\tilde{\kappa}(x) = \kappa(x) H^{-2}$ for coarse mesh size $H > 0$. -/
def localAuxWeight (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (H_mesh : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  fun x ↦ κ x * H_mesh ^ (-2 : ℤ)

@[simp, grind =]
theorem localAuxWeight_apply (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (H_mesh : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    localAuxWeight κ H_mesh x = κ x * H_mesh ^ (-2 : ℤ) := by
  unfold localAuxWeight; rfl

/-- Scaling a permeability field by `H_mesh ^ (-2 : ℤ)` (`0 < H_mesh`) preserves permeability
bounds. -/
theorem isPermeabilityField_localAuxWeight {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {κ_min κ_max H_mesh : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max) (hH : 0 < H_mesh) :
    IsPermeabilityField Ω (localAuxWeight κ H_mesh)
      (H_mesh ^ (-2 : ℤ) * κ_min) (H_mesh ^ (-2 : ℤ) * κ_max) := by
  have hpos : 0 < H_mesh ^ (-2 : ℤ) := zpow_pos hH (-2)
  have hEq : localAuxWeight κ H_mesh = fun x ↦ H_mesh ^ (-2 : ℤ) * κ x := by
    ext x; simp [localAuxWeight_apply, mul_comm]
  rw [hEq]
  exact hκ.const_mul hpos

/-- Uniform ellipticity of $\tilde{\kappa} = \kappa H^{-2}$ when $H > 0$ and $\kappa$ is uniformly
elliptic on $\Omega$. -/
theorem isUniformlyEllipticOn_localAuxWeight (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [hκ : IsUniformlyEllipticOn Ω κ]
    {H_mesh : ℝ} (hH : 0 < H_mesh) :
    IsUniformlyEllipticOn Ω (localAuxWeight κ H_mesh) := by
  obtain ⟨_, _, hfield⟩ := hκ.exists_permeability_bounds
  exact (isPermeabilityField_localAuxWeight hfield hH).isUniformlyEllipticOn

/-- Continuous linear restriction operator `L²(Ω) →L[ℝ] L²(S)` for an open subdomain `S ≤ Ω`. -/
def l2SubdomainRestrict {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} (hS : S ≤ Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  MeasureTheory.Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hS) le_rfl)

/-- Almost everywhere on `S`, `l2SubdomainRestrict hS u` agrees with `u`. -/
theorem coeFn_l2SubdomainRestrict {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} (hS : S ≤ Ω)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    (l2SubdomainRestrict hS u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))] (u : _ → ℝ) :=
  MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hS) le_rfl) u

/-- Local auxiliary weighted $L^2(S)$ bilinear form $s_S(u, v) = \int_S \tilde{\kappa} u v$. -/
def localAuxForm (S : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn S κ_tilde] :
    Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ] ℝ :=
  weightedL2Form S κ_tilde

@[simp]
theorem localAuxForm_apply (S : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn S κ_tilde]
    (u v : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    localAuxForm S κ_tilde u v = weightedL2Form S κ_tilde u v := by
  unfold localAuxForm; rfl

section GlobalAux

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [hκ : IsUniformlyEllipticOn Ω κ_tilde]

/-- Global auxiliary bilinear form $s(u, v) = \sum_{i} s_i(u|_{K_i}, v|_{K_i})$ on $L^2(\Omega)$. -/
def globalAuxForm :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ] ℝ :=
  ∑ i : ι_idx,
    have : IsUniformlyEllipticOn (P.K i) κ_tilde :=
      IsUniformlyEllipticOn.mono_domain (P.K_subset i)
    (((weightedL2Form (P.K i) κ_tilde).comp (l2SubdomainRestrict (P.K_le i))).flip.comp
      (l2SubdomainRestrict (P.K_le i))).flip

@[simp]
theorem globalAuxForm_apply
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    globalAuxForm P κ_tilde u v =
      ∑ i : ι_idx,
        have : IsUniformlyEllipticOn (P.K i) κ_tilde :=
          IsUniformlyEllipticOn.mono_domain (P.K_subset i)
        weightedL2Form (P.K i) κ_tilde
          (l2SubdomainRestrict (P.K_le i) u) (l2SubdomainRestrict (P.K_le i) v) := by
  unfold globalAuxForm
  simp

/-- Symmetry of the global auxiliary bilinear form $s(u, v) = s(v, u)$. -/
theorem globalAuxForm_symm
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    globalAuxForm P κ_tilde u v = globalAuxForm P κ_tilde v u := by
  simp only [globalAuxForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : IsUniformlyEllipticOn (P.K i) κ_tilde :=
    IsUniformlyEllipticOn.mono_domain (P.K_subset i)
  exact weightedL2Form_symm (P.K i) κ_tilde _ _

/-- Positive semidefiniteness `0 ≤ globalAuxForm P κ_tilde u u` on `L²(Ω)`. -/
theorem globalAuxForm_self_nonneg
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    0 ≤ globalAuxForm P κ_tilde u u := by
  rw [globalAuxForm_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  obtain ⟨κ_min, _, hfield⟩ := (hκ.mono_domain (P.K_subset i)).exists_permeability_bounds
  have : IsUniformlyEllipticOn (P.K i) κ_tilde := hfield.isUniformlyEllipticOn
  exact (mul_nonneg hfield.min_nonneg (sq_nonneg _)).trans
    (mul_norm_sq_le_weightedL2Form_self hfield _)

/-- When `⋃ i, K_i` covers `Ω` up to measure zero, `globalAuxForm P κ_tilde` agrees identically
with `weightedL2Form Ω κ_tilde`. -/
theorem globalAuxForm_eq_weightedL2Form
    (hcover : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      x ∈ ⋃ i, (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    globalAuxForm P κ_tilde u v = weightedL2Form Ω κ_tilde u v := by
  rw [globalAuxForm_apply, weightedL2Form_apply Ω κ_tilde]
  have hterm : ∀ i : ι_idx,
      (have : IsUniformlyEllipticOn (P.K i) κ_tilde :=
        IsUniformlyEllipticOn.mono_domain (P.K_subset i)
      weightedL2Form (P.K i) κ_tilde
        (l2SubdomainRestrict (P.K_le i) u) (l2SubdomainRestrict (P.K_le i) v)) =
      ∫ x in (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        κ_tilde x * u x * v x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro i
    have : IsUniformlyEllipticOn (P.K i) κ_tilde :=
      IsUniformlyEllipticOn.mono_domain (P.K_subset i)
    rw [weightedL2Form_apply (P.K i) κ_tilde, Measure.restrict_restrict_of_subset (P.K_subset i)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l2SubdomainRestrict (P.K_le i) u,
      coeFn_l2SubdomainRestrict (P.K_le i) v] with x hxu hxv
    rw [hxu, hxv]
  simp_rw [hterm]
  rw [← integral_iUnion_fintype (fun i ↦ (P.K i).isOpen.measurableSet) P.pairwise_disjoint
    (fun _ ↦ (integrable_weightedL2Form_integrand Ω κ_tilde u v).integrableOn),
    ← integral_indicator (MeasurableSet.iUnion fun i ↦ (P.K i).isOpen.measurableSet)]
  refine integral_congr_ae ?_
  filter_upwards [hcover] with x hx
  simp [hx]

/-- Coercivity of `globalAuxForm P κ_tilde` on `L²(Ω)` when `⋃ i, K_i` covers `Ω` up to measure
zero. -/
theorem isCoercive_globalAuxForm
    (hcover : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      x ∈ ⋃ i, (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    IsCoercive (globalAuxForm P κ_tilde) := by
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_weightedL2Form Ω κ_tilde
  exact ⟨C, hC, fun u ↦ by
    rw [globalAuxForm_eq_weightedL2Form P κ_tilde hcover u u]
    exact hcoerc u⟩

end GlobalAux

end CoarsePartitionAndForms

/-! ### 2. Local spectral eigenproblem and finite-dimensional Galerkin auxiliary space -/

section LocalSpectral

variable {d : ℕ} (S : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain S] [IsUniformlyEllipticOn S κ] [IsUniformlyEllipticOn S κ_tilde]

/-- Compact self-adjoint inverse spectral operator `T_S : WeightedH10 S κ →L[ℝ] WeightedH10 S κ`
defined via Riesz representation by `⟪T_S u, v⟫_ℝ = s_S(u, v) = ∫_S κ_tilde u v`. -/
def localSpectralOp : WeightedH10 S κ →L[ℝ] WeightedH10 S κ :=
  (InnerProductSpace.toDual ℝ
    (WeightedH10 S κ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ (WeightedH10 S κ)
        (Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ℝ).flip
      (weightedValueL S κ)).comp ((weightedL2Form S κ_tilde).comp (weightedValueL S κ)))

/-- Inner-product characterization of `localSpectralOp` against `weightedL2Form`. -/
theorem inner_localSpectralOp_left (u v : WeightedH10 S κ) :
    ⟪localSpectralOp S κ κ_tilde u, v⟫_ℝ =
      weightedL2Form S κ_tilde (weightedValueL S κ u) (weightedValueL S κ v) := by
  unfold localSpectralOp
  simp [InnerProductSpace.toDual_symm_apply]

/-- Self-adjointness of `localSpectralOp S κ κ_tilde` in `WeightedH10 S κ`. -/
theorem localSpectralOp_symm :
    (localSpectralOp S κ κ_tilde : WeightedH10 S κ →ₗ[ℝ] WeightedH10 S κ).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  exact (inner_localSpectralOp_left S κ κ_tilde u v).trans
    ((weightedL2Form_symm S κ_tilde _ _).trans
      ((inner_localSpectralOp_left S κ κ_tilde v u).symm.trans (real_inner_comm _ _)))

/-- Compactness of `localSpectralOp S κ κ_tilde` on any bounded open subdomain `S`, via Rellich–
Kondrachov compact embedding `H¹₀(S) ↪ L²(S)`. -/
theorem localSpectralOp_isCompactOperator
    (hS : Bornology.IsBounded (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    IsCompactOperator (localSpectralOp S κ κ_tilde) := by
  have hval : IsCompactOperator (weightedValueL S κ) := by
    rw [weightedValueL_def, ContinuousLinearMap.coe_comp]
    exact (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := S) (p := 2) (by simp)
      hS).comp_clm (toW1p0CLE S κ).toContinuousLinearMap
  let G : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      WeightedH10 S κ :=
    (InnerProductSpace.toDual ℝ
      (WeightedH10 S κ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((ContinuousLinearMap.compL ℝ (WeightedH10 S κ)
          (Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ℝ).flip
        (weightedValueL S κ)).comp (weightedL2Form S κ_tilde))
  have hcomp : (G ∘ weightedValueL S κ) = ⇑(localSpectralOp S κ κ_tilde) := by
    ext u
    simp [G, localSpectralOp]
  rw [← hcomp]
  exact hval.clm_comp G

/-- Injectivity (`ker = ⊥`) of `localSpectralOp S κ κ_tilde`. -/
theorem localSpectralOp_ker_eq_bot :
    LinearMap.ker (localSpectralOp S κ κ_tilde : WeightedH10 S κ →ₗ[ℝ] WeightedH10 S κ) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have h0 : weightedL2Form S κ_tilde (weightedValueL S κ u) (weightedValueL S κ u) = 0 := by
    have hT : localSpectralOp S κ κ_tilde u = 0 := hu
    rw [← inner_localSpectralOp_left, hT, inner_zero_left]
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_weightedL2Form S κ_tilde
  have hle : C * ‖weightedValueL S κ u‖ * ‖weightedValueL S κ u‖ ≤ 0 :=
    (hcoerc (weightedValueL S κ u)).trans_eq h0
  have hnorm0 : ‖weightedValueL S κ u‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖weightedValueL S κ u‖ := (norm_nonneg _).lt_of_ne' hne
    linarith [mul_pos (mul_pos hC hpos) hpos]
  exact weightedValueL_injective S κ ((norm_eq_zero.mp hnorm0).trans (map_zero _).symm)

/-- Strict positivity `0 < ⟪localSpectralOp S κ κ_tilde u, u⟫_ℝ` for nonzero `u`. -/
theorem inner_localSpectralOp_self_pos {u : WeightedH10 S κ} (hu : u ≠ 0) :
    0 < ⟪localSpectralOp S κ κ_tilde u, u⟫_ℝ := by
  rw [inner_localSpectralOp_left]
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_weightedL2Form S κ_tilde
  have hval : weightedValueL S κ u ≠ 0 := fun h ↦
    hu (weightedValueL_injective S κ (h.trans (map_zero _).symm))
  have hpos : 0 < ‖weightedValueL S κ u‖ := norm_pos_iff.mpr hval
  exact lt_of_lt_of_le (mul_pos (mul_pos hC hpos) hpos) (hcoerc (weightedValueL S κ u))

private theorem pos_of_inner_smul_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {u : E} {ν : ℝ} (heig : T u = ν • u) (hnorm : ‖u‖ = 1)
    (hpos : 0 < ⟪T u, u⟫_ℝ) : 0 < ν := by
  have hcalc : ⟪T u, u⟫_ℝ = ν := by
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  exact hcalc ▸ hpos

private theorem inv_eigenvalue_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {u v : E} {ν : ℝ} (hν : ν ≠ 0) (heig : T u = ν • u) :
    ⟪u, v⟫_ℝ = ν⁻¹ * ⟪T u, v⟫_ℝ := by
  rw [heig, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hν, one_mul]

private theorem exists_positive_hilbertEigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hker : LinearMap.ker (T : E →ₗ[ℝ] E) = ⊥)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪T u, u⟫_ℝ) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E) (ν : s → ℝ),
      ⇑b = ((↑) : s → E) ∧
      (∀ k : s, 0 < ν k) ∧
      ∀ (k : s) (v : E), ⟪b k, v⟫_ℝ = (ν k)⁻¹ * ⟪T (b k), v⟫_ℝ := by
  obtain ⟨s, b, ν, hb, hν_ne, heig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hT hsym hker
  have happly : ∀ k : s, (T : E →ₗ[ℝ] E) (b k) = ν k • b k := by
    intro k
    have hk := (heig k).apply_eq_smul
    rw [← hb] at hk
    exact hk
  have hν_pos : ∀ k : s, 0 < ν k := fun k ↦
    pos_of_inner_smul_unit (happly k) (b.orthonormal.1 k)
      (hpos (b k) (norm_pos_iff.mp (by rw [b.orthonormal.1 k]; norm_num)))
  exact ⟨s, b, ν, hb, hν_pos, fun k v ↦ inv_eigenvalue_inner_eq (hν_ne k) (happly k)⟩

/-- **Spectral theorem for the local auxiliary eigenproblem**: on any bounded open subdomain `S`,
there exists a Hilbert basis `b` of `WeightedH10 S κ` and positive eigenvalues `ν k > 0` of
`localSpectralOp S κ κ_tilde` satisfying `a_S(b k, v) = (ν k)⁻¹ * s_S(b k, v)`. -/
theorem exists_localEigenbasis
    (hS : Bornology.IsBounded (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ (s : Set (WeightedH10 S κ)) (b : HilbertBasis s ℝ (WeightedH10 S κ)) (ν : s → ℝ),
      ⇑b = ((↑) : s → WeightedH10 S κ) ∧
      (∀ k : s, 0 < ν k) ∧
      ∀ (k : s) (v : WeightedH10 S κ),
        weightedDirichletForm S κ (b k).toW1p0 v.toW1p0 =
          (ν k)⁻¹ * weightedL2Form S κ_tilde (weightedValueL S κ (b k)) (weightedValueL S κ v) := by
  have hex := exists_positive_hilbertEigenbasis
    (localSpectralOp_isCompactOperator S κ κ_tilde hS)
    (localSpectralOp_symm S κ κ_tilde)
    (localSpectralOp_ker_eq_bot S κ κ_tilde)
    (fun _ hu ↦ inner_localSpectralOp_self_pos S κ κ_tilde hu)
  rcases hex with ⟨s, b, ν, hb, hν_pos, hrel⟩
  exact ⟨s, b, ν, hb, hν_pos, fun k v ↦
    (WeightedH10.inner_apply (b k) v).symm.trans <|
      (hrel k v).trans <| congrArg ((ν k)⁻¹ * ·) (inner_localSpectralOp_left S κ κ_tilde (b k) v)⟩

section Galerkin

variable (V_h : Submodule ℝ (WeightedH10 S κ)) [FiniteDimensional ℝ V_h]

/-- Galerkin restriction of `localSpectralOp S κ κ_tilde` to a finite-dimensional subspace
`V_h ≤ WeightedH10 S κ`, defined by orthogonal projection onto `V_h`. -/
def galerkinLocalSpectralOp : V_h →ₗ[ℝ] V_h :=
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  have : V_h.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V_h
  (V_h.orthogonalProjectionOnto.toLinearMap).comp
    ((localSpectralOp S κ κ_tilde).toLinearMap.comp V_h.subtype)

/-- Inner-product characterization of `galerkinLocalSpectralOp` against `weightedL2Form`. -/
theorem inner_galerkinLocalSpectralOp (u v : V_h) :
    ⟪galerkinLocalSpectralOp S κ κ_tilde V_h u, v⟫_ℝ =
      weightedL2Form S κ_tilde (weightedValueL S κ (u : WeightedH10 S κ))
        (weightedValueL S κ (v : WeightedH10 S κ)) := by
  have : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  have : V_h.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V_h
  change ⟪(V_h.orthogonalProjectionOnto (localSpectralOp S κ κ_tilde (u : WeightedH10 S κ)) :
      WeightedH10 S κ), (v : WeightedH10 S κ)⟫_ℝ = _
  rw [← Submodule.starProjection_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr v.2, inner_localSpectralOp_left]

/-- Symmetry (self-adjointness) of the finite-dimensional Galerkin spectral operator. -/
theorem galerkinLocalSpectralOp_symm :
    (galerkinLocalSpectralOp S κ κ_tilde V_h).IsSymmetric := by
  intro u v
  exact (inner_galerkinLocalSpectralOp S κ κ_tilde V_h u v).trans
    ((weightedL2Form_symm S κ_tilde _ _).trans
      ((inner_galerkinLocalSpectralOp S κ κ_tilde V_h v u).symm.trans (real_inner_comm _ _)))

/-- Orthonormal eigenbasis of `galerkinLocalSpectralOp S κ κ_tilde V_h` ordered by nonincreasing
inverse eigenvalues `ν_0 ≥ ν_1 ≥ ⋯ > 0`. -/
def galerkinLocalEigenbasis {n : ℕ} (hn : Module.finrank ℝ V_h = n) :
    OrthonormalBasis (Fin n) ℝ V_h :=
  (galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvectorBasis hn

/-- Eigenvalues `ν_k` of `galerkinLocalSpectralOp S κ κ_tilde V_h` (with `λ_k = ν_k⁻¹`). -/
def galerkinLocalEigenvalues {n : ℕ} (hn : Module.finrank ℝ V_h = n) : Fin n → ℝ :=
  (galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvalues hn

/-- Every Galerkin inverse eigenvalue `ν_k` is strictly positive (`0 < ν_k`). -/
theorem galerkinLocalEigenvalues_pos {n : ℕ} (hn : Module.finrank ℝ V_h = n) (k : Fin n) :
    0 < galerkinLocalEigenvalues S κ κ_tilde V_h hn k := by
  let b := galerkinLocalEigenbasis S κ κ_tilde V_h hn
  have hbk_ne : (b k : WeightedH10 S κ) ≠ 0 := by
    refine norm_pos_iff.mp ?_
    rw [Submodule.norm_coe, b.orthonormal.1 k]
    exact zero_lt_one
  have heq : ⟪galerkinLocalSpectralOp S κ κ_tilde V_h (b k), b k⟫_ℝ =
      ⟪localSpectralOp S κ κ_tilde (b k : WeightedH10 S κ), (b k : WeightedH10 S κ)⟫_ℝ :=
    (inner_galerkinLocalSpectralOp S κ κ_tilde V_h (b k) (b k)).trans
      (inner_localSpectralOp_left S κ κ_tilde _ _).symm
  have hpos : 0 < ⟪galerkinLocalSpectralOp S κ κ_tilde V_h (b k), b k⟫_ℝ :=
    heq.symm ▸ inner_localSpectralOp_self_pos S κ κ_tilde hbk_ne
  exact pos_of_inner_smul_unit
    ((galerkinLocalSpectralOp_symm S κ κ_tilde V_h).apply_eigenvectorBasis hn k)
    (b.orthonormal.1 k) hpos

/-- Each Galerkin eigenvector `ψ_k = galerkinLocalEigenbasis ... k` satisfies the discrete
generalized eigenvalue equation `a_S(ψ_k, v) = (ν_k)⁻¹ * s_S(ψ_k, v)` for all `v ∈ V_h`. -/
theorem galerkinLocalEigenbasis_spec {n : ℕ} (hn : Module.finrank ℝ V_h = n) (k : Fin n) (v : V_h) :
    weightedDirichletForm S κ
        (galerkinLocalEigenbasis S κ κ_tilde V_h hn k : WeightedH10 S κ).toW1p0
        (v : WeightedH10 S κ).toW1p0 =
      (galerkinLocalEigenvalues S κ κ_tilde V_h hn k)⁻¹ *
        weightedL2Form S κ_tilde
          (weightedValueL S κ (galerkinLocalEigenbasis S κ κ_tilde V_h hn k : WeightedH10 S κ))
          (weightedValueL S κ (v : WeightedH10 S κ)) :=
  let b := galerkinLocalEigenbasis S κ κ_tilde V_h hn
  let hν := (galerkinLocalEigenvalues_pos S κ κ_tilde V_h hn k).ne'
  (WeightedH10.inner_apply (b k : WeightedH10 S κ) (v : WeightedH10 S κ)).symm.trans <|
    (Submodule.coe_inner V_h (b k) v).symm.trans <|
      (inv_eigenvalue_inner_eq hν
        ((galerkinLocalSpectralOp_symm S κ κ_tilde V_h).apply_eigenvectorBasis hn k)).trans <|
        congrArg (_⁻¹ * ·) (inner_galerkinLocalSpectralOp S κ κ_tilde V_h (b k) v)

/-- Local Galerkin auxiliary subspace $V_{\mathrm{aux}}^{(i)} = \mathrm{span}\{\psi_j^{(i)} :
j < L_i\} \le V_h(K_i) \le H^1_0(K_i)$ spanned by the first `L` local spectral eigenfunctions. -/
def localAuxSubspace {n : ℕ} (hn : Module.finrank ℝ V_h = n) (L : ℕ) :
    Submodule ℝ (WeightedH10 S κ) :=
  ((galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvectorSpan hn
    {k : Fin n | (k : ℕ) < L}).map V_h.subtype

/-- `localAuxSubspace` is contained in the local Galerkin space `V_h`. -/
theorem localAuxSubspace_le {n : ℕ} (hn : Module.finrank ℝ V_h = n) (L : ℕ) :
    localAuxSubspace S κ κ_tilde V_h hn L ≤ V_h :=
  Submodule.map_subtype_le V_h _

/-- `localAuxSubspace` is finite-dimensional. -/
instance instFiniteDimensionalLocalAuxSubspace {n : ℕ} (hn : Module.finrank ℝ V_h = n) (L : ℕ) :
    FiniteDimensional ℝ (localAuxSubspace S κ κ_tilde V_h hn L) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (localAuxSubspace_le S κ κ_tilde V_h hn L))
    (Submodule.inclusion_injective _)

/-- Defining equation for `localAuxSubspace`. -/
theorem localAuxSubspace_def {n : ℕ} (hn : Module.finrank ℝ V_h = n) (L : ℕ) :
    localAuxSubspace S κ κ_tilde V_h hn L =
      ((galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvectorSpan hn
        {k : Fin n | (k : ℕ) < L}).map V_h.subtype := by
  unfold localAuxSubspace; rfl

/-- Every Galerkin eigenfunction `ψ_k` with `(k : ℕ) < L` belongs to `localAuxSubspace`. -/
theorem galerkinLocalEigenbasis_mem_localAuxSubspace {n : ℕ} (hn : Module.finrank ℝ V_h = n)
    {L : ℕ} (k : Fin n) (hk : (k : ℕ) < L) :
    (galerkinLocalEigenbasis S κ κ_tilde V_h hn k : WeightedH10 S κ) ∈
      localAuxSubspace S κ κ_tilde V_h hn L := by
  refine Submodule.mem_map_of_mem ?_
  unfold galerkinLocalEigenbasis
  exact ((galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvectorBasis_mem_eigenvectorSpan_iff
    hn k).mpr hk

/-- `localAuxSubspace` equals the span of the first `L` Galerkin eigenfunctions. -/
theorem localAuxSubspace_eq_span_galerkinLocalEigenbasis {n : ℕ} (hn : Module.finrank ℝ V_h = n)
    (L : ℕ) :
    localAuxSubspace S κ κ_tilde V_h hn L =
      Submodule.span ℝ (Set.range fun j : {k : Fin n // (k : ℕ) < L} ↦
        (galerkinLocalEigenbasis S κ κ_tilde V_h hn j.1 : WeightedH10 S κ)) := by
  let e : {k : Fin n // (k : ℕ) < L} ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hrange : Set.range e = {k : Fin n | (k : ℕ) < L} := by
    ext k; simp [e]
  have heq : (galerkinLocalSpectralOp_symm S κ κ_tilde V_h).eigenvectorSpan hn
      {k : Fin n | (k : ℕ) < L} =
      Submodule.span ℝ (Set.range fun j : {k : Fin n // (k : ℕ) < L} ↦
        galerkinLocalEigenbasis S κ κ_tilde V_h hn j.1) := by
    rw [← hrange]
    unfold galerkinLocalEigenbasis
    let Tsymm := galerkinLocalSpectralOp_symm S κ κ_tilde V_h
    exact (Tsymm.span_range_eigenvectorBasis_apply_eq_eigenvectorSpan hn e).symm
  rw [localAuxSubspace_def, heq, Submodule.map_span, ← Set.range_comp]
  rfl

end Galerkin

end LocalSpectral

private theorem finiteDimensional_iSup_of_finite {E ι : Type*} [AddCommGroup E] [Module ℝ E]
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

section GlobalAuxSubspace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)

/-- Global auxiliary subspace $V_{\mathrm{aux}} = \sum_{i} V_{\mathrm{aux}}^{(i)} \le
\mathrm{WeightedH10}\ \Omega\ \kappa$ obtained by zero-extending the local Galerkin auxiliary
subspaces from each coarse element `P.K i`. -/
def globalAuxSubspace : Submodule ℝ (WeightedH10 Ω κ) :=
  ⨆ i : ι_idx,
    (localAuxSubspace (P.K i) κ κ_tilde (V_h i) (hn i) (L i)).map
      (embedLocalToGlobal (P.K_subset i) κ).toLinearMap

/-- Defining equation for `globalAuxSubspace`. -/
theorem globalAuxSubspace_def :
    globalAuxSubspace P κ κ_tilde V_h hn L =
      ⨆ i : ι_idx,
        (localAuxSubspace (P.K i) κ κ_tilde (V_h i) (hn i) (L i)).map
          (embedLocalToGlobal (P.K_subset i) κ).toLinearMap := by
  unfold globalAuxSubspace; rfl

/-- `globalAuxSubspace` is finite-dimensional for any finite coarse mesh `ι_idx`. -/
instance instFiniteDimensionalGlobalAuxSubspace :
    FiniteDimensional ℝ (globalAuxSubspace P κ κ_tilde V_h hn L) := by
  unfold globalAuxSubspace
  refine finiteDimensional_iSup_of_finite (ι := ι_idx) _ fun i ↦ ?_
  exact Module.Finite.map _ _

/-- Zero-extending any `w ∈ localAuxSubspace (P.K i)` to `Ω` lands in `globalAuxSubspace`. -/
theorem embedLocalToGlobal_mem_globalAuxSubspace (i : ι_idx)
    {w : WeightedH10 (P.K i) κ}
    (hw : w ∈ localAuxSubspace (P.K i) κ κ_tilde (V_h i) (hn i) (L i)) :
    embedLocalToGlobal (P.K_subset i) κ w ∈ globalAuxSubspace P κ κ_tilde V_h hn L := by
  rw [globalAuxSubspace_def]
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hw)

/-- `globalAuxSubspace` equals the span of all zero-extended local auxiliary eigenfunctions
$\psi_j^{(i)}$ for $i \in \iota$ and $j < L_i$. -/
theorem globalAuxSubspace_eq_span_auxBasis :
    globalAuxSubspace P κ κ_tilde V_h hn L =
      Submodule.span ℝ (Set.range fun q : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} ↦
        embedLocalToGlobal (P.K_subset q.1) κ
          (galerkinLocalEigenbasis (P.K q.1) κ κ_tilde (V_h q.1) (hn q.1) q.2.1 :
            WeightedH10 (P.K q.1) κ)) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [globalAuxSubspace_def]
    refine iSup_le fun i ↦ ?_
    rw [localAuxSubspace_eq_span_galerkinLocalEigenbasis, Submodule.map_span, ← Set.range_comp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨i, j⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact embedLocalToGlobal_mem_globalAuxSubspace P κ κ_tilde V_h hn L i
      (galerkinLocalEigenbasis_mem_localAuxSubspace (P.K i) κ κ_tilde (V_h i) (hn i) j.1 j.2)

end GlobalAuxSubspace

/-! ### 3. Global auxiliary projection `Π` and kernel subspace `Ṽ` -/

section AuxProjectionAndKernel

variable {d : ℕ}

/-- Type synonym for `L²(Ω)` equipped with the global auxiliary inner product `s(u, v)`. -/
@[ext]
structure AuxWeightedL2 {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) where
  /-- Construct an element of `AuxWeightedL2 P κ_tilde` from `u ∈ L²(Ω)`. -/
  ofLp ::
  /-- Underlying `L²(Ω)` function. -/
  toLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))

namespace AuxWeightedL2

section Algebraic

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  {P : CoarseMultiscalePartition Ω ι_idx}
  {κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}

@[simp, grind =]
theorem ofLp_toLp (u : AuxWeightedL2 P κ_tilde) : ofLp u.toLp = u :=
  rfl

/-- Additive commutative group structure on `AuxWeightedL2 P κ_tilde`. -/
instance instAddCommGroup : AddCommGroup (AuxWeightedL2 P κ_tilde) where
  zero := ⟨0⟩
  add u v := ⟨u.toLp + v.toLp⟩
  neg u := ⟨-u.toLp⟩
  sub u v := ⟨u.toLp - v.toLp⟩
  nsmul n u := ⟨n • u.toLp⟩
  zsmul n u := ⟨n • u.toLp⟩
  add_assoc _ _ _ := AuxWeightedL2.ext (add_assoc _ _ _)
  zero_add _ := AuxWeightedL2.ext (zero_add _)
  add_zero _ := AuxWeightedL2.ext (add_zero _)
  nsmul_zero _ := AuxWeightedL2.ext (zero_smul ℕ _)
  nsmul_succ n u := AuxWeightedL2.ext (succ_nsmul u.toLp n)
  sub_eq_add_neg _ _ := AuxWeightedL2.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AuxWeightedL2.ext (zero_smul ℤ _)
  zsmul_succ' n u := AuxWeightedL2.ext (SubNegMonoid.zsmul_succ' n u.toLp)
  zsmul_neg' n u := AuxWeightedL2.ext (SubNegMonoid.zsmul_neg' n u.toLp)
  neg_add_cancel _ := AuxWeightedL2.ext (neg_add_cancel _)
  add_comm _ _ := AuxWeightedL2.ext (add_comm _ _)

/-- Real vector space structure on `AuxWeightedL2 P κ_tilde`. -/
instance instModule : Module ℝ (AuxWeightedL2 P κ_tilde) where
  smul r u := ⟨r • u.toLp⟩
  one_smul _ := AuxWeightedL2.ext (one_smul ℝ _)
  mul_smul _ _ _ := AuxWeightedL2.ext (mul_smul _ _ _)
  smul_zero _ := AuxWeightedL2.ext (smul_zero _)
  smul_add _ _ _ := AuxWeightedL2.ext (smul_add _ _ _)
  add_smul _ _ _ := AuxWeightedL2.ext (add_smul _ _ _)
  zero_smul _ := AuxWeightedL2.ext (zero_smul ℝ _)

@[simp, grind =] theorem toLp_zero : (0 : AuxWeightedL2 P κ_tilde).toLp = 0 := rfl
@[simp, grind =] theorem toLp_add (u v : AuxWeightedL2 P κ_tilde) :
    (u + v).toLp = u.toLp + v.toLp := rfl

/-- Underlying linear equivalence `AuxWeightedL2 P κ_tilde ≃ₗ[ℝ] L²(Ω)`. -/
@[expose]
def toLpLinearEquiv (P : CoarseMultiscalePartition Ω ι_idx)
    (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    AuxWeightedL2 P κ_tilde ≃ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) where
  toFun := toLp
  invFun := ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLpLinearEquiv_apply (u : AuxWeightedL2 P κ_tilde) :
    toLpLinearEquiv P κ_tilde u = u.toLp :=
  rfl

end Algebraic

section Hilbert

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  {P : CoarseMultiscalePartition Ω ι_idx}
  {κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
  [IsUniformlyEllipticOn Ω κ_tilde] [IsAlmostEverywherePartition P]

/-- Zero-definiteness of `globalAuxForm P κ_tilde` when `P` covers `Ω` a.e. -/
theorem eq_zero_of_globalAuxForm_self_eq_zero
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))}
    (hw : globalAuxForm P κ_tilde w w = 0) : w = 0 :=
  (isCoercive_globalAuxForm P κ_tilde IsAlmostEverywherePartition.ae_mem_iUnion_K).elim
    fun C hCspec ↦ by
      have hle : C * ‖w‖ * ‖w‖ ≤ 0 := (hCspec.2 w).trans_eq hw
      have hnorm0 : ‖w‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖w‖ := (norm_nonneg _).lt_of_ne' hne
        linarith [mul_pos (mul_pos hCspec.1 hpos) hpos]
      exact norm_eq_zero.mp hnorm0

/-- `InnerProductSpace.Core` induced by `globalAuxForm P κ_tilde` when `P` covers `Ω` a.e. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (AuxWeightedL2 P κ_tilde) where
  inner u v := globalAuxForm P κ_tilde u.toLp v.toLp
  conj_inner_symm u v := by
    simpa only [RCLike.conj_to_real] using globalAuxForm_symm P κ_tilde v.toLp u.toLp
  re_inner_nonneg u := globalAuxForm_self_nonneg P κ_tilde u.toLp
  add_left u v w :=
    congrFun (congrArg DFunLike.coe ((globalAuxForm P κ_tilde).map_add u.toLp v.toLp)) w.toLp
  smul_left u v r :=
    (congrFun (congrArg DFunLike.coe ((globalAuxForm P κ_tilde).map_smul r u.toLp))
      v.toLp).trans (by simp)
  definite u hu := AuxWeightedL2.ext (eq_zero_of_globalAuxForm_self_eq_zero hu)

/-- `NormedAddCommGroup` structure on `AuxWeightedL2 P κ_tilde`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AuxWeightedL2 P κ_tilde) :=
  (innerCore (P := P) (κ_tilde := κ_tilde)).toNormedAddCommGroup

/-- `InnerProductSpace ℝ` structure on `AuxWeightedL2 P κ_tilde` with
`⟪u, v⟫_ℝ = globalAuxForm P κ_tilde u.toLp v.toLp`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (AuxWeightedL2 P κ_tilde) :=
  InnerProductSpace.ofCore (innerCore (P := P) (κ_tilde := κ_tilde)).toCore

@[simp, grind =]
theorem inner_apply (u v : AuxWeightedL2 P κ_tilde) :
    ⟪u, v⟫_ℝ = globalAuxForm P κ_tilde u.toLp v.toLp :=
  rfl

theorem norm_sq_eq (v : AuxWeightedL2 P κ_tilde) :
    ‖v‖ ^ 2 = globalAuxForm P κ_tilde v.toLp v.toLp :=
  (real_inner_self_eq_norm_sq v).symm

end Hilbert

end AuxWeightedL2

private theorem real_le_sqrt_inv_of_mul_sq_le {C a b : ℝ} (hC : 0 < C) (hb : 0 ≤ b)
    (h : C * a ^ 2 ≤ b ^ 2) : a ≤ √(1 / C) * b := by
  have h2 : a ^ 2 ≤ (√(1 / C) * b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
    exact h
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

section AuxL2Equiv

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [hκ : IsUniformlyEllipticOn Ω κ_tilde] [hPart : IsAlmostEverywherePartition P]

/-- Topological linear equivalence `AuxWeightedL2 P κ_tilde ≃L[ℝ] L²(Ω)`. -/
def AuxWeightedL2.toLpCLE :
    AuxWeightedL2 P κ_tilde ≃L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  let hC := isCoercive_globalAuxForm P κ_tilde hPart.ae_mem_iUnion_K
  let hEx := hκ.exists_permeability_bounds
  let toCLM : AuxWeightedL2 P κ_tilde →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    LinearMap.mkContinuous (AuxWeightedL2.toLpLinearEquiv P κ_tilde).toLinearMap
      (√(1 / hC.choose)) fun u ↦
        real_le_sqrt_inv_of_mul_sq_le hC.choose_spec.1 (norm_nonneg u) <|
          ((show hC.choose * ‖u.toLp‖ ^ 2 = hC.choose * ‖u.toLp‖ * ‖u.toLp‖ by ring).trans_le
            (hC.choose_spec.2 u.toLp)).trans_eq (AuxWeightedL2.norm_sq_eq u).symm
  let ofCLM : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      AuxWeightedL2 P κ_tilde :=
    LinearMap.mkContinuous (AuxWeightedL2.toLpLinearEquiv P κ_tilde).symm.toLinearMap
      (√hEx.choose_spec.choose) fun w ↦ by
        have h1 : ‖AuxWeightedL2.ofLp (P := P) (κ_tilde := κ_tilde) w‖ ^ 2 ≤
            (√hEx.choose_spec.choose * ‖w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hEx.choose_spec.choose_spec.max_nonneg]
          refine (AuxWeightedL2.norm_sq_eq (AuxWeightedL2.ofLp w)).trans_le ?_
          rw [globalAuxForm_eq_weightedL2Form P κ_tilde hPart.ae_mem_iUnion_K w w]
          have habs := abs_weightedL2Form_le hEx.choose_spec.choose_spec w w
          linarith [le_abs_self (weightedL2Form Ω κ_tilde w w),
            show hEx.choose_spec.choose * ‖w‖ * ‖w‖ =
              hEx.choose_spec.choose * ‖w‖ ^ 2 by ring]
        exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  ContinuousLinearEquiv.equivOfInverse toCLM ofCLM (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem AuxWeightedL2.toLpCLE_apply (u : AuxWeightedL2 P κ_tilde) :
    AuxWeightedL2.toLpCLE P κ_tilde u = u.toLp := by
  unfold AuxWeightedL2.toLpCLE
  rfl

@[simp, grind =]
theorem AuxWeightedL2.toLpCLE_symm_apply
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    (AuxWeightedL2.toLpCLE P κ_tilde).symm w = AuxWeightedL2.ofLp w := by
  unfold AuxWeightedL2.toLpCLE
  rfl

/-- `AuxWeightedL2 P κ_tilde` is a complete Hilbert space. -/
instance AuxWeightedL2.instCompleteSpace : CompleteSpace (AuxWeightedL2 P κ_tilde) where
  complete {f} hf := by
    let ue : AuxWeightedL2 P κ_tilde ≃ᵤ
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
      ⟨(AuxWeightedL2.toLpCLE P κ_tilde).toEquiv,
        (AuxWeightedL2.toLpCLE P κ_tilde).toContinuousLinearMap.uniformContinuous,
        (AuxWeightedL2.toLpCLE P κ_tilde).symm.toContinuousLinearMap.uniformContinuous⟩
    exact (ue.completeSpace_iff.mpr inferInstance).complete hf

end AuxL2Equiv

section ProjectorAndKernel

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)

/-- Image of `globalAuxSubspace` inside `AuxWeightedL2 P κ_tilde`. -/
def auxSubspaceInAuxL2 : Submodule ℝ (AuxWeightedL2 P κ_tilde) :=
  (globalAuxSubspace P κ κ_tilde V_h hn L).map
    (((AuxWeightedL2.toLpCLE P κ_tilde).symm.toContinuousLinearMap).comp
      (weightedValueL Ω κ)).toLinearMap

instance instFiniteDimensionalAuxSubspaceInAuxL2 :
    FiniteDimensional ℝ (auxSubspaceInAuxL2 P κ κ_tilde V_h hn L) :=
  Module.Finite.map _ _

/-- `s`-orthogonal projection onto `auxSubspaceInAuxL2` in the Hilbert space
`AuxWeightedL2 P κ_tilde`. -/
def auxProjector : AuxWeightedL2 P κ_tilde →L[ℝ] AuxWeightedL2 P κ_tilde :=
  let W := auxSubspaceInAuxL2 P κ κ_tilde V_h hn L
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  W.starProjection

/-- Global auxiliary projection $\Pi : L^2(\Omega) \to V_{\mathrm{aux}} \subset L^2(\Omega)$
characterized by $s(\Pi u, v) = s(u, v)$ for all $v \in V_{\mathrm{aux}}$. -/
def auxProjectorLp :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (AuxWeightedL2.toLpCLE P κ_tilde).toContinuousLinearMap.comp
    ((auxProjector P κ κ_tilde V_h hn L).comp
      (AuxWeightedL2.toLpCLE P κ_tilde).symm.toContinuousLinearMap)

/-- Galerkin orthogonality characterization of $\Pi$: `s(Π u, v) = s(u, v)` for all
`v ∈ globalAuxSubspace`. -/
theorem globalAuxForm_auxProjectorLp_eq
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {v : WeightedH10 Ω κ} (hv : v ∈ globalAuxSubspace P κ κ_tilde V_h hn L) :
    globalAuxForm P κ_tilde (auxProjectorLp P κ κ_tilde V_h hn L u) (weightedValueL Ω κ v) =
      globalAuxForm P κ_tilde u (weightedValueL Ω κ v) := by
  let W := auxSubspaceInAuxL2 P κ κ_tilde V_h hn L
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let u_s : AuxWeightedL2 P κ_tilde := AuxWeightedL2.ofLp u
  let v_s : AuxWeightedL2 P κ_tilde := AuxWeightedL2.ofLp (weightedValueL Ω κ v)
  have hv_s : v_s ∈ W := Submodule.mem_map_of_mem hv
  have hproj_apply : auxProjectorLp P κ κ_tilde V_h hn L u = (W.starProjection u_s).toLp := by
    unfold auxProjectorLp auxProjector
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      AuxWeightedL2.toLpCLE_symm_apply, AuxWeightedL2.toLpCLE_apply]
    rfl
  rw [hproj_apply]
  change ⟪W.starProjection u_s, v_s⟫_ℝ = ⟪u_s, v_s⟫_ℝ
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv_s]

/-- For every `v ∈ globalAuxSubspace`, `auxProjectorLp` fixes `weightedValueL Ω κ v`. -/
theorem auxProjectorLp_weightedValueL_eq_self
    {v : WeightedH10 Ω κ} (hv : v ∈ globalAuxSubspace P κ κ_tilde V_h hn L) :
    auxProjectorLp P κ κ_tilde V_h hn L (weightedValueL Ω κ v) = weightedValueL Ω κ v := by
  let W := auxSubspaceInAuxL2 P κ κ_tilde V_h hn L
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let v_s : AuxWeightedL2 P κ_tilde := AuxWeightedL2.ofLp (weightedValueL Ω κ v)
  have hv_s : v_s ∈ W := Submodule.mem_map_of_mem hv
  have h1 : W.starProjection v_s = v_s := Submodule.starProjection_eq_self_iff.mpr hv_s
  unfold auxProjectorLp auxProjector
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    AuxWeightedL2.toLpCLE_symm_apply, AuxWeightedL2.toLpCLE_apply]
  exact congrArg AuxWeightedL2.toLp h1

/-- Every image `auxProjectorLp ... u` is represented by some element of `globalAuxSubspace`. -/
theorem auxProjectorLp_mem_globalAuxSubspace
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ∃ v ∈ globalAuxSubspace P κ κ_tilde V_h hn L,
      weightedValueL Ω κ v = auxProjectorLp P κ κ_tilde V_h hn L u := by
  let W := auxSubspaceInAuxL2 P κ κ_tilde V_h hn L
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let u_s : AuxWeightedL2 P κ_tilde := AuxWeightedL2.ofLp u
  obtain ⟨v, hv, hv_eq⟩ := Submodule.mem_map.mp (W.starProjection_apply_mem u_s)
  refine ⟨v, hv, ?_⟩
  have h1 := congrArg AuxWeightedL2.toLp hv_eq
  unfold auxProjectorLp auxProjector
  simpa [u_s] using h1

/-- Uniqueness of the `s`-orthogonal projection onto `globalAuxSubspace`: if
`v ∈ globalAuxSubspace` agrees with `u` under `globalAuxForm ... · (weightedValueL Ω κ w)` for all
`w ∈ globalAuxSubspace`, then `auxProjectorLp ... u = weightedValueL Ω κ v`. -/
theorem eq_auxProjectorLp_of_globalAuxForm_eq
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {v : WeightedH10 Ω κ} (hv : v ∈ globalAuxSubspace P κ κ_tilde V_h hn L)
    (horth : ∀ w ∈ globalAuxSubspace P κ κ_tilde V_h hn L,
      globalAuxForm P κ_tilde u (weightedValueL Ω κ w) =
        globalAuxForm P κ_tilde (weightedValueL Ω κ v) (weightedValueL Ω κ w)) :
    auxProjectorLp P κ κ_tilde V_h hn L u = weightedValueL Ω κ v := by
  obtain ⟨v_p, hv_p, hv_p_eq⟩ := auxProjectorLp_mem_globalAuxSubspace P κ κ_tilde V_h hn L u
  have hd_mem : v_p - v ∈ globalAuxSubspace P κ κ_tilde V_h hn L :=
    (globalAuxSubspace P κ κ_tilde V_h hn L).sub_mem hv_p hv
  have h0 : globalAuxForm P κ_tilde (weightedValueL Ω κ (v_p - v))
      (weightedValueL Ω κ (v_p - v)) = 0 := by
    have hsplit : globalAuxForm P κ_tilde (weightedValueL Ω κ (v_p - v))
        (weightedValueL Ω κ (v_p - v)) =
        globalAuxForm P κ_tilde (weightedValueL Ω κ v_p) (weightedValueL Ω κ (v_p - v)) -
          globalAuxForm P κ_tilde (weightedValueL Ω κ v) (weightedValueL Ω κ (v_p - v)) := by
      simp
    rw [hsplit, hv_p_eq, globalAuxForm_auxProjectorLp_eq P κ κ_tilde V_h hn L u hd_mem,
      horth _ hd_mem, sub_self]
  have hval0 : weightedValueL Ω κ (v_p - v) = 0 :=
    AuxWeightedL2.eq_zero_of_globalAuxForm_self_eq_zero h0
  rw [map_sub, sub_eq_zero] at hval0
  exact hv_p_eq.symm.trans hval0

/-- Kernel subspace $\tilde{V} := \{v \in V : \Pi(v) = 0\}$ in `WeightedH10 Ω κ`. -/
def kernelSpaceVtilde : Submodule ℝ (WeightedH10 Ω κ) :=
  LinearMap.ker ((auxProjectorLp P κ κ_tilde V_h hn L).toLinearMap ∘ₗ
    (weightedValueL Ω κ).toLinearMap)

@[simp, grind =]
theorem mem_kernelSpaceVtilde_iff (v : WeightedH10 Ω κ) :
    v ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L ↔
      auxProjectorLp P κ κ_tilde V_h hn L (weightedValueL Ω κ v) = 0 := by
  unfold kernelSpaceVtilde; rfl

/-- `globalAuxSubspace` and `kernelSpaceVtilde` are `s`-orthogonal under `globalAuxForm`. -/
theorem globalAuxForm_eq_zero_of_mem_kernelSpaceVtilde
    {u v : WeightedH10 Ω κ} (hu : u ∈ globalAuxSubspace P κ κ_tilde V_h hn L)
    (hv : v ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L) :
    globalAuxForm P κ_tilde (weightedValueL Ω κ v) (weightedValueL Ω κ u) = 0 := by
  rw [← globalAuxForm_auxProjectorLp_eq P κ κ_tilde V_h hn L _ hu,
    (mem_kernelSpaceVtilde_iff P κ κ_tilde V_h hn L v).mp hv, map_zero, zero_apply]

/-- Symmetric form of `globalAuxForm_eq_zero_of_mem_kernelSpaceVtilde`. -/
theorem globalAuxForm_eq_zero_of_mem_kernelSpaceVtilde_right
    {u v : WeightedH10 Ω κ} (hu : u ∈ globalAuxSubspace P κ κ_tilde V_h hn L)
    (hv : v ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L) :
    globalAuxForm P κ_tilde (weightedValueL Ω κ u) (weightedValueL Ω κ v) = 0 :=
  (globalAuxForm_symm P κ_tilde _ _).trans
    (globalAuxForm_eq_zero_of_mem_kernelSpaceVtilde P κ κ_tilde V_h hn L hu hv)

/-- Trivial intersection `V_aux ⊓ V_tilde = ⊥` (`Disjoint V_aux V_tilde`). -/
theorem disjoint_globalAuxSubspace_kernelSpaceVtilde :
    Disjoint (globalAuxSubspace P κ κ_tilde V_h hn L)
      (kernelSpaceVtilde P κ κ_tilde V_h hn L) := by
  rw [Submodule.disjoint_def]
  intro v hv_aux hv_ker
  have hfix := auxProjectorLp_weightedValueL_eq_self P κ κ_tilde V_h hn L hv_aux
  have hzero := (mem_kernelSpaceVtilde_iff P κ κ_tilde V_h hn L v).mp hv_ker
  exact weightedValueL_injective Ω κ ((hfix.symm.trans hzero).trans (map_zero _).symm)

/-- **Direct-sum splitting `V = V_aux ⊕ V_tilde`**: `globalAuxSubspace` and `kernelSpaceVtilde` are
complementary submodules in `WeightedH10 Ω κ`. -/
theorem isCompl_globalAuxSubspace_kernelSpaceVtilde :
    IsCompl (globalAuxSubspace P κ κ_tilde V_h hn L)
      (kernelSpaceVtilde P κ κ_tilde V_h hn L) := by
  refine ⟨disjoint_globalAuxSubspace_kernelSpaceVtilde P κ κ_tilde V_h hn L, ?_⟩
  rw [codisjoint_iff_le_sup]
  intro v _
  let W := auxSubspaceInAuxL2 P κ κ_tilde V_h hn L
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let u_s : AuxWeightedL2 P κ_tilde := AuxWeightedL2.ofLp (weightedValueL Ω κ v)
  have hmem : W.starProjection u_s ∈ W := W.starProjection_apply_mem u_s
  obtain ⟨v_aux, hv_aux, hv_eq⟩ := Submodule.mem_map.mp hmem
  have hval_eq : weightedValueL Ω κ v_aux =
      auxProjectorLp P κ κ_tilde V_h hn L (weightedValueL Ω κ v) := by
    have h1 := congrArg AuxWeightedL2.toLp hv_eq
    unfold auxProjectorLp auxProjector
    simpa [u_s] using h1
  have hv_tilde : v - v_aux ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L := by
    rw [mem_kernelSpaceVtilde_iff, map_sub, map_sub,
      auxProjectorLp_weightedValueL_eq_self P κ κ_tilde V_h hn L hv_aux, hval_eq, sub_self]
  have hsum : v_aux + (v - v_aux) = v := add_sub_cancel v_aux v
  rw [← hsum]
  exact Submodule.add_mem_sup hv_aux hv_tilde

end ProjectorAndKernel

end AuxProjectionAndKernel

end Papers.arxiv_2110_13248
