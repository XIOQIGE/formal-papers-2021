module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.SubspaceDistanceAndWalls
public import Papers.arxiv_2102_02686.ToricRStability
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.LinearAlgebra.QuadraticForm.Real
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2102_02686.SimplicialPicard
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Walls in the Ample Cone

Formalization under standard Lean axioms of Section 5.3.1 (Def. 5.8 through Prop. 5.11(1)–(3)) of
Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`). Rationality of
wall equations (Prop. 5.11(4)), semi-chambers (Def. 5.12), and finiteness (Prop. 5.13) continue in
`ToricWallEquations.lean`.

## Main declarations

- **Def. 5.8 & Rem. 5.9**: `toricProjEqualLocus`, `toricProjNormEqualLocus`, `IsTypeOneWall`,
  `IsTypeTwoWall`, `IsWall`, `remark_on_walls`.
- **Prop. 5.10**: `toricProjEqualLocus_eq_biInter_insert`,
  `toricProjEqualLocus_eq_ampleCone_or_iInter_typeOne`,
  `toricProjNormEqualLocus_eq_ampleCone_or_typeOne_or_typeTwo`, `walls_contain_all_critical_points`.
- **Prop. 5.11(1)–(3)**: `wallTypeOneFunctional`, `wallBilinearForm`, `wallQuadraticForm`,
  `sylvester_diagonalization`, `IsEmbeddedCodimOneSubmanifold`, `struct_walls_type_one`,
  `struct_walls_type_two`, `picardRieszDualEquiv`, `struct_walls_simplicial`.

## Source correspondence

`main.tex` §5.3.1 (lines 1018–1137): `\label{walls_def}`,
`\label{remark_on_walls}`, `\label{walls_contain_all_critical_points}`, `\label{struct_walls}`,
`\label{quadratic_form}`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2102_02686
open Set Filter Topology TauCeti TauCeti.Toric
open scoped ContDiff Manifold Matrix Pointwise RealInnerProductSpace TensorProduct

/-! ### 1. Wall Loci, Definitions, and Remark 5.9 (Def. 5.8 & Rem. 5.9) -/
section WallDefinitions
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Locus `{D ∈ ampleCone Φ | Proj_{W_{Z₁}} χ_D^* = Proj_{W_{Z₂}} χ_D^*}` in `ampleCone Φ`. -/
noncomputable def toricProjEqualLocus (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) : Set (PicardReal Φ) :=
  {D ∈ ampleCone Φ | orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) =
    orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)}
theorem toricProjEqualLocus_def (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    toricProjEqualLocus Φ Z₁ Z₂ = {D ∈ ampleCone Φ | orthProj (toricStateSubspace Φ Z₁)
      (picardRieszDual Φ D) = orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)} := by
  delta toricProjEqualLocus; rfl
@[simp, grind =] theorem mem_toricProjEqualLocus_iff {Φ : Fan i} {Z₁ Z₂ : Finset Φ.Ray}
    {D : PicardReal Φ} : D ∈ toricProjEqualLocus Φ Z₁ Z₂ ↔ D ∈ ampleCone Φ ∧
      orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) =
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D) := by
  delta toricProjEqualLocus; rfl
theorem toricProjEqualLocus_subset_ampleCone (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    toricProjEqualLocus Φ Z₁ Z₂ ⊆ ampleCone Φ := fun _ hD ↦ hD.1
/-- Locus `{D ∈ ampleCone Φ | ‖Proj_{W_{Z₁}} χ_D^*‖ = ‖Proj_{W_{Z₂}} χ_D^*‖}` in `ampleCone Φ`. -/
noncomputable def toricProjNormEqualLocus (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    Set (PicardReal Φ) :=
  {D ∈ ampleCone Φ | ‖orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D)‖ =
    ‖orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)‖}
theorem toricProjNormEqualLocus_def (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    toricProjNormEqualLocus Φ Z₁ Z₂ = {D ∈ ampleCone Φ | ‖orthProj (toricStateSubspace Φ Z₁)
      (picardRieszDual Φ D)‖ = ‖orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)‖} := by
  delta toricProjNormEqualLocus; rfl
@[simp, grind =] theorem mem_toricProjNormEqualLocus_iff {Φ : Fan i} {Z₁ Z₂ : Finset Φ.Ray}
    {D : PicardReal Φ} : D ∈ toricProjNormEqualLocus Φ Z₁ Z₂ ↔ D ∈ ampleCone Φ ∧
      ‖orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D)‖ =
        ‖orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)‖ := by
  delta toricProjNormEqualLocus; rfl
theorem toricProjNormEqualLocus_subset_ampleCone (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    toricProjNormEqualLocus Φ Z₁ Z₂ ⊆ ampleCone Φ := fun _ hD ↦ hD.1

/-- Positive scalar invariance of `ampleCone Φ`. -/
theorem ampleCone_smul_mem {Φ : Fan i} {c : ℝ} (hc : 0 < c) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) : c • D ∈ ampleCone Φ := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  let h : PicardReal Φ ≃ₜ PicardReal Φ := Homeomorph.smulOfNeZero c hc.ne'
  have himg : h '' (nefCone Φ : Set (PicardReal Φ)) = (nefCone Φ : Set (PicardReal Φ)) :=
    Set.ext fun x ↦ ⟨fun ⟨_, hy, e⟩ ↦ e ▸ (nefCone Φ).smul_mem hc.le hy, fun hx ↦
      ⟨c⁻¹ • x, (nefCone Φ).smul_mem (inv_pos.mpr hc).le hx, by simp [h, hc.ne']⟩⟩
  rw [ampleCone_def] at hD; rw [ampleCone_def, ← himg, ← h.image_interior]; exact ⟨D, hD, rfl⟩
theorem toricProjEqualLocus_smul_of_pos (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) {c : ℝ} (hc : 0 < c)
    {D : PicardReal Φ} (hD : D ∈ toricProjEqualLocus Φ Z₁ Z₂) :
    c • D ∈ toricProjEqualLocus Φ Z₁ Z₂ :=
  ⟨ampleCone_smul_mem hc hD.1, by simp only [map_smul, hD.2]⟩
theorem toricProjNormEqualLocus_smul_of_pos (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) {c : ℝ}
    (hc : 0 < c) {D : PicardReal Φ} (hD : D ∈ toricProjNormEqualLocus Φ Z₁ Z₂) :
    c • D ∈ toricProjNormEqualLocus Φ Z₁ Z₂ :=
  ⟨ampleCone_smul_mem hc hD.1, by simp only [map_smul, norm_smul, hD.2]⟩
theorem unstableStateFinset_mono {Φ : Fan i} {S₁ S₂ : Finset Φ.Ray} (h : S₁ ⊆ S₂)
    (h₂ : S₂ ∈ unstableStateFinset Φ) : S₁ ∈ unstableStateFinset Φ := by
  rw [mem_unstableStateFinset_iff] at h₂ ⊢
  obtain ⟨C, hC, hd⟩ := h₂; exact ⟨C, hC, Finset.disjoint_of_subset_left h hd⟩
theorem toricStateSubspace_antitone {Φ : Fan i} {S₁ S₂ : Finset Φ.Ray} (h : S₁ ⊆ S₂) :
    toricStateSubspace Φ S₂ ≤ toricStateSubspace Φ S₁ := fun _ hv ↦
  mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ mem_toricStateSubspace_iff.mp hv ρ (h hρ)
theorem toricStateSubspace_union (Φ : Fan i) (S₁ S₂ : Finset Φ.Ray) :
    toricStateSubspace Φ (S₁ ∪ S₂) = toricStateSubspace Φ S₁ ⊓ toricStateSubspace Φ S₂ := by
  ext v; simp only [mem_toricStateSubspace_iff, Submodule.mem_inf, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun ρ hρ ↦ h ρ (.inl hρ), fun ρ hρ ↦ h ρ (.inr hρ)⟩,
    fun ⟨h₁, h₂⟩ ρ hρ ↦ hρ.elim (h₁ ρ) (h₂ ρ)⟩

/-- Coordinate projection `v ↦ v_ρ` on `OneParamEuclidean Φ`. -/
def oneParamCoordLinear (Φ : Fan i) (ρ : Φ.Ray) : OneParamEuclidean Φ →ₗ[ℝ] ℝ where
  toFun v := v.1.ofLp ρ; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem oneParamCoordLinear_apply (Φ : Fan i) (ρ : Φ.Ray)
    (v : OneParamEuclidean Φ) : oneParamCoordLinear Φ ρ v = v.1.ofLp ρ := by
  delta oneParamCoordLinear; rfl
theorem toricStateSubspace_insert (Φ : Fan i) (ρ : Φ.Ray) (Z : Finset Φ.Ray) :
    toricStateSubspace Φ (insert ρ Z) =
      toricStateSubspace Φ Z ⊓ LinearMap.ker (oneParamCoordLinear Φ ρ) := by
  ext v; simp only [mem_toricStateSubspace_iff, Finset.mem_insert, Submodule.mem_inf,
    LinearMap.mem_ker, oneParamCoordLinear_apply]
  exact ⟨fun h ↦ ⟨fun ν hν ↦ h ν (.inr hν), h ρ (.inl rfl)⟩,
    fun ⟨hZ, hρ⟩ ν hν ↦ hν.elim (fun h ↦ h ▸ hρ) (hZ ν)⟩
theorem finrank_toricStateSubspace_insert_le (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray) :
    Module.finrank ℝ (toricStateSubspace Φ Z) ≤
      Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 := by
  let f := (oneParamCoordLinear Φ ρ).comp (toricStateSubspace Φ Z).subtype
  have hker : LinearMap.ker f = (toricStateSubspace Φ (insert ρ Z)).comap
      (toricStateSubspace Φ Z).subtype := by ext ⟨v, hv⟩; simp [f, toricStateSubspace_insert]
  have hle := toricStateSubspace_antitone (Finset.subset_insert ρ Z)
  have hfin : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ
      (toricStateSubspace Φ (insert ρ Z)) := by
    rw [← Submodule.finrank_map_subtype_eq _ (LinearMap.ker f), hker,
      Submodule.map_comap_eq_of_le (by simpa using hle)]
  linarith [LinearMap.finrank_range_add_finrank_ker f,
    show Module.finrank ℝ (LinearMap.range f) ≤ 1 by
      simpa using Submodule.finrank_le (LinearMap.range f)]
theorem finrank_toricStateSubspace_insert_add_one_iff (Φ : Fan i) (Z : Finset Φ.Ray)
    (ρ : Φ.Ray) : Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
      Module.finrank ℝ (toricStateSubspace Φ Z) ↔
      toricStateSubspace Φ (insert ρ Z) < toricStateSubspace Φ Z := by
  have hle := toricStateSubspace_antitone (Finset.subset_insert ρ Z)
  have hbd := finrank_toricStateSubspace_insert_le Φ Z ρ
  exact ⟨fun h ↦ lt_of_le_of_ne hle fun heq ↦ by rw [heq] at h; omega,
    fun hlt ↦ by have := Submodule.finrank_lt_finrank_of_lt hlt; omega⟩

/-- Expansion of `r ⊗ₜ Φ.toToricClassGroup Dweil` in ray-divisor generators. -/
theorem toToricClassGroup_tmul_eq (Φ : Fan i) (r : ℝ) (Dweil : Φ.Ray →₀ ℤ) :
    r ⊗ₜ[ℤ] Φ.toToricClassGroup Dweil =
      ∑ ν : Φ.Ray, (r * (Dweil ν : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) := by
  let _ := Fintype.ofFinite Φ.Ray
  conv_lhs =>
    rw [show Dweil = ∑ ν : Φ.Ray, Dweil ν • Φ.primeDivisor ν by ext ν; simp [Fan.primeDivisor_def]]
  rw [map_sum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_zsmul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul',
      smul_eq_mul, mul_comm _ r, Fan.coxRayWeight_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]

/-- Expansion of `picardRealFunctional Φ D w` in maximal-cone wall functionals. -/
theorem picardRealFunctional_eq_sum_wallFunctionalReal (Φ : Fan i) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (D : PicardReal Φ)
    (w : OneParamEuclidean Φ) :
    picardRealFunctional Φ D w = ∑ ν : Φ.Ray, wallFunctionalReal Φ hσ hspan ν D * w.1.ofLp ν := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  induction D using TensorProduct.inductionOn with
  | tmul r Dp =>
    rw [show r ⊗ₜ[ℤ] Dp = r • picardToReal Φ Dp by
      simp [picardToReal_apply, TensorProduct.smul_tmul']]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; congr 1
    obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective Dp
    let m := coneCharacterHom Φ hσ hspan ψ
    let Dweil := Φ.divisorOfSupportFunction ψ + Φ.principalDivisorHom m
    have hcl : picardToClassReal Φ (picardToReal Φ (Φ.toToricPicardGroup ψ)) =
        ∑ ν : Φ.Ray, (Dweil ν : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) := by
      rw [picardToReal_apply, picardToClassReal_tmul,
        show Φ.picardToClassGroupHom (Φ.toToricPicardGroup ψ) = Φ.toToricClassGroup Dweil by
          simp [Dweil, map_add, Φ.toToricClassGroup_principalDivisorHom],
        toToricClassGroup_tmul_eq]; simp only [one_mul]
    rw [picardRealFunctional_apply, hcl, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, classRealFunctional_coxRayWeight_apply,
      wallFunctionalReal_picardToReal, wallFunctionalInt_toToricPicardGroup, smul_eq_mul]
    congr 1; simp [Dweil, m, Φ.principalDivisorHom_apply, add_comm]
  | add _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul, Finset.sum_add_distrib]

private theorem exists_maximal_cone_covering_compl {Φ : Fan i} {S : Finset Φ.Ray}
    (hS : S ∉ unstableStateFinset Φ) :
    ∃ σ, Maximal (· ∈ Φ.cones) σ ∧ ∀ ν : Φ.Ray, ¬ ν.toCone.1 ≤ σ → ν ∈ S := by
  obtain ⟨τ, hτ⟩ := not_not.mp ((mem_unstableStateFinset_iff_not_exists_cone).not.mp hS)
  obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal τ.2
  exact ⟨σ, hσmax, fun ν hν ↦ hτ ν fun hle ↦ hν ((Subtype.coe_le_coe.mpr hle).trans hτσ)⟩
private theorem orthProj_eq_zero_of_eq_zero_off_cone {Φ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (D : PicardReal Φ)
    {Z : Finset Φ.Ray} (hcov : ∀ ν : Φ.Ray, ¬ ν.toCone.1 ≤ σ → ν ∈ Z) :
    orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = 0 := by
  let w := orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)
  have hpair : picardRealFunctional Φ D w = 0 := by
    rw [picardRealFunctional_eq_sum_wallFunctionalReal Φ hσ hspan D w]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_cases hν : ν.toCone.1 ≤ σ
    · rw [wallFunctionalReal_eq_zero_of_le Φ hσ hspan hν, LinearMap.zero_apply, zero_mul]
    · rw [mem_toricStateSubspace_iff.mp (orthProj_mem _ _) ν (hcov ν hν), mul_zero]
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (inner_orthProj_self_right _ _).symm.trans ((inner_picardRieszDual_left Φ D w).trans hpair)
/-- For `S ∉ unstableStateFinset Φ`, `orthProj (toricStateSubspace Φ S) χ_D^* = 0` identically. -/
theorem orthProj_toricStateSubspace_eq_zero_of_notMem_unstableStateFinset {Φ : Fan i}
    (hΦ : Φ.IsComplete) {S : Finset Φ.Ray} (hS : S ∉ unstableStateFinset Φ) (D : PicardReal Φ) :
    orthProj (toricStateSubspace Φ S) (picardRieszDual Φ D) = 0 :=
  have ⟨_, hσmax, hcov⟩ := exists_maximal_cone_covering_compl hS
  orthProj_eq_zero_of_eq_zero_off_cone hσmax.prop
    (isComplete_span_eq_top_of_maximal hΦ hσmax) D hcov

/-- On a projective fan, nonempty `toricProjEqualLocus Φ Z (insert ρ Z)` with
`W_{insert ρ Z} < W_Z` preserves `unstableStateFinset Φ`. -/
theorem mem_unstableStateFinset_insert_of_toricProjEqualLocus_nonempty {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {Z : Finset Φ.Ray} (hZ : Z ∈ unstableStateFinset Φ)
    {ρ : Φ.Ray} (hlt : toricStateSubspace Φ (insert ρ Z) < toricStateSubspace Φ Z)
    (hne : (toricProjEqualLocus Φ Z (insert ρ Z)).Nonempty) :
    insert ρ Z ∈ unstableStateFinset Φ := by
  by_contra hnot; obtain ⟨σ, hσmax, hσ_cov⟩ := exists_maximal_cone_covering_compl hnot
  let hspan := isComplete_span_eq_top_of_maximal hproj.isComplete hσmax
  have hρ_not : ¬ ρ.toCone.1 ≤ σ := fun hρle ↦ (mem_unstableStateFinset_iff_not_exists_cone.mp hZ)
    ⟨⟨σ, hσmax.prop⟩, fun ν hν ↦ (Finset.mem_insert.mp (hσ_cov ν hν)).resolve_left fun h ↦
      hν (h ▸ hρle)⟩
  obtain ⟨D, hD_amp, hD_eq⟩ := hne; obtain ⟨u₀, hu₀Z, hu₀_not⟩ := IsConcreteLE.exists_of_lt hlt
  have hw0 := hD_eq.trans (orthProj_eq_zero_of_eq_zero_off_cone hσmax.prop hspan D hσ_cov)
  have hu₀_ρ : u₀.1.ofLp ρ ≠ 0 := fun h0 ↦ hu₀_not <| mem_toricStateSubspace_iff.mpr fun ν hν ↦
    (Finset.mem_insert.mp hν).elim (fun h ↦ h ▸ h0) (mem_toricStateSubspace_iff.mp hu₀Z ν)
  have hu₀_pair0 : picardRealFunctional Φ D u₀ = 0 := by
    rw [← inner_picardRieszDual_right, ← orthProj_eq_self_iff.mpr hu₀Z, inner_orthProj_left, hw0,
      inner_zero_right]
  have hu₀_pair_eq : picardRealFunctional Φ D u₀ =
      wallFunctionalReal Φ hσmax.prop hspan ρ D * u₀.1.ofLp ρ := by
    rw [picardRealFunctional_eq_sum_wallFunctionalReal Φ hσmax.prop hspan D u₀,
      Finset.sum_eq_single ρ _ (fun h ↦ (h (Finset.mem_univ ρ)).elim)]
    intro ν _ hνρ; by_cases hν : ν.toCone.1 ≤ σ
    · rw [wallFunctionalReal_eq_zero_of_le Φ hσmax.prop hspan hν, LinearMap.zero_apply, zero_mul]
    · rw [mem_toricStateSubspace_iff.mp hu₀Z ν
        ((Finset.mem_insert.mp (hσ_cov ν hν)).resolve_left hνρ), mul_zero]
  exact hu₀_ρ ((mul_eq_zero.mp (hu₀_pair_eq.symm.trans hu₀_pair0)).resolve_left
    ((mem_ampleCone_iff_forall_wallFunctionalReal hproj D).mp hD_amp σ hσmax ρ hρ_not).ne')

/-- **Def. 5.8 (`\label{walls_def}`) — type-one wall**: nonempty proper `toricProjEqualLocus`
with `Z, {ρ} ∈ unstableStateFinset Φ` and `codim_{W_Z} W_{insert ρ Z} = 1`. -/
def IsTypeOneWall (Φ : Fan i) (H : Set (PicardReal Φ)) : Prop :=
  H.Nonempty ∧ H ⊂ ampleCone Φ ∧ ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
    Z ∈ unstableStateFinset Φ ∧ ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ ∧
    Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
      Module.finrank ℝ (toricStateSubspace Φ Z) ∧ H = toricProjEqualLocus Φ Z (insert ρ Z)
theorem isTypeOneWall_def (Φ : Fan i) (H : Set (PicardReal Φ)) :
    IsTypeOneWall Φ H = (H.Nonempty ∧ H ⊂ ampleCone Φ ∧ ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
      Z ∈ unstableStateFinset Φ ∧ ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ ∧
      Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
        Module.finrank ℝ (toricStateSubspace Φ Z) ∧ H = toricProjEqualLocus Φ Z (insert ρ Z)) := by
  delta IsTypeOneWall; rfl
theorem IsTypeOneWall.insert_mem_unstableStateFinset {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {Z : Finset Φ.Ray} {ρ : Φ.Ray} (hZ : Z ∈ unstableStateFinset Φ)
    (hcod : Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
      Module.finrank ℝ (toricStateSubspace Φ Z))
    (hne : (toricProjEqualLocus Φ Z (insert ρ Z)).Nonempty) :
    insert ρ Z ∈ unstableStateFinset Φ :=
  mem_unstableStateFinset_insert_of_toricProjEqualLocus_nonempty hproj hZ
    ((finrank_toricStateSubspace_insert_add_one_iff Φ Z ρ).mp hcod) hne
/-- **Def. 5.8 (`\label{walls_def}`) — type-two wall**: nonempty proper `toricProjNormEqualLocus`
with `Z₁, Z₂ ∈ unstableStateFinset Φ` and incomparable subspaces `W_{Z₁}, W_{Z₂}`. -/
def IsTypeTwoWall (Φ : Fan i) (H : Set (PicardReal Φ)) : Prop :=
  H.Nonempty ∧ H ⊂ ampleCone Φ ∧ ∃ (Z₁ Z₂ : Finset Φ.Ray),
    Z₁ ∈ unstableStateFinset Φ ∧ Z₂ ∈ unstableStateFinset Φ ∧
    ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∧
    ¬ toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁ ∧ H = toricProjNormEqualLocus Φ Z₁ Z₂
theorem isTypeTwoWall_def (Φ : Fan i) (H : Set (PicardReal Φ)) :
    IsTypeTwoWall Φ H = (H.Nonempty ∧ H ⊂ ampleCone Φ ∧ ∃ (Z₁ Z₂ : Finset Φ.Ray),
      Z₁ ∈ unstableStateFinset Φ ∧ Z₂ ∈ unstableStateFinset Φ ∧
      ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∧
      ¬ toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁ ∧
      H = toricProjNormEqualLocus Φ Z₁ Z₂) := by delta IsTypeTwoWall; rfl
/-- A wall in `ampleCone Φ` is either a type-one wall or a type-two wall (`\label{walls_def}`). -/
def IsWall (Φ : Fan i) (H : Set (PicardReal Φ)) : Prop := IsTypeOneWall Φ H ∨ IsTypeTwoWall Φ H
theorem isWall_def (Φ : Fan i) (H : Set (PicardReal Φ)) :
    IsWall Φ H = (IsTypeOneWall Φ H ∨ IsTypeTwoWall Φ H) := by delta IsWall; rfl
theorem IsWall.subset_ampleCone {Φ : Fan i} {H : Set (PicardReal Φ)} (h : IsWall Φ H) :
    H ⊆ ampleCone Φ := h.elim (fun h₁ ↦ h₁.2.1.subset) (fun h₂ ↦ h₂.2.1.subset)
theorem toricProjEqualLocus_eq_ampleCone_of_subspace_eq (Φ : Fan i) {Z₁ Z₂ : Finset Φ.Ray}
    (h : toricStateSubspace Φ Z₁ = toricStateSubspace Φ Z₂) :
    toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ := by ext D; simp [mem_toricProjEqualLocus_iff, h]

/-- **Rem. 5.9 (`\label{remark_on_walls}`)**, type-two reduction for comparable subspaces. -/
theorem toricProjNormEqualLocus_eq_toricProjEqualLocus_of_le (Φ : Fan i) {Z₁ Z₂ : Finset Φ.Ray}
    (h : toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∨
      toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁) :
    toricProjNormEqualLocus Φ Z₁ Z₂ = toricProjEqualLocus Φ Z₁ Z₂ := by
  have aux {W₁ W₂ : Submodule ℝ (OneParamEuclidean Φ)} (hle : W₁ ≤ W₂) (v : OneParamEuclidean Φ) :
      ‖orthProj W₁ v‖ = ‖orthProj W₂ v‖ ↔ orthProj W₁ v = orthProj W₂ v := by
    refine ⟨fun hnorm ↦ ?_, fun heq ↦ by rw [heq]⟩
    have horth : ⟪orthProj W₁ v, orthProj W₂ v - orthProj W₁ v⟫ = 0 := by
      have h0 := inner_sub_orthProj_eq_zero W₁ (orthProj W₂ v) (orthProj_mem W₁ v)
      rwa [orthProj_of_le hle, real_inner_comm] at h0
    have hsq := norm_add_sq_eq_of_inner_eq_zero horth; rw [add_sub_cancel] at hsq
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [congrArg (· ^ 2) hnorm])))).symm
  ext D; simp only [mem_toricProjNormEqualLocus_iff, mem_toricProjEqualLocus_iff]
  exact and_congr_right fun _ ↦
    h.elim (fun h₁₂ ↦ aux h₁₂ _) fun h₂₁ ↦ by rw [eq_comm, aux h₂₁ _, eq_comm]

/-- **Rem. 5.9 (`\label{remark_on_walls}`)**: codim-1 necessity and comparable type-two
reduction. -/
theorem remark_on_walls {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    (∀ {Z : Finset Φ.Ray} {ρ : Φ.Ray},
      Z ∈ unstableStateFinset Φ → ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ →
      (toricProjEqualLocus Φ Z (insert ρ Z)).Nonempty →
      toricProjEqualLocus Φ Z (insert ρ Z) ≠ ampleCone Φ →
      Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
        Module.finrank ℝ (toricStateSubspace Φ Z) ∧ insert ρ Z ∈ unstableStateFinset Φ ∧
      IsTypeOneWall Φ (toricProjEqualLocus Φ Z (insert ρ Z))) ∧
    (∀ {Z₁ Z₂ : Finset Φ.Ray}, (toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∨
        toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁) →
      toricProjNormEqualLocus Φ Z₁ Z₂ = toricProjEqualLocus Φ Z₁ Z₂) := by
  refine ⟨fun {Z ρ} hZ hρ hne hne_amp ↦ ?_, fun hle ↦
    toricProjNormEqualLocus_eq_toricProjEqualLocus_of_le Φ hle⟩
  have hlt : toricStateSubspace Φ (insert ρ Z) < toricStateSubspace Φ Z :=
    lt_of_le_of_ne (toricStateSubspace_antitone (Finset.subset_insert ρ Z)) fun heq ↦
      hne_amp (toricProjEqualLocus_eq_ampleCone_of_subspace_eq Φ heq.symm)
  have hcod := (finrank_toricStateSubspace_insert_add_one_iff Φ Z ρ).mpr hlt
  exact ⟨hcod, mem_unstableStateFinset_insert_of_toricProjEqualLocus_nonempty hproj hZ hlt hne, hne,
    ssubset_iff_subset_ne.mpr ⟨toricProjEqualLocus_subset_ampleCone Φ Z (insert ρ Z), hne_amp⟩,
    Z, ρ, hZ, hρ, hcod, rfl⟩
end WallDefinitions

/-! ### 2. Capture of Critical Points (Prop. 5.10) -/
section CriticalPointsCapture
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem orthProj_toricStateSubspace_eq_iff_mem {Φ : Fan i} (v : OneParamEuclidean Φ)
    {A B : Finset Φ.Ray} (hAB : toricStateSubspace Φ B ≤ toricStateSubspace Φ A) :
    orthProj (toricStateSubspace Φ A) v = orthProj (toricStateSubspace Φ B) v ↔
      orthProj (toricStateSubspace Φ A) v ∈ toricStateSubspace Φ B :=
  ⟨fun h ↦ h ▸ orthProj_mem _ _,
    fun h ↦ (orthProj_eq_self_iff.mpr h).symm.trans (orthProj_of_le hAB v)⟩

/-- Exact decomposition of `toricProjEqualLocus Φ Z₁ Z₂` into single-ray projection equalities. -/
theorem toricProjEqualLocus_eq_biInter_insert (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∩
      (⋂ l ∈ Z₂, toricProjEqualLocus Φ Z₁ (insert l Z₁)) ∩
      (⋂ r ∈ Z₁, toricProjEqualLocus Φ Z₂ (insert r Z₂)) := by
  have hsub {A B : Finset Φ.Ray} (h : A ⊆ B) := toricStateSubspace_antitone h
  have hmem_union (v : OneParamEuclidean Φ) (S T : Finset Φ.Ray) :
      orthProj (toricStateSubspace Φ S) v = orthProj (toricStateSubspace Φ (S ∪ T)) v ↔
        ∀ l ∈ T, orthProj (toricStateSubspace Φ S) v =
          orthProj (toricStateSubspace Φ (insert l S)) v := by
    rw [orthProj_toricStateSubspace_eq_iff_mem v (hsub Finset.subset_union_left)]
    refine ⟨fun h l hl ↦ (orthProj_toricStateSubspace_eq_iff_mem v
        (hsub (Finset.subset_insert l S))).mpr (hsub
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right S hl, Finset.subset_union_left⟩) h),
      fun h ↦ mem_toricStateSubspace_iff.mpr fun ν hν ↦ (Finset.mem_union.mp hν).elim
        (mem_toricStateSubspace_iff.mp (orthProj_mem _ _) ν) fun hT ↦
        mem_toricStateSubspace_iff.mp ((orthProj_toricStateSubspace_eq_iff_mem v
          (hsub (Finset.subset_insert ν S))).mp (h ν hT)) ν (Finset.mem_insert_self ν S)⟩
  ext D; simp only [mem_toricProjEqualLocus_iff, Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun ⟨hD, heq⟩ ↦ ?_, fun ⟨⟨hD, h₁⟩, h₂⟩ ↦ ⟨hD, ?_⟩⟩
  · have hu (A B : Finset Φ.Ray) (he : orthProj (toricStateSubspace Φ A) (picardRieszDual Φ D) =
        orthProj (toricStateSubspace Φ B) (picardRieszDual Φ D)) :
        orthProj (toricStateSubspace Φ A) (picardRieszDual Φ D) =
          orthProj (toricStateSubspace Φ (A ∪ B)) (picardRieszDual Φ D) := by
      rw [orthProj_toricStateSubspace_eq_iff_mem _ (hsub Finset.subset_union_left),
        toricStateSubspace_union]; exact ⟨orthProj_mem _ _, he ▸ orthProj_mem _ _⟩
    exact ⟨⟨hD, fun l hl ↦ ⟨hD, (hmem_union _ Z₁ Z₂).mp (hu Z₁ Z₂ heq) l hl⟩⟩,
      fun r hr ↦ ⟨hD, (hmem_union _ Z₂ Z₁).mp (hu Z₂ Z₁ heq.symm) r hr⟩⟩
  · have hu₁ := (hmem_union (picardRieszDual Φ D) Z₁ Z₂).mpr fun l hl ↦ (h₁ l hl).2
    have hu₂ := (hmem_union (picardRieszDual Φ D) Z₂ Z₁).mpr fun r hr ↦ (h₂ r hr).2
    rw [Finset.union_comm] at hu₂; exact hu₁.trans hu₂.symm

/-- **Prop. 5.10 (`\label{walls_contain_all_critical_points}`)**, part 1 (projection equality). -/
theorem toricProjEqualLocus_eq_ampleCone_or_iInter_typeOne {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {Z₁ Z₂ : Finset Φ.Ray}
    (hZ₁ : Z₁ ∈ unstableStateFinset Φ) (hZ₂ : Z₂ ∈ unstableStateFinset Φ)
    (hne : (toricProjEqualLocus Φ Z₁ Z₂).Nonempty) :
    toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∨ ∃ ℱ : Finset (Set (PicardReal Φ)),
      ℱ.Nonempty ∧ (∀ H ∈ ℱ, IsTypeOneWall Φ H) ∧ toricProjEqualLocus Φ Z₁ Z₂ = ⋂ H ∈ ℱ, H := by
  classical
  by_cases hamp : toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ; · exact Or.inl hamp
  right
  let fL := fun l ↦ toricProjEqualLocus Φ Z₁ (insert l Z₁)
  let fR := fun r ↦ toricProjEqualLocus Φ Z₂ (insert r Z₂)
  let ℱ := (Z₂.image fL ∪ Z₁.image fR).filter (· ≠ ampleCone Φ)
  have hmemℱ (H : Set (PicardReal Φ)) :
      H ∈ ℱ ↔ ((∃ l ∈ Z₂, fL l = H) ∨ (∃ r ∈ Z₁, fR r = H)) ∧ H ≠ ampleCone Φ := by
    simp [ℱ, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  have hamp_inter : toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∩ ⋂ H ∈ ℱ, H := by
    rw [toricProjEqualLocus_eq_biInter_insert]; ext D
    simp only [Set.mem_inter_iff, Set.mem_iInter, hmemℱ]
    refine ⟨fun ⟨⟨hD, h₁⟩, h₂⟩ ↦ ⟨hD, fun H ⟨hs, _⟩ ↦
        hs.elim (fun ⟨l, hl, e⟩ ↦ e ▸ h₁ l hl) (fun ⟨r, hr, e⟩ ↦ e ▸ h₂ r hr)⟩,
      fun ⟨hD, hℱ⟩ ↦ ⟨⟨hD, fun l hl ↦ if e : fL l = ampleCone Φ then show D ∈ fL l from e ▸ hD
        else hℱ _ ⟨.inl ⟨l, hl, rfl⟩, e⟩⟩, fun r hr ↦ if e : fR r = ampleCone Φ then
          show D ∈ fR r from e ▸ hD else hℱ _ ⟨.inr ⟨r, hr, rfl⟩, e⟩⟩⟩
  have hℱ_ne : ℱ.Nonempty := by_contra fun hemp ↦
    hamp (by rw [hamp_inter, Finset.not_nonempty_iff_eq_empty.mp hemp]; simp)
  have hsub_inter : toricProjEqualLocus Φ Z₁ Z₂ = ⋂ H ∈ ℱ, H := by
    obtain ⟨H₀, hH₀⟩ := hℱ_ne; rw [hamp_inter]
    have hH₀_sub : H₀ ⊆ ampleCone Φ := by
      rcases ((hmemℱ H₀).mp hH₀).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact toricProjEqualLocus_subset_ampleCone _ _ _
    exact Set.inter_eq_right.mpr fun _ hx ↦ hH₀_sub (Set.mem_iInter₂.mp hx H₀ hH₀)
  refine ⟨ℱ, hℱ_ne, fun H hH ↦ ?_, hsub_inter⟩
  have hH_ne : H.Nonempty := hne.mono fun _ hx ↦ Set.mem_iInter₂.mp (hsub_inter ▸ hx) H hH
  rcases (hmemℱ H).mp hH with ⟨⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩, hne_amp⟩
  · exact ((remark_on_walls hproj).1 hZ₁
      (unstableStateFinset_mono (Finset.singleton_subset_iff.mpr hl) hZ₂) hH_ne hne_amp).2.2
  · exact ((remark_on_walls hproj).1 hZ₂
      (unstableStateFinset_mono (Finset.singleton_subset_iff.mpr hr) hZ₁) hH_ne hne_amp).2.2

/-- **Prop. 5.10 (`\label{walls_contain_all_critical_points}`)**, part 2 (norm equality). -/
theorem toricProjNormEqualLocus_eq_ampleCone_or_typeOne_or_typeTwo {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {Z₁ Z₂ : Finset Φ.Ray}
    (hZ₁ : Z₁ ∈ unstableStateFinset Φ) (hZ₂ : Z₂ ∈ unstableStateFinset Φ)
    (hne : (toricProjNormEqualLocus Φ Z₁ Z₂).Nonempty) :
    toricProjNormEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∨
      (∃ ℱ : Finset (Set (PicardReal Φ)), ℱ.Nonempty ∧ (∀ H ∈ ℱ, IsTypeOneWall Φ H) ∧
        toricProjNormEqualLocus Φ Z₁ Z₂ = ⋂ H ∈ ℱ, H) ∨
      IsTypeTwoWall Φ (toricProjNormEqualLocus Φ Z₁ Z₂) := by
  by_cases hamp : toricProjNormEqualLocus Φ Z₁ Z₂ = ampleCone Φ; · exact Or.inl hamp
  by_cases hcomp : toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∨
      toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁
  · rw [toricProjNormEqualLocus_eq_toricProjEqualLocus_of_le Φ hcomp] at hne hamp ⊢
    exact (toricProjEqualLocus_eq_ampleCone_or_iInter_typeOne hproj hZ₁ hZ₂ hne).elim
      (fun h ↦ absurd h hamp) fun ⟨ℱ, hℱne, hℱw, hℱeq⟩ ↦ Or.inr (Or.inl ⟨ℱ, hℱne, hℱw, hℱeq⟩)
  · push Not at hcomp; exact Or.inr (Or.inr ⟨hne, ssubset_iff_subset_ne.mpr
      ⟨toricProjNormEqualLocus_subset_ampleCone Φ Z₁ Z₂, hamp⟩,
      Z₁, Z₂, hZ₁, hZ₂, hcomp.1, hcomp.2, rfl⟩)

/-- **Prop. 5.10 (`\label{walls_contain_all_critical_points}`)**: critical-locus capture. -/
theorem walls_contain_all_critical_points {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {Z₁ Z₂ : Finset Φ.Ray} (hZ₁ : Z₁ ∈ unstableStateFinset Φ) (hZ₂ : Z₂ ∈ unstableStateFinset Φ) :
    ((toricProjEqualLocus Φ Z₁ Z₂).Nonempty → toricProjEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∨
      ∃ ℱ : Finset (Set (PicardReal Φ)), ℱ.Nonempty ∧ (∀ H ∈ ℱ, IsTypeOneWall Φ H) ∧
        toricProjEqualLocus Φ Z₁ Z₂ = ⋂ H ∈ ℱ, H) ∧
    ((toricProjNormEqualLocus Φ Z₁ Z₂).Nonempty →
      toricProjNormEqualLocus Φ Z₁ Z₂ = ampleCone Φ ∨
        (∃ ℱ : Finset (Set (PicardReal Φ)), ℱ.Nonempty ∧ (∀ H ∈ ℱ, IsTypeOneWall Φ H) ∧
          toricProjNormEqualLocus Φ Z₁ Z₂ = ⋂ H ∈ ℱ, H) ∨
        IsTypeTwoWall Φ (toricProjNormEqualLocus Φ Z₁ Z₂)) :=
  ⟨toricProjEqualLocus_eq_ampleCone_or_iInter_typeOne hproj hZ₁ hZ₂,
    toricProjNormEqualLocus_eq_ampleCone_or_typeOne_or_typeTwo hproj hZ₁ hZ₂⟩
end CriticalPointsCapture

/-! ### 3. Structure of Walls (Prop. 5.11(1)–(3) & eq. `\label{quadratic_form}`) -/
section WallStructure
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem eucl_inner_smul_left {Φ : Fan i} (c : ℝ) (u v : OneParamEuclidean Φ) :
    ⟪c • u, v⟫ = c * ⟪u, v⟫ := real_inner_smul_left u v c
private theorem eucl_inner_smul_right {Φ : Fan i} (c : ℝ) (u v : OneParamEuclidean Φ) :
    ⟪u, c • v⟫ = c * ⟪u, v⟫ := real_inner_smul_right u v c

/-- The defining linear functional `ν_ρ(D) = ⟨χ_{D_ρ}, Proj_{W_Z} χ_D^*⟩` for a type-one wall. -/
noncomputable def wallTypeOneFunctional (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray) :
    PicardReal Φ →ₗ[ℝ] ℝ :=
  (oneParamCoordLinear Φ ρ).comp
    ((orthProj (toricStateSubspace Φ Z)).toLinearMap.comp (picardRieszDual Φ))
@[simp, grind =] theorem wallTypeOneFunctional_apply (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray)
    (D : PicardReal Φ) : wallTypeOneFunctional Φ Z ρ D =
      (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)).1.ofLp ρ := by
  delta wallTypeOneFunctional; rfl
theorem toricProjEqualLocus_insert_eq_ker_inter_ampleCone (Φ : Fan i) (Z : Finset Φ.Ray)
    (ρ : Φ.Ray) : toricProjEqualLocus Φ Z (insert ρ Z) =
      (LinearMap.ker (wallTypeOneFunctional Φ Z ρ) : Set (PicardReal Φ)) ∩ ampleCone Φ := by
  have hle := toricStateSubspace_antitone (Finset.subset_insert ρ Z)
  ext D; simp only [mem_toricProjEqualLocus_iff, Set.mem_inter_iff, SetLike.mem_coe,
    LinearMap.mem_ker, wallTypeOneFunctional_apply]; rw [and_comm (a := D ∈ ampleCone Φ)]
  refine and_congr_left fun _ ↦ ?_
  rw [orthProj_toricStateSubspace_eq_iff_mem _ hle, mem_toricStateSubspace_iff]
  exact ⟨fun h ↦ h ρ (Finset.mem_insert_self ρ Z), fun h ν hν ↦ (Finset.mem_insert.mp hν).elim
    (fun e ↦ e ▸ h) (mem_toricStateSubspace_iff.mp (orthProj_mem _ _) ν)⟩
theorem wallTypeOneFunctional_ne_zero_of_ssubset {Φ : Fan i} {Z : Finset Φ.Ray} {ρ : Φ.Ray}
    (hne : toricProjEqualLocus Φ Z (insert ρ Z) ≠ ampleCone Φ) :
    wallTypeOneFunctional Φ Z ρ ≠ 0 := fun h0 ↦ hne <| by
  rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone, h0, LinearMap.ker_zero,
    Submodule.top_coe, Set.univ_inter]
theorem isOpen_ampleCone (Φ : Fan i) : IsOpen (ampleCone Φ) := by
  rw [ampleCone_def]; exact isOpen_interior
theorem continuous_wallTypeOneFunctional (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray) :
    Continuous (wallTypeOneFunctional Φ Z ρ) :=
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  IsModuleTopology.continuous_of_linearMap (wallTypeOneFunctional Φ Z ρ)

/-- Homeomorphism `PicardReal Φ ≃ₜ (Fin d → ℝ)` induced by a linear coordinate equivalence. -/
noncomputable def picardRealHomeomorph (Φ : Fan i) {d : ℕ}
    (e : PicardReal Φ ≃ₗ[ℝ] (Fin d → ℝ)) : PicardReal Φ ≃ₜ (Fin d → ℝ) :=
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  { toEquiv := e.toEquiv,
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
@[simp, grind =] theorem picardRealHomeomorph_apply (Φ : Fan i) {d : ℕ}
    (e : PicardReal Φ ≃ₗ[ℝ] (Fin d → ℝ)) (D : PicardReal Φ) :
    picardRealHomeomorph Φ e D = e D := by delta picardRealHomeomorph; rfl
@[simp, grind =] theorem picardRealHomeomorph_symm_apply (Φ : Fan i) {d : ℕ}
    (e : PicardReal Φ ≃ₗ[ℝ] (Fin d → ℝ)) (x : Fin d → ℝ) :
    (picardRealHomeomorph Φ e).symm x = e.symm x := by delta picardRealHomeomorph; rfl

/-- `S ∩ U` is a smooth embedded codimension-1 submanifold of `PicardReal Φ` under charts. -/
def IsEmbeddedCodimOneSubmanifold (Φ : Fan i) (U : TopologicalSpace.Opens (PicardReal Φ))
    (S : Set (PicardReal Φ)) : Prop :=
  ∀ e : PicardReal Φ ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ),
    let _ := (picardRealHomeomorph Φ e).pullbackChartedSpace
      (H := Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ)
    ∃ a : ChartedSpace (Fin (Module.finrank ℝ (PicardReal Φ) - 1) → ℝ) {D : U // D.1 ∈ S},
      let _ := a
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (PicardReal Φ) - 1) → ℝ) ⊤ {D : U // D.1 ∈ S} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ (PicardReal Φ) - 1) → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ) ⊤
        (fun D : {D : U // D.1 ∈ S} ↦ (D.1 : PicardReal Φ))
theorem isEmbeddedCodimOneSubmanifold_congr {Φ : Fan i}
    {U : TopologicalSpace.Opens (PicardReal Φ)} {S₁ S₂ : Set (PicardReal Φ)}
    (h : ∀ D ∈ U, D ∈ S₁ ↔ D ∈ S₂) (h₁ : IsEmbeddedCodimOneSubmanifold Φ U S₁) :
    IsEmbeddedCodimOneSubmanifold Φ U S₂ := fun e ↦ by
  let _ := (picardRealHomeomorph Φ e).pullbackChartedSpace
    (H := Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ)
  obtain ⟨a, _, ha_emb⟩ := h₁ e
  let ψ : {D : U // D.1 ∈ S₂} ≃ₜ {D : U // D.1 ∈ S₁} :=
    { toFun := fun D ↦ ⟨D.1, (h D.1.1 D.1.2).mpr D.2⟩,
      invFun := fun D ↦ ⟨D.1, (h D.1.1 D.1.2).mp D.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ (PicardReal Φ) - 1) → ℝ)
  let _ := a
  let _ := ψ.pullbackChartedSpace (H := Fin (Module.finrank ℝ (PicardReal Φ) - 1) → ℝ)
  have _ := ψ.pullback_isManifold K ⊤; refine ⟨ψ.pullbackChartedSpace, inferInstance, ?_⟩
  rw [show (fun D : {D : U // D.1 ∈ S₂} ↦ (D.1 : PicardReal Φ)) =
      (fun D : {D : U // D.1 ∈ S₁} ↦ (D.1 : PicardReal Φ)) ∘ ψ.pullbackDiffeomorph K ⊤ from
    by ext D; rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]; rfl]
  exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph
    (ψ.pullbackDiffeomorph K ⊤).isLocalDiffeomorph
    (ψ.pullbackDiffeomorph K ⊤).toHomeomorph.isEmbedding ha_emb

/-- Regular zero sets on an open `U ⊆ PicardReal Φ` form smooth embedded hypersurfaces. -/
theorem regularZeroSet_submanifold_picardReal (Φ : Fan i)
    (U : TopologicalSpace.Opens (PicardReal Φ)) (f : PicardReal Φ → ℝ)
    (hf_diff : ∀ e : PicardReal Φ ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ),
      ContDiff ℝ ⊤ (f ∘ e.symm))
    (hf_reg : ∀ e : PicardReal Φ ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ),
      ∀ x ∈ U, f x = 0 → fderiv ℝ (f ∘ e.symm) (e x) ≠ 0) :
    IsEmbeddedCodimOneSubmanifold Φ U {x | f x = 0} := fun e ↦ by
  let d := Module.finrank ℝ (PicardReal Φ); let he := picardRealHomeomorph Φ e
  let _ := he.pullbackChartedSpace (H := Fin d → ℝ)
  have _ : IsManifold 𝓘(ℝ, Fin d → ℝ) ⊤ (PicardReal Φ) := he.pullback_isManifold _ ⊤
  let hdiff := he.pullbackDiffeomorph 𝓘(ℝ, Fin d → ℝ) ⊤
  let eU : TopologicalSpace.Opens (Fin d → ℝ) := ⟨he '' U, he.isOpenMap _ U.isOpen⟩
  let g : eU → ℝ := fun y ↦ (f ∘ e.symm) y.1
  have hg_diff : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ⊤ g :=
    (hf_diff e).contMDiff.comp contMDiff_subtype_val
  have hg_reg : TauCeti.IsRegularValue 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]; intro y hy; rw [TauCeti.isRegularPoint_iff]
    obtain ⟨x, hxU, hxe⟩ := y.2; have hxe' : e x = y.1 := by simpa [he] using hxe
    have hfd_ne : fderiv ℝ (f ∘ e.symm) y.1 ≠ 0 := by
      simpa [hxe'] using hf_reg e x hxU (by simpa [g, ← hxe', e.symm_apply_apply] using hy)
    obtain ⟨v, hv⟩ : ∃ v : Fin d → ℝ, fderiv ℝ (f ∘ e.symm) y.1 v ≠ 0 := by
      by_contra h0; push Not at h0; exact hfd_ne (ContinuousLinearMap.ext h0)
    obtain ⟨u, hu⟩ := ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin d → ℝ))
      (n := (⊤ : ℕ∞ω)) (U := eU) y).isInvertible_mfderiv (by simp)).surjective
      ((fderiv ℝ (f ∘ e.symm) y.1 v)⁻¹ • v)
    have hmf : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) g y = (fderiv ℝ (f ∘ e.symm) y.1).comp
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : eU → Fin d → ℝ) y) :=
      ((((hf_diff e).differentiable (by simp) y.1).hasFDerivAt.hasMFDerivAt).comp y
        ((contMDiff_subtype_val (n := ⊤) y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine fun r ↦ ?_
    let r' : ℝ := r
    refine ⟨r' • u, ?_⟩
    rw [map_smul, hmf]
    change r' • fderiv ℝ (f ∘ e.symm) y.1 (mfderiv _ _ _ _ _) = r'
    rw [hu, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hv, mul_one]
  have hdim_eq : Module.finrank ℝ (Fin d → ℝ) - Module.finrank ℝ ℝ = d - 1 := by simp
  let K := 𝓘(ℝ, Fin (d - 1) → ℝ)
  let _ := TauCeti.regularLevelChartedSpace (fun x _ ↦ (hg_diff x).of_le le_top) hg_reg hdim_eq
  have _ := TauCeti.isManifold_regularLevel (le_top : (1 : ℕ∞ω) ≤ ⊤) (fun x _ ↦ hg_diff x)
    hg_reg hdim_eq
  have hlev := TauCeti.isSmoothEmbedding_coe_regularLevel (le_top : (1 : ℕ∞ω) ≤ ⊤)
    (fun x _ ↦ hg_diff x) hg_reg hdim_eq
  let ψ : {x : U // x.1 ∈ {z | f z = 0}} ≃ₜ {y : eU // g y = 0} :=
    { toFun := fun x ↦ ⟨⟨he x.1.1, ⟨x.1.1, x.1.2, rfl⟩⟩, by simpa [g, he] using x.2⟩,
      invFun := fun y ↦ ⟨⟨he.symm y.1.1,
        by obtain ⟨_, hxU, hxe⟩ := y.1.2; rwa [← hxe, he.symm_apply_apply]⟩,
        by simpa [g, he] using y.2⟩,
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (he.symm_apply_apply x.1.1)),
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (he.apply_symm_apply y.1.1)),
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let _ := ψ.pullbackChartedSpace (H := Fin (d - 1) → ℝ); have _ := ψ.pullback_isManifold K ⊤
  refine ⟨ψ.pullbackChartedSpace, inferInstance, ?_⟩
  have hcomp_eU : Manifold.IsSmoothEmbedding K 𝓘(ℝ, Fin d → ℝ) ⊤
      (fun x : {x : U // x.1 ∈ {z | f z = 0}} ↦ (ψ x).1) := by
    rw [show (fun x : {x : U // x.1 ∈ {z | f z = 0}} ↦ (ψ x).1) = (Subtype.val :
        {y : eU // g y = 0} → eU) ∘ ψ.pullbackDiffeomorph K ⊤ from by
      ext x; rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]]
    exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph
      (ψ.pullbackDiffeomorph K ⊤).isLocalDiffeomorph
      (ψ.pullbackDiffeomorph K ⊤).toHomeomorph.isEmbedding hlev
  rw [show (fun x : {x : U // x.1 ∈ {z | f z = 0}} ↦ (x.1 : PicardReal Φ)) = hdiff.symm ∘
      (Subtype.val ∘ fun x : {x : U // x.1 ∈ {z | f z = 0}} ↦ (ψ x).1) from by
    ext x; rw [Function.comp_apply, Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph_symm]
    exact (he.symm_apply_apply x.1.1).symm]
  exact TauCeti.isSmoothEmbedding_isLocalDiffeomorphAt_comp
    (fun _ ↦ hdiff.symm.isLocalDiffeomorph _) (Set.subset_univ _)
    (hdiff.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
    ((TauCeti.isSmoothEmbedding_subtypeVal_comp_iff (U := eU)).mpr hcomp_eU)

private theorem exists_pos_add_smul_mem_ampleCone {Φ : Fan i} {D₀ : PicardReal Φ}
    (hD₀ : D₀ ∈ ampleCone Φ) (v₁ v₂ : PicardReal Φ) :
    ∃ δ : ℝ, 0 < δ ∧ D₀ + δ • v₁ ∈ ampleCone Φ ∧ D₀ + δ • v₂ ∈ ampleCone Φ := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  have hpre (v : PicardReal Φ) : (fun t : ℝ ↦ D₀ + t • v) ⁻¹' ampleCone Φ ∈ 𝓝 0 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ D₀ + t • v).continuousAt).preimage_mem_nhds
      ((isOpen_ampleCone Φ).mem_nhds (by simpa using hD₀))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hpre v₁) (hpre v₂))
  exact ⟨ε / 2, half_pos hε, hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε⟩

/-- **Prop. 5.11 (`\label{struct_walls}`)**, part 1: type-one walls are hyperplane sections
`ker ν_ρ ∩ ampleCone Φ` spanning `ker ν_ρ` of codimension 1. -/
theorem struct_walls_type_one {Φ : Fan i} {H : Set (PicardReal Φ)} (hH : IsTypeOneWall Φ H) :
    ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
      H = (LinearMap.ker (wallTypeOneFunctional Φ Z ρ) : Set (PicardReal Φ)) ∩ ampleCone Φ ∧
      wallTypeOneFunctional Φ Z ρ ≠ 0 ∧ Module.finrank ℝ
        (LinearMap.ker (wallTypeOneFunctional Φ Z ρ)) + 1 = Module.finrank ℝ (PicardReal Φ) ∧
      Submodule.span ℝ H = LinearMap.ker (wallTypeOneFunctional Φ Z ρ) ∧
      Module.finrank ℝ (Submodule.span ℝ H) + 1 = Module.finrank ℝ (PicardReal Φ) ∧
      IsEmbeddedCodimOneSubmanifold Φ ⟨ampleCone Φ, isOpen_ampleCone Φ⟩ H := by
  obtain ⟨hH_ne, hH_ss, Z, ρ, _, _, _, rfl⟩ := hH; let ν := wallTypeOneFunctional Φ Z ρ
  have hker_eq := toricProjEqualLocus_insert_eq_ker_inter_ampleCone Φ Z ρ
  have hν_ne : ν ≠ 0 := wallTypeOneFunctional_ne_zero_of_ssubset hH_ss.ne
  have hrange : LinearMap.range ν = ⊤ := eq_top_iff.mpr fun r _ ↦ by
    obtain ⟨x, hx⟩ : ∃ x, ν x ≠ 0 := by by_contra h0; push Not at h0; exact hν_ne (LinearMap.ext h0)
    exact ⟨(r / ν x) • x, by simp [smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  have hdim : Module.finrank ℝ (LinearMap.ker ν) + 1 = Module.finrank ℝ (PicardReal Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ν
    rw [hrange, finrank_top, Module.finrank_self] at hrk; linarith
  have hspan : Submodule.span ℝ (toricProjEqualLocus Φ Z (insert ρ Z)) = LinearMap.ker ν := by
    refine le_antisymm (Submodule.span_le.mpr (by rw [hker_eq]; exact Set.inter_subset_left))
      fun v hv ↦ ?_
    obtain ⟨D₀, hD₀⟩ := hH_ne; have hD₀m := (Set.ext_iff.mp hker_eq D₀).mp hD₀
    obtain ⟨δ, hδ, hδ_amp, _⟩ := exists_pos_add_smul_mem_ampleCone hD₀m.2 v v
    have hmem : D₀ + δ • v ∈ toricProjEqualLocus Φ Z (insert ρ Z) := (Set.ext_iff.mp hker_eq _).mpr
      ⟨Submodule.add_mem _ hD₀m.1 (Submodule.smul_mem _ δ hv), hδ_amp⟩
    rw [show v = δ⁻¹ • ((D₀ + δ • v) - D₀) by rw [add_sub_cancel_left, inv_smul_smul₀ hδ.ne']]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hmem)
      (Submodule.subset_span hD₀))
  refine ⟨Z, ρ, hker_eq, hν_ne, hdim, hspan, hspan ▸ hdim, isEmbeddedCodimOneSubmanifold_congr
    (fun D hD ↦ by rw [hker_eq]; exact ⟨fun h0 ↦ ⟨h0, hD⟩, fun h ↦ h.1⟩)
    (regularZeroSet_submanifold_picardReal Φ ⟨ampleCone Φ, isOpen_ampleCone Φ⟩ ν
      (fun e ↦ ((ν.comp e.symm.toLinearMap).toContinuousLinearMap).contDiff) fun e x _ _ h0 ↦ by
        let νc := (ν.comp e.symm.toLinearMap).toContinuousLinearMap
        change fderiv ℝ ⇑νc (e x) = 0 at h0; rw [νc.hasFDerivAt.fderiv] at h0
        refine hν_ne (LinearMap.ext fun D ↦ ?_)
        simpa [νc] using
          congrArg (fun φ : (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ) →L[ℝ] ℝ ↦ φ (e D)) h0)⟩

/-- Symmetric bilinear form `\label{quadratic_form}` attached to `Z₁, Z₂`. -/
noncomputable def wallBilinearForm (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    LinearMap.BilinForm ℝ (PicardReal Φ) :=
  LinearMap.mk₂ ℝ (fun D₁ D₂ ↦
      ⟪orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₁),
        orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₂)⟫ -
      ⟪orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₁),
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₂)⟫)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, eucl_inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, eucl_inner_smul_right]; ring)
@[simp, grind =] theorem wallBilinearForm_apply (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray)
    (D₁ D₂ : PicardReal Φ) : wallBilinearForm Φ Z₁ Z₂ D₁ D₂ =
      ⟪orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₁),
        orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₂)⟫ -
      ⟪orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₁),
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₂)⟫ := by
  delta wallBilinearForm; rfl
theorem isSymm_wallBilinearForm (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    (wallBilinearForm Φ Z₁ Z₂).IsSymm :=
  ⟨fun _ _ ↦ by simp only [wallBilinearForm_apply, real_inner_comm]⟩

/-- Quadratic form `Q(D) = ‖Proj_{W_{Z₁}} χ_D^*‖^2 - ‖Proj_{W_{Z₂}} χ_D^*‖^2`. -/
noncomputable def wallQuadraticForm (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    QuadraticForm ℝ (PicardReal Φ) := LinearMap.BilinMap.toQuadraticMap (wallBilinearForm Φ Z₁ Z₂)
@[simp, grind =] theorem wallQuadraticForm_apply (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray)
    (D : PicardReal Φ) : wallQuadraticForm Φ Z₁ Z₂ D =
      ‖orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D)‖ ^ 2 -
      ‖orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D)‖ ^ 2 := by
  delta wallQuadraticForm; rw [LinearMap.BilinMap.toQuadraticMap_apply, wallBilinearForm_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
theorem continuous_wallQuadraticForm (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) :
    Continuous (wallQuadraticForm Φ Z₁ Z₂) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  have h1 := IsModuleTopology.continuous_of_linearMap (picardRieszDual Φ)
  have h2 (Z) : Continuous fun D : PicardReal Φ ↦
      ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)‖ ^ 2 :=
    (((orthProj (toricStateSubspace Φ Z)).continuous.comp h1).norm).pow 2
  rw [show (wallQuadraticForm Φ Z₁ Z₂ : PicardReal Φ → ℝ) = fun D ↦ _ from
    funext (wallQuadraticForm_apply Φ Z₁ Z₂)]; exact (h2 Z₁).sub (h2 Z₂)
theorem toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone (Φ : Fan i)
    (Z₁ Z₂ : Finset Φ.Ray) : toricProjNormEqualLocus Φ Z₁ Z₂ =
      {D : PicardReal Φ | wallQuadraticForm Φ Z₁ Z₂ D = 0} ∩ ampleCone Φ := by
  ext D; simp only [mem_toricProjNormEqualLocus_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    wallQuadraticForm_apply, sub_eq_zero]; rw [and_comm (a := D ∈ ampleCone Φ)]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩

/-- **Sylvester normal form** for a real finite-dimensional quadratic form `Q`. -/
theorem sylvester_diagonalization {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E) : ∃ e : E ≃ₗ[ℝ]
      (Fin (sigPos Q) ⊕ Fin (sigNeg Q) ⊕ Fin (Module.finrank ℝ Q.radical) → ℝ),
      (∀ v, Q v = (∑ i : Fin (sigPos Q), (e v (Sum.inl i)) ^ 2) -
          ∑ j : Fin (sigNeg Q), (e v (Sum.inr (Sum.inl j))) ^ 2) ∧
      (∀ v, v ∈ Q.radical ↔ (∀ i : Fin (sigPos Q), e v (Sum.inl i) = 0) ∧
        (∀ j : Fin (sigNeg Q), e v (Sum.inr (Sum.inl j)) = 0)) := by
  classical
  let m := sigPos Q; let n := sigNeg Q; let k := Module.finrank ℝ Q.radical
  let u : Fin m ⊕ Fin n ⊕ Fin k → SignType :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0))
  let Q' : QuadraticForm ℝ (Fin m ⊕ Fin n ⊕ Fin k → ℝ) :=
    QuadraticMap.weightedSumSquares ℝ fun x ↦ (u x : ℝ)
  have hQ'_pos : sigPos Q' = m := by
    rw [QuadraticForm.sigPos_weightedSumSquares_signType, show {x | u x = 1} = Sum.inl '' Set.univ
        by ext x; rcases x with i | (j | l) <;> simp [u],
      Set.ncard_image_of_injective _ Sum.inl_injective]; simp
  have hQ'_neg : sigNeg Q' = n := by
    rw [QuadraticForm.sigNeg_weightedSumSquares_signType, show {x | u x = -1} =
        (Sum.inr ∘ Sum.inl) '' Set.univ by ext x; rcases x with i | (j | l) <;> simp [u],
      Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]; simp
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (Fin m ⊕ Fin n ⊕ Fin k → ℝ) := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q); simp [m, n, k]; omega
  obtain ⟨iso⟩ := (QuadraticForm.equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq Q Q').mpr
    ⟨hfin, hQ'_pos.symm, hQ'_neg.symm⟩
  have hQ'_val (x : Fin m ⊕ Fin n ⊕ Fin k → ℝ) :
      Q' x = (∑ i : Fin m, x (Sum.inl i) ^ 2) - ∑ j : Fin n, x (Sum.inr (Sum.inl j)) ^ 2 := by
    simp [Q', QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, u, sq, sub_eq_add_neg]
  have hpolar (x y : Fin m ⊕ Fin n ⊕ Fin k → ℝ) : QuadraticMap.polar Q' x y =
      2 * ((∑ i : Fin m, x (Sum.inl i) * y (Sum.inl i)) -
        ∑ j : Fin n, x (Sum.inr (Sum.inl j)) * y (Sum.inr (Sum.inl j))) := by
    simp only [QuadraticMap.polar, hQ'_val, Pi.add_apply]
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have hrad_Q' (x : Fin m ⊕ Fin n ⊕ Fin k → ℝ) : x ∈ Q'.radical ↔
      (∀ i : Fin m, x (Sum.inl i) = 0) ∧ (∀ j : Fin n, x (Sum.inr (Sum.inl j)) = 0) := by
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨fun ⟨hx0, hpol⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ⟨by simp [hQ'_val, hi, hj], fun y ↦ ?_⟩⟩
    · have hp0 (z) : QuadraticMap.polar Q' x z = 0 := by
        rw [QuadraticMap.polar, hpol, hx0, sub_zero, sub_self]
      exact ⟨fun i ↦ by simpa [hpolar, Pi.single_apply] using hp0 (Pi.single (Sum.inl i) 1),
        fun j ↦ by simpa [hpolar, Pi.single_apply] using hp0 (Pi.single (Sum.inr (.inl j)) 1)⟩
    · have hpol0 : QuadraticMap.polar Q' x y = 0 := by simp [hpolar, hi, hj]
      have hx0 : Q' x = 0 := by simp [hQ'_val, hi, hj]
      have hp : QuadraticMap.polar Q' x y = Q' (x + y) - Q' x - Q' y := rfl; linarith
  refine ⟨iso.toLinearEquiv, fun v ↦ by rw [← iso.map_app, hQ'_val]; rfl, fun v ↦ ?_⟩
  have hcoe : iso.toLinearEquiv v = iso v := rfl
  simp only [hcoe]
  rw [← hrad_Q' (iso v), QuadraticMap.mem_radical_iff', QuadraticMap.mem_radical_iff']
  refine ⟨fun ⟨h0, hp⟩ ↦ ⟨by simpa [iso.map_app] using h0, fun y ↦ ?_⟩,
    fun ⟨h0, hp⟩ ↦ ⟨by simpa [iso.map_app] using h0, fun y ↦ ?_⟩⟩
  · have h := hp (iso.symm y)
    rwa [← iso.map_app, map_add, ← iso.map_app, iso.apply_symm_apply] at h
  · have h := hp (iso y); rwa [← map_add, iso.map_app, iso.map_app] at h

/-- When `sigPos Q = 0` or `sigNeg Q = 0`, `{v | Q v = 0} = Q.radical`. -/
theorem zeroLocus_eq_radical_of_sigPos_eq_zero_or_sigNeg_eq_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    (h : sigPos Q = 0 ∨ sigNeg Q = 0) : {v : E | Q v = 0} = (Q.radical : Set E) := by
  obtain ⟨e, he_val, he_rad⟩ := sylvester_diagonalization Q
  ext v; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, he_rad, he_val]
  rcases h with hm | hn
  · have hm' : ∀ i : Fin (sigPos Q), e v (Sum.inl i) = 0 := fun i ↦ Fin.elim0 (hm ▸ i)
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp [hm' i]), zero_sub, neg_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
    exact ⟨fun h ↦ ⟨hm', fun j ↦ sq_eq_zero_iff.mp (h j (Finset.mem_univ j))⟩,
      fun ⟨_, hj⟩ j _ ↦ by simp [hj j]⟩
  · have hn' : ∀ j : Fin (sigNeg Q), e v (Sum.inr (Sum.inl j)) = 0 := fun j ↦ Fin.elim0 (hn ▸ j)
    rw [show (∑ j : Fin (sigNeg Q), (e v (Sum.inr (Sum.inl j))) ^ 2) = 0 from
        Finset.sum_eq_zero fun j _ ↦ by simp [hn' j], sub_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
    exact ⟨fun h ↦ ⟨fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)), hn'⟩,
      fun ⟨hi, _⟩ i _ ↦ by simp [hi i]⟩

/-- Codimension-two radical and smooth codimension-one manifold locus for a mixed-signature
type-two wall quadratic form. -/
theorem wallQuadraticForm_nondeg_props {Φ : Fan i} {Z₁ Z₂ : Finset Φ.Ray}
    (hH_ne : (toricProjNormEqualLocus Φ Z₁ Z₂).Nonempty)
    (hm_pos : 0 < sigPos (wallQuadraticForm Φ Z₁ Z₂))
    (hn_pos : 0 < sigNeg (wallQuadraticForm Φ Z₁ Z₂)) :
    let Q := wallQuadraticForm Φ Z₁ Z₂
    Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
    (toricProjNormEqualLocus Φ Z₁ Z₂ \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
    IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
      let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
      (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩ {D : PicardReal Φ | Q D = 0} := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ); let Q := wallQuadraticForm Φ Z₁ Z₂
  have hQ_eq := toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone Φ Z₁ Z₂
  have hsum : sigPos Q + sigNeg Q + Module.finrank ℝ Q.radical =
      Module.finrank ℝ (PicardReal Φ) := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  change 0 < sigPos Q at hm_pos; change 0 < sigNeg Q at hn_pos
  have hcod2 : Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) := by omega
  have hne_diff :
      (toricProjNormEqualLocus Φ Z₁ Z₂ \ (Q.radical : Set (PicardReal Φ))).Nonempty := by
    obtain ⟨D₀, hD₀⟩ := hH_ne
    by_cases hD₀_rad : D₀ ∈ Q.radical; swap; · exact ⟨D₀, hD₀, hD₀_rad⟩
    obtain ⟨vPos, hvPos⟩ : ∃ vPos : PicardReal Φ, 0 < Q vPos := by
      by_contra h0; push Not at h0
      exact hm_pos.ne' ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mp h0)
    obtain ⟨vNeg, hvNeg⟩ : ∃ vNeg : PicardReal Φ, Q vNeg < 0 := by
      by_contra h0; push Not at h0
      exact hn_pos.ne' ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp h0)
    obtain ⟨δ, hδ, hδ_pos_amp, hδ_neg_amp⟩ := exists_pos_add_smul_mem_ampleCone
      (toricProjNormEqualLocus_subset_ampleCone Φ Z₁ Z₂ hD₀) vPos vNeg
    rw [ampleCone_def] at hδ_pos_amp hδ_neg_amp
    let γ : ℝ → PicardReal Φ := fun t ↦ (1 - t) • (D₀ + δ • vPos) + t • (D₀ + δ • vNeg)
    have hγ_end (s : ℝ) (v : PicardReal Φ) : Q (D₀ + s • v) = s ^ 2 * Q v := by
      rw [(QuadraticMap.mem_radical_iff'.mp hD₀_rad).2, QuadraticMap.map_smul, smul_eq_mul, sq]
    obtain ⟨t, ht_Icc, ht0⟩ := intermediate_value_Icc' zero_le_one
      ((continuous_wallQuadraticForm Φ Z₁ Z₂).comp (by fun_prop : Continuous γ)).continuousOn
      (by dsimp only [Function.comp_apply]; rw [show γ 0 = D₀ + δ • vPos by simp [γ],
            show γ 1 = D₀ + δ • vNeg by simp [γ], hγ_end, hγ_end]
          exact ⟨mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hvNeg.le,
            mul_nonneg (sq_nonneg δ) hvPos.le⟩)
    have ht_amp : γ t ∈ ampleCone Φ := by
      rw [ampleCone_def]; exact (nefCone Φ).convex.interior hδ_pos_amp hδ_neg_amp
        (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (by ring)
    refine ⟨γ t, (Set.ext_iff.mp hQ_eq (γ t)).mpr ⟨ht0, ht_amp⟩, fun hmem ↦ ?_⟩
    have hdiff : ((1 - t) * δ) • vPos + (t * δ) • vNeg ∈ Q.radical := by
      rw [show ((1 - t) * δ) • vPos + (t * δ) • vNeg = γ t - D₀ by
        dsimp [γ]; rw [smul_add, smul_add, smul_smul, smul_smul]; module]
      exact Q.radical.sub_mem hmem hD₀_rad
    have hqu : ((1 - t) * δ) ^ 2 * Q vPos = (t * δ) ^ 2 * Q vNeg := by
      have h := (QuadraticMap.mem_radical_iff'.mp hdiff).2 (-((t * δ) • vNeg))
      rw [add_neg_cancel_right, QuadraticMap.map_neg] at h
      simpa [QuadraticMap.map_smul, smul_eq_mul, sq] using h
    have hnn1 : 0 ≤ ((1 - t) * δ) ^ 2 * Q vPos := mul_nonneg (sq_nonneg _) hvPos.le
    have hnp2 : (t * δ) ^ 2 * Q vNeg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hvNeg.le
    have hz (c : ℝ) (v : PicardReal Φ) (hc : c ^ 2 * Q v = 0) (hv : Q v ≠ 0) : c = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_right hv)
    have h1 := hz ((1 - t) * δ) vPos (by linarith) hvPos.ne'
    have h2 := hz (t * δ) vNeg (by linarith) hvNeg.ne
    linarith [show (1 - t) * δ + t * δ = δ by ring]
  let T (e : PicardReal Φ ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ))
      (Z : Finset Φ.Ray) := ((orthProj (toricStateSubspace Φ Z)).toLinearMap.comp
    ((picardRieszDual Φ).comp e.symm.toLinearMap)).toContinuousLinearMap
  have hQf (e : PicardReal Φ ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ)) :
      (Q ∘ e.symm) = fun y ↦ ‖T e Z₁ y‖ ^ 2 - ‖T e Z₂ y‖ ^ 2 :=
    funext fun y ↦ wallQuadraticForm_apply Φ Z₁ Z₂ (e.symm y)
  refine ⟨hcod2, hne_diff, regularZeroSet_submanifold_picardReal Φ
    ⟨(Q.radical : Set (PicardReal Φ))ᶜ, (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩ Q
    (fun e ↦ by rw [hQf e]; exact ((T e Z₁).contDiff.norm_sq ℝ).sub ((T e Z₂).contDiff.norm_sq ℝ))
    (fun e x hxU hx0 hfd0 ↦ ?_)⟩
  have hfd : HasFDerivAt (Q ∘ e.symm) (2 • (innerSL ℝ (T e Z₁ (e x))).comp (T e Z₁) -
      2 • (innerSL ℝ (T e Z₂ (e x))).comp (T e Z₂)) (e x) := by
    rw [hQf e]; exact (T e Z₁).hasFDerivAt.norm_sq.sub (T e Z₂).hasFDerivAt.norm_sq
  apply hxU; change x ∈ Q.radical; rw [QuadraticMap.mem_radical_iff']; refine ⟨hx0, fun y ↦ ?_⟩
  have hval := congrArg (fun φ : (Fin (Module.finrank ℝ (PicardReal Φ)) → ℝ) →L[ℝ] ℝ ↦
    φ (e y)) hfd0
  rw [hfd.fderiv] at hval; simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, zero_apply, T,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, e.symm_apply_apply] at hval
  have hB0 : wallBilinearForm Φ Z₁ Z₂ x y = 0 := by rw [wallBilinearForm_apply]; linarith
  have hpol : QuadraticMap.polar Q x y = 2 * wallBilinearForm Φ Z₁ Z₂ x y := by
    have hsym := (isSymm_wallBilinearForm Φ Z₁ Z₂).eq x y
    change (wallBilinearForm Φ Z₁ Z₂ (x + y) (x + y) - wallBilinearForm Φ Z₁ Z₂ x x -
      wallBilinearForm Φ Z₁ Z₂ y y) = _; simp only [map_add, LinearMap.add_apply]; linarith
  have hp_def : QuadraticMap.polar Q x y = Q (x + y) - Q x - Q y := rfl; linarith

/-- Basic quadratic-form properties for a proper type-two locus in `ampleCone Φ`. -/
theorem wallQuadraticForm_props {Φ : Fan i} {Z₁ Z₂ : Finset Φ.Ray}
    (hH_ss : toricProjNormEqualLocus Φ Z₁ Z₂ ⊂ ampleCone Φ) :
    let Q := wallQuadraticForm Φ Z₁ Z₂
    toricProjNormEqualLocus Φ Z₁ Z₂ = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧
    Q ≠ 0 ∧ 1 ≤ sigPos Q + sigNeg Q ∧
    Module.finrank ℝ Q.radical + 1 ≤ Module.finrank ℝ (PicardReal Φ) ∧
    ((sigPos Q = 0 ∨ sigNeg Q = 0) →
      {D : PicardReal Φ | Q D = 0} = (Q.radical : Set (PicardReal Φ)) ∧
      toricProjNormEqualLocus Φ Z₁ Z₂ = (Q.radical : Set (PicardReal Φ)) ∩ ampleCone Φ ∧
      Submodule.span ℝ (toricProjNormEqualLocus Φ Z₁ Z₂) ≤ Q.radical ∧
      Module.finrank ℝ (Submodule.span ℝ (toricProjNormEqualLocus Φ Z₁ Z₂)) + 1 ≤
        Module.finrank ℝ (PicardReal Φ)) := by
  let Q := wallQuadraticForm Φ Z₁ Z₂
  have hQ_eq := toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone Φ Z₁ Z₂
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hH_ss.ne <| by
    rw [hQ_eq]; ext D; exact ⟨fun hD ↦ hD.2, fun hD ↦ ⟨DFunLike.congr_fun h0 D, hD⟩⟩
  have hsig_pos : 1 ≤ sigPos Q + sigNeg Q := by_contra fun h0 ↦ hQ_ne <| QuadraticMap.ext fun x ↦
    le_antisymm ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mpr (by omega) x)
      ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mpr (by omega) x)
  have hsum : sigPos Q + sigNeg Q + Module.finrank ℝ Q.radical =
      Module.finrank ℝ (PicardReal Φ) := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hcod1 : Module.finrank ℝ Q.radical + 1 ≤ Module.finrank ℝ (PicardReal Φ) := by omega
  refine ⟨hQ_eq, hQ_ne, hsig_pos, hcod1, fun hdeg ↦ ?_⟩
  have hrad := zeroLocus_eq_radical_of_sigPos_eq_zero_or_sigNeg_eq_zero Q hdeg
  have hH_rad : toricProjNormEqualLocus Φ Z₁ Z₂ = (Q.radical : Set (PicardReal Φ)) ∩ ampleCone Φ :=
    by rw [hQ_eq, hrad]
  have hspan : Submodule.span ℝ (toricProjNormEqualLocus Φ Z₁ Z₂) ≤ Q.radical :=
    Submodule.span_le.mpr (by rw [hH_rad]; exact Set.inter_subset_left)
  exact ⟨hrad, hH_rad, hspan, (Nat.add_le_add_right (Submodule.finrank_mono hspan) 1).trans hcod1⟩

/-- **Prop. 5.11 (`\label{struct_walls}`)**, part 2: type-two wall quadratic structure. -/
theorem struct_walls_type_two {Φ : Fan i} {H' : Set (PicardReal Φ)} (hH : IsTypeTwoWall Φ H') :
    ∃ (Z₁ Z₂ : Finset Φ.Ray), let Q := wallQuadraticForm Φ Z₁ Z₂
      H' = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧ Q ≠ 0 ∧ 1 ≤ sigPos Q + sigNeg Q ∧
      Module.finrank ℝ Q.radical + 1 ≤ Module.finrank ℝ (PicardReal Φ) ∧
      ((sigPos Q = 0 ∨ sigNeg Q = 0) →
        {D : PicardReal Φ | Q D = 0} = (Q.radical : Set (PicardReal Φ)) ∧
        H' = (Q.radical : Set (PicardReal Φ)) ∩ ampleCone Φ ∧ Submodule.span ℝ H' ≤ Q.radical ∧
        Module.finrank ℝ (Submodule.span ℝ H') + 1 ≤ Module.finrank ℝ (PicardReal Φ)) ∧
      ((0 < sigPos Q ∧ 0 < sigNeg Q) →
        Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
        (H' \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
        IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
          let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
          (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩
          {D : PicardReal Φ | Q D = 0}) := by
  obtain ⟨hH_ne, hH_ss, Z₁, Z₂, _, _, _, _, rfl⟩ := hH
  obtain ⟨hQ_eq, hQ_ne, hsig, hcod1, hdeg⟩ := wallQuadraticForm_props hH_ss
  exact ⟨Z₁, Z₂, hQ_eq, hQ_ne, hsig, hcod1, hdeg,
    fun ⟨hm, hn⟩ ↦ wallQuadraticForm_nondeg_props hH_ne hm hn⟩

/-- On a simplicial fan `Φ`, `picardToClassReal Φ` is bijective. -/
theorem picardToClassReal_bijective_of_isSimplicial {Φ : Fan i} (hsim : Φ.IsSimplicial) :
    Function.Bijective (picardToClassReal Φ) := by
  refine ⟨picardToClassReal_injective Φ, fun y ↦ ?_⟩
  obtain ⟨K, hK, hKmem⟩ := ((simplicial_picard_group Φ).out 1 3).mp hsim
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  induction y using TensorProduct.inductionOn with
  | tmul r c =>
    obtain ⟨p, hp⟩ := hKmem c; refine ⟨(r / (K : ℝ)) ⊗ₜ[ℤ] p, ?_⟩
    rw [picardToClassReal_tmul, hp, ← natCast_zsmul, TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, TensorProduct.smul_tmul', smul_eq_mul,
      mul_div_cancel₀ _ hK0]
  | add _ _ h₁ h₂ => obtain ⟨x₁, rfl⟩ := h₁; obtain ⟨x₂, rfl⟩ := h₂; exact ⟨x₁ + x₂, map_add _ _ _⟩
/-- `classRieszDual Φ : (ℝ ⊗[ℤ] Φ.ToricClassGroup) →ₗ[ℝ] OneParamEuclidean Φ` is bijective. -/
theorem classRieszDual_bijective (Φ : Fan i) : Function.Bijective (classRieszDual Φ) := by
  let L₁ := scalarDiagPairing ℝ Φ.ToricClassGroup
  let e₂ := (oneParamRealEquivEuclidean Φ).symm.dualMap
  let e₃ : Module.Dual ℝ (OneParamEuclidean Φ) ≃ₗ[ℝ] OneParamEuclidean Φ :=
    { toFun := rieszDual, invFun := fun v ↦ (innerSL ℝ v).toLinearMap,
      left_inv := fun f ↦ LinearMap.ext fun v ↦ inner_rieszDual_left f v,
      right_inv := fun v ↦ by symm; rw [eq_rieszDual_iff]; intro u; exact real_inner_comm v u,
      map_add' := rieszDual_add, map_smul' := fun c f ↦ by simp }
  have hcomp : classRieszDual Φ = (e₃.toLinearMap.comp e₂.toLinearMap).comp L₁ :=
    LinearMap.ext fun c ↦ ext_inner_left ℝ fun v ↦ by
      rw [inner_classRieszDual_right, classRealFunctional_def]
      change L₁ c ((oneParamRealEquivEuclidean Φ).symm v) = ⟪v, rieszDual (e₂ (L₁ c))⟫
      rw [inner_rieszDual]; rfl
  rw [hcomp]
  exact (e₃.bijective.comp e₂.bijective).comp (isPerfPair_realDiagPairing Φ).bijective_left
/-- Canonical `ℝ`-linear isomorphism `(ℝ ⊗[ℤ] Φ.ToricClassGroup) ≃ₗ[ℝ] OneParamEuclidean Φ`. -/
noncomputable def classRieszDualEquiv (Φ : Fan i) :
    (ℝ ⊗[ℤ] Φ.ToricClassGroup) ≃ₗ[ℝ] OneParamEuclidean Φ :=
  LinearEquiv.ofBijective (classRieszDual Φ) (classRieszDual_bijective Φ)
/-- When `Φ.IsSimplicial`, `picardRieszDual Φ` is bijective. -/
theorem picardRieszDual_bijective_of_isSimplicial {Φ : Fan i} (hsim : Φ.IsSimplicial) :
    Function.Bijective (picardRieszDual Φ) := by
  have hcomp : picardRieszDual Φ = (classRieszDual Φ).comp (picardToClassReal Φ) :=
    LinearMap.ext fun D ↦ ext_inner_left ℝ fun v ↦ by
      rw [LinearMap.comp_apply, inner_classRieszDual_right, inner_picardRieszDual_right,
        picardRealFunctional_apply]
  rw [hcomp]
  exact (classRieszDual_bijective Φ).comp (picardToClassReal_bijective_of_isSimplicial hsim)
/-- Canonical `ℝ`-linear isomorphism `PicardReal Φ ≃ₗ[ℝ] OneParamEuclidean Φ` when simplicial. -/
noncomputable def picardRieszDualEquiv {Φ : Fan i} (hsim : Φ.IsSimplicial) :
    PicardReal Φ ≃ₗ[ℝ] OneParamEuclidean Φ :=
  LinearEquiv.ofBijective (picardRieszDual Φ) (picardRieszDual_bijective_of_isSimplicial hsim)
@[simp, grind =] theorem picardRieszDualEquiv_apply {Φ : Fan i} (hsim : Φ.IsSimplicial)
    (D : PicardReal Φ) : picardRieszDualEquiv hsim D = picardRieszDual Φ D := by
  delta picardRieszDualEquiv; rfl

/-- On a simplicial fan, incomparable state subspaces yield a mixed-signature wall quadratic
form. -/
theorem simplicial_type_two_sig_pos {Φ : Fan i} (hsim : Φ.IsSimplicial)
    {Z₁ Z₂ : Finset Φ.Ray} (h12 : ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂)
    (h21 : ¬ toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁) :
    0 < sigPos (wallQuadraticForm Φ Z₁ Z₂) ∧ 0 < sigNeg (wallQuadraticForm Φ Z₁ Z₂) := by
  let Q := wallQuadraticForm Φ Z₁ Z₂; let φ := picardRieszDualEquiv hsim
  have hgap (A B : Finset Φ.Ray) (hnot : ¬ toricStateSubspace Φ A ≤ toricStateSubspace Φ B) :
      ∃ D : PicardReal Φ, ‖orthProj (toricStateSubspace Φ B) (φ D)‖ ^ 2 <
        ‖orthProj (toricStateSubspace Φ A) (φ D)‖ ^ 2 := by
    obtain ⟨w, hwA, hwB⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    obtain ⟨D, rfl⟩ := φ.surjective w
    have hsq := norm_sq_eq_norm_orthProj_sq_add_norm_sub_sq (toricStateSubspace Φ B) (φ D)
    have hne0 : φ D - orthProj (toricStateSubspace Φ B) (φ D) ≠ 0 := fun h ↦
      hwB ((sub_eq_zero.mp h) ▸ orthProj_mem (toricStateSubspace Φ B) (φ D))
    refine ⟨D, ?_⟩; rw [orthProj_eq_self_iff.mpr hwA]
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne0)]
  refine ⟨by_contra fun h0 ↦ ?_, by_contra fun h0 ↦ ?_⟩
  · have hnp := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mpr (Nat.eq_zero_of_not_pos h0)
    obtain ⟨D, hD⟩ := hgap Z₁ Z₂ h12; have := hnp D; dsimp only [Q] at this
    rw [wallQuadraticForm_apply] at this; simp only [← picardRieszDualEquiv_apply hsim] at this
    linarith
  · have hnn := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mpr (Nat.eq_zero_of_not_pos h0)
    obtain ⟨D, hD⟩ := hgap Z₂ Z₁ h21; have := hnn D; dsimp only [Q] at this
    rw [wallQuadraticForm_apply] at this; simp only [← picardRieszDualEquiv_apply hsim] at this
    linarith

/-- **Prop. 5.11 (`\label{struct_walls}`)**, part 3 (simplicial case): mixed signature and
singular codimension `≥ 2`. -/
theorem struct_walls_simplicial {Φ : Fan i} (hsim : Φ.IsSimplicial) {H' : Set (PicardReal Φ)}
    (hH : IsTypeTwoWall Φ H') :
    ∃ (Z₁ Z₂ : Finset Φ.Ray),
      let Q := wallQuadraticForm Φ Z₁ Z₂; let W₁ := toricStateSubspace Φ Z₁
      let W₂ := toricStateSubspace Φ Z₂
      H' = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧
      picardRieszDualEquiv hsim '' {D : PicardReal Φ | Q D = 0} = equidistantLocus W₁ W₂ ∧
      picardRieszDualEquiv hsim '' (Q.radical : Set (PicardReal Φ)) =
        (equidistantSingularSubspace W₁ W₂ : Set (OneParamEuclidean Φ)) ∧
      0 < sigPos Q ∧ 0 < sigNeg Q ∧
      Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
      (H' \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
      IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
        let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
        (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩
        {D : PicardReal Φ | Q D = 0} := by
  obtain ⟨hH_ne, _, Z₁, Z₂, _, _, h12, h21, rfl⟩ := hH; let Q := wallQuadraticForm Φ Z₁ Z₂
  let W₁ := toricStateSubspace Φ Z₁; let W₂ := toricStateSubspace Φ Z₂
  let φ := picardRieszDualEquiv hsim
  have himg_zero : φ '' {D : PicardReal Φ | Q D = 0} = equidistantLocus W₁ W₂ := by
    ext v; obtain ⟨D, rfl⟩ := φ.surjective v; rw [φ.image_eq_preimage_symm]
    simp only [Set.mem_preimage, LinearEquiv.symm_apply_apply, Set.mem_ofPred_eq,
      mem_equidistantLocus_iff_norm_orthProj_eq]
    dsimp only [Q]; rw [wallQuadraticForm_apply, sub_eq_zero, picardRieszDualEquiv_apply]
    exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h, fun h ↦ by rw [h]⟩
  have hpol_eq (D₁ D₂ : PicardReal Φ) :
      QuadraticMap.polar Q D₁ D₂ = 2 * ⟪orthProj W₁ (φ D₁) - orthProj W₂ (φ D₁), φ D₂⟫ := by
    have hφ : ∀ D, picardRieszDual Φ D = φ D := fun D ↦ (picardRieszDualEquiv_apply hsim D).symm
    have hidem (W : Submodule ℝ (OneParamEuclidean Φ)) :
        ⟪orthProj W (φ D₁), orthProj W (φ D₂)⟫ = ⟪φ D₁, orthProj W (φ D₂)⟫ := by
      rw [inner_orthProj_left, orthProj_eq_self_iff.mpr (orthProj_mem _ _)]
    simp only [QuadraticMap.polar, Q, wallQuadraticForm_apply, map_add, hφ]; dsimp only [W₁, W₂]
    rw [inner_sub_left, inner_orthProj_left (toricStateSubspace Φ Z₁),
      inner_orthProj_left (toricStateSubspace Φ Z₂), norm_add_sq_real, norm_add_sq_real,
      hidem (toricStateSubspace Φ Z₁), hidem (toricStateSubspace Φ Z₂)]; linarith
  have hrad_iff (D : PicardReal Φ) : D ∈ Q.radical ↔ φ D ∈ equidistantSingularSubspace W₁ W₂ := by
    rw [mem_equidistantSingularSubspace_iff, QuadraticMap.mem_radical_iff']
    refine ⟨fun ⟨hx0, hp⟩ ↦ sub_eq_zero.mp (ext_inner_right ℝ fun v ↦ ?_), fun h ↦ ?_⟩
    · obtain ⟨D₂, rfl⟩ := φ.surjective v
      have h0 : QuadraticMap.polar Q D D₂ = 0 := by rw [QuadraticMap.polar, hp D₂, hx0]; ring
      rw [hpol_eq, mul_eq_zero] at h0; simpa using h0.resolve_left two_ne_zero
    · have hD0 : Q D = 0 := by
        dsimp only [Q]; rw [wallQuadraticForm_apply, ← picardRieszDualEquiv_apply hsim, h, sub_self]
      refine ⟨hD0, fun D₂ ↦ ?_⟩
      have hp0 : QuadraticMap.polar Q D D₂ = 0 := by
        rw [hpol_eq, sub_eq_zero.mpr h, inner_zero_left, mul_zero]
      have hpd : QuadraticMap.polar Q D D₂ = Q (D + D₂) - Q D - Q D₂ := rfl; linarith
  have himg_rad : φ '' (Q.radical : Set (PicardReal Φ)) =
      (equidistantSingularSubspace W₁ W₂ : Set (OneParamEuclidean Φ)) := by
    ext v; obtain ⟨D, rfl⟩ := φ.surjective v; rw [φ.image_eq_preimage_symm]
    simpa [Set.mem_preimage, SetLike.mem_coe] using hrad_iff D
  obtain ⟨hpos_pos, hneg_pos⟩ := simplicial_type_two_sig_pos hsim h12 h21
  obtain ⟨hcod2, hne_diff, hsub⟩ := wallQuadraticForm_nondeg_props hH_ne hpos_pos hneg_pos
  exact ⟨Z₁, Z₂, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone Φ Z₁ Z₂, himg_zero,
    himg_rad, hpos_pos, hneg_pos, hcod2, hne_diff, hsub⟩
end WallStructure

end Papers.arxiv_2102_02686
