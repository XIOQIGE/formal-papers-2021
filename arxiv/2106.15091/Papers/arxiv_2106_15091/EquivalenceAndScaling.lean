module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2106_15091.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coordinate Chart Completion and Direct/Sequential OC-DMD Equivalence

Formalization of Sections 5.1–5.2 of *The Effect of Sensor Fusion on Data-Driven Learning of
Koopman Operators* (`arXiv:2106.15091`):

1. **Coordinate chart completion (Proposition 2 / Nijmeijer–van der Schaft Prop. 2.18)**:
   smooth and analytic coordinate chart extension on `C^r` manifolds (`r ≠ 0`, `r : ℕ∞ω`) and
   Euclidean domains (`coordinate_chart_completion_manifold`,
   `coordinate_chart_completion_manifold_at`, `coordinate_chart_completion_euclid`,
   `coordinate_chart_completion_euclid_at`).
2. **Equivalence of direct and sequential OC-DMD (Theorem 3)**:
   exact Frobenius-loss decomposition (`directOCDMDLoss_eq_seqOCDMDLoss_add`,
   `directOCDMDLoss_eq_zero_iff_seqOCDMDLosses_zero`), forward embedding
   (`seqOCKoopmanRep_to_direct`), two-step coordinate transformation and converse reduction from
   minimal state-inclusive OC-KO representations (`direct_ocKoopmanRep_step1_state_split`,
   `direct_ocKoopmanRep_step2_output_split`, `direct_ocKoopmanRep_to_seqOCKoopmanRep`,
   `equivalence_direct_sequential_ocdmd`).

## Main declarations

- `Papers.arxiv_2106_15091.coordinate_chart_completion_manifold`,
  `Papers.arxiv_2106_15091.coordinate_chart_completion_manifold_at`,
  `Papers.arxiv_2106_15091.coordinate_chart_completion_euclid`,
  `Papers.arxiv_2106_15091.coordinate_chart_completion_euclid_at`.
- `Papers.arxiv_2106_15091.directOCDMDLoss_eq_seqOCDMDLoss_add`,
  `Papers.arxiv_2106_15091.directOCDMDLoss_eq_zero_iff_seqOCDMDLosses_zero`,
  `Papers.arxiv_2106_15091.seqOCKoopmanRep_to_direct`,
  `Papers.arxiv_2106_15091.direct_ocKoopmanRep_step1_state_split`,
  `Papers.arxiv_2106_15091.direct_ocKoopmanRep_step2_output_split`,
  `Papers.arxiv_2106_15091.direct_ocKoopmanRep_to_seqOCKoopmanRep`,
  `Papers.arxiv_2106_15091.equivalence_direct_sequential_ocdmd`.

## Source correspondence

- `sections/5_ocdeepDMD.tex`: Eq. (`eq: direct oc-deepDMD`), Eq. (`eq: sequential_optimization`),
  Eq. (`eq: sequential optimization model structure`).
- `theorems/theorem_split_optimization.tex`: Proposition
  (`proposition coordinate chart from nijmeijer`), Theorem (`theorem sequential deepDMD`).

## Formalization Notes

None in Proposition 2 and Theorem 3 (see `README.md#formalization-notes` for Proposition 3).
-/

@[expose] public section

open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2106_15091

/-! ### 1. Coordinate Chart Completion (Proposition 2) -/

section Prop2CoordinateCharts

private theorem linearIndependent_surjective_fin {n k : ℕ}
    (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦ (LinearMap.proj i).comp L₁)) :
    k ≤ n ∧ Function.Surjective L₁ := by
  have hk : k ≤ n := by
    have hcard := hlin.fintype_card_le_finrank
    have hfin : Module.finrank ℝ ((Fin n → ℝ) →ₗ[ℝ] ℝ) = n := by simp
    simpa [Fintype.card_fin, hfin] using hcard
  refine ⟨hk, ?_⟩
  have hinj_dual : Function.Injective L₁.dualMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    let c : Fin k → ℝ := fun i ↦ φ (Pi.single i 1)
    have hsum : ∑ i : Fin k, c i • ((LinearMap.proj i).comp L₁) = 0 := by
      apply LinearMap.ext
      intro v
      have hv : L₁ v = ∑ i : Fin k, (L₁ v i) • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        (∑ i : Fin k, c i • ((LinearMap.proj i).comp L₁)) v
            = ∑ i : Fin k, (L₁ v i) * φ (Pi.single i 1) := by
              simp [c, Finset.sum_apply, mul_comm]
        _ = φ (∑ i : Fin k, (L₁ v i) • Pi.single i (1 : ℝ)) := by
              simp only [map_sum, map_smul, smul_eq_mul]
        _ = φ (L₁ v) := by rw [← hv]
        _ = L₁.dualMap φ v := rfl
        _ = 0 := by rw [hφ]; rfl
    have hc : ∀ i : Fin k, c i = 0 := fun i ↦ (Fintype.linearIndependent_iff.mp hlin) c hsum i
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      φ v = φ (∑ i : Fin k, v i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hv]
      _ = ∑ i : Fin k, v i * c i := by simp [c, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by simp [hc]
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range,
    LinearMap.finrank_range_of_inj hinj_dual, Subspace.dual_finrank_eq]

private theorem exists_complement_linearMap_of_surjective {n k : ℕ} (hk : k ≤ n)
    (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hsurj : Function.Surjective L₁) :
    ∃ (L₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - k) → ℝ)) (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      ∀ v : Fin n → ℝ,
        e v = (Fin.append (L₁ v) (L₂ v)) ∘ (finCongr (Nat.add_sub_of_le hk)).symm := by
  have hker_rank : Module.finrank ℝ (LinearMap.ker L₁) = n - k := by
    have h := L₁.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker L₁)
  let e_ker : LinearMap.ker L₁ ≃ₗ[ℝ] (Fin (n - k) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hker_rank])
  let P : (Fin n → ℝ) →ₗ[ℝ] LinearMap.ker L₁ := (LinearMap.ker L₁).projectionOnto W hcompl
  let L₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - k) → ℝ) := e_ker.toLinearMap.comp P
  let e_dim : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hk)
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ (Fin.append (L₁ v) (L₂ v)) ∘ e_dim.symm
      map_add' := fun u v ↦ by
        ext i
        obtain ⟨s, rfl⟩ := e_dim.surjective i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) s
        · simp [Equiv.symm_apply_apply, Fin.append_left]
        · simp [Equiv.symm_apply_apply, Fin.append_right]
      map_smul' := fun r v ↦ by
        ext i
        obtain ⟨s, rfl⟩ := e_dim.surjective i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) s
        · simp [Equiv.symm_apply_apply, Fin.append_left]
        · simp [Equiv.symm_apply_apply, Fin.append_right] }
  have hkerL : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hL₁ : L₁ v = 0 := by
      ext i
      have hi := congrFun hv (e_dim (Fin.castAdd (n - k) i))
      simpa [L, Equiv.symm_apply_apply, Fin.append_left] using hi
    have hL₂ : L₂ v = 0 := by
      ext j
      have hj := congrFun hv (e_dim (Fin.natAdd k j))
      simpa [L, Equiv.symm_apply_apply, Fin.append_right] using hj
    have hv_ker : v ∈ LinearMap.ker L₁ := LinearMap.mem_ker.mpr hL₁
    have hPv : P v = ⟨v, hv_ker⟩ := Submodule.projectionOnto_apply_of_mem_left hcompl hv_ker
    have hev : (⟨v, hv_ker⟩ : LinearMap.ker L₁) = 0 := e_ker.injective (by
      simpa [L₂, hPv] using hL₂)
    exact congrArg Subtype.val hev
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hkerL
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e_lin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective L hbij
  let e_clm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := e_lin.toContinuousLinearEquiv
  exact ⟨L₂, e_clm, fun _ ↦ rfl⟩

/-- **Coordinate chart completion on a `C^r` manifold (Proposition 2)**:
if `f : Fin k → M → ℝ` are `C^r` (`r ≠ 0`) on an open neighborhood `U₀` of `p ∈ M` with linearly
independent differentials at `p`, then `k ≤ n` and there exist `C^r` complementary functions
`g : Fin (n - k) → M → ℝ` and a chart `φ` in the `C^r` maximal atlas of `M` around `p` whose
source lies in `U₀` and whose coordinates are `(f₁, ..., f_k, g₁, ..., g_{n - k})`. -/
theorem coordinate_chart_completion_manifold {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {r : ℕ∞ω} [IsManifold 𝓘(ℝ, Fin n → ℝ) r M] (hr0 : r ≠ 0)
    {p : M} {U₀ : Set M} (hU₀ : IsOpen U₀) (hpU₀ : p ∈ U₀)
    {f : Fin k → M → ℝ}
    (hf : ∀ i : Fin k, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) U₀)
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦
      (NormedSpace.fromTangentSpace (f i p)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p).comp
          (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) p).symm.toContinuousLinearMap))) :
    ∃ hk : k ≤ n, ∃ (g : Fin (n - k) → M → ℝ) (φ : OpenPartialHomeomorph M (Fin n → ℝ)),
      p ∈ φ.source ∧ φ.source ⊆ U₀ ∧ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) r M ∧
      (∀ j : Fin (n - k), ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (g j) φ.source) ∧
      (∀ x ∈ φ.source, ∀ i : Fin k, φ x (Fin.castLE hk i) = f i x) ∧
      (∀ x ∈ φ.source, ∀ j : Fin (n - k),
        φ x (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = g j x) := by
  let D : Fin k → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    (NormedSpace.fromTangentSpace (f i p)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p).comp
        (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) p).symm.toContinuousLinearMap)
  let L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i ↦ D i v
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun s v ↦ by ext i; simp }
  have hL₁_lin : LinearIndependent ℝ (fun i : Fin k ↦ (LinearMap.proj i).comp L₁) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hlin c ?_
    ext v
    have hv := DFunLike.congr_fun hc v
    simpa [L₁, D] using hv
  obtain ⟨hk, hsurj⟩ := linearIndependent_surjective_fin L₁ hL₁_lin
  obtain ⟨L₂, e_clm, he_clm⟩ := exists_complement_linearMap_of_surjective hk L₁ hsurj
  let e_dim : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hk)
  let c : OpenPartialHomeomorph M (Fin n → ℝ) := chartAt (Fin n → ℝ) p
  let y₀ : Fin n → ℝ := c p
  let g : Fin (n - k) → M → ℝ := fun j x ↦ L₂ (c x) j
  let Ψ : M → (Fin n → ℝ) := fun x ↦
    (Fin.append (fun i ↦ f i x) (fun j ↦ g j x)) ∘ e_dim.symm
  let F : (Fin n → ℝ) → (Fin n → ℝ) := Ψ ∘ c.symm
  let V : Set (Fin n → ℝ) := c.target ∩ c.symm ⁻¹' U₀
  have hV_open : IsOpen V :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hU₀
  have hy₀V : y₀ ∈ V := ⟨c.map_source (mem_chart_source _ p), by
    simpa [y₀, c.left_inv (mem_chart_source _ p)] using hpU₀⟩
  have h_one_le : (1 : ℕ∞ω) ≤ r := ENat.one_le_iff_ne_zero_withTop.mpr hr0
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 1 M := IsManifold.of_le h_one_le
  have hF_coord : ∀ y ∈ c.target, F y =
      (Fin.append (fun i ↦ f i (c.symm y)) (fun j ↦ L₂ y j)) ∘ e_dim.symm := by
    intro y hy
    ext a
    simp only [F, Ψ, g, Function.comp_apply, c.right_inv hy]
  have hf_local : ∀ i : Fin k, ContDiffOn ℝ r (fun y ↦ f i (c.symm y)) V := by
    intro i
    rw [← contMDiffOn_iff_contDiffOn]
    have hc_symm : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r c.symm V :=
      (contMDiffOn_chart_symm (x := p)).mono Set.inter_subset_left
    exact (hf i).comp hc_symm (fun _ hy ↦ hy.2)
  have hL₂_diff : ∀ j : Fin (n - k), ContDiff ℝ r (fun y ↦ L₂ y j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp L₂.toContinuousLinearMap).contDiff
  let P_coord : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦
    (Fin.append (fun i ↦ f i (c.symm y)) (fun j ↦ L₂ y j)) ∘ e_dim.symm
  have hP_contDiffOn : ContDiffOn ℝ r P_coord V := by
    rw [contDiffOn_pi]
    intro a
    obtain ⟨s, rfl⟩ := e_dim.surjective a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) s
    · have heq : (fun y ↦ P_coord y (e_dim (Fin.castAdd (n - k) i))) =
          fun y ↦ f i (c.symm y) := by
        ext y
        simp [P_coord, Equiv.symm_apply_apply, Fin.append_left]
      rw [heq]
      exact hf_local i
    · have heq : (fun y ↦ P_coord y (e_dim (Fin.natAdd k j))) = fun y ↦ L₂ y j := by
        ext y
        simp [P_coord, Equiv.symm_apply_apply, Fin.append_right]
      rw [heq]
      exact (hL₂_diff j).contDiffOn
  have hF_contDiffOn : ContDiffOn ℝ r F V :=
    hP_contDiffOn.congr (fun y hy ↦ hF_coord y hy.1)
  have hF_contDiffAt : ContDiffAt ℝ r F y₀ :=
    hF_contDiffOn.contDiffAt (hV_open.mem_nhds hy₀V)
  have hF_fderiv : HasFDerivAt F (e_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y₀ := by
    have hpi : (e_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
        ContinuousLinearMap.pi fun a ↦
          ContinuousLinearMap.proj (R := ℝ) a ∘L (e_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
      ext v a
      rfl
    rw [hpi, hasFDerivAt_pi]
    intro a
    obtain ⟨s, rfl⟩ := e_dim.surjective a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) s
    · have hfi_at : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) p :=
        (hf i).contMDiffAt (hU₀.mem_nhds hpU₀)
      have hfi_mdiff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p :=
        hfi_at.mdifferentiableAt hr0
      have hmf := hfi_mdiff.hasMFDerivAt
      have hfderiv_i : HasFDerivAt (fun y ↦ f i (c.symm y)) (D i) y₀ := by
        have hwithin := hmf.2
        simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Set.range_id,
          hasFDerivWithinAt_univ] at hwithin
        convert hwithin
        · simp [OpenPartialHomeomorph.extend, chartAt_self_eq, c]
        · rfl
        · simp [OpenPartialHomeomorph.extend, y₀, c]
      have hcoord : (fun y ↦ F y (e_dim (Fin.castAdd (n - k) i))) =
          fun y ↦ f i (c.symm y) := by
        ext y
        simp [F, Ψ, Equiv.symm_apply_apply, Fin.append_left]
      have hproj : ContinuousLinearMap.proj (R := ℝ) (e_dim (Fin.castAdd (n - k) i)) ∘L
          (e_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = D i := by
        ext v
        simp [he_clm, e_dim, Fin.append_left, L₁]
      rw [hcoord, hproj]
      exact hfderiv_i
    · have hcoord_ev : (fun y ↦ F y (e_dim (Fin.natAdd k j))) =ᶠ[𝓝 y₀] fun y ↦ L₂ y j := by
        filter_upwards [c.open_target.mem_nhds hy₀V.1] with y hy
        simp [hF_coord y hy, Equiv.symm_apply_apply, Fin.append_right]
      have hproj : ContinuousLinearMap.proj (R := ℝ) (e_dim (Fin.natAdd k j)) ∘L
          (e_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
            (ContinuousLinearMap.proj (R := ℝ) j).comp L₂.toContinuousLinearMap := by
        ext v
        simp [he_clm, e_dim, Fin.append_right]
      have hlin_deriv : HasFDerivAt (fun y ↦ L₂ y j)
          ((ContinuousLinearMap.proj (R := ℝ) j).comp L₂.toContinuousLinearMap) y₀ :=
        ((ContinuousLinearMap.proj (R := ℝ) j).comp L₂.toContinuousLinearMap).hasFDerivAt
      rw [hproj]
      exact hlin_deriv.congr_of_eventuallyEq hcoord_ev
  let e_loc := hF_contDiffAt.toOpenPartialHomeomorph F hF_fderiv hr0
  have hderiv_cont : ContinuousOn (fderiv ℝ F) V := by
    have hc := hF_contDiffOn.continuousOn_fderivWithin hV_open.uniqueDiffOn h_one_le
    refine hc.congr fun y hy ↦ ?_
    exact (fderivWithin_of_isOpen hV_open hy).symm
  let W₁ : Set (Fin n → ℝ) :=
    V ∩ (fderiv ℝ F) ⁻¹' {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) | T.IsInvertible}
  have hW₁_open : IsOpen W₁ :=
    hderiv_cont.isOpen_inter_preimage hV_open ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hy₀W₁ : y₀ ∈ W₁ := by
    refine ⟨hy₀V, ?_⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hF_fderiv.fderiv]
    exact ⟨e_clm, rfl⟩
  let W₀ : Set (Fin n → ℝ) := e_loc.source ∩ W₁
  have hW₀_open : IsOpen W₀ := e_loc.open_source.inter hW₁_open
  have hy₀W₀ : y₀ ∈ W₀ :=
    ⟨hF_contDiffAt.mem_toOpenPartialHomeomorph_source hF_fderiv hr0, hy₀W₁⟩
  let e_shrunk := e_loc.restrOpen W₀ hW₀_open
  let φ : OpenPartialHomeomorph M (Fin n → ℝ) := c.trans e_shrunk
  have hp_src : p ∈ φ.source := by
    refine ⟨mem_chart_source _ p, ?_⟩
    exact ⟨hy₀W₀.1, hy₀W₀⟩
  have hφ_sub : φ.source ⊆ U₀ := by
    intro x hx
    have hcx : c x ∈ V := (hx.2.2).2.1
    simpa [c.left_inv hx.1] using hcx.2
  have he_src : ContDiffOn ℝ r e_shrunk e_shrunk.source := by
    have hsub : e_shrunk.source ⊆ V := fun y hy ↦ hy.2.2.1
    exact (hF_contDiffOn.mono hsub).congr fun y _ ↦ rfl
  have he_tgt : ContDiffOn ℝ r e_shrunk.symm e_shrunk.target := by
    intro z hz
    have hzt : z ∈ e_loc.target := hz.1
    have hysrc : e_loc.symm z ∈ W₀ := hz.2
    have hyV : e_loc.symm z ∈ V := hysrc.2.1
    obtain ⟨f'y, hf'y⟩ := hysrc.2.2
    have hF_at : ContDiffAt ℝ r F (e_loc.symm z) :=
      hF_contDiffOn.contDiffAt (hV_open.mem_nhds hyV)
    have hF_deriv_at : HasFDerivAt F (f'y : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (e_loc.symm z) := by
      rw [hf'y]
      exact (hF_at.differentiableAt hr0).hasFDerivAt
    have hsymm_at : ContDiffAt ℝ r e_loc.symm z :=
      e_loc.contDiffAt_symm hzt hF_deriv_at hF_at
    exact hsymm_at.contDiffWithinAt
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) r M := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r e_shrunk e_shrunk.source :=
        he_src.contMDiffOn
      have h2 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r c φ.source :=
        (contMDiffOn_chart (x := p)).mono fun _ hx ↦ hx.1
      exact h1.comp h2 fun _ hx ↦ hx.2
    · have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r c.symm c.target :=
        contMDiffOn_chart_symm (x := p)
      have h2 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r e_shrunk.symm φ.target :=
        he_tgt.contMDiffOn.mono fun _ hz ↦ hz.1
      exact h1.comp h2 fun _ hz ↦ hz.2
  have hg_smooth : ∀ j : Fin (n - k),
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (g j) φ.source := by
    intro j
    have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (fun y ↦ L₂ y j) c.target :=
      (hL₂_diff j).contDiffOn.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) r c φ.source :=
      (contMDiffOn_chart (x := p)).mono fun _ hx ↦ hx.1
    exact h1.comp h2 fun _ hx ↦ c.map_source hx.1
  refine ⟨hk, g, φ, hp_src, hφ_sub, hφ_atlas, hg_smooth, fun x hx i ↦ ?_, fun x hx j ↦ ?_⟩
  · have hx_c : c x ∈ c.target := c.map_source hx.1
    have hcast : Fin.castLE hk i = e_dim (Fin.castAdd (n - k) i) := by ext; rfl
    calc
      φ x (Fin.castLE hk i) = e_shrunk (c x) (e_dim (Fin.castAdd (n - k) i)) := by rw [hcast]; rfl
      _ = F (c x) (e_dim (Fin.castAdd (n - k) i)) := rfl
      _ = f i (c.symm (c x)) := by
          rw [hF_coord (c x) hx_c]
          simp [Equiv.symm_apply_apply, Fin.append_left]
      _ = f i x := by rw [c.left_inv hx.1]
  · have hx_c : c x ∈ c.target := c.map_source hx.1
    calc
      φ x (e_dim (Fin.natAdd k j)) = F (c x) (e_dim (Fin.natAdd k j)) := rfl
      _ = L₂ (c x) j := by
          rw [hF_coord (c x) hx_c]
          simp [Equiv.symm_apply_apply, Fin.append_right]
      _ = g j x := rfl

/-- Pointwise `ContMDiffAt` version of `coordinate_chart_completion_manifold` for `r ≠ 0` and
`r ≠ ∞` (covering finite `C^k` classes `k ≥ 1` and the real-analytic class `ω`). -/
theorem coordinate_chart_completion_manifold_at {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {r : ℕ∞ω} [IsManifold 𝓘(ℝ, Fin n → ℝ) r M]
    (hr0 : r ≠ 0) (hr_top : r ≠ ∞) {p : M} {f : Fin k → M → ℝ}
    (hf : ∀ i : Fin k, ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) p)
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦
      (NormedSpace.fromTangentSpace (f i p)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p).comp
          (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) p).symm.toContinuousLinearMap))) :
    ∃ hk : k ≤ n, ∃ (g : Fin (n - k) → M → ℝ) (φ : OpenPartialHomeomorph M (Fin n → ℝ)),
      p ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) r M ∧
      (∀ j : Fin (n - k), ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (g j) φ.source) ∧
      (∀ x ∈ φ.source, ∀ i : Fin k, φ x (Fin.castLE hk i) = f i x) ∧
      (∀ x ∈ φ.source, ∀ j : Fin (n - k),
        φ x (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = g j x) := by
  have hnhds : ∀ i : Fin k, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) U := by
    intro i
    obtain ⟨s, hs, hsm⟩ := (contMDiffAt_iff_contMDiffOn_nhds hr_top).mp (hf i)
    obtain ⟨U, hUs, hUopen, hpU⟩ := mem_nhds_iff.mp hs
    exact ⟨U, hUopen, hpU, hsm.mono hUs⟩
  choose U hUopen hpU hUsm using hnhds
  let U₀ : Set M := ⋂ i : Fin k, U i
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hUopen
  have hpU₀ : p ∈ U₀ := Set.mem_iInter.mpr hpU
  have hf₀ : ∀ i : Fin k, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) U₀ := fun i ↦
    (hUsm i).mono (Set.iInter_subset U i)
  obtain ⟨hk, g, φ, hp_src, _, hφ_atlas, hg, hfi, hgj⟩ :=
    coordinate_chart_completion_manifold hr0 hU₀_open hpU₀ hf₀ hlin
  exact ⟨hk, g, φ, hp_src, hφ_atlas, hg, hfi, hgj⟩

/-- **Euclidean coordinate chart completion (Proposition 2)**:
for `f : Fin k → (Fin n → ℝ) → ℝ` of class `C^r` (`r ≠ 0`) on an open neighborhood `U₀` of `p`
with linearly independent Fréchet derivatives at `p`, there exist an open neighborhood `U ⊆ U₀`
of `p`, complementary `C^r` functions `g`, and a chart `φ : OpenPartialHomeomorph` on `U` with
`C^r` forward and inverse maps matching `(f₁, ..., f_k, g₁, ..., g_{n - k})`. -/
theorem coordinate_chart_completion_euclid {n k : ℕ} {r : ℕ∞ω} (hr0 : r ≠ 0)
    {p : Fin n → ℝ} {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p ∈ U₀)
    {f : Fin k → (Fin n → ℝ) → ℝ}
    (hf : ∀ i : Fin k, ContDiffOn ℝ r (f i) U₀)
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦ fderiv ℝ (f i) p)) :
    ∃ hk : k ≤ n, ∃ (U : Set (Fin n → ℝ)) (g : Fin (n - k) → (Fin n → ℝ) → ℝ)
      (φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ U₀ ∧ φ.source = U ∧
      ContDiffOn ℝ r φ U ∧ ContDiffOn ℝ r φ.symm φ.target ∧
      (∀ j : Fin (n - k), ContDiffOn ℝ r (g j) U) ∧
      (∀ x ∈ U, ∀ i : Fin k, φ x (Fin.castLE hk i) = f i x) ∧
      (∀ x ∈ U, ∀ j : Fin (n - k),
        φ x (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = g j x) := by
  have hmf : ∀ i : Fin k, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) U₀ := fun i ↦
    (hf i).contMDiffOn
  have hlin_m : LinearIndependent ℝ (fun i : Fin k ↦
      (NormedSpace.fromTangentSpace (f i p)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p).comp
          (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) p).symm.toContinuousLinearMap)) := by
    have heq : (fun i : Fin k ↦
        (NormedSpace.fromTangentSpace (f i p)).toContinuousLinearMap.comp
          ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f i) p).comp
            (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) p).symm.toContinuousLinearMap)) =
        fun i : Fin k ↦ fderiv ℝ (f i) p := by
      ext i v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    rw [heq]
    exact hlin
  obtain ⟨hk, g, φ, hp_src, hφ_sub, hφ_atlas, hg, hfi, hgj⟩ :=
    coordinate_chart_completion_manifold hr0 hU₀ hpU₀ hmf hlin_m
  have hφ_cd := (IsManifold.mem_maximalAtlas_iff_contMDiffOn φ).mp hφ_atlas
  refine ⟨hk, φ.source, g, φ, φ.open_source, hp_src, hφ_sub, rfl, ?_, ?_, ?_, hfi, hgj⟩
  · exact contMDiffOn_iff_contDiffOn.mp hφ_cd.1
  · exact contMDiffOn_iff_contDiffOn.mp hφ_cd.2
  · intro j
    exact contMDiffOn_iff_contDiffOn.mp (hg j)

/-- Pointwise `ContDiffAt` Euclidean version of `coordinate_chart_completion_euclid` for `r ≠ 0`
and `r ≠ ∞`. -/
theorem coordinate_chart_completion_euclid_at {n k : ℕ} {r : ℕ∞ω} (hr0 : r ≠ 0) (hr_top : r ≠ ∞)
    {p : Fin n → ℝ} {f : Fin k → (Fin n → ℝ) → ℝ}
    (hf : ∀ i : Fin k, ContDiffAt ℝ r (f i) p)
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦ fderiv ℝ (f i) p)) :
    ∃ hk : k ≤ n, ∃ (U : Set (Fin n → ℝ)) (g : Fin (n - k) → (Fin n → ℝ) → ℝ)
      (φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)),
      IsOpen U ∧ p ∈ U ∧ φ.source = U ∧
      ContDiffOn ℝ r φ U ∧ ContDiffOn ℝ r φ.symm φ.target ∧
      (∀ j : Fin (n - k), ContDiffOn ℝ r (g j) U) ∧
      (∀ x ∈ U, ∀ i : Fin k, φ x (Fin.castLE hk i) = f i x) ∧
      (∀ x ∈ U, ∀ j : Fin (n - k),
        φ x (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = g j x) := by
  have hnhds : ∀ i : Fin k, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ r (f i) U := by
    intro i
    have hmt : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) r (f i) p := (hf i).contMDiffAt
    obtain ⟨s, hs, hsm⟩ := (contMDiffAt_iff_contMDiffOn_nhds hr_top).mp hmt
    obtain ⟨U, hUs, hUopen, hpU⟩ := mem_nhds_iff.mp hs
    exact ⟨U, hUopen, hpU, (contMDiffOn_iff_contDiffOn.mp hsm).mono hUs⟩
  choose U hUopen hpU hUsm using hnhds
  let U₀ : Set (Fin n → ℝ) := ⋂ i : Fin k, U i
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hUopen
  have hpU₀ : p ∈ U₀ := Set.mem_iInter.mpr hpU
  have hf₀ : ∀ i : Fin k, ContDiffOn ℝ r (f i) U₀ := fun i ↦
    (hUsm i).mono (Set.iInter_subset U i)
  obtain ⟨hk, U', g, φ, hU', hpU', _, hsrc, hφ, hφs, hg, hfi, hgj⟩ :=
    coordinate_chart_completion_euclid hr0 hU₀_open hpU₀ hf₀ hlin
  exact ⟨hk, U', g, φ, hU', hpU', hsrc, hφ, hφs, hg, hfi, hgj⟩

end Prop2CoordinateCharts

/-! ### 2. Equivalence of Direct and Sequential OC-DMD (Theorem 3) -/

section DirectSequentialEquivalence

/-- **Exact Frobenius-loss decomposition (Theorem 3, objective identity)**:
evaluating `directOCDMDLoss` on the composite dictionary `S.fullObs`, block-triangular Koopman
matrix `S.fullK`, and padded output matrix `S.fullWh` of a `SeqOCKoopmanRep` equals the exact
sum of the three sequential OC-DMD stage losses (`seqOCDMDStateLoss`, `seqOCDMDClosureLoss`,
and `seqOCDMDOutputLoss`). -/
theorem directOCDMDLoss_eq_seqOCDMDLoss_add {n p N nx ny nxy : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy)
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ) :
    directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh =
      seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ +
      seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ +
      seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ := by
  rw [directOCDMDLoss_def, seqOCDMDStateLoss_def, seqOCDMDClosureLoss_def,
    seqOCDMDOutputLoss_def]
  have hmul : Matrix.fromRows S.fullK S.fullWh * evalObsSnapshots S.fullObs Xp =
      Matrix.fromRows (S.fullK * evalObsSnapshots S.fullObs Xp)
        (S.fullWh * evalObsSnapshots S.fullObs Xp) :=
    Matrix.fromRows_mul S.fullK S.fullWh (evalObsSnapshots S.fullObs Xp)
  have hsub : Matrix.fromRows (evalObsSnapshots S.fullObs Xf) Yp -
      Matrix.fromRows (S.fullK * evalObsSnapshots S.fullObs Xp)
        (S.fullWh * evalObsSnapshots S.fullObs Xp) =
      Matrix.fromRows (evalObsSnapshots S.fullObs Xf - S.fullK * evalObsSnapshots S.fullObs Xp)
        (Yp - S.fullWh * evalObsSnapshots S.fullObs Xp) := by
    ext (i | i) j <;> simp
  rw [hmul, hsub, frobenius_norm_sq_fromRows]
  have hout : S.fullWh * evalObsSnapshots S.fullObs Xp =
      S.Wh₁ * evalObsSnapshots (fun x ↦ Fin.append (stateInclusiveObs S.φx x) (S.φy x)) Xp := by
    ext i k
    change (S.fullWh *ᵥ S.fullObs (fun r ↦ Xp r k)) i =
      (S.Wh₁ *ᵥ Fin.append (stateInclusiveObs S.φx (fun r ↦ Xp r k))
        (S.φy (fun r ↦ Xp r k))) i
    rw [S.fullWh_mulVec_fullObs]
  rw [hout]
  have hKsplit : ‖evalObsSnapshots S.fullObs Xf - S.fullK * evalObsSnapshots S.fullObs Xp‖ ^ 2 =
      ‖evalObsSnapshots (stateInclusiveObs S.φx) Xf -
          S.K₁ * evalObsSnapshots (stateInclusiveObs S.φx) Xp‖ ^ 2 +
        ‖evalObsSnapshots (fun x ↦ Fin.append (S.φy x) (S.φxy x)) Xf -
          S.K₂ * evalObsSnapshots (fun x ↦ Fin.append (stateInclusiveObs S.φx x)
            (Fin.append (S.φy x) (S.φxy x))) Xp‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    rw [Fin.sum_univ_add (a := n + nx)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : evalObsSnapshots S.fullObs Xf (Fin.castAdd (ny + nxy) i) k =
          evalObsSnapshots (stateInclusiveObs S.φx) Xf i k := by
        rw [evalObsSnapshots_apply, evalObsSnapshots_apply, S.fullObs_def, Fin.append_left]
      have h2 : (S.fullK * evalObsSnapshots S.fullObs Xp) (Fin.castAdd (ny + nxy) i) k =
          (S.K₁ * evalObsSnapshots (stateInclusiveObs S.φx) Xp) i k := by
        change (S.fullK *ᵥ S.fullObs (fun r ↦ Xp r k)) (Fin.castAdd (ny + nxy) i) =
          (S.K₁ *ᵥ stateInclusiveObs S.φx (fun r ↦ Xp r k)) i
        rw [S.fullK_mulVec_fullObs, Fin.append_left]
      rw [Matrix.sub_apply, Matrix.sub_apply, h1, h2]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : evalObsSnapshots S.fullObs Xf (Fin.natAdd (n + nx) j) k =
          evalObsSnapshots (fun x ↦ Fin.append (S.φy x) (S.φxy x)) Xf j k := by
        rw [evalObsSnapshots_apply, evalObsSnapshots_apply, S.fullObs_def, Fin.append_right]
      have h2 : (S.fullK * evalObsSnapshots S.fullObs Xp) (Fin.natAdd (n + nx) j) k =
          (S.K₂ * evalObsSnapshots (fun x ↦ Fin.append (stateInclusiveObs S.φx x)
            (Fin.append (S.φy x) (S.φxy x))) Xp) j k := by
        change (S.fullK *ᵥ S.fullObs (fun r ↦ Xp r k)) (Fin.natAdd (n + nx) j) =
          (S.K₂ *ᵥ Fin.append (stateInclusiveObs S.φx (fun r ↦ Xp r k))
            (Fin.append (S.φy (fun r ↦ Xp r k)) (S.φxy (fun r ↦ Xp r k)))) j
        rw [S.fullK_mulVec_fullObs, Fin.append_right]
        rfl
      rw [Matrix.sub_apply, Matrix.sub_apply, h1, h2]
  rw [hKsplit, add_assoc]

/-- **Simultaneous zero-loss equivalence**: the direct OC-DMD loss of `S.toOCKoopmanRep` vanishes
if and only if all three sequential OC-DMD stage losses vanish. -/
theorem directOCDMDLoss_eq_zero_iff_seqOCDMDLosses_zero {n p N nx ny nxy : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy)
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ) :
    directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 ↔
      seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
      seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 ∧
      seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0 := by
  rw [directOCDMDLoss_eq_seqOCDMDLoss_add]
  have h1 : 0 ≤ seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ := sq_nonneg _
  have h2 : 0 ≤ seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ := sq_nonneg _
  have h3 : 0 ≤ seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ := sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2, and_assoc]

private theorem linearIndependent_mulVec_eq_zero {n d m : ℕ} {M : Set (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → (Fin d → ℝ)}
    (hlin : LinearIndependent ℝ (fun k : Fin d ↦ fun x : M ↦ ψ x.1 k))
    {W : Matrix (Fin m) (Fin d) ℝ} (hW : ∀ x ∈ M, W *ᵥ ψ x = 0) :
    W = 0 := by
  ext i k
  have hsum : ∑ j : Fin d, W i j • (fun x : M ↦ ψ x.1 j) = 0 := by
    ext x
    have hx := congrFun (hW x.1 x.2) i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
  exact (Fintype.linearIndependent_iff.mp hlin) (W i) hsum k

private theorem linearIndependent_of_obs_eq_mulVec_reindex {n d₁ d₂ : ℕ} {M : Set (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → (Fin d₂ → ℝ)}
    (hlin : LinearIndependent ℝ (fun k : Fin d₂ ↦ fun x : M ↦ ψ x.1 k))
    {A : Matrix (Fin d₂) (Fin d₂) ℝ} (hA : IsUnit A.det)
    (e : Fin d₁ ≃ Fin d₂) (obs : (Fin n → ℝ) → (Fin d₁ → ℝ))
    (hobs : ∀ x ∈ M, obs x = (A *ᵥ ψ x) ∘ e) :
    LinearIndependent ℝ (fun k : Fin d₁ ↦ fun x : M ↦ obs x.1 k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  let c' : Fin d₂ → ℝ := (fun j ↦ c (e.symm j)) ᵥ* A
  have hsum : ∑ q : Fin d₂, c' q • (fun x : M ↦ ψ x.1 q) = 0 := by
    ext x
    have hcx := congrFun hc x
    have hdot1 : (∑ q : Fin d₂, c' q * ψ x.1 q) =
        ∑ j : Fin d₂, c (e.symm j) * (A *ᵥ ψ x.1) j := by
      simpa [c', dotProduct] using (Matrix.dotProduct_mulVec (fun j ↦ c (e.symm j)) A (ψ x.1)).symm
    have hdot2 : (∑ j : Fin d₂, c (e.symm j) * (A *ᵥ ψ x.1) j) =
        ∑ i : Fin d₁, c i * obs x.1 i := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.symm_apply_apply, congrFun (hobs x.1 x.2) i, Function.comp_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcx ⊢
    rw [hdot1, hdot2, hcx]
  have hc' : c' = 0 := by
    ext q
    exact (Fintype.linearIndependent_iff.mp hlin) c' hsum q
  have hce : (fun j ↦ c (e.symm j)) = 0 := by
    calc
      (fun j ↦ c (e.symm j)) = (fun j ↦ c (e.symm j)) ᵥ* 1 := (Matrix.vecMul_one _).symm
      _ = (fun j ↦ c (e.symm j)) ᵥ* (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA]
      _ = c' ᵥ* A⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hc', Matrix.zero_vecMul]
  simpa [Equiv.symm_apply_apply] using congrFun hce (e k)

private theorem exists_invertible_completion_rows {r d : ℕ}
    (B : Matrix (Fin r) (Fin d) ℝ) (hB : B.rank = r) :
    ∃ hr : r ≤ d, ∃ C : Matrix (Fin (d - r)) (Fin d) ℝ,
      IsUnit ((Matrix.fromRows B C).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm id).det := by
  have hcard : Fintype.card (Fin r) = (Set.range B.row).finrank ℝ := by
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, hB, Fintype.card_fin]
  have hrow : LinearIndependent ℝ B.row := linearIndependent_iff_card_eq_finrank_span.mpr hcard
  have hr : r ≤ d := by
    have hle := hrow.fintype_card_le_finrank
    simpa using hle
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range B.row)
  have hS_fin : Module.finrank ℝ S = r := by
    rw [finrank_span_eq_card hrow, Fintype.card_fin]
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl S
  have hW_fin : Module.finrank ℝ W = d - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hS_fin, Module.finrank_fin_fun] at hsum
    omega
  let bW := Module.finBasisOfFinrankEq ℝ W hW_fin
  let C : Matrix (Fin (d - r)) (Fin d) ℝ := Matrix.of fun j k ↦ (bW j).1 k
  let e_row : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let T : Matrix (Fin d) (Fin d) ℝ := (Matrix.fromRows B C).submatrix e_row.symm id
  have hT_row : LinearIndependent ℝ T.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let u : Fin d → ℝ := ∑ i : Fin r, c (e_row (Sum.inl i)) • B.row i
    let v : Fin d → ℝ := ∑ j : Fin (d - r), c (e_row (Sum.inr j)) • (bW j).1
    have huS : u ∈ S := Submodule.sum_mem S fun i _ ↦
      Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩)
    have hvW : v ∈ W := by
      have hv_eq : v = ((∑ j : Fin (d - r), c (e_row (Sum.inr j)) • bW j : W) : Fin d → ℝ) := by
        simp [v]
      rw [hv_eq]
      exact Submodule.coe_mem _
    have huv : u + v = 0 := by
      have hsum : ∑ x : Fin d, c x • T.row x = u + v := by
        rw [← Equiv.sum_comp e_row, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow_i : T.row (e_row (Sum.inl i)) = B.row i := by
            ext k; simp [T, Matrix.row, Equiv.symm_apply_apply]
          rw [hrow_i]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hrow_j : T.row (e_row (Sum.inr j)) = (bW j).1 := by
            ext k; simp [T, C, Matrix.row, Equiv.symm_apply_apply]
          rw [hrow_j]
      rwa [← hsum]
    have hu_bot : u ∈ S ⊓ W := ⟨huS, (eq_neg_of_add_eq_zero_left huv) ▸ W.neg_mem hvW⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hu_bot
    have hv_zero : v = 0 := by rwa [hu_bot, zero_add] at huv
    have hc₁ : ∀ i : Fin r, c (e_row (Sum.inl i)) = 0 :=
      (Fintype.linearIndependent_iff.mp hrow) _ hu_bot
    have hc₂ : ∀ j : Fin (d - r), c (e_row (Sum.inr j)) = 0 := by
      have hv' : (∑ j : Fin (d - r), c (e_row (Sum.inr j)) • bW j : W) = 0 := by
        ext k
        have hkv := congrFun hv_zero k
        simpa [v] using hkv
      exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) _ hv'
    obtain ⟨si | sj, rfl⟩ := e_row.surjective a
    · exact hc₁ si
    · exact hc₂ sj
  exact ⟨hr, C,
    (Matrix.isUnit_iff_isUnit_det T).mp (Matrix.linearIndependent_row_iff_isUnit.mp hT_row)⟩

private theorem blockDiag_one_isUnit_det {n d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : IsUnit T.det) :
    IsUnit ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).det := by
  rw [Matrix.det_submatrix_equiv_self finSumFinEquiv.symm, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]
  exact hT

private theorem blockDiag_one_inv {n d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (hT : IsUnit T.det) :
    ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)⁻¹ =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T⁻¹).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_nonsing_inv T hT]
  ext r c
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective r <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective c
  · simp [Matrix.one_apply]
  · simp only [add_zero, Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.fromBlocks_one,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, ne_eq, reduceCtorEq,
      not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp; omega)).symm
  · simp only [add_zero, Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.fromBlocks_one,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd, ne_eq, reduceCtorEq,
      not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp; omega)).symm
  · simp [Matrix.one_apply]

private lemma blockDiag_mulVec_stateInclusive {n d : ℕ}
    (T : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ) :
    ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) *ᵥ stateInclusiveObs φ x =
      stateInclusiveObs (fun z ↦ T *ᵥ φ z) x := by
  ext a
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a
  · simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [Matrix.one_apply]
  · simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp
    rfl

private lemma blockDiag_conj_fromBlocks {n d : ℕ}
    (T : Matrix (Fin d) (Fin d) ℝ) (hT : IsUnit T.det)
    (K : Matrix (Fin (n + d)) (Fin (n + d)) ℝ) :
    let A := (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    (A * K * A⁻¹).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (K.submatrix (Fin.castAdd d) (Fin.castAdd d))
        (K.submatrix (Fin.castAdd d) (Fin.natAdd n) * T⁻¹)
        (T * K.submatrix (Fin.natAdd n) (Fin.castAdd d))
        (T * K.submatrix (Fin.natAdd n) (Fin.natAdd n) * T⁻¹) := by
  intro A
  have hAinv := blockDiag_one_inv (n := n) T hT
  have hKblk : K.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (K.submatrix (Fin.castAdd d) (Fin.castAdd d))
        (K.submatrix (Fin.castAdd d) (Fin.natAdd n))
        (K.submatrix (Fin.natAdd n) (Fin.castAdd d))
        (K.submatrix (Fin.natAdd n) (Fin.natAdd n)) := by
    ext (i | j) (i' | j') <;> rfl
  have h1 : (A * K).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T *
        K.submatrix finSumFinEquiv finSumFinEquiv := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [A, finSumFinEquiv.symm_apply_apply]
  have hsL : ∀ a₁ : Fin n, finSumFinEquiv.symm (Fin.castAdd d a₁) = Sum.inl a₁ := fun _ ↦
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have hsR : ∀ a₂ : Fin d, finSumFinEquiv.symm (Fin.natAdd n a₂) = Sum.inr a₂ := fun _ ↦
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have h2 : (A * K * A⁻¹).submatrix finSumFinEquiv finSumFinEquiv =
      (A * K).submatrix finSumFinEquiv finSumFinEquiv *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T⁻¹ := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, hAinv]
    rw [Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
    · simp [Matrix.submatrix_apply, hsL]
    · simp [Matrix.submatrix_apply, hsR]
  rw [h2, h1, hKblk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- **Forward direction of Theorem 3**: every sequential OC-KO representation `S` induces a
direct OC-KO representation `S.toOCKoopmanRep` satisfying the Koopman and output equations on `M`
and achieving zero direct and sequential OC-DMD losses on any snapshot matrices generated from `M`
via `f` and `h`. -/
theorem seqOCKoopmanRep_to_direct {n p N nx ny nxy : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy)
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (hXp : ∀ k : Fin N, (fun i ↦ Xp i k) ∈ M)
    (hXf : ∀ k : Fin N, (fun i ↦ Xf i k) = f (fun i ↦ Xp i k))
    (hYp : ∀ k : Fin N, (fun r ↦ Yp r k) = h (fun i ↦ Xp i k)) :
    (∀ x ∈ M, S.toOCKoopmanRep.ψ (f x) = S.toOCKoopmanRep.K *ᵥ S.toOCKoopmanRep.ψ x) ∧
    (∀ x ∈ M, h x = S.toOCKoopmanRep.Wh *ᵥ S.toOCKoopmanRep.ψ x) ∧
    directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 ∧
    seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
    seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 ∧
    seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0 := by
  have hseq := S.seqOCDMD_losses_zero Xp Xf Yp hXp hXf hYp
  exact ⟨S.toOCKoopmanRep.koopman_eq, S.toOCKoopmanRep.output_eq, hseq.2.2.2, hseq.1, hseq.2.2.1,
    hseq.2.1⟩

/-- **Step 1 of Theorem 3 (state-dynamics block decoupling)**:
given a minimal state-inclusive direct OC-KO representation `R` with dictionary `[x, φ_{y*}(x)]`
on a forward-invariant set `M`, and a full-row-rank state-dynamics sub-dictionary
`φ_x(x) = T₁₁ φ_{y*}(x)` satisfying `stateInclusiveObs φ_x (f x) = K₁ *ᵥ stateInclusiveObs φ_x x`
on `M`, `T₁₁` extends to an invertible matrix `T₁ = [T₁₁; T₁₂]` whose inverse `[T₁_inv₁ | T₁_inv₂]`
decouples the state dynamics (`Kt₁₂ * T₁_inv₂ = 0` and `T₁₁ * Kt₂₂ * T₁_inv₂ = 0`), expresses
`K₁` in block form, and puts the remaining observables `phiTilde_y = T₁₂ φ_{y*}` and output `h`
into block-triangular form. -/
theorem direct_ocKoopmanRep_step1_state_split {n p nystar nx : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + nystar)) (hf : Set.MapsTo f M M)
    (φystar : (Fin n → ℝ) → (Fin nystar → ℝ)) (hψ : R.ψ = stateInclusiveObs φystar)
    (hlin : LinearIndependent ℝ (fun k : Fin (n + nystar) ↦ fun x : M ↦ R.ψ x.1 k))
    (T₁₁ : Matrix (Fin nx) (Fin nystar) ℝ) (hT₁₁ : T₁₁.rank = nx)
    (φx : (Fin n → ℝ) → (Fin nx → ℝ)) (hφx : ∀ x ∈ M, φx x = T₁₁ *ᵥ φystar x)
    (K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ)
    (hK₁ : ∀ x ∈ M, stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x) :
    ∃ hnx : nx ≤ nystar, ∃ T₁₂ : Matrix (Fin (nystar - nx)) (Fin nystar) ℝ,
      let e_row : Fin nx ⊕ Fin (nystar - nx) ≃ Fin nystar :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnx))
      let T₁ : Matrix (Fin nystar) (Fin nystar) ℝ :=
        (Matrix.fromRows T₁₁ T₁₂).submatrix e_row.symm id
      let T₁_inv₁ : Matrix (Fin nystar) (Fin nx) ℝ := T₁⁻¹.submatrix id (e_row ∘ Sum.inl)
      let T₁_inv₂ : Matrix (Fin nystar) (Fin (nystar - nx)) ℝ :=
        T₁⁻¹.submatrix id (e_row ∘ Sum.inr)
      let Kt₁₁ : Matrix (Fin n) (Fin n) ℝ :=
        R.K.submatrix (Fin.castAdd nystar) (Fin.castAdd nystar)
      let Kt₁₂ : Matrix (Fin n) (Fin nystar) ℝ :=
        R.K.submatrix (Fin.castAdd nystar) (Fin.natAdd n)
      let Kt₂₁ : Matrix (Fin nystar) (Fin n) ℝ :=
        R.K.submatrix (Fin.natAdd n) (Fin.castAdd nystar)
      let Kt₂₂ : Matrix (Fin nystar) (Fin nystar) ℝ :=
        R.K.submatrix (Fin.natAdd n) (Fin.natAdd n)
      let phiTilde_y : (Fin n → ℝ) → (Fin (nystar - nx) → ℝ) := fun x ↦ T₁₂ *ᵥ φystar x
      IsUnit T₁.det ∧
      Kt₁₂ * T₁_inv₂ = 0 ∧
      T₁₁ * Kt₂₂ * T₁_inv₂ = 0 ∧
      K₁.submatrix (Fin.castAdd nx) (Fin.castAdd nx) = Kt₁₁ ∧
      K₁.submatrix (Fin.castAdd nx) (Fin.natAdd n) = Kt₁₂ * T₁_inv₁ ∧
      K₁.submatrix (Fin.natAdd n) (Fin.castAdd nx) = T₁₁ * Kt₂₁ ∧
      K₁.submatrix (Fin.natAdd n) (Fin.natAdd n) = T₁₁ * Kt₂₂ * T₁_inv₁ ∧
      (∃ K₂_mid : Matrix (Fin (nystar - nx)) (Fin (n + nx + (nystar - nx))) ℝ,
        ∀ x ∈ M, phiTilde_y (f x) = K₂_mid *ᵥ Fin.append (stateInclusiveObs φx x) (phiTilde_y x)) ∧
      (∃ Wh_mid : Matrix (Fin p) (Fin (n + nx + (nystar - nx))) ℝ,
        ∀ x ∈ M, h x = Wh_mid *ᵥ Fin.append (stateInclusiveObs φx x) (phiTilde_y x)) := by
  obtain ⟨hnx, T₁₂, hT₁⟩ := exists_invertible_completion_rows T₁₁ hT₁₁
  let e_row : Fin nx ⊕ Fin (nystar - nx) ≃ Fin nystar :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnx))
  let T₁ : Matrix (Fin nystar) (Fin nystar) ℝ := (Matrix.fromRows T₁₁ T₁₂).submatrix e_row.symm id
  let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T₁).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hA_unit : IsUnit A.det := blockDiag_one_isUnit_det T₁ hT₁
  let e_all : Fin (n + nx + (nystar - nx)) ≃ Fin (n + nystar) := finCongr (by omega)
  let phiTilde_y : (Fin n → ℝ) → (Fin (nystar - nx) → ℝ) := fun x ↦ T₁₂ *ᵥ φystar x
  let obs_mid : (Fin n → ℝ) → (Fin (n + nx + (nystar - nx)) → ℝ) := fun x ↦
    Fin.append (stateInclusiveObs φx x) (phiTilde_y x)
  have h_obs_mid : ∀ x ∈ M, obs_mid x = (A *ᵥ R.ψ x) ∘ e_all := by
    intro x hx
    have hA_mul : A *ᵥ R.ψ x = stateInclusiveObs (fun z ↦ T₁ *ᵥ φystar z) x := by
      rw [hψ]; exact blockDiag_mulVec_stateInclusive T₁ φystar x
    rw [hA_mul]
    ext a
    refine Fin.addCases (fun b ↦ ?_) (fun l ↦ ?_) a
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
      · have hL : e_all (Fin.castAdd (nystar - nx) (Fin.castAdd nx i)) = Fin.castAdd nystar i := by
          ext; rfl
        rw [Function.comp_apply, hL]
        simp [obs_mid, Fin.append_left]
      · have hM : e_all (Fin.castAdd (nystar - nx) (Fin.natAdd n j)) =
            Fin.natAdd n (e_row (Sum.inl j)) := by ext; rfl
        rw [Function.comp_apply, hM]
        simp [obs_mid, Fin.append_left, hφx x hx, T₁, Matrix.mulVec, dotProduct,
          Equiv.symm_apply_apply]
    · have hR : e_all (Fin.natAdd (n + nx) l) = Fin.natAdd n (e_row (Sum.inr l)) := by
        ext; dsimp [e_all, e_row]; omega
      rw [Function.comp_apply, hR]
      simp [obs_mid, Fin.append_right, phiTilde_y, T₁, Matrix.mulVec, dotProduct,
        Equiv.symm_apply_apply]
  have hlin_mid : LinearIndependent ℝ (fun k : Fin (n + nx + (nystar - nx)) ↦
      fun x : M ↦ obs_mid x.1 k) :=
    linearIndependent_of_obs_eq_mulVec_reindex hlin hA_unit e_all obs_mid h_obs_mid
  let K_mid : Matrix (Fin (n + nx + (nystar - nx))) (Fin (n + nx + (nystar - nx))) ℝ :=
    (A * R.K * A⁻¹).submatrix e_all e_all
  have hK_mid_eq : ∀ x ∈ M, obs_mid (f x) = K_mid *ᵥ obs_mid x := by
    intro x hx
    rw [h_obs_mid (f x) (hf hx), h_obs_mid x hx]
    ext a
    have heq : (A *ᵥ R.ψ (f x)) (e_all a) = ((A * R.K * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) (e_all a) := by
      calc
        (A *ᵥ R.ψ (f x)) (e_all a) = (A *ᵥ (R.K *ᵥ R.ψ x)) (e_all a) := by rw [R.koopman_eq x hx]
        _ = ((A * R.K) *ᵥ R.ψ x) (e_all a) := by rw [Matrix.mulVec_mulVec]
        _ = ((A * R.K * (A⁻¹ * A)) *ᵥ R.ψ x) (e_all a) := by
            rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
        _ = (((A * R.K * A⁻¹) * A) *ᵥ R.ψ x) (e_all a) := by
            rw [Matrix.mul_assoc (A * R.K) A⁻¹ A]
        _ = ((A * R.K * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) (e_all a) := by rw [Matrix.mulVec_mulVec]
    rw [Function.comp_apply, heq]
    simp only [K_mid, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact (Equiv.sum_comp e_all (fun y ↦ (A * R.K * A⁻¹) (e_all a) y * (A *ᵥ R.ψ x) y)).symm
  let K₁_pad : Matrix (Fin (n + nx)) (Fin (n + nx + (nystar - nx))) ℝ :=
    (Matrix.fromCols K₁ (0 : Matrix (Fin (n + nx)) (Fin (nystar - nx)) ℝ)).submatrix
      id finSumFinEquiv.symm
  let K_mid_top : Matrix (Fin (n + nx)) (Fin (n + nx + (nystar - nx))) ℝ :=
    K_mid.submatrix (Fin.castAdd (nystar - nx)) id
  have htop_eq : K_mid_top = K₁_pad := by
    refine sub_eq_zero.mp (linearIndependent_mulVec_eq_zero hlin_mid fun x hx ↦ ?_)
    rw [Matrix.sub_mulVec, sub_eq_zero]
    ext r
    have h1 : (K_mid_top *ᵥ obs_mid x) r = obs_mid (f x) (Fin.castAdd (nystar - nx) r) := by
      have hk := congrFun (hK_mid_eq x hx) (Fin.castAdd (nystar - nx) r)
      simpa [K_mid_top, Matrix.mulVec, dotProduct] using hk.symm
    have h2 : obs_mid (f x) (Fin.castAdd (nystar - nx) r) = stateInclusiveObs φx (f x) r := by
      simp [obs_mid, Fin.append_left]
    have h3 : (K₁_pad *ᵥ obs_mid x) r = (K₁ *ᵥ stateInclusiveObs φx x) r := by
      simp only [K₁_pad, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [obs_mid, Fin.append_left]
    rw [h1, h2, h3, hK₁ x hx]
  let Kt₁₁ := R.K.submatrix (Fin.castAdd nystar) (Fin.castAdd nystar)
  let Kt₁₂ := R.K.submatrix (Fin.castAdd nystar) (Fin.natAdd n)
  let Kt₂₁ := R.K.submatrix (Fin.natAdd n) (Fin.castAdd nystar)
  let Kt₂₂ := R.K.submatrix (Fin.natAdd n) (Fin.natAdd n)
  let T₁_inv₁ : Matrix (Fin nystar) (Fin nx) ℝ := T₁⁻¹.submatrix id (e_row ∘ Sum.inl)
  let T₁_inv₂ : Matrix (Fin nystar) (Fin (nystar - nx)) ℝ := T₁⁻¹.submatrix id (e_row ∘ Sum.inr)
  let M_blk := (A * R.K * A⁻¹).submatrix finSumFinEquiv finSumFinEquiv
  have hM_blk : M_blk =
      Matrix.fromBlocks Kt₁₁ (Kt₁₂ * T₁⁻¹) (T₁ * Kt₂₁) (T₁ * Kt₂₂ * T₁⁻¹) :=
    blockDiag_conj_fromBlocks T₁ hT₁ R.K
  have hcell : ∀ a b, (A * R.K * A⁻¹) a b = M_blk (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) :=
    fun a b ↦ by simp [M_blk]
  have hL : ∀ i : Fin n,
      finSumFinEquiv.symm (e_all (Fin.castAdd (nystar - nx) (Fin.castAdd nx i))) =
        Sum.inl i := fun i ↦ finSumFinEquiv.symm_apply_eq.mpr (by ext; rfl)
  have hM : ∀ j : Fin nx, finSumFinEquiv.symm (e_all (Fin.castAdd (nystar - nx) (Fin.natAdd n j))) =
      Sum.inr (e_row (Sum.inl j)) := fun j ↦ finSumFinEquiv.symm_apply_eq.mpr (by ext; rfl)
  have hR : ∀ l : Fin (nystar - nx), finSumFinEquiv.symm (e_all (Fin.natAdd (n + nx) l)) =
      Sum.inr (e_row (Sum.inr l)) := fun l ↦
    finSumFinEquiv.symm_apply_eq.mpr (by ext; dsimp [e_all, e_row]; omega)
  have hT₁_row : ∀ j : Fin nx, ∀ q : Fin nystar, T₁ (e_row (Sum.inl j)) q = T₁₁ j q := fun j q ↦ by
    simp [T₁, Equiv.symm_apply_apply]
  have hblock₁₁ : K₁.submatrix (Fin.castAdd nx) (Fin.castAdd nx) = Kt₁₁ := by
    ext i i'
    have hc := congrFun (congrFun htop_eq (Fin.castAdd nx i))
      (Fin.castAdd (nystar - nx) (Fin.castAdd nx i'))
    have hs : finSumFinEquiv.symm (Fin.castAdd (nystar - nx) (Fin.castAdd nx i')) =
        Sum.inl (Fin.castAdd nx i') := finSumFinEquiv.symm_apply_eq.mpr rfl
    simpa [K_mid_top, K₁_pad, K_mid, hcell, hL, hM_blk, hs] using hc.symm
  have hblock₁₂ : K₁.submatrix (Fin.castAdd nx) (Fin.natAdd n) = Kt₁₂ * T₁_inv₁ := by
    ext i j'
    have hc := congrFun (congrFun htop_eq (Fin.castAdd nx i))
      (Fin.castAdd (nystar - nx) (Fin.natAdd n j'))
    have hs : finSumFinEquiv.symm (Fin.castAdd (nystar - nx) (Fin.natAdd n j')) =
        Sum.inl (Fin.natAdd n j') := finSumFinEquiv.symm_apply_eq.mpr rfl
    simpa [K_mid_top, K₁_pad, K_mid, hcell, hL, hM, hM_blk, hs, Matrix.mul_apply, T₁_inv₁] using
      hc.symm
  have hdecouple₁ : Kt₁₂ * T₁_inv₂ = 0 := by
    ext i l
    have hc := congrFun (congrFun htop_eq (Fin.castAdd nx i)) (Fin.natAdd (n + nx) l)
    have hs : finSumFinEquiv.symm (Fin.natAdd (n + nx) l) = Sum.inr l :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simpa [K_mid_top, K₁_pad, K_mid, hcell, hL, hR, hM_blk, hs, Matrix.mul_apply, T₁_inv₂] using hc
  have hblock₂₁ : K₁.submatrix (Fin.natAdd n) (Fin.castAdd nx) = T₁₁ * Kt₂₁ := by
    ext j i'
    have hc := congrFun (congrFun htop_eq (Fin.natAdd n j))
      (Fin.castAdd (nystar - nx) (Fin.castAdd nx i'))
    have hs : finSumFinEquiv.symm (Fin.castAdd (nystar - nx) (Fin.castAdd nx i')) =
        Sum.inl (Fin.castAdd nx i') := finSumFinEquiv.symm_apply_eq.mpr rfl
    simpa [K_mid_top, K₁_pad, K_mid, hcell, hL, hM, hM_blk, hs, Matrix.mul_apply, hT₁_row] using
      hc.symm
  have hblock₂₂ : K₁.submatrix (Fin.natAdd n) (Fin.natAdd n) = T₁₁ * Kt₂₂ * T₁_inv₁ := by
    ext j j'
    have hc := congrFun (congrFun htop_eq (Fin.natAdd n j))
      (Fin.castAdd (nystar - nx) (Fin.natAdd n j'))
    have hs : finSumFinEquiv.symm (Fin.castAdd (nystar - nx) (Fin.natAdd n j')) =
        Sum.inl (Fin.natAdd n j') := finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [K_mid_top, K₁_pad, K_mid, Matrix.submatrix_apply, id_eq, hcell, hM, hM_blk, hs,
      Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl] at hc
    dsimp only [Matrix.submatrix_apply]
    rw [← hc]
    simp only [Matrix.mul_apply, hT₁_row, T₁_inv₁, Matrix.submatrix_apply, id_eq,
      Function.comp_apply, Finset.sum_mul]
  have hdecouple₂ : T₁₁ * Kt₂₂ * T₁_inv₂ = 0 := by
    ext j l
    have hc := congrFun (congrFun htop_eq (Fin.natAdd n j)) (Fin.natAdd (n + nx) l)
    have hs : finSumFinEquiv.symm (Fin.natAdd (n + nx) l) = Sum.inr l :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [K_mid_top, K₁_pad, K_mid, Matrix.submatrix_apply, id_eq, hcell, hM, hR, hM_blk, hs,
      Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inr, Matrix.zero_apply] at hc
    dsimp only [Matrix.zero_apply]
    rw [← hc]
    simp only [Matrix.mul_apply, hT₁_row, T₁_inv₂, Matrix.submatrix_apply, id_eq,
      Function.comp_apply, Finset.sum_mul]
  let K₂_mid : Matrix (Fin (nystar - nx)) (Fin (n + nx + (nystar - nx))) ℝ :=
    K_mid.submatrix (Fin.natAdd (n + nx)) id
  have hK₂_mid : ∀ x ∈ M,
      phiTilde_y (f x) = K₂_mid *ᵥ Fin.append (stateInclusiveObs φx x) (phiTilde_y x) := by
    intro x hx; ext l
    have hk := congrFun (hK_mid_eq x hx) (Fin.natAdd (n + nx) l)
    simpa [obs_mid, K₂_mid, Fin.append_right, Matrix.mulVec, dotProduct] using hk
  let Wh_mid : Matrix (Fin p) (Fin (n + nx + (nystar - nx))) ℝ :=
    (R.Wh * A⁻¹).submatrix id e_all
  have hWh_mid : ∀ x ∈ M, h x = Wh_mid *ᵥ Fin.append (stateInclusiveObs φx x) (phiTilde_y x) := by
    intro x hx
    change h x = Wh_mid *ᵥ obs_mid x
    rw [R.output_eq x hx, h_obs_mid x hx]
    ext r
    have heq : (R.Wh *ᵥ R.ψ x) r = ((R.Wh * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) r := by
      calc
        (R.Wh *ᵥ R.ψ x) r = ((R.Wh * (A⁻¹ * A)) *ᵥ R.ψ x) r := by
          rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
        _ = (((R.Wh * A⁻¹) * A) *ᵥ R.ψ x) r := by rw [Matrix.mul_assoc]
        _ = ((R.Wh * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) r := by rw [Matrix.mulVec_mulVec]
    rw [heq]
    simp only [Wh_mid, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact (Equiv.sum_comp e_all (fun y ↦ (R.Wh * A⁻¹) r y * (A *ᵥ R.ψ x) y)).symm
  exact ⟨hnx, T₁₂, hT₁, hdecouple₁, hdecouple₂, hblock₁₁, hblock₁₂, hblock₂₁, hblock₂₂,
    ⟨K₂_mid, hK₂_mid⟩, ⟨Wh_mid, hWh_mid⟩⟩

private lemma seq_fullObs_eq_blockDiag_mulVec {n nystar nx ny : ℕ} (hnxy : nx + ny ≤ nystar)
    {M : Set (Fin n → ℝ)} (φystar : (Fin n → ℝ) → (Fin nystar → ℝ))
    (T₁₁ : Matrix (Fin nx) (Fin nystar) ℝ) (L : Matrix (Fin ny) (Fin nystar) ℝ)
    (T₃ : Matrix (Fin (nystar - (nx + ny))) (Fin nystar) ℝ)
    (φx : (Fin n → ℝ) → (Fin nx → ℝ)) (hφx : ∀ x ∈ M, φx x = T₁₁ *ᵥ φystar x)
    (φy : (Fin n → ℝ) → (Fin ny → ℝ)) (hφy : ∀ x ∈ M, φy x = L *ᵥ φystar x) :
    let nxy := nystar - (nx + ny)
    let e_s : Fin (nx + ny + nxy) ≃ Fin nystar := finCongr (Nat.add_sub_of_le hnxy)
    let B : Matrix (Fin (nx + ny)) (Fin nystar) ℝ :=
      (Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id
    let T : Matrix (Fin nystar) (Fin nystar) ℝ :=
      (Matrix.fromRows B T₃).submatrix (finSumFinEquiv.trans e_s).symm id
    let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
    let e : Fin (n + nx + (ny + nxy)) ≃ Fin (n + nystar) := finCongr (by omega)
    ∀ x ∈ M,
      Fin.append (stateInclusiveObs φx x) (Fin.append (φy x) (T₃ *ᵥ φystar x)) =
        (A *ᵥ stateInclusiveObs φystar x) ∘ e := by
  intro nxy e_s B T A e x hx
  rw [blockDiag_mulVec_stateInclusive T φystar x]
  ext a
  let e_row : Fin (nx + ny) ⊕ Fin nxy ≃ Fin nystar := finSumFinEquiv.trans e_s
  have hT_inl : ∀ k q, T (e_row (Sum.inl k)) q = B k q := fun k q ↦ by
    simp [T, e_row, Equiv.symm_apply_apply]
  have hT_inr : ∀ m q, T (e_row (Sum.inr m)) q = T₃ m q := fun m q ↦ by
    simp [T, e_row, Equiv.symm_apply_apply]
  refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
    · have h0 : e (Fin.castAdd (ny + nxy) (Fin.castAdd nx i)) = Fin.castAdd nystar i := by
        ext; rfl
      rw [Function.comp_apply, h0]
      simp [Fin.append_left]
    · have h1 : e (Fin.castAdd (ny + nxy) (Fin.natAdd n j)) =
          Fin.natAdd n (e_row (Sum.inl (finSumFinEquiv (Sum.inl j)))) := by ext; rfl
      rw [Function.comp_apply, h1]
      simp [Fin.append_left, hφx x hx, hT_inl, B, Matrix.mulVec, dotProduct]
  · refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) b
    · have h2 : e (Fin.natAdd (n + nx) (Fin.castAdd nxy l)) =
          Fin.natAdd n (e_row (Sum.inl (finSumFinEquiv (Sum.inr l)))) := by
        simp [Fin.ext_iff, e, e_row, e_s]; omega
      rw [Function.comp_apply, h2]
      simp [Fin.append_right, Fin.append_left, hφy x hx, hT_inl, B, Matrix.mulVec, dotProduct]
    · have h3 : e (Fin.natAdd (n + nx) (Fin.natAdd ny m)) =
          Fin.natAdd n (e_row (Sum.inr m)) := by
        simp [Fin.ext_iff, e, e_row, e_s]; omega
      rw [Function.comp_apply, h3]
      simp [Fin.append_right, hT_inr, Matrix.mulVec, dotProduct]

/-- **Converse direction of Theorem 3 (direct OC-KO to sequential OC-KO)**:
given a minimal state-inclusive direct OC-KO representation `R` with dictionary
`[x, φ_{y*}(x)]` on a forward-invariant set `M`, a state-dynamics sub-dictionary
`φ_x(x) = T₁₁ φ_{y*}(x)` closed under `K₁`, and a complementary output sub-dictionary
`φ_y(x) = L φ_{y*}(x)` (such that `[T₁₁; L]` has full row rank `nx + ny`) capturing `h` via
`Wh₁`, there exists a `SeqOCKoopmanRep M f h nx ny (nystar - (nx + ny))` with exact `φ_x`,
`φ_y`, `K₁`, `Wh₁`, linearly conjugate to `R` via an invertible block-diagonal transformation
fixing `x`, and attaining zero direct and sequential OC-DMD losses on valid snapshot matrices
from `M`. -/
theorem direct_ocKoopmanRep_to_seqOCKoopmanRep {n p nystar nx ny : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + nystar)) (hf : Set.MapsTo f M M)
    (φystar : (Fin n → ℝ) → (Fin nystar → ℝ)) (hψ : R.ψ = stateInclusiveObs φystar)
    (hlin : LinearIndependent ℝ (fun k : Fin (n + nystar) ↦ fun x : M ↦ R.ψ x.1 k))
    (T₁₁ : Matrix (Fin nx) (Fin nystar) ℝ)
    (φx : (Fin n → ℝ) → (Fin nx → ℝ)) (hφx : ∀ x ∈ M, φx x = T₁₁ *ᵥ φystar x)
    (K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ)
    (hK₁ : ∀ x ∈ M, stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x)
    (L : Matrix (Fin ny) (Fin nystar) ℝ)
    (hL : ((Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id).rank = nx + ny)
    (φy : (Fin n → ℝ) → (Fin ny → ℝ)) (hφy : ∀ x ∈ M, φy x = L *ᵥ φystar x)
    (Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ)
    (hWh₁ : ∀ x ∈ M, h x = Wh₁ *ᵥ Fin.append (stateInclusiveObs φx x) (φy x)) :
    ∃ hnxy : nx + ny ≤ nystar,
      ∃ (S : SeqOCKoopmanRep M f h nx ny (nystar - (nx + ny)))
        (T : Matrix (Fin nystar) (Fin nystar) ℝ),
        let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm
        let e : Fin (n + nx + (ny + (nystar - (nx + ny)))) ≃ Fin (n + nystar) :=
          finCongr (by omega)
        IsUnit T.det ∧ IsUnit A.det ∧
        S.φx = φx ∧ S.φy = φy ∧ S.K₁ = K₁ ∧ S.Wh₁ = Wh₁ ∧
        (∀ x ∈ M, S.fullObs x = (A *ᵥ R.ψ x) ∘ e) ∧
        S.fullK = (A * R.K * A⁻¹).submatrix e e ∧
        S.fullWh = (R.Wh * A⁻¹).submatrix id e ∧
        (∀ {N : ℕ} (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ),
          (∀ k : Fin N, (fun i ↦ Xp i k) ∈ M) →
          (∀ k : Fin N, (fun i ↦ Xf i k) = f (fun i ↦ Xp i k)) →
          (∀ k : Fin N, (fun r ↦ Yp r k) = h (fun i ↦ Xp i k)) →
          directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 ∧
          seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
          seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 ∧
          seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0) := by
  let B : Matrix (Fin (nx + ny)) (Fin nystar) ℝ :=
    (Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id
  obtain ⟨hnxy, T₃, hT⟩ := exists_invertible_completion_rows B hL
  let nxy : ℕ := nystar - (nx + ny)
  let e_s : Fin (nx + ny + nxy) ≃ Fin nystar := finCongr (Nat.add_sub_of_le hnxy)
  let T : Matrix (Fin nystar) (Fin nystar) ℝ :=
    (Matrix.fromRows B T₃).submatrix (finSumFinEquiv.trans e_s).symm id
  let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hA : IsUnit A.det := blockDiag_one_isUnit_det T hT
  let e : Fin (n + nx + (ny + nxy)) ≃ Fin (n + nystar) := finCongr (by omega)
  let φxy : (Fin n → ℝ) → (Fin nxy → ℝ) := fun x ↦ T₃ *ᵥ φystar x
  let K_tilde : Matrix (Fin (n + nx + (ny + nxy))) (Fin (n + nx + (ny + nxy))) ℝ :=
    (A * R.K * A⁻¹).submatrix e e
  let Wh_tilde : Matrix (Fin p) (Fin (n + nx + (ny + nxy))) ℝ :=
    (R.Wh * A⁻¹).submatrix id e
  let K₂ : Matrix (Fin (ny + nxy)) (Fin (n + nx + (ny + nxy))) ℝ :=
    K_tilde.submatrix (Fin.natAdd (n + nx)) id
  let obs : (Fin n → ℝ) → (Fin (n + nx + (ny + nxy)) → ℝ) := fun x ↦
    Fin.append (stateInclusiveObs φx x) (Fin.append (φy x) (φxy x))
  have h_obs : ∀ x ∈ M, obs x = (A *ᵥ R.ψ x) ∘ e := fun x hx ↦ by
    rw [hψ]
    exact seq_fullObs_eq_blockDiag_mulVec hnxy φystar T₁₁ L T₃ φx hφx φy hφy x hx
  have hK_eq : ∀ x ∈ M, obs (f x) = K_tilde *ᵥ obs x := by
    intro x hx
    rw [h_obs (f x) (hf hx), h_obs x hx]
    ext a
    have heq : (A *ᵥ R.ψ (f x)) (e a) = ((A * R.K * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) (e a) := by
      calc
        (A *ᵥ R.ψ (f x)) (e a) = (A *ᵥ (R.K *ᵥ R.ψ x)) (e a) := by rw [R.koopman_eq x hx]
        _ = ((A * R.K) *ᵥ R.ψ x) (e a) := by rw [Matrix.mulVec_mulVec]
        _ = ((A * R.K * (A⁻¹ * A)) *ᵥ R.ψ x) (e a) := by
            rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
        _ = (((A * R.K * A⁻¹) * A) *ᵥ R.ψ x) (e a) := by
            rw [Matrix.mul_assoc (A * R.K) A⁻¹ A]
        _ = ((A * R.K * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) (e a) := by rw [Matrix.mulVec_mulVec]
    rw [Function.comp_apply, heq]
    simp only [K_tilde, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact (Equiv.sum_comp e (fun y ↦ (A * R.K * A⁻¹) (e a) y * (A *ᵥ R.ψ x) y)).symm
  let S : SeqOCKoopmanRep M f h nx ny nxy :=
    { φx := φx
      φy := φy
      φxy := φxy
      K₁ := K₁
      Wh₁ := Wh₁
      K₂ := K₂
      state_koopman_eq := hK₁
      output_param_eq := hWh₁
      closure_koopman_eq := fun x hx ↦ by
        ext j
        have hj := congrFun (hK_eq x hx) (Fin.natAdd (n + nx) j)
        have hL : obs (f x) (Fin.natAdd (n + nx) j) =
            Fin.append (φy (f x)) (φxy (f x)) j := by
          simp [obs, Fin.append_right]
        have hR : (K_tilde *ᵥ obs x) (Fin.natAdd (n + nx) j) = (K₂ *ᵥ obs x) j := rfl
        rwa [hL, hR] at hj }
  have h_S_obs : ∀ x ∈ M, S.fullObs x = (A *ᵥ R.ψ x) ∘ e := fun x hx ↦ by
    rw [S.fullObs_def]; exact h_obs x hx
  have hlin_S : LinearIndependent ℝ (fun k : Fin (n + nx + (ny + nxy)) ↦
      fun x : M ↦ S.fullObs x.1 k) :=
    linearIndependent_of_obs_eq_mulVec_reindex hlin hA e S.fullObs h_S_obs
  have hfullK : S.fullK = K_tilde := by
    refine sub_eq_zero.mp (linearIndependent_mulVec_eq_zero hlin_S fun x hx ↦ ?_)
    rw [Matrix.sub_mulVec, sub_eq_zero]
    have hS_koop : S.fullK *ᵥ S.fullObs x = S.fullObs (f x) := by
      rw [S.fullK_mulVec_fullObs, S.fullObs_def x, ← S.state_koopman_eq x hx,
        ← S.closure_koopman_eq x hx, ← S.fullObs_def (f x)]
    have hobs_fx : S.fullObs (f x) = obs (f x) := by rw [S.fullObs_def]
    have hobs_x : S.fullObs x = obs x := by rw [S.fullObs_def]
    rw [hS_koop, hobs_fx, hobs_x, hK_eq x hx]
  have hfullWh : S.fullWh = Wh_tilde := by
    refine sub_eq_zero.mp (linearIndependent_mulVec_eq_zero hlin_S fun x hx ↦ ?_)
    rw [Matrix.sub_mulVec, sub_eq_zero]
    have hS_out : S.fullWh *ᵥ S.fullObs x = h x := by
      rw [S.fullWh_mulVec_fullObs, ← S.output_param_eq x hx]
    rw [hS_out, R.output_eq x hx, h_S_obs x hx]
    ext r
    have heq : (R.Wh *ᵥ R.ψ x) r = ((R.Wh * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) r := by
      calc
        (R.Wh *ᵥ R.ψ x) r = ((R.Wh * (A⁻¹ * A)) *ᵥ R.ψ x) r := by
          rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
        _ = (((R.Wh * A⁻¹) * A) *ᵥ R.ψ x) r := by rw [Matrix.mul_assoc]
        _ = ((R.Wh * A⁻¹) *ᵥ (A *ᵥ R.ψ x)) r := by rw [Matrix.mulVec_mulVec]
    rw [heq]
    simp only [Wh_tilde, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact (Equiv.sum_comp e (fun y ↦ (R.Wh * A⁻¹) r y * (A *ᵥ R.ψ x) y)).symm
  refine ⟨hnxy, S, T, hT, hA, rfl, rfl, rfl, rfl, h_S_obs, hfullK, hfullWh, ?_⟩
  intro N Xp Xf Yp hXp hXf hYp
  have hseq := S.seqOCDMD_losses_zero Xp Xf Yp hXp hXf hYp
  exact ⟨hseq.2.2.2, hseq.1, hseq.2.2.1, hseq.2.1⟩

/-- **Two-step output-split variant of Theorem 3 (`direct_ocKoopmanRep_step2_output_split`)**:
given an invertible Stage-1 matrix `T₁ = [T₁₁; T₁₂]` from `direct_ocKoopmanRep_step1_state_split`
and full-row-rank `T₂₁ : Matrix (Fin ny) (Fin (nystar - nx)) ℝ` such that `φ_y(x) = T₂₁ φ̃_y(x)`
captures `h` together with `[x, φ_x]` via `Wh₁`, `(T₁₁, T₂₁ * T₁₂)` satisfies the full-row-rank
hypothesis of `direct_ocKoopmanRep_to_seqOCKoopmanRep` and yields the sequential OC-KO
representation `SeqOCKoopmanRep M f h nx ny (nystar - (nx + ny))`. -/
theorem direct_ocKoopmanRep_step2_output_split {n p nystar nx ny : ℕ} (hnx : nx ≤ nystar)
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + nystar)) (hf : Set.MapsTo f M M)
    (φystar : (Fin n → ℝ) → (Fin nystar → ℝ)) (hψ : R.ψ = stateInclusiveObs φystar)
    (hlin : LinearIndependent ℝ (fun k : Fin (n + nystar) ↦ fun x : M ↦ R.ψ x.1 k))
    (T₁₁ : Matrix (Fin nx) (Fin nystar) ℝ) (T₁₂ : Matrix (Fin (nystar - nx)) (Fin nystar) ℝ)
    (hT₁ : IsUnit ((Matrix.fromRows T₁₁ T₁₂).submatrix
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnx))).symm id).det)
    (φx : (Fin n → ℝ) → (Fin nx → ℝ)) (hφx : ∀ x ∈ M, φx x = T₁₁ *ᵥ φystar x)
    (K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ)
    (hK₁ : ∀ x ∈ M, stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x)
    (T₂₁ : Matrix (Fin ny) (Fin (nystar - nx)) ℝ) (hT₂₁ : T₂₁.rank = ny)
    (φy : (Fin n → ℝ) → (Fin ny → ℝ)) (hφy : ∀ x ∈ M, φy x = T₂₁ *ᵥ (T₁₂ *ᵥ φystar x))
    (Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ)
    (hWh₁ : ∀ x ∈ M, h x = Wh₁ *ᵥ Fin.append (stateInclusiveObs φx x) (φy x)) :
    ∃ hnxy : nx + ny ≤ nystar,
      ∃ (S : SeqOCKoopmanRep M f h nx ny (nystar - (nx + ny)))
        (T : Matrix (Fin nystar) (Fin nystar) ℝ),
        let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm
        let e : Fin (n + nx + (ny + (nystar - (nx + ny)))) ≃ Fin (n + nystar) :=
          finCongr (by omega)
        IsUnit T.det ∧ IsUnit A.det ∧
        S.φx = φx ∧ S.φy = φy ∧ S.K₁ = K₁ ∧ S.Wh₁ = Wh₁ ∧
        (∀ x ∈ M, S.fullObs x = (A *ᵥ R.ψ x) ∘ e) ∧
        S.fullK = (A * R.K * A⁻¹).submatrix e e ∧
        S.fullWh = (R.Wh * A⁻¹).submatrix id e := by
  let e_row : Fin nx ⊕ Fin (nystar - nx) ≃ Fin nystar :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnx))
  let T₁ : Matrix (Fin nystar) (Fin nystar) ℝ := (Matrix.fromRows T₁₁ T₁₂).submatrix e_row.symm id
  have hT₁' : IsUnit T₁.det := hT₁
  let L : Matrix (Fin ny) (Fin nystar) ℝ := T₂₁ * T₁₂
  have hφy' : ∀ x ∈ M, φy x = L *ᵥ φystar x := fun x hx ↦ by
    simpa [L, Matrix.mulVec_mulVec] using hφy x hx
  let D : Matrix (Fin (nx + ny)) (Fin nystar) ℝ :=
    (Matrix.fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 0 T₂₁).submatrix
      finSumFinEquiv.symm e_row.symm
  have hB_eq : (Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id = D * T₁ := by
    ext r j
    obtain ⟨sr | sr, hr⟩ := finSumFinEquiv.surjective r
    · have hsr : finSumFinEquiv.symm r = Sum.inl sr := finSumFinEquiv.symm_apply_eq.mpr hr.symm
      rw [Matrix.submatrix_apply, id_eq, hsr, Matrix.fromRows_apply_inl, Matrix.mul_apply,
        ← Equiv.sum_comp e_row, Fintype.sum_sum_type]
      simp [D, T₁, hsr, Equiv.symm_apply_apply, Matrix.one_apply]
    · have hsr : finSumFinEquiv.symm r = Sum.inr sr := finSumFinEquiv.symm_apply_eq.mpr hr.symm
      rw [Matrix.submatrix_apply, id_eq, hsr, Matrix.fromRows_apply_inr, Matrix.mul_apply,
        ← Equiv.sum_comp e_row, Fintype.sum_sum_type]
      simp [D, T₁, L, Matrix.mul_apply, hsr, Equiv.symm_apply_apply]
  have hD_rank : D.rank = nx + ny := by
    conv_rhs => rw [← Fintype.card_fin (nx + ny)]
    rw [Matrix.rank_eq_card_iff_vecMul_injective]
    have hinjT₂₁ : Function.Injective T₂₁.vecMul :=
      (Matrix.rank_eq_card_iff_vecMul_injective T₂₁).mp (hT₂₁.trans (Fintype.card_fin ny).symm)
    have htop : ∀ w (sa : Fin nx),
        (w ᵥ* D) (e_row (Sum.inl sa)) = w (finSumFinEquiv (Sum.inl sa)) := by
      intro w sa
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [D, Equiv.symm_apply_apply, Matrix.one_apply]
    have hbot : ∀ w (q : Fin (nystar - nx)),
        (w ᵥ* D) (e_row (Sum.inr q)) =
          ((fun j : Fin ny ↦ w (finSumFinEquiv (Sum.inr j))) ᵥ* T₂₁) q := by
      intro w q
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [D, Equiv.symm_apply_apply]
    intro u v huv
    ext a
    obtain ⟨sa | sa, rfl⟩ := finSumFinEquiv.surjective a
    · have ha := congrFun huv (e_row (Sum.inl sa))
      dsimp only at ha
      rwa [htop u sa, htop v sa] at ha
    · have huv_bot : (fun j : Fin ny ↦ u (finSumFinEquiv (Sum.inr j))) ᵥ* T₂₁ =
          (fun j : Fin ny ↦ v (finSumFinEquiv (Sum.inr j))) ᵥ* T₂₁ := by
        ext q
        have ha := congrFun huv (e_row (Sum.inr q))
        dsimp only at ha
        rwa [hbot u q, hbot v q] at ha
      exact congrFun (hinjT₂₁ huv_bot) sa
  have hB_rank : ((Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id).rank = nx + ny := by
    rw [hB_eq, Matrix.rank_mul_eq_left_of_isUnit_det T₁ D hT₁', hD_rank]
  obtain ⟨hnxy, S, T, hT, hA, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    direct_ocKoopmanRep_to_seqOCKoopmanRep R hf φystar hψ hlin T₁₁ φx hφx K₁ hK₁ L hB_rank φy
      hφy' Wh₁ hWh₁
  exact ⟨hnxy, S, T, hT, hA, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Combined direct vs. sequential OC-DMD equivalence (Theorem 3)**:
summarizes the bidirectional correspondence between sequential OC-KO models and minimal
state-inclusive direct OC-KO models under invertible block-diagonal coordinate transformations
fixing the base state `x`, together with exact zero-loss equivalence on snapshot trajectories. -/
theorem equivalence_direct_sequential_ocdmd {n p : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (hf : Set.MapsTo f M M) :
    (∀ {nx ny nxy : ℕ} (S : SeqOCKoopmanRep M f h nx ny nxy)
      {N : ℕ} (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ),
      directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh =
        seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ +
        seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ +
        seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁) ∧
    (∀ {nystar nx ny : ℕ} (R : OCKoopmanRep M f h (n + nystar))
      (φystar : (Fin n → ℝ) → (Fin nystar → ℝ)),
      R.ψ = stateInclusiveObs φystar →
      LinearIndependent ℝ (fun k : Fin (n + nystar) ↦ fun x : M ↦ R.ψ x.1 k) →
      ∀ (T₁₁ : Matrix (Fin nx) (Fin nystar) ℝ) (φx : (Fin n → ℝ) → (Fin nx → ℝ)),
      (∀ x ∈ M, φx x = T₁₁ *ᵥ φystar x) →
      ∀ K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ,
      (∀ x ∈ M, stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x) →
      ∀ (L : Matrix (Fin ny) (Fin nystar) ℝ),
      ((Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id).rank = nx + ny →
      ∀ φy : (Fin n → ℝ) → (Fin ny → ℝ),
      (∀ x ∈ M, φy x = L *ᵥ φystar x) →
      ∀ Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ,
      (∀ x ∈ M, h x = Wh₁ *ᵥ Fin.append (stateInclusiveObs φx x) (φy x)) →
      ∃ hnxy : nx + ny ≤ nystar,
        ∃ (S : SeqOCKoopmanRep M f h nx ny (nystar - (nx + ny)))
          (T : Matrix (Fin nystar) (Fin nystar) ℝ),
          let A : Matrix (Fin (n + nystar)) (Fin (n + nystar)) ℝ :=
            (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 T).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm
          let e : Fin (n + nx + (ny + (nystar - (nx + ny)))) ≃ Fin (n + nystar) :=
            finCongr (by omega)
          IsUnit T.det ∧ IsUnit A.det ∧
          S.φx = φx ∧ S.φy = φy ∧ S.K₁ = K₁ ∧ S.Wh₁ = Wh₁ ∧
          (∀ x ∈ M, S.fullObs x = (A *ᵥ R.ψ x) ∘ e) ∧
          S.fullK = (A * R.K * A⁻¹).submatrix e e ∧
          S.fullWh = (R.Wh * A⁻¹).submatrix id e) := by
  refine ⟨fun {nx ny nxy} S {N} Xp Xf Yp ↦ directOCDMDLoss_eq_seqOCDMDLoss_add S Xp Xf Yp, ?_⟩
  intro nystar nx ny R φystar hψ hlin T₁₁ φx hφx K₁ hK₁ L hL φy hφy Wh₁ hWh₁
  obtain ⟨hnxy, S, T, hT, hA, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    direct_ocKoopmanRep_to_seqOCKoopmanRep R hf φystar hψ hlin T₁₁ φx hφx K₁ hK₁ L hL φy hφy
      Wh₁ hWh₁
  exact ⟨hnxy, S, T, hT, hA, h1, h2, h3, h4, h5, h6, h7⟩

end DirectSequentialEquivalence

end Papers.arxiv_2106_15091
