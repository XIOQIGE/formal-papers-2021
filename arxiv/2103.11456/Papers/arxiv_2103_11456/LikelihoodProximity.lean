module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import «Papers».arxiv_2103_11456.ParallelProjection
public import «Papers».arxiv_2103_11456.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Polyhedral Proximity Attainment, Inconsistent Feasibility, and ML Decision Consistency

Formalizes the variational characterization of Hilbert-space projection, unconditional polyhedral
global attainment of `weightedSqDistObj` when `\bigcap_{q=1}^{Q+2} C_q` may be empty (Remark 1),
sharpness of polyhedrality via an exponential counterexample in `\mathbb{R}^2`, priority-weighting
monotonicity, joint non-vacuity witnesses for consistent (Problem 1) and inconsistent (Remark 1)
constraint families, and end-to-end consistency of `centralUnitMlDecision`.

## Main declarations

- `Papers.arxiv_2103_11456.isMinOn_half_norm_sq_nearestPointProj`,
  `Papers.arxiv_2103_11456.eq_nearestPointProj_of_isMinOn_half_norm_sq`,
  `Papers.arxiv_2103_11456.existsUnique_isMinOn_half_norm_sq`
- `Papers.arxiv_2103_11456.exists_isMinOn_weightedSqDistObj_likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.tendsto_likelihoodParallelProjSeq_isMinOn_of_nonempty`,
  `Papers.arxiv_2103_11456.tendsto_likelihoodParallelProjSeq_isMinOn`
- `Papers.arxiv_2103_11456.exists_not_isMinOn_weightedSqDistObj_fin2`,
  `Papers.arxiv_2103_11456.likelihood_priority_tradeoff`,
  `Papers.arxiv_2103_11456.likelihood_priority_monotone`,
  `Papers.arxiv_2103_11456.likelihood_pair_priority_monotone`
- `Papers.arxiv_2103_11456.exists_nonzero_mem_iInter_likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.exists_empty_iInter_nonempty_likelihoodConstraintFamily`
- `Papers.arxiv_2103_11456.centralUnitMlDecision_eq_of_likelihoodApprox`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision_eventually_eq_of_tendsto_gaussianSubspace`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq`

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):
- Preliminaries (line 118): `isMinOn_half_norm_sq_nearestPointProj`,
  `eq_nearestPointProj_of_isMinOn_half_norm_sq`,
  `existsUnique_isMinOn_half_norm_sq`.
- Problem 1 (``, lines 192–195):
  `exists_nonzero_mem_iInter_likelihoodConstraintFamily`.
- Remark 1 (lines 252–254): `exists_isMinOn_weightedSqDistObj_likelihoodConstraintFamily`,
  `tendsto_likelihoodParallelProjSeq_isMinOn_of_nonempty`,
  `tendsto_likelihoodParallelProjSeq_isMinOn`, `exists_not_isMinOn_weightedSqDistObj_fin2`,
  `likelihood_priority_tradeoff`, `likelihood_priority_monotone`,
  `likelihood_pair_priority_monotone`, `exists_empty_iInter_nonempty_likelihoodConstraintFamily`.
- ML decision (``, ``, lines 157–164, 183):
  `centralUnitMlDecision_eq_of_likelihoodApprox`,
  `centralUnitMlDecision_eventually_eq_of_tendsto_gaussianSubspace`,
  `centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11456

open Filter MeasureTheory Optimization ProbabilityTheory Real Set
open scoped InnerProductSpace NNReal Topology

/-! ### Variational Characterization of Hilbert-Space Nearest-Point Projection -/

/-- The nearest-point projection `Metric.nearestPointProj C x` minimizes `y ↦ (1 / 2) * ‖x - y‖²`
over any nonempty closed convex subset `C` of a real Hilbert space. -/
theorem isMinOn_half_norm_sq_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2) C (Metric.nearestPointProj C x) := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; exact mem_univ x
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  rw [Metric.mem_metricProjSet_iff_norm] at hmem
  exact fun y hy ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hmem.2 y hy) 2) (by norm_num)

/-- Uniqueness of the variational projection minimizer: any `z ∈ C` minimizing
`y ↦ (1 / 2) * ‖x - y‖²` on `C` equals `Metric.nearestPointProj C x`. -/
theorem eq_nearestPointProj_of_isMinOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C)
    (hmin : IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2) C z) :
    z = Metric.nearestPointProj C x := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; exact mem_univ x
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_norm]
  refine ⟨hz, fun q hq ↦ ?_⟩
  have hle : (1 / 2 : ℝ) * ‖x - z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - q‖ ^ 2 := hmin hq
  have hsq : ‖x - z‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Existence and uniqueness of the variational projection minimizer: for any nonempty closed
convex subset `C` of a real Hilbert space `H` and every `x : H`, there exists a unique `z ∈ C`
minimizing `y ↦ (1 / 2) * ‖x - y‖²` on `C`. -/
theorem existsUnique_isMinOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    ∃! z : H, z ∈ C ∧ IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2) C z :=
  ⟨Metric.nearestPointProj C x,
    ⟨Metric.nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv x,
      isMinOn_half_norm_sq_nearestPointProj hC_ne hC_closed hC_conv x⟩,
    fun _ ⟨hz, hmin⟩ ↦
      eq_nearestPointProj_of_isMinOn_half_norm_sq hC_ne hC_closed hC_conv x hz hmin⟩

/-! ### Unconditional Polyhedral Proximity Attainment and Sharpness Counterexample -/

private lemma isClosed_nonnegConeSet_all {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    IsClosed (nonnegConeSet σ x) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hatom : ∀ c : ℝ, gaussianAtom 0 c = 0 := fun c ↦ by
      apply Lp.ext; refine (coeFn_gaussianAtom 0 c).trans ?_
      rw [show gaussianVar 0 = 0 by simp [gaussianVar_def], gaussianPDFReal_zero_var]
      exact (Lp.coeFn_zero ℝ 2 volume).symm
    have heq : nonnegConeSet 0 x = {0} := by
      ext φ
      simp only [mem_nonnegConeSet_iff, mem_singleton_iff, hatom, smul_zero, Finset.sum_const_zero]
      exact ⟨fun ⟨_, _, hφ⟩ ↦ Subtype.ext hφ, fun h ↦ ⟨0, fun _ ↦ le_rfl, congr_arg Subtype.val h⟩⟩
    rw [heq]; exact isClosed_singleton
  · have hpos : 0 < |σ| := abs_pos.mpr hσ
    have hvar : gaussianVar |σ| = gaussianVar σ := by simp [gaussianVar_def]
    have hatom : ∀ c : ℝ, gaussianAtom |σ| c = gaussianAtom σ c := fun c ↦ by
      simp [gaussianAtom, hvar]
    have hsub : gaussianSubspace σ x = gaussianSubspace |σ| x := by
      simp [gaussianSubspace_def, hatom]
    let e : gaussianSubspace σ x ≃ₜ gaussianSubspace |σ| x :=
      (LinearEquiv.ofEq _ _ hsub).toContinuousLinearEquiv.toHomeomorph
    have hpre : e ⁻¹' nonnegConeSet |σ| x = nonnegConeSet σ x := by
      ext φ; simp only [Set.mem_preimage, mem_nonnegConeSet_iff, hatom]; rfl
    rw [← hpre]; exact e.isClosed_preimage.mpr (isClosed_nonnegConeSet hpos x)

private lemma isClosed_likelihoodConstraintFamily_all {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) :
    ∀ q : Fin (Q + 2), IsClosed (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd q) := by
  intro q
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun q₀ ↦ ?_) q
  · simpa [likelihoodConstraintFamily] using isClosed_nonnegConeSet_all σ x
  · simpa [likelihoodConstraintFamily] using isClosed_normalizationSet σ x S hS_meas hS_bdd
  · simpa [likelihoodConstraintFamily] using
      isClosed_sampleIntervalSet σ x (a q₀) (b q₀) (pL q₀) (pH q₀)

private def innerCompBilin {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V →ₗ[ℝ] E) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ⟪f u, f v⟫_ℝ
      map_add' := fun _ _ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' _ _ := by ext; simp [map_add, inner_add_left]
  map_smul' _ _ := by ext; simp [map_smul, inner_smul_left]

@[simp]
private lemma innerCompBilin_apply {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V →ₗ[ℝ] E) (u v : V) :
    innerCompBilin f u v = ⟪f u, f v⟫_ℝ :=
  rfl

private lemma sq_norm_sub_nearestPointProj_le_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (φ y : H) (hy : y ∈ C) :
    ‖φ - Metric.nearestPointProj C φ‖ ^ 2 ≤ ‖φ - y‖ ^ 2 := by
  have hd : ‖φ - Metric.nearestPointProj C φ‖ ≤ ‖φ - y‖ := by
    rw [Metric.norm_sub_nearestPointProj_eq_infDist hC_ne hC_closed hC_conv φ, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2

/-- **Unconditional polyhedral attainment (Remark 1)**: for every likelihood constraint family
`likelihoodConstraintFamily` whose constituent sets are nonempty and any non-negative weights
`β q ≥ 0`, `weightedSqDistObj` attains its global minimum on `𝒢` even when
`⋂_{q=1}^{Q+2} C_q = ∅`. -/
theorem exists_isMinOn_weightedSqDistObj_likelihoodConstraintFamily {N Q : ℕ} (σ : ℝ)
    (x : Fin N → ℝ) (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hC_ne : ∀ q : Fin (Q + 2), (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd q).Nonempty)
    {β : Fin (Q + 2) → ℝ} (hβ_nn : ∀ q : Fin (Q + 2), 0 ≤ β q) :
    ∃ φStar : gaussianSubspace σ x,
      IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd) β) Set.univ φStar := by
  let Cfam := likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
    S hS_meas hS_bdd
  have hC_closed := isClosed_likelihoodConstraintFamily_all σ x a b pL pH S hS_meas hS_bdd
  have hC_conv := convex_likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
    S hS_meas hS_bdd
  let G := gaussianSubspace σ x
  let Y := Fin (Q + 1) → G
  let W := Fin N → ℝ
  let V := G × Y × W
  let projPhi : V →L[ℝ] G := ContinuousLinearMap.fst ℝ G (Y × W)
  let projY : V →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y W).comp (ContinuousLinearMap.snd ℝ G (Y × W))
  let projW : V →L[ℝ] W :=
    (ContinuousLinearMap.snd ℝ Y W).comp (ContinuousLinearMap.snd ℝ G (Y × W))
  let linSample : Fin Q → V →L[ℝ] ℝ := fun q ↦
    (innerSL ℝ (projGaussianSubspace σ x (intervalIndicatorL2 (a q) (b q)))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (Fin.castSucc q)).comp projY)
  let linNorm : V →L[ℝ] ℝ :=
    (innerSL ℝ (projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (Fin.last Q)).comp projY)
  let g : Fin Q ⊕ Fin Q ⊕ Bool ⊕ Fin N → V →ᴬ[ℝ] ℝ
    | Sum.inl q => ContinuousAffineMap.const ℝ V (pL q) - (linSample q).toContinuousAffineMap
    | Sum.inr (Sum.inl q) =>
        (linSample q).toContinuousAffineMap - ContinuousAffineMap.const ℝ V (pH q)
    | Sum.inr (Sum.inr (Sum.inl true)) =>
        ContinuousAffineMap.const ℝ V 1 - linNorm.toContinuousAffineMap
    | Sum.inr (Sum.inr (Sum.inl false)) =>
        linNorm.toContinuousAffineMap - ContinuousAffineMap.const ℝ V 1
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        -((ContinuousLinearMap.proj (R := ℝ) i).comp projW).toContinuousAffineMap
  let P : Set V := {z : V | ∀ k : Fin Q ⊕ Fin Q ⊕ Bool ⊕ Fin N, g k z ≤ 0}
  have hP_poly : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_setOf_forall g
  have hSample_eq : ∀ q : Fin Q,
      Cfam (Fin.castSucc (Fin.castSucc q)) = sampleIntervalSet σ x (a q) (b q) (pL q) (pH q) :=
    fun q ↦ by simp [Cfam, likelihoodConstraintFamily]
  have hNorm_eq : Cfam (Fin.castSucc (Fin.last Q)) = normalizationSet σ x S hS_meas hS_bdd := by
    simp [Cfam, likelihoodConstraintFamily]
  have hmem_P_iff : ∀ z : V, z ∈ P ↔
      (∀ q : Fin Q, z.2.1 (Fin.castSucc q) ∈ Cfam (Fin.castSucc (Fin.castSucc q))) ∧
      z.2.1 (Fin.last Q) ∈ Cfam (Fin.castSucc (Fin.last Q)) ∧ (∀ i : Fin N, 0 ≤ z.2.2 i) := by
    intro z; constructor
    · intro hz
      refine ⟨fun q ↦ ?_, ?_, fun i ↦ neg_nonpos.mp (hz (Sum.inr (Sum.inr (Sum.inr i))))⟩
      · rw [hSample_eq q, mem_sampleIntervalSet_iff]
        exact ⟨sub_nonpos.mp (hz (Sum.inl q)), sub_nonpos.mp (hz (Sum.inr (Sum.inl q)))⟩
      · rw [hNorm_eq, mem_normalizationSet_iff]
        exact le_antisymm (sub_nonpos.mp (hz (Sum.inr (Sum.inr (Sum.inl false)))))
          (sub_nonpos.mp (hz (Sum.inr (Sum.inr (Sum.inl true)))))
    · rintro ⟨hQ, hN_mem, hW⟩ k
      rcases k with q | (q | (b_flag | i))
      · have hQq := hQ q; rw [hSample_eq q, mem_sampleIntervalSet_iff] at hQq
        exact sub_nonpos.mpr hQq.1
      · have hQq := hQ q; rw [hSample_eq q, mem_sampleIntervalSet_iff] at hQq
        exact sub_nonpos.mpr hQq.2
      · rw [hNorm_eq, mem_normalizationSet_iff] at hN_mem
        cases b_flag
        · exact sub_nonpos.mpr hN_mem.le
        · exact sub_nonpos.mpr hN_mem.ge
      · exact neg_nonpos.mpr (hW i)
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (∑ q : Fin (Q + 1), β (Fin.castSucc q) •
      innerCompBilin (projPhi.toLinearMap - (LinearMap.proj q).comp projY.toLinearMap)) +
    β (Fin.last (Q + 1)) •
      innerCompBilin (projPhi.toLinearMap - (weightSynthMap σ x).comp projW.toLinearMap)
  have hB_diag : ∀ z : V,
      B z z = (∑ q : Fin (Q + 1), β (Fin.castSucc q) * ‖z.1 - z.2.1 q‖ ^ 2) +
        β (Fin.last (Q + 1)) * ‖z.1 - weightSynthMap σ x z.2.2‖ ^ 2 := fun z ↦ by
    simp only [B, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      innerCompBilin_apply, real_inner_self_eq_norm_sq, LinearMap.sub_apply,
      ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hobj_le : ∀ z ∈ P, weightedSqDistObj Cfam β z.1 ≤ B z z := by
    intro z hz
    obtain ⟨hQ, hN_mem, hW⟩ := (hmem_P_iff z).mp hz
    have hy_mem : ∀ q : Fin (Q + 1), z.2.1 q ∈ Cfam (Fin.castSucc q) :=
      Fin.lastCases hN_mem hQ
    have hW_mem : weightSynthMap σ x z.2.2 ∈ Cfam (Fin.last (Q + 1)) := by
      have hCone : Cfam (Fin.last (Q + 1)) = nonnegConeSet σ x := by
        simp [Cfam, likelihoodConstraintFamily]
      rw [hCone, mem_nonnegConeSet_iff_exists_weightSynthMap]; exact ⟨z.2.2, hW, rfl⟩
    rw [weightedSqDistObj_def, Fin.sum_univ_castSucc, hB_diag]
    exact add_le_add
      (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
        (sq_norm_sub_nearestPointProj_le_of_mem (hC_ne _) (hC_closed _) (hC_conv _)
          z.1 (z.2.1 q) (hy_mem q)) (hβ_nn (Fin.castSucc q)))
      (mul_le_mul_of_nonneg_left
        (sq_norm_sub_nearestPointProj_le_of_mem (hC_ne _) (hC_closed _) (hC_conv _)
          z.1 (weightSynthMap σ x z.2.2) hW_mem) (hβ_nn (Fin.last (Q + 1))))
  have hexists_lift : ∀ φ : G, ∃ z ∈ P, z.1 = φ ∧ B z z = weightedSqDistObj Cfam β φ := by
    intro φ
    let y : Y := fun q ↦ Metric.nearestPointProj (Cfam (Fin.castSucc q)) φ
    have hy_mem : ∀ q : Fin (Q + 1), y q ∈ Cfam (Fin.castSucc q) := fun q ↦
      Metric.nearestPointProj_mem_of_isClosed_convex (hC_ne _) (hC_closed _) (hC_conv _) φ
    have hCone_mem : Metric.nearestPointProj (Cfam (Fin.last (Q + 1))) φ ∈ nonnegConeSet σ x := by
      have hmem := Metric.nearestPointProj_mem_of_isClosed_convex
        (hC_ne (Fin.last (Q + 1))) (hC_closed (Fin.last (Q + 1))) (hC_conv (Fin.last (Q + 1))) φ
      simpa [Cfam, likelihoodConstraintFamily] using hmem
    obtain ⟨w, hw_nn, hw_eq⟩ := mem_nonnegConeSet_iff_exists_weightSynthMap.mp hCone_mem
    refine ⟨(φ, y, w), (hmem_P_iff (φ, y, w)).mpr ⟨fun q ↦ hy_mem (Fin.castSucc q),
      hy_mem (Fin.last Q), hw_nn⟩, rfl, ?_⟩
    rw [hB_diag, weightedSqDistObj_def]; conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [y, hw_eq]
  obtain ⟨z₀, hz₀_mem, _, _⟩ := hexists_lift 0
  have hbdd : BddBelow ((fun z : V ↦ B z z + (0 : V →ₗ[ℝ] ℝ) z + 0) '' P) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩; simp only [LinearMap.zero_apply, add_zero]
    exact (weightedSqDistObj_nonneg Cfam hβ_nn z.1).trans (hobj_le z hz)
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    Optimization.exists_isMinOn_quad_of_isConvexPolyhedron hP_poly ⟨z₀, hz₀_mem⟩ B 0 0 hbdd
  refine ⟨zStar.1, fun ψ _ ↦ ?_⟩
  obtain ⟨zψ, hzψ_mem, _, hzψ_val⟩ := hexists_lift ψ
  have hquad_le : B zStar zStar ≤ B zψ zψ := by
    have hmin : B zStar zStar + (0 : V →ₗ[ℝ] ℝ) zStar + 0 ≤ B zψ zψ + (0 : V →ₗ[ℝ] ℝ) zψ + 0 :=
      hzStar_min hzψ_mem
    simpa only [LinearMap.zero_apply, add_zero] using hmin
  calc weightedSqDistObj Cfam β zStar.1
      ≤ B zStar zStar := hobj_le zStar hzStar_mem
    _ ≤ B zψ zψ := hquad_le
    _ = weightedSqDistObj Cfam β ψ := hzψ_val

/-- **Unconditional parallel projection convergence (Remark 1)**: whenever all `Q + 2` sets in
`likelihoodConstraintFamily` are nonempty and `0 < σ`, for every `β q > 0` with `∑ q, β q = 1`
and every `φ₀ ∈ 𝒢`, `parallelProjSeq` converges in `𝒢` and `L²(ℝ)` to a global minimizer of
`weightedSqDistObj` without assuming `⋂_{q=1}^{Q+2} C_q \neq \emptyset`. -/
theorem tendsto_likelihoodParallelProjSeq_isMinOn_of_nonempty {N Q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hC_ne : ∀ q : Fin (Q + 2), (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd q).Nonempty)
    {β : Fin (Q + 2) → ℝ} (hβ_pos : ∀ q : Fin (Q + 2), 0 < β q)
    (hβ_sum : ∑ q : Fin (Q + 2), β q = 1) (φ₀ : gaussianSubspace σ x) :
    ∃ φStar : gaussianSubspace σ x,
      IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd) β) Set.univ φStar ∧
      Filter.Tendsto (parallelProjSeq (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd) β φ₀) Filter.atTop (nhds φStar) ∧
      Filter.Tendsto (fun n ↦ ((parallelProjSeq (likelihoodConstraintFamily σ x (a := a)
        (b := b) (pL := pL) (pH := pH) S hS_meas hS_bdd) β φ₀ n :
          gaussianSubspace σ x) : L2Real)) Filter.atTop (nhds (φStar : L2Real)) := by
  obtain ⟨φStar, hmin, htend⟩ := tendsto_parallelProjSeq_isMinOn_weightedSqDistObj hC_ne
    (isClosed_likelihoodConstraintFamily hσ x (a := a) (b := b) (pL := pL) (pH := pH)
      S hS_meas hS_bdd)
    (convex_likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
      S hS_meas hS_bdd)
    hβ_pos hβ_sum
    (exists_isMinOn_weightedSqDistObj_likelihoodConstraintFamily σ x a b pL pH S hS_meas hS_bdd
      hC_ne fun q ↦ (hβ_pos q).le) φ₀
  exact ⟨φStar, hmin, htend, (continuous_subtype_val.tendsto φStar).comp htend⟩

/-- **Unconditional parallel projection convergence under primitive parameters**: when `0 < N`,
`0 < σ`, `a q < b q`, `pL q ≤ pH q`, and `0 < volume S`, `parallelProjSeq` converges in `𝒢` and
in `L²(ℝ)` to a global minimizer of `weightedSqDistObj` without assuming nonemptiness of the
intersection or existence of a minimizer. -/
theorem tendsto_likelihoodParallelProjSeq_isMinOn {N Q : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (a b pL pH : Fin Q → ℝ)
    (hab : ∀ q : Fin Q, a q < b q) (hp : ∀ q : Fin Q, pL q ≤ pH q)
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hS_vol : 0 < volume S)
    {β : Fin (Q + 2) → ℝ} (hβ_pos : ∀ q : Fin (Q + 2), 0 < β q)
    (hβ_sum : ∑ q : Fin (Q + 2), β q = 1) (φ₀ : gaussianSubspace σ x) :
    ∃ φStar : gaussianSubspace σ x,
      IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd) β) Set.univ φStar ∧
      Filter.Tendsto (parallelProjSeq (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd) β φ₀) Filter.atTop (nhds φStar) ∧
      Filter.Tendsto (fun n ↦ ((parallelProjSeq (likelihoodConstraintFamily σ x (a := a)
        (b := b) (pL := pL) (pH := pH) S hS_meas hS_bdd) β φ₀ n :
          gaussianSubspace σ x) : L2Real)) Filter.atTop (nhds (φStar : L2Real)) :=
  tendsto_likelihoodParallelProjSeq_isMinOn_of_nonempty hσ x a b pL pH S hS_meas hS_bdd
    (nonempty_likelihoodConstraintFamily hN hσ x a b pL pH hab hp S hS_meas hS_bdd hS_vol)
    hβ_pos hβ_sum φ₀

/-- **Sharpness counterexample for non-polyhedral sets**: in `EuclideanSpace ℝ (Fin 2)`, the
epigraph `C₀ = {p | exp (p 0) ≤ p 1}` and half-space `C₁ = {p | p 1 ≤ 0}` are nonempty, closed,
and convex, yet `weightedSqDistObj Cfam (fun _ ↦ 1 / 2)` attains no global minimum on `ℝ²`. -/
theorem exists_not_isMinOn_weightedSqDistObj_fin2 :
    ∃ (Cfam : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (β : Fin 2 → ℝ),
      (∀ q : Fin 2, (Cfam q).Nonempty) ∧ (∀ q : Fin 2, IsClosed (Cfam q)) ∧
      (∀ q : Fin 2, Convex ℝ (Cfam q)) ∧ (∀ q : Fin 2, 0 < β q) ∧
      (∑ q : Fin 2, β q = 1) ∧
      ¬ ∃ z : EuclideanSpace ℝ (Fin 2), IsMinOn (weightedSqDistObj Cfam β) Set.univ z := by
  let H := EuclideanSpace ℝ (Fin 2)
  let C₀ : Set H := {p : H | Real.exp (p 0) ≤ p 1}
  let C₁ : Set H := {p : H | p 1 ≤ 0}
  let Cfam : Fin 2 → Set H := fun q ↦ if q = 0 then C₀ else C₁
  let β : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hC₀_ne : C₀.Nonempty := ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1, by simp [C₀]⟩
  have hC₁_ne : C₁.Nonempty := ⟨0, by simp [C₁]⟩
  have hC₀_closed : IsClosed C₀ :=
    isClosed_le (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0))
      (PiLp.continuous_apply 2 _ 1)
  have hC₁_closed : IsClosed C₁ := isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const
  have hC₀_conv : Convex ℝ C₀ := fun x hx y hy a b ha hb hab ↦ by
    change Real.exp (a * x 0 + b * y 0) ≤ a * x 1 + b * y 1
    calc Real.exp (a * x 0 + b * y 0)
        ≤ a * Real.exp (x 0) + b * Real.exp (y 0) :=
          convexOn_exp.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
      _ ≤ a * x 1 + b * y 1 := by gcongr <;> [exact hx; exact hy]
  have hC₁_conv : Convex ℝ C₁ := fun x hx y hy a b ha hb _ ↦ by
    have hx1 : x 1 ≤ 0 := hx; have hy1 : y 1 ≤ 0 := hy
    change a * x 1 + b * y 1 ≤ 0; nlinarith
  refine ⟨Cfam, β, ?_, ?_, ?_, fun _ ↦ by norm_num, by simp [β], ?_⟩
  · intro q; fin_cases q <;> [exact hC₀_ne; exact hC₁_ne]
  · intro q; fin_cases q <;> [exact hC₀_closed; exact hC₁_closed]
  · intro q; fin_cases q <;> [exact hC₀_conv; exact hC₁_conv]
  · rintro ⟨z, hz_min⟩
    let v : ℝ := weightedSqDistObj Cfam β z
    have hv_nn : 0 ≤ v := weightedSqDistObj_nonneg Cfam (fun _ ↦ by norm_num) z
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hsum : (1 / 2 : ℝ) * ‖z - Metric.nearestPointProj C₀ z‖ ^ 2 +
          (1 / 2 : ℝ) * ‖z - Metric.nearestPointProj C₁ z‖ ^ 2 = 0 := by
        simpa [v, weightedSqDistObj_def, Cfam, β, Fin.sum_univ_two] using hv0
      have hmem_of_zero : ∀ {C : Set H}, C.Nonempty → IsClosed C → Convex ℝ C →
          ‖z - Metric.nearestPointProj C z‖ ^ 2 = 0 → z ∈ C := fun h1 h2 h3 hsq ↦
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))) ▸
          Metric.nearestPointProj_mem_of_isClosed_convex h1 h2 h3 z
      have hzC₀ : z ∈ C₀ := hmem_of_zero hC₀_ne hC₀_closed hC₀_conv (by
        nlinarith [sq_nonneg ‖z - Metric.nearestPointProj C₀ z‖,
          sq_nonneg ‖z - Metric.nearestPointProj C₁ z‖])
      have hzC₁ : z ∈ C₁ := hmem_of_zero hC₁_ne hC₁_closed hC₁_conv (by
        nlinarith [sq_nonneg ‖z - Metric.nearestPointProj C₀ z‖,
          sq_nonneg ‖z - Metric.nearestPointProj C₁ z‖])
      exact (Real.exp_pos (z 0)).not_ge ((show Real.exp (z 0) ≤ z 1 from hzC₀).trans hzC₁)
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    let u : ℝ := (Real.sqrt v)⁻¹
    have hu_pos : 0 < u := inv_pos.mpr (Real.sqrt_pos.mpr hv_pos)
    have hexp_neg_lt : Real.exp (-u) < Real.sqrt v := by
      rw [Real.exp_neg]
      calc (Real.exp u)⁻¹ < u⁻¹ := inv_strictAnti₀ hu_pos (by linarith [Real.add_one_le_exp u])
        _ = Real.sqrt v := inv_inv (Real.sqrt v)
    have hexp_sq_lt : Real.exp (-u) ^ 2 < v := by
      calc Real.exp (-u) ^ 2 < Real.sqrt v ^ 2 :=
            sq_lt_sq' (by linarith [Real.exp_pos (-u)]) hexp_neg_lt
        _ = v := Real.sq_sqrt hv_pos.le
    let ψ : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -u else 0
    let q₀ : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -u else Real.exp (-u)
    have hproj₁ : Metric.nearestPointProj C₁ ψ = ψ :=
      Metric.nearestPointProj_of_mem (by simp [C₁, ψ])
    have hdist₀_sq : ‖ψ - Metric.nearestPointProj C₀ ψ‖ ^ 2 ≤ Real.exp (-u) ^ 2 := by
      have hle := sq_norm_sub_nearestPointProj_le_of_mem hC₀_ne hC₀_closed hC₀_conv
        ψ q₀ (by simp [C₀, q₀])
      have hdiff : ψ - q₀ = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else -Real.exp (-u) := by
        ext i; rw [WithLp.ofLp_sub]; fin_cases i <;> simp [ψ, q₀]
      have hdiff_sq : ‖ψ - q₀‖ ^ 2 = Real.exp (-u) ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      exact hle.trans_eq hdiff_sq
    have hobj_ψ : weightedSqDistObj Cfam β ψ < v := by
      rw [weightedSqDistObj_def, Fin.sum_univ_two]
      simp only [Cfam, β, ↓reduceIte, Fin.isValue, one_ne_zero, hproj₁, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith
    exact hobj_ψ.not_ge (hz_min (mem_univ ψ))

/-- **Priority-weighting trade-off for likelihood estimation (Remark 1)**: when
`β_{Q+1} = β_{Q+2} > β_q` for all `q : Fin Q`, any global minimizer `φStar` of
`weightedSqDistObj` achieves a smaller or equal squared residual to `C_{qHi}` (`qHi ∈ {Q, Q + 1}`)
than any competing `ψ` with equal unweighted residual sum on `{qHi, qLo}` and equal residuals
elsewhere. -/
theorem likelihood_priority_tradeoff {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {β : Fin (Q + 2) → ℝ}
    (hβ_eq : β (Fin.castSucc (Fin.last Q)) = β (Fin.last (Q + 1)))
    (hβ_gt : ∀ q : Fin Q, β (Fin.castSucc (Fin.castSucc q)) < β (Fin.last (Q + 1)))
    {qHi : Fin (Q + 2)} (hqHi : qHi = Fin.castSucc (Fin.last Q) ∨ qHi = Fin.last (Q + 1))
    (qLo : Fin Q) {φStar ψ : gaussianSubspace σ x}
    (hmin : IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd) β) Set.univ φStar)
    (hsum_eq :
      ‖φStar - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) φStar‖ ^ 2 +
      ‖φStar - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.castSucc (Fin.castSucc qLo))) φStar‖ ^ 2 =
      ‖ψ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) ψ‖ ^ 2 +
      ‖ψ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.castSucc (Fin.castSucc qLo))) ψ‖ ^ 2)
    (hrest : ∀ q : Fin (Q + 2), q ≠ qHi → q ≠ Fin.castSucc (Fin.castSucc qLo) →
      ‖φStar - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd q) φStar‖ ^ 2 =
      ‖ψ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd q) ψ‖ ^ 2) :
    ‖φStar - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) φStar‖ ^ 2 ≤
    ‖ψ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) ψ‖ ^ 2 := by
  rcases hqHi with rfl | rfl
  · exact weighted_priority_tradeoff_of_isMinOn
      (Fin.ne_of_gt (Fin.castSucc_lt_castSucc_iff.mpr qLo.isLt))
      (hβ_eq.symm ▸ hβ_gt qLo) hmin hsum_eq hrest
  · exact weighted_priority_tradeoff_of_isMinOn
      (Fin.ne_of_gt (Fin.castSucc_lt_last _)) (hβ_gt qLo) hmin hsum_eq hrest

/-- **Single-constraint comparative statics for likelihood estimation (Remark 1)**: increasing the
relative weight of constraint `qHi : Fin (Q + 2)` (`β₂ q = c * β₁ q` for `q ≠ qHi` with
`c > 0`, and `c * β₁ qHi < β₂ qHi`) produces a global minimizer `φ₂` of `weightedSqDistObj` whose
squared residual `‖φ₂ - P_{C_{qHi}}(φ₂)‖²` is no larger than that of any global minimizer `φ₁`
under `β₁`. -/
theorem likelihood_priority_monotone {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {β₁ β₂ : Fin (Q + 2) → ℝ}
    {qHi : Fin (Q + 2)} {c : ℝ} (hc : 0 < c)
    (hβ_eq : ∀ q : Fin (Q + 2), q ≠ qHi → β₂ q = c * β₁ q)
    (hβ_gt : c * β₁ qHi < β₂ qHi) {φ₁ φ₂ : gaussianSubspace σ x}
    (hmin₁ : IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd) β₁) Set.univ φ₁)
    (hmin₂ : IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd) β₂) Set.univ φ₂) :
    ‖φ₂ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) φ₂‖ ^ 2 ≤
    ‖φ₁ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd qHi) φ₁‖ ^ 2 :=
  weighted_priority_monotone_of_isMinOn hc hβ_eq hβ_gt hmin₁ hmin₂

/-- **Pairwise comparative statics for normalization and cone priority weights (Remark 1)**:
increasing the relative weights of `C_{Q+1}` (`Fin.castSucc (Fin.last Q)`) and `C_{Q+2}`
(`Fin.last (Q + 1)`) by a common shift `δ > 0` after positive rescaling (`β₂ q = c * β₁ q` on
sample intervals `q : Fin Q` with `c > 0`, and `β₂ qᵢ = c * β₁ qᵢ + δ` for `i ∈ {Q+1, Q+2}`)
produces a global minimizer `φ₂` of `weightedSqDistObj` whose joint squared residual
`‖φ₂ - P_{C_{Q+1}}(φ₂)‖² + ‖φ₂ - P_{C_{Q+2}}(φ₂)‖²` is no larger than that of any global
minimizer `φ₁` under `β₁`. -/
theorem likelihood_pair_priority_monotone {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {β₁ β₂ : Fin (Q + 2) → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ)
    (hβ_eq : ∀ q : Fin Q,
      β₂ (Fin.castSucc (Fin.castSucc q)) = c * β₁ (Fin.castSucc (Fin.castSucc q)))
    (hβ₁ : β₂ (Fin.castSucc (Fin.last Q)) = c * β₁ (Fin.castSucc (Fin.last Q)) + δ)
    (hβ₂ : β₂ (Fin.last (Q + 1)) = c * β₁ (Fin.last (Q + 1)) + δ)
    {φ₁ φ₂ : gaussianSubspace σ x}
    (hmin₁ : IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd) β₁) Set.univ φ₁)
    (hmin₂ : IsMinOn (weightedSqDistObj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd) β₂) Set.univ φ₂) :
    ‖φ₂ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.castSucc (Fin.last Q))) φ₂‖ ^ 2 +
      ‖φ₂ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.last (Q + 1))) φ₂‖ ^ 2 ≤
    ‖φ₁ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
      (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.castSucc (Fin.last Q))) φ₁‖ ^ 2 +
      ‖φ₁ - Metric.nearestPointProj (likelihoodConstraintFamily σ x (a := a) (b := b)
        (pL := pL) (pH := pH) S hS_meas hS_bdd (Fin.last (Q + 1))) φ₁‖ ^ 2 := by
  refine weighted_pair_priority_monotone_of_isMinOn
    (Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last Q))) hc hδ ?_ hβ₁ hβ₂ hmin₁ hmin₂
  intro q hq₁ hq₂
  induction q using Fin.lastCases with
  | last => exact False.elim (hq₂ rfl)
  | cast q' =>
    induction q' using Fin.lastCases with
    | last => exact False.elim (hq₁ rfl)
    | cast q₀ => exact hβ_eq q₀

/-! ### Joint Non-Vacuity Witnesses (Consistent Problem 1 & Inconsistent Remark 1) -/

/-- The feasible set `⋂_{q=1}^{Q+2} C_q` of Problem 1 (`likelihoodConstraintFamily`) is jointly
inhabited by a nonzero Gaussian density in `𝒢 ⊂ L²(ℝ)`. -/
theorem exists_nonzero_mem_iInter_likelihoodConstraintFamily :
    ∃ φ : gaussianSubspace (1 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ)),
      φ ≠ 0 ∧
        φ ∈ ⋂ q : Fin 3,
          likelihoodConstraintFamily (1 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ))
            (a := fun _ : Fin 1 ↦ (-1 : ℝ)) (b := fun _ : Fin 1 ↦ (1 : ℝ))
            (pL := fun _ : Fin 1 ↦ (0 : ℝ)) (pH := fun _ : Fin 1 ↦ (1 : ℝ))
            (Set.Icc (-2 : ℝ) 2) measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) q := by
  let x : Fin 1 → ℝ := fun _ ↦ 0
  let S : Set ℝ := Set.Icc (-2 : ℝ) 2
  have hsupp : Function.support (gaussianPDFReal 0 (gaussianVar 1)) = Set.univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (gaussianPDFReal_pos 0 (gaussianVar 1) t (gaussianVar_ne_zero zero_lt_one)).ne'
  have hI_pos : 0 < ∫ t in S, gaussianPDFReal 0 (gaussianVar 1) t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 (gaussianVar 1) t)
      (integrable_gaussianPDFReal 0 (gaussianVar 1)).integrableOn, hsupp, univ_inter,
      Real.volume_Icc]
    norm_num
  let I : ℝ := ∫ t in S, gaussianPDFReal 0 (gaussianVar 1) t
  let φ : gaussianSubspace (1 : ℝ) x := weightSynthMap (1 : ℝ) x (fun _ ↦ 1 / I)
  have heval_t : ∀ t : ℝ,
      gaussianSubspaceEval (1 : ℝ) x φ t = (1 / I) * gaussianPDFReal 0 (gaussianVar 1) t :=
    fun t ↦ by simp [φ, x, gaussianSubspaceEval_weightSynthMap, gaussianKernelVal_def]
  have hφ_cone : φ ∈ nonnegConeSet (1 : ℝ) x :=
    mem_nonnegConeSet_iff_exists_weightSynthMap.mpr
      ⟨fun _ ↦ 1 / I, fun _ ↦ div_nonneg zero_le_one hI_pos.le, rfl⟩
  have hφ_norm :
      φ ∈ normalizationSet (1 : ℝ) x S measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) := by
    rw [mem_normalizationSet_iff,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval
        1 x S measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) φ]
    simp_rw [heval_t]; rw [integral_const_mul, one_div_mul_cancel hI_pos.ne']
  have hφ_sample : φ ∈ sampleIntervalSet (1 : ℝ) x (-1) 1 0 1 := by
    rw [mem_sampleIntervalSet_iff,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval
        1 x (by norm_num : (-1 : ℝ) ≤ 1) φ,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp_rw [heval_t]
    have hpt_nn : ∀ t : ℝ, 0 ≤ (1 / I) * gaussianPDFReal 0 (gaussianVar 1) t := fun t ↦
      mul_nonneg (div_nonneg zero_le_one hI_pos.le) (gaussianPDFReal_nonneg 0 (gaussianVar 1) t)
    refine ⟨integral_nonneg hpt_nn, ?_⟩
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ S := Set.Icc_subset_Icc (by norm_num) (by norm_num)
    exact (setIntegral_mono_set
      ((integrable_gaussianPDFReal 0 (gaussianVar 1)).const_mul (1 / I)).integrableOn
      (ae_of_all _ hpt_nn) (ae_of_all _ fun t ht ↦ hsub ht)).trans_eq
      (by rw [integral_const_mul, one_div_mul_cancel hI_pos.ne'])
  have hφ_ne : φ ≠ 0 := fun hzero ↦ by
    have h0 : gaussianSubspaceEval (1 : ℝ) x φ 0 = 0 := by simp [hzero]
    have hpos : 0 < gaussianSubspaceEval (1 : ℝ) x φ 0 := by
      rw [heval_t 0]
      exact mul_pos (div_pos zero_lt_one hI_pos)
        (gaussianPDFReal_pos 0 (gaussianVar 1) 0 (gaussianVar_ne_zero zero_lt_one))
    linarith
  refine ⟨φ, hφ_ne, mem_iInter.mpr fun q ↦ ?_⟩
  refine Fin.lastCases hφ_cone (Fin.lastCases hφ_norm fun q₀ ↦ ?_) q
  fin_cases q₀; exact hφ_sample

/-- Joint non-vacuity witness for inconsistent feasibility (Remark 1): when `N = 1`, `Q = 1`,
`x = fun _ ↦ 0`, `a = fun _ ↦ -1`, `b = fun _ ↦ 1`, `pL = fun _ ↦ 2`, `pH = fun _ ↦ 3`, and
`S = [-2, 2]`, every individual set `C_q` (`q : Fin 3`) is nonempty while `⋂ q : Fin 3, C_q = ∅`. -/
theorem exists_empty_iInter_nonempty_likelihoodConstraintFamily :
    (∀ q : Fin 3,
      (likelihoodConstraintFamily (1 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ))
        (a := fun _ : Fin 1 ↦ (-1 : ℝ)) (b := fun _ : Fin 1 ↦ (1 : ℝ))
        (pL := fun _ : Fin 1 ↦ (2 : ℝ)) (pH := fun _ : Fin 1 ↦ (3 : ℝ))
        (Set.Icc (-2 : ℝ) 2) measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) q).Nonempty) ∧
    (⋂ q : Fin 3,
      likelihoodConstraintFamily (1 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ))
        (a := fun _ : Fin 1 ↦ (-1 : ℝ)) (b := fun _ : Fin 1 ↦ (1 : ℝ))
        (pL := fun _ : Fin 1 ↦ (2 : ℝ)) (pH := fun _ : Fin 1 ↦ (3 : ℝ))
        (Set.Icc (-2 : ℝ) 2) measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) q) = ∅ := by
  let x : Fin 1 → ℝ := fun _ ↦ 0
  let a : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let pL : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
  let pH : Fin 1 → ℝ := fun _ ↦ (3 : ℝ)
  let S : Set ℝ := Set.Icc (-2 : ℝ) 2
  refine ⟨nonempty_likelihoodConstraintFamily Nat.zero_lt_one zero_lt_one x a b pL pH
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) S measurableSet_Icc
    (Metric.isBounded_Icc (-2 : ℝ) 2) (by rw [Real.volume_Icc]; norm_num), ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro φ hφ; rw [mem_iInter] at hφ
  have h0 := hφ 0; change φ ∈ sampleIntervalSet (1 : ℝ) x (-1) 1 2 3 at h0
  have h1 := hφ 1
  change φ ∈ normalizationSet (1 : ℝ) x S measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) at h1
  have h2 := hφ 2; change φ ∈ nonnegConeSet (1 : ℝ) x at h2
  have hint_ge : (2 : ℝ) ≤ ∫ t in Set.Icc (-1 : ℝ) 1, gaussianSubspaceEval (1 : ℝ) x φ t := by
    rw [mem_sampleIntervalSet_iff,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval
      1 x (by norm_num : (-1 : ℝ) ≤ 1) φ,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h0
    exact h0.1
  have hint_eq : ∫ t in S, gaussianSubspaceEval (1 : ℝ) x φ t = 1 := by
    rw [mem_normalizationSet_iff,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval
        1 x S measurableSet_Icc (Metric.isBounded_Icc (-2 : ℝ) 2) φ] at h1
    exact h1
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ S := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hint_le :
      ∫ t in Set.Icc (-1 : ℝ) 1, gaussianSubspaceEval (1 : ℝ) x φ t ≤
        ∫ t in S, gaussianSubspaceEval (1 : ℝ) x φ t :=
    setIntegral_mono_set
      (continuous_gaussianSubspaceEval (1 : ℝ) x φ).continuousOn.integrableOn_Icc
      (ae_of_all _ (gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet (1 : ℝ) h2))
      (ae_of_all _ fun t ht ↦ hsub ht)
  linarith

/-! ### End-to-End Central-Unit ML Decision Consistency -/

/-- When the converged likelihood approximations `φPosApprox l`, `φNegApprox l` at each RRH `l`
have the same aggregate log-likelihood ratio sign as `φPosTrue l`, `φNegTrue l`, the central-unit
ML symbol decision `centralUnitMlDecision` agrees identically. -/
theorem centralUnitMlDecision_eq_of_likelihoodApprox {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPosApprox φNegApprox φPosTrue φNegTrue : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    (hsign : (0 ≤ centralUnitLogLikelihoodRatio f φPosApprox φNegApprox r) ↔
      (0 ≤ centralUnitLogLikelihoodRatio f φPosTrue φNegTrue r)) :
    centralUnitMlDecision f φPosApprox φNegApprox r =
      centralUnitMlDecision f φPosTrue φNegTrue r := by
  by_cases h0 : 0 ≤ centralUnitLogLikelihoodRatio f φPosApprox φNegApprox r
  · simp [centralUnitMlDecision_def, h0, hsign.mp h0]
  · have h1 : ¬0 ≤ centralUnitLogLikelihoodRatio f φPosTrue φNegTrue r :=
      fun ht ↦ h0 (hsign.mpr ht)
    simp [centralUnitMlDecision_def, not_le.mp h0, not_le.mp h1]

/-- **End-to-end ML decision consistency from subspace convergence**: if at each RRH `l : Fin R`,
sequences `φPosSeq l` and `φNegSeq l` converge in `gaussianSubspace` to `φPosStar l` and
`φNegStar l` whose pointwise evaluations at `f l (r l)` are strictly positive and yield a nonzero
aggregate log-likelihood ratio, then for all sufficiently large `n`, all local likelihoods are
strictly positive and `centralUnitMlDecision` along the sequence equals the limit decision. -/
theorem centralUnitMlDecision_eventually_eq_of_tendsto_gaussianSubspace {R M : ℕ}
    {NPos NNeg : Fin R → ℕ} {σPos σNeg : Fin R → ℝ}
    {xPos : ∀ l : Fin R, Fin (NPos l) → ℝ} {xNeg : ∀ l : Fin R, Fin (NNeg l) → ℝ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    {φPosSeq : ∀ l : Fin R, ℕ → gaussianSubspace (σPos l) (xPos l)}
    {φNegSeq : ∀ l : Fin R, ℕ → gaussianSubspace (σNeg l) (xNeg l)}
    {φPosStar : ∀ l : Fin R, gaussianSubspace (σPos l) (xPos l)}
    {φNegStar : ∀ l : Fin R, gaussianSubspace (σNeg l) (xNeg l)}
    (htendPos : ∀ l : Fin R, Filter.Tendsto (φPosSeq l) Filter.atTop (nhds (φPosStar l)))
    (htendNeg : ∀ l : Fin R, Filter.Tendsto (φNegSeq l) Filter.atTop (nhds (φNegStar l)))
    (hPosStar : ∀ l : Fin R,
      0 < gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l)))
    (hNegStar : ∀ l : Fin R,
      0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l)))
    (hLLR :
      centralUnitLogLikelihoodRatio f
        (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
        (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ l : Fin R, 0 < localLikelihoodPos (f l)
        (gaussianSubspaceEval (σPos l) (xPos l) (φPosSeq l n)) (r l)) ∧
      (∀ l : Fin R, 0 < localLikelihoodNeg (f l)
        (gaussianSubspaceEval (σNeg l) (xNeg l) (φNegSeq l n)) (r l)) ∧
      centralUnitMlDecision f
        (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosSeq l n))
        (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegSeq l n)) r =
      centralUnitMlDecision f
        (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
        (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r := by
  let evalPos := fun n l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosSeq l n)
  let evalNeg := fun n l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegSeq l n)
  let evalPosStar := fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l)
  let evalNegStar := fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)
  have htend_evalPos : ∀ l, Filter.Tendsto (fun n ↦ evalPos n l (f l (r l)))
      Filter.atTop (nhds (evalPosStar l (f l (r l)))) := fun l ↦
    tendsto_gaussianSubspaceEval_of_tendsto (σPos l) (xPos l) (htendPos l) (f l (r l))
  have htend_evalNeg : ∀ l, Filter.Tendsto (fun n ↦ evalNeg n l (f l (r l)))
      Filter.atTop (nhds (evalNegStar l (f l (r l)))) := fun l ↦
    tendsto_gaussianSubspaceEval_of_tendsto (σNeg l) (xNeg l) (htendNeg l) (f l (r l))
  have htend_llr :
      Filter.Tendsto (fun n ↦ centralUnitLogLikelihoodRatio f (evalPos n) (evalNeg n) r)
        Filter.atTop (nhds (centralUnitLogLikelihoodRatio f evalPosStar evalNegStar r)) := by
    simp only [centralUnitLogLikelihoodRatio_def, localLikelihoodPos_def, localLikelihoodNeg_def]
    induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
    | empty => simp
    | @insert l s hl ih =>
      simp only [Finset.sum_insert hl]
      have hdiv_pos : 0 < evalPosStar l (f l (r l)) / evalNegStar l (f l (r l)) :=
        div_pos (hPosStar l) (hNegStar l)
      exact ((Real.continuousAt_log hdiv_pos.ne').tendsto.comp
        ((htend_evalPos l).div (htend_evalNeg l) (hNegStar l).ne')).add ih
  have hevDec : ∀ᶠ n in Filter.atTop, centralUnitMlDecision f (evalPos n) (evalNeg n) r =
      centralUnitMlDecision f evalPosStar evalNegStar r := by
    rcases lt_or_gt_of_ne hLLR with hlt | hgt
    · filter_upwards [(tendsto_order.1 htend_llr).2 0 hlt] with n hn
      exact centralUnitMlDecision_eq_of_likelihoodApprox f (evalPos n) (evalNeg n)
        evalPosStar evalNegStar r (iff_of_false (not_le.mpr hn) (not_le.mpr hlt))
    · filter_upwards [(tendsto_order.1 htend_llr).1 0 hgt] with n hn
      exact centralUnitMlDecision_eq_of_likelihoodApprox f (evalPos n) (evalNeg n)
        evalPosStar evalNegStar r (iff_of_true hn.le hgt.le)
  filter_upwards [eventually_all.mpr fun l ↦ (tendsto_order.1 (htend_evalPos l)).1 0 (hPosStar l),
    eventually_all.mpr fun l ↦ (tendsto_order.1 (htend_evalNeg l)).1 0 (hNegStar l), hevDec]
    with n hnPos hnNeg hnDec
  exact ⟨hnPos, hnNeg, hnDec⟩

/-- **End-to-end central-unit ML decision consistency for parallel projection**: running
`parallelProjSeq` independently for `+1` and `-1` likelihood models at each RRH `l : Fin R`
yields converged proximity minimizers `(φPosStar, φNegStar)` and eventual agreement of the
central-unit ML symbol decision along the iteration sequence. -/
theorem centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq {R M : ℕ}
    (NPos NNeg : Fin R → ℕ) (hNPos : ∀ l, 0 < NPos l) (hNNeg : ∀ l, 0 < NNeg l)
    (σPos σNeg : Fin R → ℝ) (hσPos : ∀ l, 0 < σPos l) (hσNeg : ∀ l, 0 < σNeg l)
    (xPos : ∀ l, Fin (NPos l) → ℝ) (xNeg : ∀ l, Fin (NNeg l) → ℝ) (QPos QNeg : Fin R → ℕ)
    (aPos bPos pLPos pHPos : ∀ l, Fin (QPos l) → ℝ)
    (aNeg bNeg pLNeg pHNeg : ∀ l, Fin (QNeg l) → ℝ)
    (habPos : ∀ l q, aPos l q < bPos l q) (hpPos : ∀ l q, pLPos l q ≤ pHPos l q)
    (habNeg : ∀ l q, aNeg l q < bNeg l q) (hpNeg : ∀ l q, pLNeg l q ≤ pHNeg l q)
    (SPos SNeg : Fin R → Set ℝ)
    (hSPos_meas : ∀ l, MeasurableSet (SPos l)) (hSPos_bdd : ∀ l, Bornology.IsBounded (SPos l))
    (hSPos_vol : ∀ l, 0 < volume (SPos l))
    (hSNeg_meas : ∀ l, MeasurableSet (SNeg l)) (hSNeg_bdd : ∀ l, Bornology.IsBounded (SNeg l))
    (hSNeg_vol : ∀ l, 0 < volume (SNeg l))
    (βPos : ∀ l, Fin (QPos l + 2) → ℝ) (hβPos_pos : ∀ l q, 0 < βPos l q)
    (hβPos_sum : ∀ l, ∑ q, βPos l q = 1)
    (βNeg : ∀ l, Fin (QNeg l + 2) → ℝ) (hβNeg_pos : ∀ l q, 0 < βNeg l q)
    (hβNeg_sum : ∀ l, ∑ q, βNeg l q = 1)
    (φPos0 : ∀ l, gaussianSubspace (σPos l) (xPos l))
    (φNeg0 : ∀ l, gaussianSubspace (σNeg l) (xNeg l))
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    (hMinNondeg :
      ∀ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
        (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
        (∀ l, IsMinOn (weightedSqDistObj (likelihoodConstraintFamily (σPos l) (xPos l)
          (a := aPos l) (b := bPos l) (pL := pLPos l) (pH := pHPos l)
          (SPos l) (hSPos_meas l) (hSPos_bdd l)) (βPos l)) Set.univ (φPosStar l)) →
        (∀ l, IsMinOn (weightedSqDistObj (likelihoodConstraintFamily (σNeg l) (xNeg l)
          (a := aNeg l) (b := bNeg l) (pL := pLNeg l) (pH := pHNeg l)
          (SNeg l) (hSNeg_meas l) (hSNeg_bdd l)) (βNeg l)) Set.univ (φNegStar l)) →
        (∀ l, 0 < gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l))) ∧
        (∀ l, 0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l))) ∧
        centralUnitLogLikelihoodRatio f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r ≠ 0) :
    ∃ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
      (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
      (∀ l, IsMinOn (weightedSqDistObj (likelihoodConstraintFamily (σPos l) (xPos l)
        (a := aPos l) (b := bPos l) (pL := pLPos l) (pH := pHPos l)
        (SPos l) (hSPos_meas l) (hSPos_bdd l)) (βPos l)) Set.univ (φPosStar l)) ∧
      (∀ l, IsMinOn (weightedSqDistObj (likelihoodConstraintFamily (σNeg l) (xNeg l)
        (a := aNeg l) (b := bNeg l) (pL := pLNeg l) (pH := pHNeg l)
        (SNeg l) (hSNeg_meas l) (hSNeg_bdd l)) (βNeg l)) Set.univ (φNegStar l)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (∀ l, 0 < localLikelihoodPos (f l) (gaussianSubspaceEval (σPos l) (xPos l)
          (parallelProjSeq (likelihoodConstraintFamily (σPos l) (xPos l) (a := aPos l)
            (b := bPos l) (pL := pLPos l) (pH := pHPos l) (SPos l) (hSPos_meas l)
            (hSPos_bdd l)) (βPos l) (φPos0 l) n)) (r l)) ∧
        (∀ l, 0 < localLikelihoodNeg (f l) (gaussianSubspaceEval (σNeg l) (xNeg l)
          (parallelProjSeq (likelihoodConstraintFamily (σNeg l) (xNeg l) (a := aNeg l)
            (b := bNeg l) (pL := pLNeg l) (pH := pHNeg l) (SNeg l) (hSNeg_meas l)
            (hSNeg_bdd l)) (βNeg l) (φNeg0 l) n)) (r l)) ∧
        centralUnitMlDecision f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l)
            (parallelProjSeq (likelihoodConstraintFamily (σPos l) (xPos l) (a := aPos l)
              (b := bPos l) (pL := pLPos l) (pH := pHPos l) (SPos l) (hSPos_meas l)
              (hSPos_bdd l)) (βPos l) (φPos0 l) n))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l)
            (parallelProjSeq (likelihoodConstraintFamily (σNeg l) (xNeg l) (a := aNeg l)
              (b := bNeg l) (pL := pLNeg l) (pH := pHNeg l) (SNeg l) (hSNeg_meas l)
              (hSNeg_bdd l)) (βNeg l) (φNeg0 l) n)) r =
        centralUnitMlDecision f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r := by
  choose φPosStar hPosMin hPosTend _ using fun l : Fin R ↦
    tendsto_likelihoodParallelProjSeq_isMinOn (hNPos l) (hσPos l) (xPos l) (aPos l) (bPos l)
      (pLPos l) (pHPos l) (habPos l) (hpPos l) (SPos l) (hSPos_meas l) (hSPos_bdd l)
      (hSPos_vol l) (hβPos_pos l) (hβPos_sum l) (φPos0 l)
  choose φNegStar hNegMin hNegTend _ using fun l : Fin R ↦
    tendsto_likelihoodParallelProjSeq_isMinOn (hNNeg l) (hσNeg l) (xNeg l) (aNeg l) (bNeg l)
      (pLNeg l) (pHNeg l) (habNeg l) (hpNeg l) (SNeg l) (hSNeg_meas l) (hSNeg_bdd l)
      (hSNeg_vol l) (hβNeg_pos l) (hβNeg_sum l) (φNeg0 l)
  obtain ⟨hPosEval, hNegEval, hLLR⟩ := hMinNondeg φPosStar φNegStar hPosMin hNegMin
  exact ⟨φPosStar, φNegStar, hPosMin, hNegMin,
    centralUnitMlDecision_eventually_eq_of_tendsto_gaussianSubspace f r
      hPosTend hNegTend hPosEval hNegEval hLLR⟩

end Papers.arxiv_2103_11456
