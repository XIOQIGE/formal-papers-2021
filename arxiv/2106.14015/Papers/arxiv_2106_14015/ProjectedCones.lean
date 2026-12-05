module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14015.Defs
public import Papers.arxiv_2106_14015.BallEllipsoidOnline
public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Optimization.Conic.EllipsoidalConeUpdate
public import PaperLib.Optimization.Conic.SimplicialInradius
import Papers.arxiv_2106_14015.Offline
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General Online Contextual Inverse Optimization via Projected Cones

Formalization of Section 5 (`OPL_Section_5.tex`) and `Proof_Appendix.tex` (lines 509–972)
of Besbes, Fonseca, and Lobel (`arXiv:2106.14015v1`) under standard Lean axioms.

## Main declarations

* Subspace existence & stopping rule: `lemma_existence_subspace`, `lemma_stopping_rule_2`.
* Sharp shallow-cut contraction & ray-scaled Lemma 8: `det_ellipsoidCutMatrix_shallow_le_ten`,
  `prod_ellipsoidalConeUpdateWeights_shallow_le_ten`, `lemma_cone_update_general_repaired`,
  `lemma_properties_robust_update_ray_scaled`.
* Repaired Lemma 9: `SubspaceConeState`, `subspaceConeStep`, `subspaceConeTrace`,
  `lemma_cone_updates_per_subspace`.
* Appendix auxiliary bridges & Lemma 10: `lemma_simplicial_cones`, `lemma_cond_number`,
  `lemma_fwl`, `polyhedralConeK`, `polyCenterVec`, `polyCenterSubspace`, `polyCenterSystemMatrix`,
  `isUnit_polyCenterSystemMatrix`, `polyCenterSystemMatrix_mulVec_sol`,
  `polyCenterMinNormVec_unique`, `lemma_gamma_pointed`.
* Repaired Theorem 4 bridge and cost-norm scaling remark:
  `theorem_regret_projectedBallEllipsoids_repaired`, `onlineRegret_per_unit_cost_norm`,
  `onlineRegret_projectedBallEllipsoids_per_unit_cost_norm`.

## Source correspondence

* `OPL_Section_5.tex` (`\label{lemma:existence_subspace}`, `\label{theorem:regret_general_case}`
  repaired via
  `projectedBallEllipsoidsPolicy`, and cost-norm scaling remark on line 194). Algorithm 4
  (`\label{algo:general_algo}`, `ProjectedCones`) and its invariant counterexample live in
  `ProjectedConesAlgo.lean` and `ConeUpdateErrata.lean`.
* `Proof_Appendix.tex` (lines 509–972, including
  `\label{lemma:cone_update_general}`, and `\label{lemma:FWL}`).
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Subspace Projection and Isometry Helpers -/

section SubspaceHelpers

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma inner_basis_sum_smul {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (a : Fin p → ℝ) (i : Fin p) :
    ⟪B i, ∑ j : Fin p, a j • B j⟫_ℝ = a i := by
  simp [inner_sum, real_inner_smul_right, (orthonormal_iff_ite.1 hb) i]

private lemma inner_basis_projVec {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    ⟪B j, projVec B x⟫_ℝ = ⟪B j, x⟫_ℝ := by
  rw [projVec_def, inner_basis_sum_smul hb, projCoords_apply]

private lemma inner_sub_projVec_basis {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    ⟪x - projVec B x, B j⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_comm (B j) x, real_inner_comm (B j) (projVec B x),
    inner_basis_projVec hb x j, sub_self]

private lemma projCoords_projVec {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) :
    projCoords B (projVec B x) = projCoords B x := by
  ext i; rw [projCoords_apply, projCoords_apply, inner_basis_projVec hb x i]

private lemma inner_projVec_left {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪projVec B x, y⟫_ℝ = projCoords B x ⬝ᵥ projCoords B y := by
  simp [projVec_def, sum_inner, real_inner_smul_left, projCoords_apply, dotProduct]

private lemma inner_toLp_projCoords {d p : ℕ} (B : Fin p → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (projCoords B x), WithLp.toLp 2 (projCoords B y)⟫_ℝ =
      projCoords B x ⬝ᵥ projCoords B y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toLp_col_zero {d m : ℕ} (B : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (projCoords B δ), WithLp.toLp 2 (U.col 0)⟫_ℝ =
      ⟪δ, ∑ i : Fin (m + 1), U.col 0 i • B i⟫_ℝ := by
  rw [inner_sum, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp, projCoords_apply,
    real_inner_smul_right, real_inner_comm δ (B i)]

private noncomputable def coordSpanMap {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) :
    EuclideanSpace ℝ (Fin p) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := ∑ i : Fin p, y i • B i
  map_add' y z := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ add_smul (y i) (z i) (B i)
  map_smul' r y := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (y i) (B i)
  norm_map' y := by
    change ‖∑ i : Fin p, y i • B i‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_left, inner_basis_sum_smul hb, Real.norm_eq_abs, sq_abs, sq]

private lemma coordSpanMap_apply {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (y : EuclideanSpace ℝ (Fin p)) :
    coordSpanMap hb y = ∑ i : Fin p, y i • B i := rfl

private lemma coordSpanMap_toLp_projCoords {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) :
    coordSpanMap hb (WithLp.toLp 2 (projCoords B x)) = projVec B x := by
  rw [coordSpanMap_apply, projVec_def]

private lemma norm_toLp_projCoords_le {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (projCoords B x)‖ ≤ ‖x‖ := by
  have horth : ⟪x - projVec B x, projVec B x⟫_ℝ = 0 := by
    nth_rw 2 [projVec_def]; rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_right, inner_sub_projVec_basis hb x i, mul_zero]
  have hpyth : ‖x - projVec B x‖ ^ 2 + ‖projVec B x‖ ^ 2 = ‖x‖ ^ 2 := by
    conv_rhs => rw [show x = (x - projVec B x) + projVec B x from (sub_add_cancel x _).symm]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (coordSpanMap hb).norm_map,
    coordSpanMap_toLp_projCoords]
  linarith [sq_nonneg ‖x - projVec B x‖]

private lemma projVec_eq_self_of_mem_span {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Submodule.span ℝ (Set.range B)) : projVec B x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simp [projVec_def, projCoords_apply, (orthonormal_iff_ite.1 hb) _ i]
  | zero => simp [projVec_def, projCoords_apply]
  | add _ _ _ _ h1 h2 =>
    rw [projVec_def]
    simp_rw [projCoords_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [projVec_def] at h1 h2; simp_rw [projCoords_apply] at h1 h2; rw [h1, h2]
  | smul _ _ _ h1 =>
    rw [projVec_def]
    simp_rw [projCoords_apply, real_inner_smul_right, ← smul_smul, ← Finset.smul_sum]
    rw [projVec_def] at h1; simp_rw [projCoords_apply] at h1; rw [h1]

private lemma projCoords_coordSpanMap {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (y : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (projCoords B (coordSpanMap hb y)) = y := by
  ext i; rw [WithLp.ofLp_toLp, projCoords_apply, coordSpanMap_apply, inner_basis_sum_smul hb]

private lemma span_eq_span_of_linearIndependent_projCoords {d p : ℕ}
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)} (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    Submodule.span ℝ (Set.range δ) = Submodule.span ℝ (Set.range B) := by
  have hδ_li : LinearIndependent ℝ δ := by
    rw [show δ = coordSpanMap hb ∘ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))) from
      funext fun i ↦ by dsimp; rw [coordSpanMap_toLp_projCoords,
        projVec_eq_self_of_mem_span hb (hspan i)]]
    exact hg.map' (coordSpanMap hb).toLinearMap
      (LinearMap.ker_eq_bot.2 (coordSpanMap hb).injective)
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hspan))
  rw [finrank_span_eq_card hδ_li, finrank_span_eq_card hb.linearIndependent]

private lemma coordSpanMap_mem_span {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    (hg_img : ∀ j, coordSpanMap hb (WithLp.toLp 2 (projCoords B (δ j))) = δ j)
    (S : Finset (Fin p)) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ Submodule.span ℝ
      ((fun j ↦ WithLp.toLp 2 (projCoords B (δ j))) '' (S : Set (Fin p)))) :
    coordSpanMap hb y ∈ Submodule.span ℝ (δ '' (S : Set (Fin p))) := by
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨j, hj, rfl⟩ := hz; rw [hg_img j]; exact Submodule.subset_span ⟨j, hj, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private lemma coordSpanMap_orthoProjResidual_sq_ge {d p : ℕ}
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)} (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B))
    {η : ℝ} (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2)
    (i : Fin p) (hi : 0 < i.1) :
    let g := fun j ↦ WithLp.toLp 2 (projCoords B (δ j))
    η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2 := by
  intro g; set S := Finset.univ.filter (· < i); set r := Matrix.orthoProjResidual g S (g i)
  have hg_img : ∀ j, coordSpanMap hb (g j) = δ j := fun j ↦ by
    rw [coordSpanMap_toLp_projCoords hb (δ j), projVec_eq_self_of_mem_span hb (hspan j)]
  have hmem_span : δ i - coordSpanMap hb r ∈ Submodule.span ℝ (δ '' (S : Set (Fin p))) := by
    rw [← hg_img i, ← map_sub]
    exact coordSpanMap_mem_span hb hg_img S (Matrix.sub_orthoProjResidual_mem_span g S (g i))
  have hnorm_le : ‖Matrix.orthoProjResidual δ S (δ i)‖ ≤ ‖r‖ := by
    have hbest := Matrix.norm_orthoProjResidual_le_norm_sub δ S (δ i) hmem_span
    rwa [sub_sub_cancel, (coordSpanMap hb).norm_map] at hbest
  exact (hseq i hi).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)

private lemma circumradius_polyhedralPolarCone_le_arccos {d p : ℕ} (hp : 1 ≤ p) (hpd : p ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B)) (hunit : ∀ i, ‖δ i‖ = 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2) :
    InnerProductGeometry.sphericalCircumradius
        (Optimization.polyhedralPolarCone (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) ≤
      Real.arccos (η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ)) := by
  set g := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
  have hg_unit : ∀ i, ‖g i‖ = 1 := fun i ↦ by
    rw [← (coordSpanMap hb).norm_map, coordSpanMap_toLp_projCoords hb (δ i),
      projVec_eq_self_of_mem_span hb (hspan i), hunit i]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [Optimization.polyhedralPolarCone_circumradius_fin_one g (hg_unit 0)]
    exact Real.arccos_nonneg _
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hden_le : (p : ℝ) * Real.sqrt p ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hd_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact mul_le_mul (by exact_mod_cast hpd) (Real.sqrt_le_sqrt (by exact_mod_cast hpd))
        (Real.sqrt_nonneg _) hd_pos.le
    exact (Optimization.polyhedralPolarCone_circumradius_le_of_sequential hp2 g hg_unit hη0 hη1
      fun i hi ↦ coordSpanMap_orthoProjResidual_sq_ge hb hspan hseq i hi).trans
      (Real.arccos_le_arccos (div_le_div₀ (pow_nonneg hη0.le _)
        (pow_le_pow_of_le_one hη0.le hη1 (Nat.sub_le_sub_right hpd 1)) (by positivity) hden_le))

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [← neg_neg (1 / 10 : ℝ), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  calc Real.exp 1 = (Real.exp (1 / 10 : ℝ)) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (10 / 9 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h1 10
    _ < 3 := by norm_num

end SubspaceHelpers

/-! ### 2. Lemma 6 (Existence of Subspace) and Lemma 7 (Low-Regret Certificate) -/

section SubspaceExistenceAndStopping

/-- **Lemma 6** : at the first period `t₀` where
`fseq t₀ (xPi t₀) ≠ fseq t₀ (xStar t₀)`, every strictly earlier period incurs zero regret, and the
projection of `C(I_{t₀+1})` onto the 1D span `Δ := ℝ ∙ δ_{t₀}` lives in the nonnegative ray
`{γ • δ_{t₀} | γ ≥ 0}` and has `uncertaintyAngle = 0 < π / 2`. -/
theorem lemma_existence_subspace {n d : ℕ} {π : OnlinePolicy n d}
    (hπ : IsFeasibleOnlinePolicy π)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) {t₀ : ℕ}
    (hX : IsBoundedCompact n (Xseq t₀)) (hf : IsUnitLipschitz (fseq t₀))
    (hfirst : (∀ s < t₀, fseq s (playAction π Xseq fseq xStarSeq s) = fseq s (xStarSeq s)) ∧
      fseq t₀ (playAction π Xseq fseq xStarSeq t₀) ≠ fseq t₀ (xStarSeq t₀)) :
    let δ₀ := effectiveDiff (fseq t₀) (playAction π Xseq fseq xStarSeq t₀) (xStarSeq t₀)
    let Δ := ℝ ∙ δ₀
    (∀ s < t₀, ∀ c : EuclideanSpace ℝ (Fin d),
      ⟪fseq s (playAction π Xseq fseq xStarSeq s) - fseq s (xStarSeq s), c⟫_ℝ = 0) ∧
      (Δ.starProjection '' (Subtype.val ''
        onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t₀ + 1))) ⊆
          {c : EuclideanSpace ℝ (Fin d) | ∃ γ : ℝ, 0 ≤ γ ∧ c = γ • δ₀}) ∧
      uncertaintyAngle (Δ.starProjection '' (Subtype.val ''
        onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t₀ + 1)))) = 0 ∧
      uncertaintyAngle (Δ.starProjection '' (Subtype.val ''
        onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t₀ + 1)))) < Real.pi / 2 := by
  dsimp only; set xPi0 := playAction π Xseq fseq xStarSeq t₀
  set δ₀ := effectiveDiff (fseq t₀) xPi0 (xStarSeq t₀)
  set Δ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ℝ ∙ δ₀
  set S : Set (EuclideanSpace ℝ (Fin d)) := Δ.starProjection '' (Subtype.val ''
    onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t₀ + 1)))
  have hδ₀_norm : ‖δ₀‖ = 1 := norm_effectiveDiff_eq_one_of_ne hfirst.2
  have hproj_eq (x : EuclideanSpace ℝ (Fin d)) : Δ.starProjection x = ⟪δ₀, x⟫_ℝ • δ₀ := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (K := Δ)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ₀)) ?_
    rw [Submodule.mem_orthogonal]; rintro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hδ₀_norm, one_pow, mul_one, real_inner_comm x δ₀, sub_self]
  have hmem_xPi0 : xPi0 ∈ Xseq t₀ := playAction_mem_feasible hπ Xseq fseq xStarSeq hX hf
  have hsub : S ⊆ {c : EuclideanSpace ℝ (Fin d) | ∃ γ : ℝ, 0 ≤ γ ∧ c = γ • δ₀} := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; rw [onlineKnowledgeSet_historyAt_succ] at hc
    exact ⟨⟪δ₀, c.1⟫_ℝ, by
      dsimp only [δ₀]; rw [effectiveDiff_def, real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _))
        (by rw [inner_sub_left, sub_nonneg]; exact hc.2 xPi0 hmem_xPi0), hproj_eq c.1⟩
  have hangle : uncertaintyAngle S = 0 := by
    rw [uncertaintyAngle_def]
    refine le_antisymm ?_ (InnerProductGeometry.sphericalCircumradius_nonneg S)
    by_cases hSne : S.Nonempty
    · refine InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere hSne
        ⟨δ₀, mem_sphere_zero_iff_norm.2 hδ₀_norm⟩ fun c hc ↦ ?_
      obtain ⟨γ, hγ, rfl⟩ := hsub hc
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · simp
      · rw [InnerProductGeometry.sphericalRayAngle_smul_left hγ_pos]
        exact (InnerProductGeometry.sphericalRayAngle_self _).le
    · rw [Set.not_nonempty_iff_eq_empty.1 hSne, InnerProductGeometry.sphericalCircumradius_empty]
  exact ⟨fun s hs c ↦ by rw [hfirst.1 s hs, sub_self, inner_zero_left],
    hsub, hangle, hangle ▸ Real.pi_div_two_pos⟩

/-- **Lemma 7** : subspace low-regret certificate. When
`Π_B(C(I_t)) ⊆ E(diag w, U)`, `‖δ - projVec B δ‖ ≤ η`, and the projected ellipsoid quadratic form
satisfies `uᵀ diag(w) u ≤ ε ^ 2` (`0 ≤ ε`), period regret is at most `ε + η`. -/
theorem lemma_stopping_rule_2 {n d m : ℕ}
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {t : ℕ} {h : OnlineHistory n d t}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hcStar : cStar ∈ onlineKnowledgeSet C₀ h)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    {xPi xStar : EuclideanSpace ℝ (Fin n)}
    (hxPi : xPi ∈ forwardOptSet (∑ i : Fin (m + 1), U.col 0 i • B i) X f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f)
    (hsub : (fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (projCoords B c)) ''
        (Subtype.val '' onlineKnowledgeSet C₀ h) ⊆
      Optimization.ellipsoidalCone (Matrix.diagonal w) U)
    {ε η : ℝ} (hε : 0 ≤ ε)
    (hr : ‖effectiveDiff f xPi xStar - projVec B (effectiveDiff f xPi xStar)‖ ≤ η)
    (hu :
      let u := Optimization.ellipsoidalConeUpdateDir U
        (WithLp.toLp 2 (projCoords B (effectiveDiff f xPi xStar)))
      u ⬝ᵥ (Matrix.diagonal w *ᵥ u) ≤ ε ^ 2) :
    ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤ ε + η := by
  refine (regret_le_inner_effectiveDiff hX hf (mem_forwardOptSet_iff.1 hxPi).1 hxStar).trans ?_
  set δ := effectiveDiff f xPi xStar; set r := δ - projVec B δ
  have hrc : ⟪r, cStar.1⟫_ℝ ≤ η := (real_inner_le_norm r cStar.1).trans
    (by simpa [norm_eq_of_mem_sphere cStar] using hr)
  have hcone := Optimization.inner_le_sqrt_quad_of_mem_ellipsoidalCone
    (Matrix.PosDef.diagonal hw) hU
    (hsub (Set.mem_image_of_mem _ (Set.mem_image_of_mem Subtype.val hcStar)))
    ((norm_toLp_projCoords_le hb cStar.1).trans_eq (norm_eq_of_mem_sphere cStar))
    (by rw [inner_toLp_col_zero B U δ]
        exact inner_effectiveDiff_nonpos_of_proxy hxPi (mem_forwardOptSet_iff.1 hxStar).1)
  have hquad : Real.sqrt ((Fin.tail (Uᵀ *ᵥ (WithLp.toLp 2 (projCoords B δ)).ofLp)) ⬝ᵥ
      (Matrix.diagonal w *ᵥ Fin.tail (Uᵀ *ᵥ (WithLp.toLp 2 (projCoords B δ)).ofLp))) ≤ ε := by
    rw [← Optimization.ellipsoidalConeUpdateDir_def]
    exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq hε)
  have hsplit : ⟪δ, cStar.1⟫_ℝ = ⟪r, cStar.1⟫_ℝ +
      ⟪WithLp.toLp 2 (projCoords B δ), WithLp.toLp 2 (projCoords B cStar.1)⟫_ℝ := by
    rw [inner_toLp_projCoords, ← inner_projVec_left, ← inner_add_left, sub_add_cancel]
  linarith [hcone.trans hquad]

end SubspaceExistenceAndStopping

/-! ### 3. Sharp Shallow-Cut Determinant Contraction and Repaired Lemma 8 -/

section ShallowCutAndLemma8

/-- Sharp shallow-cut determinant contraction: for `1 ≤ m`, `W.PosDef`, `0 < u ⬝ᵥ (W *ᵥ u)`,
and `-(1 : ℝ) / (2 * m) ≤ β ≤ 0`, `(ellipsoidCutMatrix m W u β).det ≤ exp(-1 / (10 * m)) * W.det`.
-/
theorem det_ellipsoidCutMatrix_shallow_le_ten {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) {u : Fin m → ℝ}
    (hq : 0 < u ⬝ᵥ (W *ᵥ u)) {β : ℝ} (hβ1 : -(1 : ℝ) / (2 * m) ≤ β) (hβ2 : β ≤ 0) :
    (Optimization.ellipsoidCutMatrix m W u β).det ≤ Real.exp (-(1 : ℝ) / (10 * m)) * W.det := by
  have hWdet : 0 < W.det := hW.det_pos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Optimization.ellipsoidCutMatrix_one, Matrix.det_smul, Fintype.card_fin, pow_one]
    exact mul_le_mul_of_nonneg_right ((by nlinarith : (1 - β) ^ 2 / 4 ≤ 9 / 10).trans
      (by linarith [Real.add_one_le_exp (-(1 : ℝ) / (10 * (1 : ℕ)))])) hWdet.le
  · have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm0 : (0 : ℝ) < m := by linarith
    have hm_sq : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have h1mβ : 1 / 2 ≤ 1 + (m : ℝ) * β := by
      have hmul : (m : ℝ) * (-(1 : ℝ) / (2 * m)) = -1 / 2 := by field_simp [hm0.ne']
      linarith [mul_le_mul_of_nonneg_left hβ1 hm0.le]
    have h1β : 0 < 1 + β := by
      have hle : -(1 / 4 : ℝ) ≤ -(1 : ℝ) / (2 * m) := by
        rw [neg_div, neg_le, neg_neg]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    rw [Optimization.det_ellipsoidCutMatrix_of_two_le hm2 hW hq (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ hWdet.le
    set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
    set r := (m : ℝ) * (1 - β) / ((m : ℝ) + 1)
    have hc_pos : 0 < c := mul_pos (div_pos (by nlinarith) hm_sq) (by nlinarith)
    have hr_pos : 0 < r := div_pos (mul_pos hm0 (by linarith)) (by linarith)
    have hsplit : c ^ m * (((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β))) =
        c ^ (m - 1) * r ^ 2 := by
      rw [show c ^ m = c ^ (m - 1) * c by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ],
        mul_assoc]; congr 1
      dsimp only [c, r]; field_simp [hm_sq.ne', h1β.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    have hc_exp : c ^ (m - 1) ≤ Real.exp ((1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) + 1)) := by
      have h2 := pow_le_pow_left₀ hc_pos.le (by simpa using Real.add_one_le_exp (c - 1)) (m - 1)
      rw [← Real.exp_nat_mul] at h2; refine h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))
      rw [Nat.cast_sub hm, Nat.cast_one]; dsimp only [c]
      field_simp [hm_sq.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    have hr_exp : r ^ 2 ≤ Real.exp (-2 * (1 + (m : ℝ) * β) / ((m : ℝ) + 1)) := by
      have h2 := pow_le_pow_left₀ hr_pos.le (by simpa using Real.add_one_le_exp (r - 1)) 2
      rw [← Real.exp_nat_mul] at h2; refine h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))
      dsimp only [r]; field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    rw [hsplit]
    refine (mul_le_mul hc_exp hr_exp (sq_nonneg r) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, show (1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) + 1) +
        -2 * (1 + (m : ℝ) * β) / ((m : ℝ) + 1) = -(1 + (m : ℝ) * β) ^ 2 / ((m : ℝ) + 1) by
      field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring]
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 + (m : ℝ) * β) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1mβ 2]
    calc -(1 + (m : ℝ) * β) ^ 2 / ((m : ℝ) + 1)
        ≤ -(1 / 4 : ℝ) / ((m : ℝ) + 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = -(1 : ℝ) / (4 * ((m : ℝ) + 1)) := by field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
      _ ≤ -(1 : ℝ) / (10 * (m : ℝ)) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

private lemma prod_eigenvaluesInc_eq_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) : ∏ i : Fin m, hA.eigenvaluesInc ⟨i.1, by simp⟩ = A.det := by
  let σ := (finCongr (Fintype.card_fin m).symm |>.trans Fin.revPerm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  have hprod : ∏ i : Fin m, hA.eigenvaluesInc ⟨i.1, by simp⟩ =
      ∏ i : Fin m, hA.eigenvalues (σ i) := Finset.prod_congr rfl fun i _ ↦ by
    dsimp only [σ]
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  rw [hprod, Equiv.prod_comp σ hA.eigenvalues]
  simpa [RCLike.ofReal_real_eq_id] using hA.det_eq_prod_eigenvalues.symm

/-- Sharp shallow-cut weight product contraction: `∏ w' ≤ exp(-1 / (10 * m)) * ∏ w`. -/
theorem prod_ellipsoidalConeUpdateWeights_shallow_le_ten {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ))
    (hη_le : η ≤ Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) / (2 * m)) :
    ∏ i : Fin m, Optimization.ellipsoidalConeUpdateWeights m w U δ η i ≤
      Real.exp (-(1 : ℝ) / (10 * m)) * ∏ i : Fin m, w i := by
  set r := Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
    (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ))
  have hr : 0 < r := Real.sqrt_pos.2 hq_pos
  have hβ1 : -(1 : ℝ) / (2 * m) ≤ Optimization.ellipsoidalConeUpdateDepth w U δ η := by
    rw [Optimization.ellipsoidalConeUpdateDepth_def, le_div_iff₀ hr,
      show -(1 : ℝ) / (2 * m) * r = -(r / (2 * m)) by ring]; linarith
  have hβ2 : Optimization.ellipsoidalConeUpdateDepth w U δ η ≤ 0 := by
    rw [Optimization.ellipsoidalConeUpdateDepth_def]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0) hr.le
  rw [show (∏ i : Fin m, Optimization.ellipsoidalConeUpdateWeights m w U δ η i) =
      (Optimization.ellipsoidalConeUpdateMatrix m w U δ η).det from by
      simp_rw [Optimization.ellipsoidalConeUpdateWeights_def]
      exact prod_eigenvaluesInc_eq_det
        (Optimization.isHermitian_ellipsoidalConeUpdateMatrix m w U δ η),
    Optimization.ellipsoidalConeUpdateMatrix_def, ← Matrix.det_diagonal]
  exact det_ellipsoidCutMatrix_shallow_le_ten hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ2

/-- **Repaired Lemma 8a** : ray-scaled ellipsoidal cone
update containment together with orthogonality, weight positivity, and both `exp(-1 / (20 * m))`
and `exp(-1 / (10 * m))` weight-product bounds. -/
theorem lemma_cone_update_general_repaired {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin (m + 1))} (hδ_orth : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ))
    (hη_le : η ≤ Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) / (2 * m)) :
    (Optimization.ellipsoidalCone (Matrix.diagonal w) U ∩
        {c | -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ} ⊆
      Optimization.ellipsoidalCone
        (Matrix.diagonal (Optimization.ellipsoidalConeUpdateWeights m w U δ η))
        (Optimization.ellipsoidalConeUpdateBasis m w U δ η)) ∧
      (Optimization.ellipsoidalConeUpdateBasis m w U δ η)ᵀ *
        Optimization.ellipsoidalConeUpdateBasis m w U δ η = 1 ∧
      (∀ i, 0 < Optimization.ellipsoidalConeUpdateWeights m w U δ η i) ∧
      (∏ i : Fin m, Optimization.ellipsoidalConeUpdateWeights m w U δ η i ≤
        Real.exp (-(1 : ℝ) / (20 * m)) * ∏ i : Fin m, w i) ∧
      (∏ i : Fin m, Optimization.ellipsoidalConeUpdateWeights m w U δ η i ≤
        Real.exp (-(1 : ℝ) / (10 * m)) * ∏ i : Fin m, w i) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hη_lt : η < Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) / m :=
    hη_le.trans_lt (div_lt_div_of_pos_left (Real.sqrt_pos.2 hq_pos) hm0 (by linarith))
  exact ⟨Optimization.subset_ellipsoidalConeUpdate_of_scaled hm hw hU hδ_orth hη0 hq_pos hη_le,
    Optimization.ellipsoidalConeUpdateBasis_orthogonal m w hU δ η,
    Optimization.ellipsoidalConeUpdateWeights_pos hm hw hη0 hq_pos hη_lt,
    Optimization.prod_ellipsoidalConeUpdateWeights_shallow_le hm hw U δ hη0 hq_pos hη_le,
    prod_ellipsoidalConeUpdateWeights_shallow_le_ten hm hw U δ hη0 hq_pos hη_le⟩

/-- **Ray-scaled robust cone update slice** :
subspace-projected `ConeUpdate` containment (`η ≤ ε / (2 * d)`) restricted to vectors
`c ∈ C(I_t)` satisfying the ray-scaled condition `-(η * (Uᵀ *ᵥ cProj) 0) ≤ ⟪projVec B δ, c.1⟫_ℝ`,
together with `exp(-1 / (20 * m))` and `exp(-1 / (10 * m))` weight-product bounds. Note that
valid `cStar ∈ C(I_{t+1})` with `‖r‖ ≤ η` can violate this ray-scaled condition and escape the
updated cone (see `not_lemma_properties_robust_update_ray_scaled_guard` and
`not_projectedConesStep_invariant`). -/
theorem lemma_properties_robust_update_ray_scaled {n d m : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d)
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (_hb : Orthonormal ℝ B)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {t : ℕ} {h : OnlineHistory n d t}
    (hsub : (fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (projCoords B c)) ''
        (Subtype.val '' onlineKnowledgeSet C₀ h) ⊆
      Optimization.ellipsoidalCone (Matrix.diagonal w) U)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)}
    (hxPi : xPi ∈ forwardOptSet (∑ i : Fin (m + 1), U.col 0 i • B i) X f) (hxStar : xStar ∈ X)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη : η ≤ ε / (2 * d))
    (hq_gt :
      let u := Optimization.ellipsoidalConeUpdateDir U
        (WithLp.toLp 2 (projCoords B (effectiveDiff f xPi xStar)))
      ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) :
    let δ := effectiveDiff f xPi xStar
    let δ_sub := WithLp.toLp 2 (projCoords B δ)
    let w' := Optimization.ellipsoidalConeUpdateWeights m w U δ_sub η
    let U' := Optimization.ellipsoidalConeUpdateBasis m w U δ_sub η
    (∀ c ∈ onlineKnowledgeSet C₀ h,
      -(η * (Uᵀ *ᵥ (WithLp.toLp 2 (projCoords B c.1)).ofLp) 0) ≤ ⟪projVec B δ, c.1⟫_ℝ →
      WithLp.toLp 2 (projCoords B c.1) ∈ Optimization.ellipsoidalCone (Matrix.diagonal w') U') ∧
      U'ᵀ * U' = 1 ∧ (∀ i, 0 < w' i) ∧
      (∏ i : Fin m, w' i ≤ Real.exp (-(1 : ℝ) / (20 * m)) * ∏ i : Fin m, w i) ∧
      (∏ i : Fin m, w' i ≤ Real.exp (-(1 : ℝ) / (10 * m)) * ∏ i : Fin m, w i) := by
  dsimp only; set δ := effectiveDiff f xPi xStar; set δ_sub := WithLp.toLp 2 (projCoords B δ)
  have hq_pos : 0 < Optimization.ellipsoidalConeUpdateDir U δ_sub ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ_sub) :=
    lt_trans (sq_pos_of_pos hε) hq_gt
  have hη_le : η ≤ Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ_sub ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ_sub)) / (2 * m) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hmd_real : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
    calc η ≤ ε / (2 * d) := hη
      _ ≤ ε / (2 * m) := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right ((Real.lt_sqrt hε.le).2 hq_gt).le (by positivity)
  have hδ_orth : ⟪δ_sub, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 := by
    rw [inner_toLp_col_zero B U δ]; exact inner_effectiveDiff_nonpos_of_proxy hxPi hxStar
  obtain ⟨hcone, hU', hw', hprod20, hprod10⟩ :=
    lemma_cone_update_general_repaired hm hw hU hδ_orth hη0 hq_pos hη_le
  refine ⟨fun c hc hray ↦ hcone ⟨hsub (Set.mem_image_of_mem _
    (Set.mem_image_of_mem Subtype.val hc)), ?_⟩, hU', hw', hprod20, hprod10⟩
  rw [Set.mem_ofPred_eq, inner_toLp_projCoords, ← inner_projVec_left]; exact hray

end ShallowCutAndLemma8

/-! ### 4. Repaired Lemma 9 (Cone Updates per Subspace) -/

section ConeUpdatesPerSubspace

/-- State maintained while operating in a fixed `(m + 1)`-dimensional subspace. -/
structure SubspaceConeState (m : ℕ) where
  /-- Positive diagonal cone weights in ascending order. -/
  weights : Fin m → ℝ
  /-- Positivity of diagonal weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Monotonicity (`λ_0 ≤ … ≤ λ_{m-1}`) of diagonal weights. -/
  weights_mono : Monotone weights
  /-- Orthonormal rotation matrix in the `(m + 1)`-dimensional subspace. -/
  rot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  /-- Orthogonality certificate `rotᵀ * rot = 1`. -/
  rot_orth : rotᵀ * rot = 1
  /-- Number of cone updates performed in this subspace so far. -/
  updates : ℕ

/-- Initial isotropic subspace cone state with weights `fun _ ↦ r₀` and rotation `U₀`. -/
def initSubspaceConeState {m : ℕ} (r₀ : ℝ) (hr₀ : 0 < r₀)
    (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hU₀ : U₀ᵀ * U₀ = 1) :
    SubspaceConeState m where
  weights := fun _ ↦ r₀
  weights_pos := fun _ ↦ hr₀
  weights_mono := fun _ _ _ ↦ le_rfl
  rot := U₀
  rot_orth := hU₀
  updates := 0

/-- Single-period cone-update / low-regret step inside a fixed `(m + 1)`-dimensional subspace. -/
noncomputable def subspaceConeStep {m d : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d)
    (B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 ≤ η)
    (hη : η ≤ ε / (2 * d)) (st : SubspaceConeState m)
    (δ : EuclideanSpace ℝ (Fin d)) : SubspaceConeState m :=
  let δ_sub := WithLp.toLp 2 (projCoords B δ)
  let u := Optimization.ellipsoidalConeUpdateDir st.rot δ_sub
  if hq : ε ^ 2 < u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u) then
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hmd_real : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
    have hq_pos : 0 < u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u) := lt_trans (sq_pos_of_pos hε) hq
    have hsqrt_gt : ε < Real.sqrt (u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u)) := by
      rw [Real.lt_sqrt hε.le]; exact hq
    have hη_lt : η < Real.sqrt (u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u)) / m := by
      calc η ≤ ε / (2 * d) := hη
        _ ≤ ε / (2 * m) := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
        _ < ε / m := div_lt_div_of_pos_left hε hm0 (by linarith)
        _ < _ := div_lt_div_of_pos_right hsqrt_gt hm0
    { weights := Optimization.ellipsoidalConeUpdateWeights m st.weights st.rot δ_sub η
      weights_pos := Optimization.ellipsoidalConeUpdateWeights_pos hm st.weights_pos hη0 hq_pos
        hη_lt
      weights_mono := Optimization.ellipsoidalConeUpdateWeights_mono m st.weights st.rot δ_sub η
      rot := Optimization.ellipsoidalConeUpdateBasis m st.weights st.rot δ_sub η
      rot_orth := Optimization.ellipsoidalConeUpdateBasis_orthogonal m st.weights st.rot_orth
        δ_sub η
      updates := st.updates + 1 }
  else
    st

/-- State trace after `k` steps inside a fixed `(m + 1)`-dimensional subspace. -/
noncomputable def subspaceConeTrace {m d : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d)
    (B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 ≤ η)
    (hη : η ≤ ε / (2 * d)) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hU₀ : U₀ᵀ * U₀ = 1)
    (δSeq : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → SubspaceConeState m
  | 0 => initSubspaceConeState r₀ hr₀ U₀ hU₀
  | k + 1 =>
    subspaceConeStep hm hmd B ε η hε hη0 hη
      (subspaceConeTrace hm hmd B ε η hε hη0 hη r₀ hr₀ U₀ hU₀ δSeq k) (δSeq k)

/-- Exact formula `tan α(E(r₀ • I_m, U₀)) = √r₀` for an isotropic ellipsoidal cone. -/
theorem tan_uncertaintyAngle_isotropic_ellipsoidalCone {m : ℕ} (hm : 1 ≤ m) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) :
    Real.tan (uncertaintyAngle (Optimization.ellipsoidalCone
      (Matrix.diagonal fun _ : Fin m ↦ r₀) U₀)) = Real.sqrt r₀ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [uncertaintyAngle_def,
    Optimization.sphericalCircumradius_ellipsoidalCone_eq_sup' hm (fun _ ↦ hr₀) hU₀]
  have hsup : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun _ : Fin m ↦ r₀) = r₀ :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin m ↦ r₀) (Finset.mem_univ ⟨0, hm⟩))
  rw [hsup, Real.tan_arctan]

private lemma min_eigenvaluesInc_eq_weight_zero {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw_mono : Monotone w) :
    (Matrix.isHermitian_diagonal w).eigenvaluesInc
      ⟨0, by rw [Fintype.card_fin]; exact hm⟩ = w ⟨0, hm⟩ := by
  have : NeZero m := ⟨by omega⟩; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set hD := Matrix.isHermitian_diagonal w
  let i0 : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  let j : Fin m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) i0.rev
  let v := hD.eigenvectorBasis j
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hD.eigenvectorBasis.norm_eq_one j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, Real.norm_eq_abs, sq] using h1
  have hmul : Matrix.diagonal w *ᵥ v.ofLp = hD.eigenvaluesInc i0 • v.ofLp := by
    rw [← show hD.eigenvalues j = hD.eigenvaluesInc i0 by
      rw [Matrix.IsHermitian.eigenvaluesInc_def]; simp [Matrix.IsHermitian.eigenvalues, j]]
    exact hD.mulVec_eigenvectorBasis j
  have hle : w ⟨0, hm⟩ ≤ hD.eigenvaluesInc i0 := by
    have hquad : w ⟨0, hm⟩ * (v.ofLp ⬝ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hw_mono (Fin.zero_le i))
        (mul_self_nonneg _)).trans_eq (by ring)
    simpa [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] using hquad
  have hge : hD.eigenvaluesInc i0 ≤ w ⟨0, hm⟩ := by
    have hray := hD.eigenvaluesInc_zero_le_rayleighQuotient (fun h0 ↦ by
      have h1 := congrFun h0 ⟨0, hm⟩; simp at h1 : (Pi.single ⟨0, hm⟩ (1 : ℝ) : Fin m → ℝ) ≠ 0)
    rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m))) = i0 from Fin.ext rfl] at hray
    simpa [Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using hray
  exact le_antisymm hge hle

private lemma norm_toLp_updateDir_le {m d : ℕ}
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1) :
    ‖WithLp.toLp 2 (Optimization.ellipsoidalConeUpdateDir U
      (WithLp.toLp 2 (projCoords B δ)))‖ ≤ 1 := by
  have hUU : U * Uᵀ = 1 := by
    have hd : U.det * U.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hU
    rw [← Matrix.inv_eq_left_inv hU]
    exact Matrix.mul_nonsing_inv U (isUnit_iff_exists_inv.2 ⟨U.det, hd⟩)
  set g := WithLp.toLp 2 (projCoords B δ)
  have hrot : ‖WithLp.toLp 2 (Uᵀ *ᵥ g.ofLp)‖ = ‖g‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hsq : ∀ v : Fin (m + 1) → ℝ, ∑ i : Fin (m + 1), ‖v i‖ ^ 2 = v ⬝ᵥ v := fun v ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq, hsq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  have htail : ‖WithLp.toLp 2 (Optimization.ellipsoidalConeUpdateDir U g)‖ ≤
      ‖WithLp.toLp 2 (Uᵀ *ᵥ g.ofLp)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Optimization.ellipsoidalConeUpdateDir_def]
    simp only [Fin.tail]
    linarith [sq_nonneg ‖(Uᵀ *ᵥ g.ofLp) 0‖]
  exact htail.trans (hrot.le.trans ((norm_toLp_projCoords_le hb δ).trans hδ))

private lemma quad_diag_const_le_sq {m d : ℕ}
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1)
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hle : r₀ ≤ ε ^ 2) :
    let u := Optimization.ellipsoidalConeUpdateDir U (WithLp.toLp 2 (projCoords B δ))
    u ⬝ᵥ (Matrix.diagonal (fun _ : Fin m ↦ r₀) *ᵥ u) ≤ ε ^ 2 := by
  intro u
  have hu_sq : u ⬝ᵥ u ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by
      nlinarith [norm_toLp_updateDir_le hb hU hδ, norm_nonneg (WithLp.toLp 2 u)]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    rwa [show u ⬝ᵥ u = ∑ i : Fin m, ‖u i‖ ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]]
  rw [show u ⬝ᵥ (Matrix.diagonal (fun _ : Fin m ↦ r₀) *ᵥ u) = r₀ * (u ⬝ᵥ u) by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (mul_le_of_le_one_right hr₀.le hu_sq).trans hle

private lemma subspaceConeTrace_inv {m d : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d)
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη : η ≤ ε / (2 * d))
    {r₀ : ℝ} (hr₀ : (ε / (10 * ((m : ℝ) + 1))) ^ 2 < r₀)
    {U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (δSeq : ℕ → EuclideanSpace ℝ (Fin d)) (hδ : ∀ t, ‖δSeq t‖ ≤ 1) (k : ℕ) :
    let tr := subspaceConeTrace hm hmd B ε η hε hη0 hη r₀
      (lt_trans (sq_pos_of_pos (div_pos hε (by positivity))) hr₀) U₀ hU₀ δSeq k
    (∀ i : Fin m, (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤ tr.weights i) ∧
      ∏ i : Fin m, tr.weights i ≤ r₀ ^ m * Real.exp (-(tr.updates : ℝ) / (10 * (m : ℝ))) := by
  have : NeZero m := ⟨by omega⟩
  have hr₀_pos : 0 < r₀ := lt_trans (sq_pos_of_pos (div_pos hε (by positivity))) hr₀
  induction k with
  | zero => refine ⟨fun _ ↦ hr₀.le, ?_⟩; simp [subspaceConeTrace, initSubspaceConeState]
  | succ k ih =>
    rcases ih with ⟨hw_lo, hprod_le⟩
    set st := subspaceConeTrace hm hmd B ε η hε hη0 hη r₀ hr₀_pos U₀ hU₀ δSeq k
    change (∀ i : Fin m, (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤
        (subspaceConeStep hm hmd B ε η hε hη0 hη st (δSeq k)).weights i) ∧
      ∏ i : Fin m, (subspaceConeStep hm hmd B ε η hε hη0 hη st (δSeq k)).weights i ≤
        r₀ ^ m * Real.exp (-((subspaceConeStep hm hmd B ε η hε hη0 hη st (δSeq k)).updates : ℝ) /
          (10 * (m : ℝ)))
    dsimp only [subspaceConeStep]
    set δ_sub := WithLp.toLp 2 (projCoords B (δSeq k))
    set u := Optimization.ellipsoidalConeUpdateDir st.rot δ_sub
    split_ifs with hq
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hmd_real : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
      have hq_pos : 0 < u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u) := lt_trans (sq_pos_of_pos hε) hq
      have hη_le : η ≤ Real.sqrt (u ⬝ᵥ (Matrix.diagonal st.weights *ᵥ u)) / (2 * m) :=
        hη.trans ((div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)).trans
          (div_le_div_of_nonneg_right ((Real.lt_sqrt hε.le).2 hq).le (by positivity)))
      have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := norm_toLp_updateDir_le hb st.rot_orth (hδ k)
      have hw0_new : (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤
          Optimization.ellipsoidalConeUpdateWeights m st.weights st.rot δ_sub η ⟨0, hm⟩ := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · convert Optimization.ellipsoidalConeUpdateWeights_one_ge st.weights_pos st.rot δ_sub
            hu_norm hq hη0 using 2; norm_num
        · by_cases hsmall : (Matrix.isHermitian_diagonal st.weights).eigenvaluesInc
              ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ (ε / (10 * m)) ^ 2
          · have hpres := Optimization.ellipsoidalConeUpdateWeights_zero_ge_of_small hm2
              st.weights_pos st.rot δ_sub hε hu_norm hq hη0 hη_le hsmall
            rw [min_eigenvaluesInc_eq_weight_zero hm st.weights_mono] at hpres
            exact (hw_lo ⟨0, hm⟩).trans hpres
          · have hη_lt := hη_le.trans_lt
              (div_lt_div_of_pos_left (Real.sqrt_pos.2 hq_pos) hm0 (by linarith))
            have hmul := Optimization.ellipsoidalConeUpdateWeights_zero_ge_mul hm st.weights_pos
              st.rot δ_sub hη0 hq_pos hη_lt
            have htel : ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (ε / (10 * (m : ℝ))) ^ 2 =
                (ε / (10 * ((m : ℝ) + 1))) ^ 2 := by
              field_simp [hm0.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
            exact (htel ▸ mul_le_mul_of_nonneg_left (lt_of_not_ge hsmall).le (sq_nonneg _)).trans
              hmul
      have hprod_new : ∏ i : Fin m,
          Optimization.ellipsoidalConeUpdateWeights m st.weights st.rot δ_sub η i ≤
          r₀ ^ m * Real.exp (-((st.updates + 1 : ℕ) : ℝ) / (10 * (m : ℝ))) := by
        calc ∏ i : Fin m, Optimization.ellipsoidalConeUpdateWeights m st.weights st.rot δ_sub η i
            ≤ Real.exp (-(1 : ℝ) / (10 * m)) * ∏ i : Fin m, st.weights i :=
              prod_ellipsoidalConeUpdateWeights_shallow_le_ten hm st.weights_pos st.rot δ_sub
                hη0 hq_pos hη_le
          _ ≤ Real.exp (-(1 : ℝ) / (10 * m)) *
                (r₀ ^ m * Real.exp (-(st.updates : ℝ) / (10 * (m : ℝ)))) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = r₀ ^ m * Real.exp (-((st.updates + 1 : ℕ) : ℝ) / (10 * (m : ℝ))) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
      exact ⟨fun i ↦ hw0_new.trans (Optimization.ellipsoidalConeUpdateWeights_mono m st.weights
        st.rot δ_sub η (Fin.zero_le i)), hprod_new⟩
    · exact ⟨hw_lo, hprod_le⟩

/-- **Repaired Lemma 9** : repaired with the `10 * p`
threshold (for `p = m + 1`, `2 ≤ p ≤ d`), isotropic initialization `W_{t₀^p} = r₀ • I_{p-1}`,
and sharp `exp(-I / (10 * (p - 1)))` contraction. -/
theorem lemma_cone_updates_per_subspace {m d : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d)
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη : η ≤ ε / (2 * d))
    (δSeq : ℕ → EuclideanSpace ℝ (Fin d)) (hδ : ∀ t, ‖δSeq t‖ ≤ 1) :
    let p : ℕ := m + 1
    let tr := subspaceConeTrace hm hmd B ε η hε hη0 hη r₀ hr₀ U₀ hU₀ δSeq
    ((ε / (10 * (p : ℝ))) ^ 2 < r₀ →
      (∀ k,
        (∏ i : Fin m, (tr k).weights i ≤
          r₀ ^ m * Real.exp (-((tr k).updates : ℝ) / (10 * (m : ℝ)))) ∧
        ((tr k).weights ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≤
          (10 * (p : ℝ) / ε) ^ (2 * (m - 1)) * r₀ ^ m *
            Real.exp (-((tr k).updates : ℝ) / (10 * (m : ℝ)))) ∧
        ((tr k).updates : ℝ) ≤
          20 * (m : ℝ) ^ 2 * Real.log (10 * (p : ℝ) * Real.tan (uncertaintyAngle
            (Optimization.ellipsoidalCone (Matrix.diagonal fun _ : Fin m ↦ r₀) U₀)) / ε)) ∧
      (-(20 : ℝ) * (m : ℝ) * Real.log (10 * (p : ℝ)) < -1 ∧
        ∀ x : ℝ, 20 * (m : ℝ) ^ 2 * Real.log (10 * (p : ℝ) * Real.sqrt r₀ / ε) -
            20 * (m : ℝ) * Real.log (10 * (p : ℝ)) ≤ x →
          (10 * (p : ℝ) / ε) ^ (2 * (m - 1)) * r₀ ^ m *
            Real.exp (-x / (10 * (m : ℝ))) ≤ ε ^ 2)) ∧
    (r₀ ≤ (ε / (10 * (p : ℝ))) ^ 2 →
      (∀ k, (tr k).updates = 0 ∧ tr k = initSubspaceConeState r₀ hr₀ U₀ hU₀) ∧
      ∀ {n t : ℕ} {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
        {h : OnlineHistory n d t} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1},
        cStar ∈ onlineKnowledgeSet C₀ h →
        ((fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (projCoords B c)) ''
          (Subtype.val '' onlineKnowledgeSet C₀ h) ⊆
          Optimization.ellipsoidalCone (Matrix.diagonal fun _ : Fin m ↦ r₀) U₀) →
        ∀ {X : Set (EuclideanSpace ℝ (Fin n))}
          {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
          {xPi xStar : EuclideanSpace ℝ (Fin n)},
          IsBoundedCompact n X → IsUnitLipschitz f →
          xPi ∈ forwardOptSet (∑ i : Fin (m + 1), U₀.col 0 i • B i) X f →
          xStar ∈ forwardOptSet cStar.1 X f →
          ‖effectiveDiff f xPi xStar - projVec B (effectiveDiff f xPi xStar)‖ ≤ η →
          ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤ ε + η) := by
  dsimp only; set tr := subspaceConeTrace hm hmd B ε η hε hη0 hη r₀ hr₀ U₀ hU₀ δSeq
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_real : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  have hp2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
  have hlog_r₀ : Real.log r₀ = 2 * Real.log (Real.sqrt r₀) := by
    conv_lhs => rw [← Real.sq_sqrt hr₀.le]; rw [Real.log_pow]; norm_num
  have hlog_comb : 2 * Real.log (10 * ((m + 1 : ℕ) : ℝ) / ε) + Real.log r₀ =
      2 * Real.log (10 * ((m + 1 : ℕ) : ℝ) * Real.sqrt r₀ / ε) := by
    rw [hlog_r₀, show 10 * ((m + 1 : ℕ) : ℝ) * Real.sqrt r₀ / ε =
      (10 * ((m + 1 : ℕ) : ℝ) / ε) * Real.sqrt r₀ by ring,
      Real.log_mul (by positivity) (Real.sqrt_pos.2 hr₀).ne']; ring
  refine ⟨fun hgt ↦ ⟨fun k ↦ ?_, ?_⟩, fun hle ↦ ⟨?_, ?_⟩⟩
  · have hgt' : (ε / (10 * ((m : ℝ) + 1))) ^ 2 < r₀ := by rwa [← hp_real]
    obtain ⟨hw_lo, hprod_le⟩ := subspaceConeTrace_inv hm hmd hb hε hη0 hη hgt' hU₀ δSeq hδ k
    have hw_lo' : ∀ i : Fin m, (ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2 ≤ (tr k).weights i := by
      simpa [hp_real] using hw_lo
    let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
    have hbase_pos : 0 < (ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2 := by positivity
    have hprod_split : (tr k).weights i_last *
          ((ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2) ^ (m - 1) ≤ ∏ i : Fin m, (tr k).weights i := by
      rw [← Finset.mul_prod_erase Finset.univ (tr k).weights (Finset.mem_univ i_last)]
      refine mul_le_mul_of_nonneg_left ?_ ((tr k).weights_pos i_last).le
      have hcard : (Finset.univ.erase i_last).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i_last), Finset.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun i _ ↦ hw_lo' i
    have hmax_le : (tr k).weights i_last ≤
        (10 * ((m + 1 : ℕ) : ℝ) / ε) ^ (2 * (m - 1)) * r₀ ^ m *
          Real.exp (-((tr k).updates : ℝ) / (10 * (m : ℝ))) := by
      have hdiv_le : (tr k).weights i_last ≤
          (((ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2) ^ (m - 1))⁻¹ *
            (r₀ ^ m * Real.exp (-((tr k).updates : ℝ) / (10 * (m : ℝ)))) :=
        (le_inv_mul_iff₀ (pow_pos hbase_pos _)).2
          (by rw [mul_comm]; exact hprod_split.trans hprod_le)
      rwa [← pow_mul, ← inv_pow, inv_div, ← mul_assoc] at hdiv_le
    have hlog_le := Real.log_le_log (pow_pos hbase_pos _) ((by simp :
        ((ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2) ^ m =
          ∏ _i : Fin m, (ε / (10 * ((m + 1 : ℕ) : ℝ))) ^ 2).trans_le
      ((Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun i _ ↦ hw_lo' i).trans hprod_le))
    rw [Real.log_mul (pow_pos hr₀ _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_pow, Real.log_pow, neg_div,
      show Real.log (ε / (10 * ((m + 1 : ℕ) : ℝ))) = -Real.log (10 * ((m + 1 : ℕ) : ℝ) / ε) by
        rw [← Real.log_inv, inv_div]] at hlog_le
    have hlog_eq : Real.log (10 * ((m : ℝ) + 1) / ε) =
        Real.log (10 * ((m + 1 : ℕ) : ℝ) / ε) := by rw [hp_real]
    have h1 : ((tr k).updates : ℝ) / (10 * (m : ℝ)) ≤
        (m : ℝ) * (2 * Real.log (10 * ((m + 1 : ℕ) : ℝ) / ε) + Real.log r₀) := by
      norm_num at hlog_le; rw [hlog_eq] at hlog_le; linarith
    rw [hlog_comb, div_le_iff₀ (by positivity)] at h1
    rw [tan_uncertaintyAngle_isotropic_ellipsoidalCone hm hr₀ hU₀]
    exact ⟨hprod_le, hmax_le, by nlinarith⟩
  · have hlog_gt1 : 1 < Real.log (10 * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_three.trans_le (by linarith))
    refine ⟨by nlinarith, fun x hx ↦ ?_⟩
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hr₀ _).ne', Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat, neg_div,
      Real.log_div (by positivity) hε.ne']
    have hx_div : (m : ℝ) * Real.log r₀ +
        2 * ((m : ℝ) - 1) * (Real.log (10 * ((m + 1 : ℕ) : ℝ)) - Real.log ε) -
          2 * Real.log ε ≤ x / (10 * (m : ℝ)) := by
      rw [show Real.log (10 * ((m + 1 : ℕ) : ℝ) * Real.sqrt r₀ / ε) =
          Real.log (10 * ((m + 1 : ℕ) : ℝ)) - Real.log ε + Real.log r₀ / 2 by
        rw [← Real.log_div (by positivity) hε.ne']; linarith [hlog_comb]] at hx
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith
  · have hr₀_eps : r₀ ≤ ε ^ 2 :=
      hle.trans (pow_le_pow_left₀ (by positivity) (div_le_self hε.le (by linarith)) 2)
    have htr_eq : ∀ k, tr k = initSubspaceConeState r₀ hr₀ U₀ hU₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        change subspaceConeStep hm hmd B ε η hε hη0 hη (tr k) (δSeq k) = _
        rw [ih]; dsimp only [subspaceConeStep, initSubspaceConeState]
        split_ifs with hq
        · exact absurd hq (not_lt.2 (quad_diag_const_le_sq hb hU₀ (hδ k) hr₀ hr₀_eps))
        · rfl
    exact fun k ↦ ⟨by rw [htr_eq k]; rfl, htr_eq k⟩
  · intro n t C₀ h cStar hcStar hsub X f xPi xStar hX hf hxPi hxStar hr
    exact lemma_stopping_rule_2 hb (fun _ ↦ hr₀) hU₀ hcStar hX hf hxPi hxStar hsub hε.le hr
      (quad_diag_const_le_sq hb hU₀ (norm_effectiveDiff_le_one _ _ _) hr₀
        (hle.trans (pow_le_pow_left₀ (by positivity) (div_le_self hε.le (by linarith)) 2)))

end ConeUpdatesPerSubspace

/-! ### 5. Appendix Aux Lemmas and Lemma 10 (`PolyCenter` and `polyhedralConeK`) -/

section AppendixAndLemma10

/-- **Appendix Lemma 11** : spectral condition-number lower
bound on the inradius of a simplicial cone generated by `p ≥ 2` linearly independent vectors. -/
theorem lemma_simplicial_cones {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    let hG : (Matrix.gram ℝ g).IsHermitian :=
      (Matrix.posDef_gram_iff_linearIndependent.2 hg).isHermitian
    (Real.sqrt p)⁻¹ * Real.sqrt
        (hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ /
          hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩) ≤
      Optimization.coneInradius (Optimization.simplicialCone g) :=
  Optimization.simplicialCone_inradius_ge hp g hg

/-- **Appendix Lemma 12** : repaired with full leave-one-out range
`i ∈ Fin p` (covering `i = 0`), bounding `λ_max(G' G) / λ_min(G' G) ≤ (p / φ) ^ 2`. -/
theorem lemma_cond_number {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (hp : 2 ≤ p) (g : Fin p → E) (hunit : ∀ i, ‖g i‖ = 1)
    (hg : LinearIndependent ℝ g) :
    let hG : (Matrix.gram ℝ g).IsHermitian :=
      (Matrix.posDef_gram_iff_linearIndependent.2 hg).isHermitian
    let φ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖)
    hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩ /
        hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ ≤
      ((p : ℝ) / φ) ^ 2 :=
  Matrix.gram_condition_le_sq_div hp g hunit hg

/-- **Appendix Lemma 13** : Frisch–Waugh–Lovell sequential residual lower
bound on leave-one-out residuals. -/
theorem lemma_fwl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (g : Fin p → E) (hunit : ∀ i, ‖g i‖ = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2)
    (i : Fin p) :
    η ^ (2 * (p - 1 - i.1) + if 0 < i.1 then 2 else 0) ≤
      ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 :=
  Matrix.orthoProjResidual_sq_ge_of_sequential g hunit hη0 hseq i

/-- Period-`t` polyhedral cone `K_t = {c ∈ span δ | ∀ i, 0 ≤ ⟪δ i, c⟫_ℝ}`. -/
def polyhedralConeK {d p : ℕ} (δ : Fin p → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {c | c ∈ Submodule.span ℝ (Set.range δ) ∧ ∀ i : Fin p, 0 ≤ ⟪δ i, c⟫_ℝ}

theorem polyhedralConeK_def {d p : ℕ} (δ : Fin p → EuclideanSpace ℝ (Fin d)) :
    polyhedralConeK δ =
      {c | c ∈ Submodule.span ℝ (Set.range δ) ∧ ∀ i : Fin p, 0 ≤ ⟪δ i, c⟫_ℝ} := (rfl)

@[simp, grind =]
theorem mem_polyhedralConeK_iff {d p : ℕ} {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} :
    c ∈ polyhedralConeK δ ↔
      c ∈ Submodule.span ℝ (Set.range δ) ∧ ∀ i : Fin p, 0 ≤ ⟪δ i, c⟫_ℝ := Iff.rfl

/-- `PolyCenter` circumcenter vector in `B`-coordinates `ℝ^p`. -/
noncomputable def polyCenterVec {d p : ℕ} (hp : 1 ≤ p)
    (B : Fin p → EuclideanSpace ℝ (Fin d)) (δ : Fin p → EuclideanSpace ℝ (Fin d))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
  Optimization.polyCenterPoint (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))) hp hg

theorem polyCenterVec_def {d p : ℕ} (hp : 1 ≤ p)
    (B : Fin p → EuclideanSpace ℝ (Fin d)) (δ : Fin p → EuclideanSpace ℝ (Fin d))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    polyCenterVec hp B δ hg =
      Optimization.polyCenterPoint (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))) hp hg := (rfl)

/-- `PolyCenter` circumcenter lifted into ambient space `S^(d-1)`.
-/
noncomputable def polyCenterSubspace {d p : ℕ} (hp : 1 ≤ p)
    (B : Fin p → EuclideanSpace ℝ (Fin d)) (hb : Orthonormal ℝ B)
    (δ : Fin p → EuclideanSpace ℝ (Fin d))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨coordSpanMap hb (polyCenterVec hp B δ hg : EuclideanSpace ℝ (Fin p)),
    mem_sphere_zero_iff_norm.2 (by rw [(coordSpanMap hb).norm_map, norm_eq_of_mem_sphere])⟩

theorem polyCenterSubspace_def {d p : ℕ} (hp : 1 ≤ p)
    (B : Fin p → EuclideanSpace ℝ (Fin d)) (hb : Orthonormal ℝ B)
    (δ : Fin p → EuclideanSpace ℝ (Fin d))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    (polyCenterSubspace hp B hb δ hg : EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin p, (polyCenterVec hp B δ hg : EuclideanSpace ℝ (Fin p)) i • B i := (rfl)

/-- Coefficient matrix of the `k`-th `p × p` linear system in Algorithm 3 (`PolyCenter`):
row `k` enforces `⟪polyCenterInteriorDir g, c⟫_ℝ = 1` and row `i ≠ k` enforces `⟪g i, c⟫_ℝ = 0`.
-/
noncomputable def polyCenterSystemMatrix {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (k : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i = k then (Optimization.polyCenterInteriorDir g).ofLp j else (g i).ofLp j

theorem polyCenterSystemMatrix_def {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    polyCenterSystemMatrix g k = Matrix.of fun i j ↦
      if i = k then (Optimization.polyCenterInteriorDir g).ofLp j else (g i).ofLp j := (rfl)

/-- Each of the `p` `PolyCenter` `p × p` system matrices `polyCenterSystemMatrix g k` is
invertible (`IsUnit`) whenever `1 ≤ p` and `g` is linearly independent. -/
theorem isUnit_polyCenterSystemMatrix {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g) (k : Fin p) :
    IsUnit (polyCenterSystemMatrix g k) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let vx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hrow : ∀ i : Fin p, (polyCenterSystemMatrix g k *ᵥ v) i = 0 := fun i ↦ by rw [hv_mul]; rfl
  have hz : ⟪Optimization.polyCenterInteriorDir g, vx⟫_ℝ = 0 := by
    have hk := hrow k
    simpa [polyCenterSystemMatrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, vx,
      mul_comm] using hk
  have hne_i : ∀ i ≠ k, ⟪g i, vx⟫_ℝ = 0 := fun i hik ↦ by
    have hi := hrow i
    simpa [polyCenterSystemMatrix_def, hik, Matrix.mulVec, dotProduct, PiLp.inner_apply, vx,
      mul_comm] using hi
  have hne_sum : ∑ i : Fin p, g i ≠ 0 := fun h0 ↦ by
    have hlin := (Fintype.linearIndependent_iff.1 hg (fun _ ↦ (1 : ℝ)) (by simp [h0])) ⟨0, hp⟩
    exact one_ne_zero hlin
  have hsum_eq : ∑ i : Fin p, g i =
      ‖∑ i : Fin p, g i‖ • Optimization.polyCenterInteriorDir g := by
    rw [Optimization.polyCenterInteriorDir_def, smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.2 hne_sum).ne', one_smul]
  have hsum_z : ∑ i : Fin p, ⟪g i, vx⟫_ℝ = 0 := by
    rw [← sum_inner, hsum_eq, real_inner_smul_left, hz, mul_zero]
  have hgk : ⟪g k, vx⟫_ℝ = 0 := by
    rw [← Finset.sum_eq_single k (fun i _ hik ↦ hne_i i hik)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    exact hsum_z
  have hall : ∀ i : Fin p, ⟪g i, vx⟫_ℝ = 0 := fun i ↦ by
    by_cases hik : i = k
    · exact hik ▸ hgk
    · exact hne_i i hik
  have hcard : Fintype.card (Fin p) = Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by simp
  let hb := basisOfLinearIndependentOfCardEqFinrank' g hg hcard
  have hcoe : ⇑hb = g := coe_basisOfLinearIndependentOfCardEqFinrank' g hg hcard
  have hvx0 : vx = 0 := InnerProductSpace.ext_inner_left_basis hb fun i ↦ by
    rw [hcoe, hall i, inner_zero_right]
  exact hv_ne (by ext i; simpa [vx] using congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x i) hvx0)

/-- `Optimization.polyCenterSystemSol g hg k` is the unique solution of the `k`-th `p × p`
linear system `polyCenterSystemMatrix g k *ᵥ x = Pi.single k 1`. -/
theorem polyCenterSystemMatrix_mulVec_sol {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g) (k : Fin p)
    (x : Fin p → ℝ) :
    polyCenterSystemMatrix g k *ᵥ x = Pi.single k (1 : ℝ) ↔
      x = (Optimization.polyCenterSystemSol g hg k).ofLp := by
  constructor
  · intro hx
    let vx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hrow : ∀ i : Fin p,
        (polyCenterSystemMatrix g k *ᵥ x) i = (Pi.single k (1 : ℝ) : Fin p → ℝ) i :=
      fun i ↦ congrFun hx i
    have hz : ⟪Optimization.polyCenterInteriorDir g, vx⟫_ℝ = 1 := by
      have hk := hrow k; simp only [Pi.single_eq_same] at hk
      simpa [polyCenterSystemMatrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, vx,
        mul_comm] using hk
    have horth : ∀ i ≠ k, ⟪g i, vx⟫_ℝ = 0 := fun i hik ↦ by
      have hi := hrow i; simp only [Pi.single_eq_of_ne hik] at hi
      simpa [polyCenterSystemMatrix_def, hik, Matrix.mulVec, dotProduct, PiLp.inner_apply, vx,
        mul_comm] using hi
    exact congrArg WithLp.ofLp (Optimization.eq_polyCenterSystemSol_of_inner hp hg hz horth)
  · intro hx; subst hx; ext i
    by_cases hik : i = k
    · subst hik; simp only [Pi.single_eq_same]
      simpa [polyCenterSystemMatrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm] using Optimization.inner_polyCenterInteriorDir_polyCenterSystemSol hp g hg i
    · simp only [Pi.single_eq_of_ne hik]
      simpa [polyCenterSystemMatrix_def, hik, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm] using Optimization.inner_polyCenterSystemSol_of_ne g hg hik

/-- Uniqueness of the `PolyCenter` simplex quadratic-program minimizer: any element of
`polyCenterSimplexImage g hg` with norm at most `‖polyCenterMinNormVec g hp hg‖` equals
`polyCenterMinNormVec g hp hg`. -/
theorem polyCenterMinNormVec_unique {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g)
    {c : EuclideanSpace ℝ (Fin p)} (hc : c ∈ Optimization.polyCenterSimplexImage g hg)
    (hle : ‖c‖ ≤ ‖Optimization.polyCenterMinNormVec g hp hg‖) :
    c = Optimization.polyCenterMinNormVec g hp hg := by
  set c₀ := Optimization.polyCenterMinNormVec g hp hg
  have hmid : ((1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c) ∈ Optimization.polyCenterSimplexImage g hg :=
    Optimization.convex_polyCenterSimplexImage g hg
      (Optimization.polyCenterMinNormVec_mem g hp hg) hc (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid := Optimization.isMinOn_norm_polyCenterMinNormVec g hp hg hmid
  have hpar := parallelogram_law_with_norm ℝ c₀ c
  have hmid_sq : ‖(1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c‖ ^ 2 = (1 / 4 : ℝ) * ‖c₀ + c‖ ^ 2 := by
    rw [show (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • (c₀ + c) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hc₀_le : ‖c₀‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmin_mid 2
  have hcsq : ‖c‖ ^ 2 ≤ ‖c₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsub0 : ‖c₀ - c‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₀ - c‖]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsub0))).symm

private lemma linearIndependent_projCoords_of_sequential {d p : ℕ}
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B)) (hunit : ∀ i, ‖δ i‖ = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2) :
    LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))) := by
  set g : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
  have hg_unit : ∀ i, ‖g i‖ = 1 := fun i ↦ by
    rw [← (coordSpanMap hb).norm_map, coordSpanMap_toLp_projCoords hb (δ i),
      projVec_eq_self_of_mem_span hb (hspan i), hunit i]
  exact Optimization.linearIndependent_of_sequential_orthoProjResidual g hg_unit hη0 hη1
    fun i hi ↦ coordSpanMap_orthoProjResidual_sq_ge hb hspan hseq i hi

private lemma isCircumcenter_coordSpanMap_polyhedralPolarCone {d p : ℕ} (hp : 1 ≤ p)
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B))
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i)))) :
    let g := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
    polyhedralConeK δ = coordSpanMap hb '' Optimization.polyhedralPolarCone g ∧
      uncertaintyAngle (polyhedralConeK δ) =
        InnerProductGeometry.sphericalCircumradius (Optimization.polyhedralPolarCone g) ∧
      IsCircumcenter (polyhedralConeK δ) (polyCenterSubspace hp B hb δ hg) ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        IsCircumcenter (polyhedralConeK δ) u → u = polyCenterSubspace hp B hb δ hg := by
  set g : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
  have hg_img : ∀ i, coordSpanMap hb (g i) = δ i := fun i ↦ by
    rw [coordSpanMap_toLp_projCoords hb (δ i), projVec_eq_self_of_mem_span hb (hspan i)]
  have hspan_eq := span_eq_span_of_linearIndependent_projCoords hb hspan hg
  have hK_eq : polyhedralConeK δ = coordSpanMap hb '' Optimization.polyhedralPolarCone g := by
    ext x; rw [mem_polyhedralConeK_iff]; constructor
    · rintro ⟨hx_span, hx_inn⟩; rw [hspan_eq] at hx_span
      refine ⟨WithLp.toLp 2 (projCoords B x),
        (Optimization.mem_polyhedralPolarCone_iff g).2 fun i ↦ ?_,
        (coordSpanMap_toLp_projCoords hb x).trans (projVec_eq_self_of_mem_span hb hx_span)⟩
      rw [← (coordSpanMap hb).inner_map_map, hg_img i, coordSpanMap_toLp_projCoords,
        projVec_eq_self_of_mem_span hb hx_span]; exact hx_inn i
    · rintro ⟨y, hy, rfl⟩; refine ⟨?_, fun i ↦ ?_⟩
      · rw [hspan_eq, coordSpanMap_apply]; exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [← hg_img i, (coordSpanMap hb).inner_map_map]
        exact (Optimization.mem_polyhedralPolarCone_iff g).1 hy i
  set u₀ := polyCenterVec hp B δ hg; set w₀ := polyCenterSubspace hp B hb δ hg
  set r₀ := ‖Optimization.polyCenterMinNormVec g hp hg‖
  have hr₀_pos : 0 < r₀ := Optimization.norm_polyCenterMinNormVec_pos g hp hg
  have hcap_w₀ : InnerProductGeometry.sphericalCapRadius (polyhedralConeK δ) w₀ =
      Real.arccos r₀ := by
    have hmap : (fun c : EuclideanSpace ℝ (Fin d) ↦
        InnerProductGeometry.sphericalRayAngle c (w₀ : EuclideanSpace ℝ (Fin d))) ''
          polyhedralConeK δ =
        (fun x : EuclideanSpace ℝ (Fin p) ↦
          InnerProductGeometry.sphericalRayAngle x (u₀ : EuclideanSpace ℝ (Fin p))) ''
          Optimization.polyhedralPolarCone g := by
      ext a; constructor
      · rintro ⟨c, hc, rfl⟩; rw [hK_eq] at hc; obtain ⟨x, hx, rfl⟩ := hc
        exact ⟨x, hx, (InnerProductGeometry.sphericalRayAngle_linearIsometry
          (coordSpanMap hb) x u₀).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨coordSpanMap hb x, hK_eq ▸ ⟨x, hx, rfl⟩,
          InnerProductGeometry.sphericalRayAngle_linearIsometry (coordSpanMap hb) x u₀⟩
    rw [InnerProductGeometry.sphericalCapRadius_def, hmap,
      ← InnerProductGeometry.sphericalCapRadius_def,
      show u₀ = Optimization.polyCenterPoint g hp hg from polyCenterVec_def hp B δ hg,
      InnerProductGeometry.isSphericalCircumcenter_iff.1
        (Optimization.isSphericalCircumcenter_polyCenterPoint hp g hg),
      Optimization.sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm hp g hg]
  have hcap_ge (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      Real.arccos r₀ ≤ InnerProductGeometry.sphericalCapRadius (polyhedralConeK δ) w := by
    by_cases hpi2 : Real.pi / 2 ≤ InnerProductGeometry.sphericalCapRadius (polyhedralConeK δ) w
    · exact (Real.arccos_lt_pi_div_two.2 hr₀_pos).le.trans hpi2
    · have hlt : InnerProductGeometry.sphericalCapRadius (polyhedralConeK δ) w < Real.pi / 2 :=
        lt_of_not_ge hpi2
      set wp := WithLp.toLp 2 (projCoords B (w : EuclideanSpace ℝ (Fin d)))
      have hwp_le : ‖wp‖ ≤ 1 :=
        (norm_toLp_projCoords_le hb w.1).trans_eq (norm_eq_of_mem_sphere w)
      have hinner_eq (x : EuclideanSpace ℝ (Fin p)) :
          ⟪coordSpanMap hb x, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪x, wp⟫_ℝ := by
        rw [coordSpanMap_apply, sum_inner, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [wp, real_inner_smul_left, projCoords_apply, mul_comm]
      have hwp0 : wp ≠ 0 := fun h0 ↦ by
        let x₀ := Optimization.polyCenterRay g hg ⟨0, hp⟩
        have hmem_K : coordSpanMap hb x₀ ∈ polyhedralConeK δ := by
          rw [hK_eq]
          exact ⟨x₀, Optimization.polyCenterRay_mem_polyhedralPolarCone g hg ⟨0, hp⟩, rfl⟩
        have hx₀_ne : coordSpanMap hb x₀ ≠ 0 := by
          rw [ne_eq, ← norm_eq_zero, (coordSpanMap hb).norm_map, Optimization.norm_polyCenterRay]
          exact one_ne_zero
        have hle := InnerProductGeometry.le_sphericalCapRadius_of_mem hmem_K w
        rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hx₀_ne
            (norm_eq_of_mem_sphere w), real_inner_smul_left, hinner_eq, h0, inner_zero_right,
          mul_zero, Real.arccos_zero] at hle
        linarith
      let u' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
        ⟨‖wp‖⁻¹ • wp, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hwp0)⟩
      have hcap_u' :
          InnerProductGeometry.sphericalCapRadius (Optimization.polyhedralPolarCone g) u' ≤
            InnerProductGeometry.sphericalCapRadius (polyhedralConeK δ) w := by
        refine (InnerProductGeometry.sphericalCapRadius_le_iff
          ⟨0, (Optimization.mem_polyhedralPolarCone_iff g).2 fun _ ↦ by simp⟩ u').2
          fun x hx ↦ ?_
        by_cases hx0 : x = 0
        · subst hx0; rw [InnerProductGeometry.sphericalRayAngle_zero_left]
          exact InnerProductGeometry.sphericalCapRadius_nonneg _ _
        · have hcx_ne : coordSpanMap hb x ≠ 0 :=
            fun h ↦ hx0 ((coordSpanMap hb).injective (h.trans (map_zero _).symm))
          have hmem_K : coordSpanMap hb x ∈ polyhedralConeK δ := by rw [hK_eq]; exact ⟨x, hx, rfl⟩
          have hle := InnerProductGeometry.le_sphericalCapRadius_of_mem hmem_K w
          rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hcx_ne
              (norm_eq_of_mem_sphere w), (coordSpanMap hb).norm_map, ← map_smul, hinner_eq,
            show wp = ‖wp‖ • u'.1 from by
              dsimp only [u']
              rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.2 hwp0).ne', one_smul],
            real_inner_smul_right] at hle
          have hpos : 0 < ‖wp‖ * ⟪‖x‖⁻¹ • x, u'.1⟫_ℝ :=
            Real.arccos_lt_pi_div_two.1 (hle.trans_lt hlt)
          have hiu_pos : 0 < ⟪‖x‖⁻¹ • x, u'.1⟫_ℝ := pos_of_mul_pos_right hpos (norm_nonneg wp)
          rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hx0
            (norm_eq_of_mem_sphere u')]
          exact (Real.arccos_le_arccos (mul_le_of_le_one_left hiu_pos.le hwp_le)).trans hle
      exact (Optimization.sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm
        hp g hg).symm.trans_le
        ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius u').trans hcap_u')
  have hang_eq : uncertaintyAngle (polyhedralConeK δ) = Real.arccos r₀ := by
    rw [uncertaintyAngle_def]; refine le_antisymm
      ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius w₀).trans_eq hcap_w₀) ?_
    rw [InnerProductGeometry.sphericalCircumradius_def]
    exact le_csInf ⟨_, w₀, rfl⟩ fun _ ⟨w, hw⟩ ↦ hw ▸ hcap_ge w
  have hcirc : IsCircumcenter (polyhedralConeK δ) w₀ := by
    rw [isCircumcenter_iff, InnerProductGeometry.isSphericalCircumcenter_iff,
      ← uncertaintyAngle_def, hang_eq, hcap_w₀]
  have hK0 : (polyhedralConeK δ \ {(0 : EuclideanSpace ℝ (Fin d))}).Nonempty := by
    refine ⟨coordSpanMap hb (Optimization.polyCenterRay g hg ⟨0, hp⟩), ?_, norm_pos_iff.1 ?_⟩
    · rw [hK_eq]; exact ⟨_, Optimization.polyCenterRay_mem_polyhedralPolarCone g hg ⟨0, hp⟩, rfl⟩
    · rw [(coordSpanMap hb).norm_map, Optimization.norm_polyCenterRay]; exact zero_lt_one
  exact ⟨hK_eq,
    by rw [hang_eq, Optimization.sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm
      hp g hg],
    hcirc, fun u hu ↦ circumcenter_unique hK0 (hang_eq ▸ Real.arccos_lt_pi_div_two.2 hr₀_pos)
      hu hcirc⟩

/-- **Lemma 10** : for `η ∈ (0, 1]`, `1 ≤ p ≤ d`, orthonormal
`B : Fin p → ℝ^d` spanning sequential effective differences `δ` with residuals `≥ η`:
(a) `projVec B '' C(I_t) ⊆ polyhedralConeK δ`;
(b) the `p` `p × p` linear systems `polyCenterSystemMatrix g k` (`O(p^4)` total elimination
cost) are invertible with unique solutions `polyCenterSystemSol`, and `polyCenterSubspace`
normalizes the unique simplex QP minimizer to the unique circumcenter of `polyhedralConeK δ`;
(c) `uncertaintyAngle (polyhedralConeK δ) ≤ Real.arccos (η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem lemma_gamma_pointed {n d p t : ℕ} (hp : 1 ≤ p) (hpd : p ≤ d) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B)) (hunit : ∀ i, ‖δ i‖ = 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h : OnlineHistory n d t) (τ : Fin p → Fin t)
    (hδ_hist : ∀ i, δ i =
      effectiveDiff (h.pastContext (τ i)) (h.pastChosen (τ i)) (h.pastOptimal (τ i)))
    (hchosen : ∀ i, h.pastChosen (τ i) ∈ h.pastFeasible (τ i)) :
    let g := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
    (projVec B '' (Subtype.val '' onlineKnowledgeSet C₀ h) ⊆ polyhedralConeK δ) ∧
      (LinearIndependent ℝ g ∧
        ∀ hg : LinearIndependent ℝ g,
          IsCircumcenter (polyhedralConeK δ) (polyCenterSubspace hp B hb δ hg) ∧
            (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              IsCircumcenter (polyhedralConeK δ) u → u = polyCenterSubspace hp B hb δ hg) ∧
            (∀ k : Fin p, IsUnit (polyCenterSystemMatrix g k) ∧
              ∀ x : Fin p → ℝ,
                polyCenterSystemMatrix g k *ᵥ x = Pi.single k (1 : ℝ) ↔
                  x = (Optimization.polyCenterSystemSol g hg k).ofLp) ∧
            (∀ c ∈ Optimization.polyCenterSimplexImage g hg,
              ‖c‖ ≤ ‖Optimization.polyCenterMinNormVec g hp hg‖ →
                c = Optimization.polyCenterMinNormVec g hp hg)) ∧
      uncertaintyAngle (polyhedralConeK δ) ≤
        Real.arccos (η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ)) := by
  dsimp only
  have hg := linearIndependent_projCoords_of_sequential hb hspan hunit hη0 hη1 hseq
  obtain ⟨_, hang_polar, _, _⟩ :=
    isCircumcenter_coordSpanMap_polyhedralPolarCone hp hb hspan hg
  have hspan_eq := span_eq_span_of_linearIndependent_projCoords hb hspan hg
  have hsub_K : projVec B '' (Subtype.val '' onlineKnowledgeSet C₀ h) ⊆ polyhedralConeK δ := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; rw [mem_polyhedralConeK_iff]; refine ⟨?_, fun i ↦ ?_⟩
    · rw [hspan_eq, projVec_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hc_opt : 0 ≤ ⟪δ i, c.1⟫_ℝ := by
        rw [hδ_hist i, effectiveDiff_def, real_inner_smul_left]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by
          rw [inner_sub_left, sub_nonneg]
          exact (mem_onlineKnowledgeSet_iff.1 hc).2 (τ i) (h.pastChosen (τ i)) (hchosen i))
      rw [← projVec_eq_self_of_mem_span hb (hspan i), inner_projVec_left,
        projCoords_projVec hb c.1, ← inner_projVec_left, projVec_eq_self_of_mem_span hb (hspan i)]
      exact hc_opt
  refine ⟨hsub_K, ⟨hg, fun hg' ↦
    let hres := isCircumcenter_coordSpanMap_polyhedralPolarCone hp hb hspan hg'
    ⟨hres.2.2.1, hres.2.2.2, fun k ↦ ⟨isUnit_polyCenterSystemMatrix hp hg' k,
      polyCenterSystemMatrix_mulVec_sol hp hg' k⟩, fun _ hc hle ↦
        polyCenterMinNormVec_unique hp hg' hc hle⟩⟩,
    hang_polar.symm ▸
      circumradius_polyhedralPolarCone_le_arccos hp hpd hη0 hη1 hb hspan hunit hseq⟩

end AppendixAndLemma10

/-! ### 6. Repaired Theorem 4 Bridge and Cost-Norm Scaling Remark -/

section RepairedTheorem4AndScaling

/-- **Repaired Theorem 4**: universal `O(d^3 ln T)` (hence
`O(d^4 ln T)`) worst-case regret and structural rank/spectral-decomposition complexity of the
repaired replacement policy `projectedBallEllipsoidsPolicy` for every `n`, `2 ≤ d`, `1 ≤ T`, and
any initial knowledge set `C₀ ⊆ S^(d-1)`. (For the failure of Algorithm 4's original `ConeUpdate`
cone-containment invariant, see `ProjectedConesAlgo.lean` and `not_projectedConesStep_invariant`.)
-/
theorem theorem_regret_projectedBallEllipsoids_repaired (n d T : ℕ) (hd : 2 ≤ d) (hT : 1 ≤ T)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsFeasibleOnlinePolicy (projectedBallEllipsoidsPolicy n d hd T) ∧
      onlineWorstCaseRegret (projectedBallEllipsoidsPolicy n d hd T) T C₀ ≤
        40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) + 2 * (d : ℝ) + 1 ∧
      onlineWorstCaseRegret (projectedBallEllipsoidsPolicy n d hd T) T C₀ ≤
        43 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2) ∧
      ∀ (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
        (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        let tr := ballEllipsoidTrace hd T Xseq fseq xStarSeq
        (tr T).subUpdates ≤ d ∧
          (tr T).subUpdates + ∑ p : Fin d, (tr T).ellipsoidUpdates p.succ ≤ T ∧
          (∑ p : Fin d, ((tr T).ellipsoidUpdates p.succ : ℝ)) ≤
            40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) := by
  refine ⟨isFeasibleOnlinePolicy_projectedBallEllipsoidsPolicy n d hd T,
    (theorem_regret_general_case_repaired n d T hd hT C₀).1,
    (theorem_regret_general_case_repaired n d T hd hT C₀).2,
    fun Xseq fseq xStarSeq ↦ ?_⟩
  have hcomp := projectedBallEllipsoids_poly_time n d T hd Xseq fseq xStarSeq
  have hsub := hcomp.2.1 T
  exact ⟨hsub.2 ▸ hsub.1, hcomp.2.2.2.1, hcomp.2.2.2.2 hT⟩

/-- **Cost-norm scaling remark (`OPL_Section_5.tex` line 194)**: for any nonzero unnormalized
true cost `cStar ≠ 0` and any online policy `π`, cumulative unnormalized regret equals `‖cStar‖`
times the unit-sphere regret `onlineRegret π T (‖cStar‖⁻¹ • cStar)`. -/
theorem onlineRegret_per_unit_cost_norm {n d T : ℕ}
    {cStar : EuclideanSpace ℝ (Fin d)} (hcStar : cStar ≠ 0)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (π : OnlinePolicy n d) :
    let uStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖cStar‖⁻¹ • cStar, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hcStar)])⟩
    ∑ t ∈ Finset.range T,
      ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar⟫_ℝ =
      ‖cStar‖ * onlineRegret π T uStar Xseq fseq xStarSeq := by
  dsimp only
  have hnorm_pos : 0 < ‖cStar‖ := norm_pos_iff.2 hcStar
  set uStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖cStar‖⁻¹ • cStar, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hcStar)⟩
  rw [onlineRegret_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← real_inner_smul_right,
    show ‖cStar‖ • (uStar : EuclideanSpace ℝ (Fin d)) = cStar by
      dsimp only [uStar]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]]

/-- **Repaired per-unit-cost-norm regret bound (`OPL_Section_5.tex` line 194)**: for any nonzero
unnormalized true cost `cStar ≠ 0`, `projectedBallEllipsoidsPolicy` incurs unnormalized cumulative
regret at most `‖cStar‖ * (40 d^3 ln(20 T) + 2 d + 1)` and at most `‖cStar‖ * 43 d^4 ln(T + 2)`. -/
theorem onlineRegret_projectedBallEllipsoids_per_unit_cost_norm {n d T : ℕ} (hd : 2 ≤ d)
    (hT : 1 ≤ T) {cStar : EuclideanSpace ℝ (Fin d)} (hcStar : cStar ≠ 0)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar (Xseq t) (fseq t)) :
    ∑ t ∈ Finset.range T,
      ⟪fseq t (playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t) -
        fseq t (xStarSeq t), cStar⟫_ℝ ≤
      ‖cStar‖ * (40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) + 2 * (d : ℝ) + 1) ∧
    ∑ t ∈ Finset.range T,
      ⟪fseq t (playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t) -
        fseq t (xStarSeq t), cStar⟫_ℝ ≤
      ‖cStar‖ * (43 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2)) := by
  have hnorm_pos : 0 < ‖cStar‖ := norm_pos_iff.2 hcStar
  set uStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖cStar‖⁻¹ • cStar, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hcStar)⟩
  have hvalid_u : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet uStar.1 (Xseq t) (fseq t) := fun t ht ↦ by
    obtain ⟨hX, hf, hx⟩ := hvalid t ht; have hx' := mem_forwardOptSet_iff.1 hx
    refine ⟨hX, hf, mem_forwardOptSet_iff.2 ⟨hx'.1, fun y hy ↦ ?_⟩⟩
    change ⟪fseq t (xStarSeq t), ‖cStar‖⁻¹ • cStar⟫_ℝ ≤ ⟪fseq t y, ‖cStar‖⁻¹ • cStar⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hx'.2 y hy) (inv_nonneg.2 hnorm_pos.le)
  have hscale := onlineRegret_per_unit_cost_norm (T := T) hcStar Xseq fseq xStarSeq
    (projectedBallEllipsoidsPolicy n d hd T)
  dsimp only at hscale
  rw [hscale]
  have hle :=
    le_onlineWorstCaseRegret (isFeasibleOnlinePolicy_projectedBallEllipsoidsPolicy n d hd T)
      (Set.mem_univ uStar) hvalid_u
  have hrep := theorem_regret_general_case_repaired n d T hd hT Set.univ
  exact ⟨mul_le_mul_of_nonneg_left (hle.trans hrep.1) hnorm_pos.le,
    mul_le_mul_of_nonneg_left (hle.trans hrep.2) hnorm_pos.le⟩

end RepairedTheorem4AndScaling

end Papers.arxiv_2106_14015
