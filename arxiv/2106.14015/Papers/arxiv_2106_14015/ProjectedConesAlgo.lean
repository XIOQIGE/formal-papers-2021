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
public import Papers.arxiv_2106_14015.ProjectedCones
public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Optimization.Conic.EllipsoidalConeUpdate

import Papers.arxiv_2106_14015.Offline
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algorithm 4 (`ProjectedCones`) and Subspace Revolution-Cone Initialization

Formalization of Algorithm 4 (`\label{algo:general_algo}`, `ProjectedCones`) from Section 5
(`OPL_Section_5.tex`, lines 143–173) of Besbes, Fonseca, and Lobel (`arXiv:2106.14015v1`) under
standard Lean axioms:

1. `polyCenterOrthMatrix` and `polyhedralConeK_subset_revolution_ellipsoidalCone`: constructs an
   orthogonal matrix `U_{t+1}` with column `0` at `PolyCenter` and proves that for `p ≥ 2` and
   `r₀ = d^3 / η^(2(d - 1))`, the revolution cone `E(r₀ I_{p-1}, U_{t+1})` contains the
   coordinate image of `polyhedralConeK`.
2. `ProjectedConesCore`, `ProjectedConesState`, `projectedConesStep`, `projectedConesPolicy`, and
   `projectedConesTrace`: full inductive-rank formalization of Algorithm 4 supporting the initial
   `Δ_1 = {0}` pre-regret phase, `Fin.snoc` orthonormal subspace extensions restarted via
   `PolyCenter`, low-regret no-op rounds, and `ConeUpdate` steps.
3. Unconditional feasibility (`isFeasibleOnlinePolicy_projectedConesPolicy`), subspace-update
   dimension bound (`projectedConesTrace_subUpdates_le_d`), subspace-update revolution-cone
   containment (`projectedConesStep_subspaceUpdate_revolution_cone`), and non-vacuity witness
   `witness_dim_three_subspace_two_gamma_pointed`.

Note: While Algorithm 4's subspace-update restarts reliably contain `Π_{Δ_{t+1}}(C(I_{t+1}))`,
its `ConeUpdate` step does not preserve `Π_{Δ_t}(C(I_{t+1})) ⊆ E(W_{t+1}, U_{t+1})` in general
(disproved in `not_projectedConesStep_invariant` in `ConeUpdateErrata.lean`); the
unconditional `O(d^3 ln T)` / `O(d^4 ln T)` universal bound is proved via
`projectedBallEllipsoidsPolicy` in `BallEllipsoidOnline.lean`.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. PolyCenter Frame Lift and Subspace Revolution-Cone Containment -/

section RevolutionConeLift

private lemma norm_inv_smul_eq_one' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma inner_basis_sum_smul' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (a : Fin p → ℝ) (i : Fin p) :
    ⟪B i, ∑ j : Fin p, a j • B j⟫_ℝ = a i := by
  simp [inner_sum, real_inner_smul_right, (orthonormal_iff_ite.1 hb) i]

private noncomputable def coordSpanMap' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) :
    EuclideanSpace ℝ (Fin p) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := ∑ i : Fin p, y i • B i
  map_add' y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_smul (y i) (z i) (B i)
  map_smul' r y := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (y i) (B i)
  norm_map' y := by
    change ‖∑ i : Fin p, y i • B i‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_left, inner_basis_sum_smul' hb, Real.norm_eq_abs, sq_abs, sq]

private lemma coordSpanMap'_apply {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (y : EuclideanSpace ℝ (Fin p)) :
    coordSpanMap' hb y = ∑ i : Fin p, y i • B i := rfl

private lemma projVec_eq_self_of_mem_span' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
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

private lemma projCoords_coordSpanMap' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (y : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (projCoords B (coordSpanMap' hb y)) = y := by
  ext i
  rw [WithLp.ofLp_toLp, projCoords_apply, coordSpanMap'_apply, inner_basis_sum_smul' hb]

private lemma projCoords_projVec' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) :
    projCoords B (projVec B x) = projCoords B x := by
  ext i; rw [projCoords_apply, projCoords_apply, projVec_def, inner_basis_sum_smul' hb,
    projCoords_apply]

private lemma inner_sub_projVec_basis' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    ⟪x - projVec B x, B j⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_comm (B j) x, real_inner_comm (B j) (projVec B x), projVec_def,
    inner_basis_sum_smul' hb, projCoords_apply, sub_self]

private lemma inner_sub_projVec_of_mem_span' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Submodule.span ℝ (Set.range B)) : ⟪x - projVec B x, y⟫_ℝ = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ hz => obtain ⟨j, rfl⟩ := hz; exact inner_sub_projVec_basis' hb x j
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [real_inner_smul_right, h1, mul_zero]

private lemma orthonormal_snoc_unit_residual' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) {x : EuclideanSpace ℝ (Fin d)} (hr : x - projVec B x ≠ 0) :
    Orthonormal ℝ (Fin.snoc B (‖x - projVec B x‖⁻¹ • (x - projVec B x))) := by
  set r := x - projVec B x
  set u := ‖r‖⁻¹ • r
  have hnu : ‖u‖ = 1 := norm_inv_smul_eq_one' hr
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · simp [hnu]
    · intro j'
      have hne : Fin.last p ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
      rw [real_inner_smul_left, inner_sub_projVec_basis' hb x j', mul_zero]
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
      rw [real_inner_smul_right, real_inner_comm r (B i'), inner_sub_projVec_basis' hb x i',
        mul_zero]
    · intro j'
      simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact (orthonormal_iff_ite.1 hb) i' j'

private lemma rank_lt_of_residual_ne_zero' {d p : ℕ} {B : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ B) {x : EuclideanSpace ℝ (Fin d)} (hr : x - projVec B x ≠ 0) :
    p < d := by
  have hli := (orthonormal_snoc_unit_residual' hb hr).linearIndependent
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
  omega

private lemma linearIndependent_snoc_of_residual_ne_zero {d p : ℕ}
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {gens : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, gens i ∈ Submodule.span ℝ (Set.range B)) (hli : LinearIndependent ℝ gens)
    {δ : EuclideanSpace ℝ (Fin d)} (hr : δ - projVec B δ ≠ 0) :
    LinearIndependent ℝ (Fin.snoc gens δ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set r := δ - projVec B δ
  have hproj_mem : projVec B δ ∈ Submodule.span ℝ (Set.range B) := by
    rw [projVec_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set gens' : Fin (p + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc gens δ
  have hrr : ⟪r, δ⟫_ℝ = ‖r‖ ^ 2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq]
    have hsplit : δ = r + projVec B δ := (sub_add_cancel δ _).symm
    conv_lhs =>
      rw [hsplit, inner_add_right, inner_sub_projVec_of_mem_span' hb δ hproj_mem, add_zero]
  have hr_sum : ⟪r, ∑ i : Fin (p + 1), c i • gens' i⟫_ℝ = c (Fin.last p) * ‖r‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc, inner_add_right, inner_sum]
    have h0 : ∑ i : Fin p, ⟪r, c i.castSucc • gens' i.castSucc⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show gens' i.castSucc = gens i from Fin.snoc_castSucc .., real_inner_smul_right,
          inner_sub_projVec_of_mem_span' hb δ (hspan i), mul_zero]
    rw [h0, zero_add, show gens' (Fin.last p) = δ from Fin.snoc_last ..,
      real_inner_smul_right, hrr]
  rw [hc, inner_zero_right] at hr_sum
  have hlast : c (Fin.last p) = 0 :=
    (mul_eq_zero.1 hr_sum.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hr))
  have hprev_sum : ∑ i : Fin p, c i.castSucc • gens i = 0 := by
    have h : ∑ i : Fin (p + 1), c i • gens' i = 0 := hc
    rw [Fin.sum_univ_castSucc, show gens' (Fin.last p) = δ from Fin.snoc_last ..,
      hlast, zero_smul, add_zero] at h
    simpa only [gens', Fin.snoc_castSucc] using h
  have hprev := Fintype.linearIndependent_iff.1 hli (fun i ↦ c i.castSucc) hprev_sum
  intro i
  refine Fin.lastCases hlast (fun j ↦ hprev j) i

private lemma linearIndependent_projCoords_of_linearIndependent {d p : ℕ}
    {B : Fin p → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {gens : Fin p → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, gens i ∈ Submodule.span ℝ (Set.range B)) (hli : LinearIndependent ℝ gens) :
    LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (gens i))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∑ i : Fin p, c i • gens i = 0 := by
    calc ∑ i : Fin p, c i • gens i
        = ∑ i : Fin p, c i • coordSpanMap' hb (WithLp.toLp 2 (projCoords B (gens i))) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [coordSpanMap'_apply, ← projVec_def, projVec_eq_self_of_mem_span' hb (hspan i)]
      _ = coordSpanMap' hb (∑ i : Fin p, c i • WithLp.toLp 2 (projCoords B (gens i))) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
      _ = 0 := by rw [hc, map_zero]
  exact Fintype.linearIndependent_iff.1 hli c hsum

/-- Householder orthogonal matrix whose column `0` equals a prescribed unit vector `v ∈ S^(p-1)`.
-/
noncomputable def polyCenterOrthMatrix {p : ℕ} (hp : 1 ≤ p)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : Matrix (Fin p) (Fin p) ℝ :=
  let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  if _hv : (v : EuclideanSpace ℝ (Fin p)) = e0 then 1
  else
    let w : EuclideanSpace ℝ (Fin p) :=
      ‖(v : EuclideanSpace ℝ (Fin p)) - e0‖⁻¹ • ((v : EuclideanSpace ℝ (Fin p)) - e0)
    1 - (2 : ℝ) • Matrix.vecMulVec w.ofLp w.ofLp

/-- `polyCenterOrthMatrix hp v` is orthogonal and has `WithLp.toLp 2 (U.col 0) = v.1`. -/
theorem polyCenterOrthMatrix_spec {p : ℕ} (hp : 1 ≤ p)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    (polyCenterOrthMatrix hp v)ᵀ * polyCenterOrthMatrix hp v = 1 ∧
      WithLp.toLp 2 ((polyCenterOrthMatrix hp v).col ⟨0, hp⟩) =
        (v : EuclideanSpace ℝ (Fin p)) := by
  dsimp only [polyCenterOrthMatrix]
  set e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  split_ifs with hv
  · refine ⟨by simp, ?_⟩
    ext i; change (1 : Matrix (Fin p) (Fin p) ℝ) i ⟨0, hp⟩ = v.1 i
    rw [hv, Matrix.one_apply]; simp [e0, EuclideanSpace.single]
  · set w : EuclideanSpace ℝ (Fin p) := ‖v.1 - e0‖⁻¹ • (v.1 - e0)
    have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [norm_inv_smul_eq_one' (sub_ne_zero.2 hv), one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1
    set U : Matrix (Fin p) (Fin p) ℝ := 1 - (2 : ℝ) • Matrix.vecMulVec w.ofLp w.ofLp
    have hUT : Uᵀ = U := by
      ext i j; simp [U, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    have hmul : Uᵀ * U = 1 := by
      have hsq : Matrix.vecMulVec w.ofLp w.ofLp * Matrix.vecMulVec w.ofLp w.ofLp =
          Matrix.vecMulVec w.ofLp w.ofLp := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin p, w.ofLp i * w.ofLp k * (w.ofLp k * w.ofLp j)
            = (w.ofLp i * w.ofLp j) * (w.ofLp ⬝ᵥ w.ofLp) := by
              simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = w.ofLp i * w.ofLp j := by rw [hww, mul_one]
      rw [hUT]; ext i j; simp only [U, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hsq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hcol : WithLp.toLp 2 (U.col ⟨0, hp⟩) = v.1 := by
      have he0_norm : ‖e0‖ = 1 := by
        simp [e0, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 ⟨0, hp⟩]
      have hnorm_sq : ‖v.1 - e0‖ ^ 2 = -2 * (v.1 ⟨0, hp⟩ - 1) := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere v, he0_norm]
        simp [e0, PiLp.inner_apply, EuclideanSpace.single]; ring
      have hv0 : v.1 ⟨0, hp⟩ - 1 ≠ 0 := fun h0 ↦ (norm_pos_iff.2 (sub_ne_zero.2 hv)).ne'
        (sq_eq_zero_iff.1 (by rw [hnorm_sq, h0, mul_zero]))
      have h2w0 : 2 * (w.ofLp ⟨0, hp⟩ * ‖v.1 - e0‖⁻¹) = -1 := by
        rw [show w.ofLp ⟨0, hp⟩ = ‖v.1 - e0‖⁻¹ * (v.1 ⟨0, hp⟩ - 1) by
          change ‖v.1 - e0‖⁻¹ * (v.1.ofLp ⟨0, hp⟩ - e0.ofLp ⟨0, hp⟩) = _
          simp [e0, EuclideanSpace.single]]
        rw [show 2 * (‖v.1 - e0‖⁻¹ * (v.1 ⟨0, hp⟩ - 1) * ‖v.1 - e0‖⁻¹) =
          2 * (v.1 ⟨0, hp⟩ - 1) / ‖v.1 - e0‖ ^ 2 by ring, hnorm_sq]
        field_simp [hv0]
      ext i; simp only [Matrix.col_apply, U, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [show 2 * (w.ofLp i * w.ofLp ⟨0, hp⟩) =
          (2 * (w.ofLp ⟨0, hp⟩ * ‖v.1 - e0‖⁻¹)) * (v.1.ofLp i - e0.ofLp i) by
          change 2 * (‖v.1 - e0‖⁻¹ * (v.1.ofLp i - e0.ofLp i) * w.ofLp ⟨0, hp⟩) = _; ring,
        h2w0, show (if i = ⟨0, hp⟩ then (1 : ℝ) else 0) = e0.ofLp i by
          simp [e0, EuclideanSpace.single]]; ring
    exact ⟨hmul, hcol⟩

/-- **Algorithm 4 subspace revolution-cone containment** : for
`2 ≤ p ≤ d` (`p = m + 1`, `1 ≤ m`), `η ∈ (0, 1]`, orthogonal `U` with column `0` at `PolyCenter`,
and `r₀ = d ^ 3 / η ^ (2 * (d - 1))`, the coordinate image of `polyhedralConeK δ` is contained in
`Optimization.ellipsoidalCone (Matrix.diagonal fun _ ↦ r₀) U`. -/
theorem polyhedralConeK_subset_revolution_ellipsoidalCone {d m : ℕ} (hm : 1 ≤ m)
    (hmd : m + 1 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {δ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B)) (hunit : ∀ i, ‖δ i‖ = 1)
    (hseq : ∀ i : Fin (m + 1), 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2)
    (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))))
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    (hU0 : WithLp.toLp 2 (U.col 0) =
      (polyCenterVec (by omega : 1 ≤ m + 1) B δ hg : EuclideanSpace ℝ (Fin (m + 1)))) :
    let r₀ : ℝ := (d : ℝ) ^ 3 / η ^ (2 * (d - 1))
    (fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (projCoords B c)) '' polyhedralConeK δ ⊆
      Optimization.ellipsoidalCone (Matrix.diagonal fun _ : Fin m ↦ r₀) U := by
  dsimp only; set r₀ : ℝ := (d : ℝ) ^ 3 / η ^ (2 * (d - 1))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hr₀_pos : 0 < r₀ := by positivity
  set g := fun i ↦ WithLp.toLp 2 (projCoords B (δ i))
  have hg_img : ∀ i, coordSpanMap' hb (g i) = δ i := fun i ↦ by
    change coordSpanMap' hb (WithLp.toLp 2 (projCoords B (δ i))) = δ i
    rw [coordSpanMap'_apply, ← projVec_def, projVec_eq_self_of_mem_span' hb (hspan i)]
  have hδ_li : LinearIndependent ℝ δ := by
    rw [show δ = coordSpanMap' hb ∘ g from funext fun i ↦ (hg_img i).symm]
    exact hg.map' (coordSpanMap' hb).toLinearMap
      (LinearMap.ker_eq_bot.2 (coordSpanMap' hb).injective)
  have hspan_eq : Submodule.span ℝ (Set.range δ) = Submodule.span ℝ (Set.range B) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hspan))
    rw [finrank_span_eq_card hδ_li, finrank_span_eq_card hb.linearIndependent]
  have hK_eq : polyhedralConeK δ = coordSpanMap' hb '' Optimization.polyhedralPolarCone g := by
    ext x; rw [mem_polyhedralConeK_iff]; constructor
    · rintro ⟨hx_span, hx_inn⟩; rw [hspan_eq] at hx_span
      refine ⟨WithLp.toLp 2 (projCoords B x),
        (Optimization.mem_polyhedralPolarCone_iff g).2 fun i ↦ ?_, ?_⟩
      · rw [← (coordSpanMap' hb).inner_map_map, hg_img i]
        change ⟪δ i, coordSpanMap' hb (WithLp.toLp 2 (projCoords B x))⟫_ℝ ≥ 0
        rw [coordSpanMap'_apply, ← projVec_def, projVec_eq_self_of_mem_span' hb hx_span]
        exact hx_inn i
      · rw [coordSpanMap'_apply, ← projVec_def, projVec_eq_self_of_mem_span' hb hx_span]
    · rintro ⟨y, hy, rfl⟩; refine ⟨?_, fun i ↦ ?_⟩
      · rw [hspan_eq, coordSpanMap'_apply]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [← hg_img i, (coordSpanMap' hb).inner_map_map]
        exact (Optimization.mem_polyhedralPolarCone_iff g).1 hy i
  have hcoord_eq : (fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (projCoords B c)) ''
      polyhedralConeK δ = Optimization.polyhedralPolarCone g := by
    ext y; refine ⟨fun ⟨c, hc, hce⟩ ↦ ?_, fun hy ↦
      ⟨coordSpanMap' hb y, hK_eq ▸ ⟨y, hy, rfl⟩, projCoords_coordSpanMap' hb y⟩⟩
    obtain ⟨y', hy', rfl⟩ := hK_eq ▸ hc; dsimp only at hce
    rwa [← hce, projCoords_coordSpanMap' hb y']
  rw [hcoord_eq]
  have hg_unit : ∀ i, ‖g i‖ = 1 := fun i ↦ by
    rw [← (coordSpanMap' hb).norm_map, hg_img i, hunit i]
  have hseq_g : ∀ i : Fin (m + 1), 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2 := by
    intro i hi; set S := Finset.univ.filter (· < i); set r := Matrix.orthoProjResidual g S (g i)
    have hcoord_mem : ∀ {z : EuclideanSpace ℝ (Fin (m + 1))},
        z ∈ Submodule.span ℝ (g '' (S : Set (Fin (m + 1)))) →
        coordSpanMap' hb z ∈ Submodule.span ℝ (δ '' (S : Set (Fin (m + 1)))) := by
      intro z hz; induction hz using Submodule.span_induction with
      | mem _ hm' =>
        obtain ⟨j, hj, rfl⟩ := hm'; rw [hg_img j]; exact Submodule.subset_span ⟨j, hj, rfl⟩
      | zero => simp
      | add _ _ _ _ hx hy' => rw [map_add]; exact Submodule.add_mem _ hx hy'
      | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have hmem_span :
        δ i - coordSpanMap' hb r ∈ Submodule.span ℝ (δ '' (S : Set (Fin (m + 1)))) := by
      rw [← hg_img i, ← map_sub]
      exact hcoord_mem (Matrix.sub_orthoProjResidual_mem_span g S (g i))
    have hnorm_le : ‖Matrix.orthoProjResidual δ S (δ i)‖ ≤ ‖r‖ := by
      have hbest := Matrix.norm_orthoProjResidual_le_norm_sub δ S (δ i) hmem_span
      rwa [sub_sub_cancel, (coordSpanMap' hb).norm_map] at hbest
    exact (hseq i hi).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
  have hden_le : ((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1 : ℕ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hd_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul (by exact_mod_cast hmd) (Real.sqrt_le_sqrt (by exact_mod_cast hmd))
      (Real.sqrt_nonneg _) hd_pos.le
  have hang_bound :
      InnerProductGeometry.sphericalCircumradius (Optimization.polyhedralPolarCone g) ≤
        Real.arccos (η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ)) :=
    (Optimization.polyhedralPolarCone_circumradius_le_of_sequential (by omega : 2 ≤ m + 1)
      g hg_unit hη0 hη1 hseq_g).trans
      (Real.arccos_le_arccos (div_le_div₀ (pow_nonneg hη0.le _)
        (pow_le_pow_of_le_one hη0.le hη1 (Nat.sub_le_sub_right hmd 1)) (by positivity) hden_le))
  have harc_le_atan : Real.arccos (η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ)) ≤
      Real.arctan (Real.sqrt r₀) := by
    have hr₀_eq : Real.sqrt r₀ = (d : ℝ) ^ (3 / 2 : ℝ) / η ^ (d - 1) := by
      have h1 : (d : ℝ) ^ 3 = ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      rw [show r₀ = ((d : ℝ) ^ (3 / 2 : ℝ) / η ^ (d - 1)) ^ 2 by
        dsimp only [r₀]; rw [h1, show η ^ (2 * (d - 1)) = (η ^ (d - 1)) ^ 2 by ring, div_pow],
        Real.sqrt_sq (by positivity)]
    have hcos_le :
        Real.cos (Real.arctan (Real.sqrt r₀)) ≤ η ^ (d - 1) / (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.cos_arctan, Real.sq_sqrt hr₀_pos.le]
      exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 hr₀_pos)
        (Real.sqrt_le_sqrt (by linarith : r₀ ≤ 1 + r₀))).trans_eq (by rw [hr₀_eq, one_div_div])
    exact (Real.arccos_le_arccos hcos_le).trans_eq (Real.arccos_cos
      (Real.arctan_nonneg.2 (Real.sqrt_nonneg _))
      ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])))
  intro y hy; by_cases hy0 : y = 0
  · subst hy0; exact Optimization.zero_mem_ellipsoidalCone _ _
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set yHat := ‖y‖⁻¹ • y
    have hray_le : InnerProductGeometry.sphericalRayAngle yHat (WithLp.toLp 2 (U.col 0)) ≤
        Real.arctan (Real.sqrt r₀) := by
      rw [hU0, polyCenterVec_def]
      exact (InnerProductGeometry.le_sphericalCapRadius_of_mem
        (Optimization.smul_mem_polyhedralPolarCone (inv_nonneg.2 hy_pos.le) hy)
        (Optimization.polyCenterPoint g (by omega : 1 ≤ m + 1) hg)).trans
        ((InnerProductGeometry.isSphericalCircumcenter_iff.1
          (Optimization.isSphericalCircumcenter_polyCenterPoint
            (by omega : 1 ≤ m + 1) g hg)).le.trans (hang_bound.trans harc_le_atan))
    rw [show y = ‖y‖ • yHat from by
      dsimp only [yHat]; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]]
    exact Optimization.smul_mem_ellipsoidalCone hy_pos.le
      (Optimization.mem_ellipsoidalCone_diagonal_const_of_angle_le hr₀_pos hU
        (norm_inv_smul_eq_one' hy0) hray_le)

end RevolutionConeLift

/-! ### 2. Algorithm 4 (`ProjectedCones`) State, Step, Policy, and Trace -/

section ProjectedConesAlgorithm

/-- Subspace-and-cone core maintained by Algorithm 4 (`ProjectedCones`), separating the initial
`Δ_1 = {0}` pre-regret phase (`empty`) from an active `(m + 1)`-dimensional subspace (`1 ≤ m + 1
≤ d`, `m = p - 1`). -/
inductive ProjectedConesCore (d : ℕ) where
  | empty : ProjectedConesCore d
  | active (m : ℕ) (hm : m + 1 ≤ d)
      (basis : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (basis_orthonormal : Orthonormal ℝ basis)
      (gens : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (gens_unit : ∀ i, ‖gens i‖ = 1)
      (gens_span : ∀ i, gens i ∈ Submodule.span ℝ (Set.range basis))
      (gens_linIndep : LinearIndependent ℝ gens)
      (weights : Fin m → ℝ) (weights_pos : ∀ i, 0 < weights i)
      (rot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (rot_orth : rotᵀ * rot = 1) :
      ProjectedConesCore d

/-- Full state of Algorithm 4 (`ProjectedCones`) in `ℝ^d`. -/
structure ProjectedConesState (d : ℕ) where
  /-- Current subspace and ellipsoidal-cone data. -/
  core : ProjectedConesCore d
  /-- Cumulative number of subspace-extension updates performed. -/
  subUpdates : ℕ
  /-- Cumulative number of `ConeUpdate` steps performed. -/
  coneUpdates : ℕ

/-- Initial Algorithm 4 state with `Δ_1 = {0}` and zero updates. -/
def initProjectedConesState (d : ℕ) : ProjectedConesState d where
  core := .empty
  subUpdates := 0
  coneUpdates := 0

theorem initProjectedConesState_subUpdates (d : ℕ) :
    (initProjectedConesState d).subUpdates = 0 := (rfl)

theorem initProjectedConesState_coneUpdates (d : ℕ) :
    (initProjectedConesState d).coneUpdates = 0 := (rfl)

/-- Unit proxy cost vector `c_t^π ∈ S^(d-1)` chosen by `ProjectedCones` in state `s`
(`c_1^π = e_0` when `core = .empty`, and `B_{Δ_t}' U_t e_0` when `core = .active`). -/
noncomputable def projectedConesProxyCost {d : ℕ} (hd : 2 ≤ d)
    (s : ProjectedConesState d) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  match s.core with
  | .empty =>
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), mem_sphere_zero_iff_norm.2 (by
      simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, by omega⟩])⟩
  | .active _m _hm basis hb _gens _hg_unit _hg_span _hg_li _weights _hw rot hrot =>
    let v : EuclideanSpace ℝ (Fin d) := ∑ i, rot.col 0 i • basis i
    ⟨v, mem_sphere_zero_iff_norm.2 (by
      have hcol : ‖WithLp.toLp 2 (rot.col 0)‖ = 1 := by
        have hdot : rot.col 0 ⬝ᵥ rot.col 0 = 1 := by
          simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hrot 0) 0
        have hsq : ‖WithLp.toLp 2 (rot.col 0)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq] using hdot
        nlinarith [norm_nonneg (WithLp.toLp 2 (rot.col 0))]
      change ‖coordSpanMap' hb (WithLp.toLp 2 (rot.col 0))‖ = 1
      rw [(coordSpanMap' hb).norm_map, hcol])⟩

theorem projectedConesProxyCost_empty {d : ℕ} (hd : 2 ≤ d) (subUp coneUp : ℕ) :
    (projectedConesProxyCost hd
      ({ core := .empty, subUpdates := subUp, coneUpdates := coneUp } :
        ProjectedConesState d)).1 =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := (rfl)

theorem projectedConesProxyCost_active {d m : ℕ} (hd : 2 ≤ d) (hm : m + 1 ≤ d)
    (basis : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hb : Orthonormal ℝ basis)
    (gens : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hg_unit : ∀ i, ‖gens i‖ = 1)
    (hg_span : ∀ i, gens i ∈ Submodule.span ℝ (Set.range basis))
    (hg_li : LinearIndependent ℝ gens) (weights : Fin m → ℝ) (hw : ∀ i, 0 < weights i)
    (rot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hrot : rotᵀ * rot = 1)
    (subUp coneUp : ℕ) :
    (projectedConesProxyCost hd
      ({ core := .active m hm basis hb gens hg_unit hg_span hg_li weights hw rot hrot
         subUpdates := subUp, coneUpdates := coneUp } :
        ProjectedConesState d)).1 =
      ∑ i, rot.col 0 i • basis i := (rfl)

/-- Single-period transition of Algorithm 4 (`ProjectedCones`). -/
noncomputable def projectedConesStep {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) (s : ProjectedConesState d)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) : ProjectedConesState d :=
  let δ := effectiveDiff f xPi xStar
  match s.core with
  | .empty =>
    if hr : η < ‖δ‖ then
      have hδ0 : δ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr; linarith
      have hfne : f xPi ≠ f xStar := fun h ↦ hδ0 (by simp [δ, h])
      have hδ_unit : ‖δ‖ = 1 := norm_effectiveDiff_eq_one_of_ne hfne
      have hb1 : Orthonormal ℝ (fun _ : Fin 1 ↦ δ) := by
        rw [orthonormal_iff_ite]; intro i j
        have hij : i = j := Subsingleton.elim i j
        subst hij; simp [hδ_unit]
      have hli1 : LinearIndependent ℝ (fun _ : Fin 1 ↦ δ) :=
        Fintype.linearIndependent_iff.2 fun c hc i ↦ by
          have h0 : c 0 • δ = 0 := by simpa using hc
          obtain rfl : i = 0 := Subsingleton.elim i 0
          exact (smul_eq_zero.1 h0).resolve_right hδ0
      { core := .active 0 (by omega) (fun _ ↦ δ) hb1 (fun _ ↦ δ) (fun _ ↦ hδ_unit)
          (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
          hli1 Fin.elim0 (fun i ↦ Fin.elim0 i) 1 (by simp)
        subUpdates := s.subUpdates + 1
        coneUpdates := s.coneUpdates }
    else
      s
  | .active m hm basis hb gens hg_unit hg_span hg_li weights hw rot hrot =>
    let r := δ - projVec basis δ
    if hr : η < ‖r‖ then
      have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr; linarith
      have hfne : f xPi ≠ f xStar := fun h ↦ hr0 (by simp [r, δ, h, projVec_def, projCoords_apply])
      have hδ_unit : ‖δ‖ = 1 := norm_effectiveDiff_eq_one_of_ne hfne
      have hlt : m + 1 < d := rank_lt_of_residual_ne_zero' hb hr0
      let B' := Fin.snoc basis (‖r‖⁻¹ • r)
      have hb' : Orthonormal ℝ B' := orthonormal_snoc_unit_residual' hb hr0
      let gens' := Fin.snoc gens δ
      have hsub_span : Submodule.span ℝ (Set.range basis) ≤ Submodule.span ℝ (Set.range B') := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i.castSucc, by simp [B']⟩
      have hg_span' : ∀ i, gens' i ∈ Submodule.span ℝ (Set.range B') :=
        Fin.lastCases (by
          have hproj_mem : projVec basis δ ∈ Submodule.span ℝ (Set.range B') :=
            hsub_span (by
              rw [projVec_def]
              exact Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          have hr_mem : r ∈ Submodule.span ℝ (Set.range B') := by
            rw [show r = ‖r‖ • (‖r‖⁻¹ • r) by
              rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.2 hr0).ne', one_smul]]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (m + 1), by simp [B']⟩)
          dsimp only [gens']
          rw [Fin.snoc_last, show δ = r + projVec basis δ from (sub_add_cancel δ _).symm]
          exact Submodule.add_mem _ hr_mem hproj_mem)
          (fun i ↦ by simpa [gens'] using hsub_span (hg_span i))
      have hg_li' : LinearIndependent ℝ gens' :=
        @linearIndependent_snoc_of_residual_ne_zero d (m + 1) basis hb gens hg_span hg_li δ hr0
      have hg_coords :=
        @linearIndependent_projCoords_of_linearIndependent d (m + 2) B' hb' gens' hg_span' hg_li'
      let u₁ := polyCenterVec (by omega : 1 ≤ (m + 1) + 1) B' gens' hg_coords
      let U' := polyCenterOrthMatrix (by omega : 1 ≤ (m + 1) + 1) u₁
      let r₀ : ℝ := (d : ℝ) ^ 3 / η ^ (2 * (d - 1))
      { core := .active (m + 1) hlt B' hb' gens'
          (Fin.lastCases (by simpa [gens'] using hδ_unit)
            (fun i ↦ by simpa [gens'] using hg_unit i))
          hg_span' hg_li' (fun _ ↦ r₀) (fun _ ↦ by positivity) U'
          (polyCenterOrthMatrix_spec (by omega : 1 ≤ (m + 1) + 1) u₁).1
        subUpdates := s.subUpdates + 1
        coneUpdates := s.coneUpdates }
    else if hm_pos : 1 ≤ m then
      let δ_sub := WithLp.toLp 2 (projCoords basis δ)
      let u := Optimization.ellipsoidalConeUpdateDir rot δ_sub
      if hq : ε ^ 2 < u ⬝ᵥ (Matrix.diagonal weights *ᵥ u) then
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm_pos
        have hm_le_d : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
        have hq_pos : 0 < u ⬝ᵥ (Matrix.diagonal weights *ᵥ u) := lt_trans (sq_pos_of_pos hε) hq
        have hsqrt_gt : ε < Real.sqrt (u ⬝ᵥ (Matrix.diagonal weights *ᵥ u)) := by
          rw [Real.lt_sqrt hε.le]; exact hq
        have hη_lt : η < Real.sqrt (u ⬝ᵥ (Matrix.diagonal weights *ᵥ u)) / m := by
          calc η ≤ ε / (2 * d) := hη
            _ ≤ ε / (2 * m) := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
            _ < ε / m := div_lt_div_of_pos_left hε hm0 (by linarith)
            _ < _ := div_lt_div_of_pos_right hsqrt_gt hm0
        { core := .active m hm basis hb gens hg_unit hg_span hg_li
            (Optimization.ellipsoidalConeUpdateWeights m weights rot δ_sub η)
            (Optimization.ellipsoidalConeUpdateWeights_pos hm_pos hw hη0.le hq_pos hη_lt)
            (Optimization.ellipsoidalConeUpdateBasis m weights rot δ_sub η)
            (Optimization.ellipsoidalConeUpdateBasis_orthogonal m weights hrot δ_sub η)
          subUpdates := s.subUpdates
          coneUpdates := s.coneUpdates + 1 }
      else
        s
    else
      s

private noncomputable def coneAlgoPrefix {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) {t : ℕ}
    (fPast : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPiPast xStarPast : Fin t → EuclideanSpace ℝ (Fin n)) :
    (k : ℕ) → k ≤ t → ProjectedConesState d
  | 0, _ => initProjectedConesState d
  | k + 1, hk =>
      let st := coneAlgoPrefix hd ε η hε hη0 hη fPast xPiPast xStarPast k (Nat.le_of_succ_le hk)
      let idx : Fin t := ⟨k, hk⟩
      projectedConesStep hd ε η hε hη0 hη st (fPast idx) (xPiPast idx) (xStarPast idx)

/-- Algorithm 4 state reconstructed from an online history `h : OnlineHistory n d t`. -/
noncomputable def projectedConesStateOfHistory {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) {t : ℕ} (h : OnlineHistory n d t) :
    ProjectedConesState d :=
  coneAlgoPrefix hd ε η hε hη0 hη h.pastContext h.pastChosen h.pastOptimal t le_rfl

private noncomputable def forwardOptChoice {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (forwardOptSet c X f).Nonempty (Classical.propDecidable _)
    (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0)

private lemma forwardOptChoice_mem {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f) :
    forwardOptChoice c X f ∈ forwardOptSet c X f := by
  dsimp only [forwardOptChoice]
  split_ifs with hopt
  · exact Classical.choose_spec hopt
  · exact absurd (forwardOptSet_nonempty c hX hf) hopt

/-- Algorithm 4 (`ProjectedCones`) as a non-anticipatory
`OnlinePolicy n d`. -/
noncomputable def projectedConesPolicy (n d : ℕ) (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) : OnlinePolicy n d :=
  fun _t h ↦
    let s := projectedConesStateOfHistory hd ε η hε hη0 hη h
    forwardOptChoice (projectedConesProxyCost hd s).1 h.currFeasible h.currContext

/-- `projectedConesPolicy` is unconditionally feasible. -/
theorem isFeasibleOnlinePolicy_projectedConesPolicy (n d : ℕ) (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) :
    IsFeasibleOnlinePolicy (projectedConesPolicy n d hd ε η hε hη0 hη) := by
  rw [isFeasibleOnlinePolicy_iff]
  intro _t h hX hf
  dsimp only [projectedConesPolicy]
  exact (mem_forwardOptSet_iff.1 (forwardOptChoice_mem _ hX hf)).1

/-- Execution trace of `projectedConesPolicy` at the start of period `t`. -/
noncomputable def projectedConesTrace {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ProjectedConesState d :=
  projectedConesStateOfHistory hd ε η hε hη0 hη
    (historyAt (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq t)

private lemma coneAlgoPrefix_ext {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) {t₁ t₂ : ℕ}
    {f₁ : Fin t₁ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₁ xStar₁ : Fin t₁ → EuclideanSpace ℝ (Fin n)}
    {f₂ : Fin t₂ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₂ xStar₂ : Fin t₂ → EuclideanSpace ℝ (Fin n)}
    (k : ℕ) (hk₁ : k ≤ t₁) (hk₂ : k ≤ t₂)
    (hf : ∀ i : ℕ, (hi : i < k) →
      f₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = f₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxPi : ∀ i : ℕ, (hi : i < k) →
      xPi₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xPi₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxStar : ∀ i : ℕ, (hi : i < k) →
      xStar₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xStar₂ ⟨i, lt_of_lt_of_le hi hk₂⟩) :
    coneAlgoPrefix hd ε η hε hη0 hη f₁ xPi₁ xStar₁ k hk₁ =
      coneAlgoPrefix hd ε η hε hη0 hη f₂ xPi₂ xStar₂ k hk₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [coneAlgoPrefix]
      rw [ih (Nat.le_of_succ_le hk₁) (Nat.le_of_succ_le hk₂)
        (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hxPi i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hxStar i (Nat.lt_succ_of_lt hi))]
      rw [hf k (Nat.lt_succ_self k), hxPi k (Nat.lt_succ_self k), hxStar k (Nat.lt_succ_self k)]

theorem projectedConesTrace_zero {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq 0 = initProjectedConesState d := (rfl)

theorem projectedConesTrace_succ {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq (t + 1) =
      projectedConesStep hd ε η hε hη0 hη
        (projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t) (fseq t)
        (playAction (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq t)
        (xStarSeq t) := by
  conv_lhs => dsimp only [projectedConesTrace, projectedConesStateOfHistory, coneAlgoPrefix]
  have hprev : coneAlgoPrefix hd ε η hε hη0 hη
      (historyAt (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq
        (t + 1)).pastContext
      (historyAt (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq
        (t + 1)).pastChosen
      (historyAt (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq
        (t + 1)).pastOptimal
      t (Nat.le_succ t) =
      projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t :=
    coneAlgoPrefix_ext hd ε η hε hη0 hη t (Nat.le_succ t) le_rfl
      (fun i _ ↦ by simp) (fun i _ ↦ by simp) (fun i _ ↦ by simp)
  rw [hprev, historyAt_pastContext, historyAt_pastChosen, historyAt_pastOptimal]

theorem playAction_projectedConesPolicy_mem {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ}
    (hX : IsBoundedCompact n (Xseq t)) (hf : IsUnitLipschitz (fseq t)) :
    playAction (projectedConesPolicy n d hd ε η hε hη0 hη) Xseq fseq xStarSeq t ∈
      forwardOptSet (projectedConesProxyCost hd
        (projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t)).1 (Xseq t) (fseq t) := by
  rw [playAction_def]
  dsimp only [projectedConesPolicy]
  simpa [projectedConesTrace] using
    forwardOptChoice_mem (projectedConesProxyCost hd
      (projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t)).1 hX hf

end ProjectedConesAlgorithm

/-! ### 3. Subspace Dimension Bound, Revolution-Cone Restart, ConeUpdate Unfolding, and Witness -/

section SubspaceRestartAndWitness

/-- Dimension count associated with a `ProjectedConesCore d`. -/
def ProjectedConesCore.dim {d : ℕ} : ProjectedConesCore d → ℕ
  | .empty => 0
  | .active m _ _ _ _ _ _ _ _ _ _ _ => m + 1

theorem projectedConesCore_dim_le {d : ℕ} (c : ProjectedConesCore d) : c.dim ≤ d := by
  cases c with
  | empty => exact Nat.zero_le d
  | active m hm _ _ _ _ _ _ _ _ _ _ => exact hm

theorem projectedConesTrace_subUpdates_le_d {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let tr := projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq
    (tr t).subUpdates = (tr t).core.dim ∧ (tr t).subUpdates ≤ d ∧
      (tr t).subUpdates + (tr t).coneUpdates ≤ t := by
  have hinv : ∀ k,
      let st := projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq k
      st.subUpdates = st.core.dim ∧ st.subUpdates ≤ d ∧ st.subUpdates + st.coneUpdates ≤ k := by
    intro k; induction k with
    | zero =>
      rw [projectedConesTrace_zero, initProjectedConesState]
      exact ⟨rfl, Nat.zero_le d, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨ih_eq, ih_le, ih_sum⟩
      rw [projectedConesTrace_succ]
      set st := projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq k
      cases hcore : st.core with
      | empty =>
        change (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates =
            (projectedConesStep hd ε η hε hη0 hη st _ _ _).core.dim ∧
          (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates ≤ d ∧
          (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates +
            (projectedConesStep hd ε η hε hη0 hη st _ _ _).coneUpdates ≤ k + 1
        dsimp only [projectedConesStep]; rw [hcore]; dsimp only
        rw [hcore, ProjectedConesCore.dim] at ih_eq
        split_ifs
        · dsimp only [ProjectedConesCore.dim]
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by rw [hcore, ProjectedConesCore.dim, ih_eq], ih_le,
            ih_sum.trans (Nat.le_succ k)⟩
      | active m hm B hb gens hg_unit hg_span hg_li w hw rot hrot =>
        change (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates =
            (projectedConesStep hd ε η hε hη0 hη st _ _ _).core.dim ∧
          (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates ≤ d ∧
          (projectedConesStep hd ε η hε hη0 hη st _ _ _).subUpdates +
            (projectedConesStep hd ε η hε hη0 hη st _ _ _).coneUpdates ≤ k + 1
        dsimp only [projectedConesStep]; rw [hcore]; dsimp only
        rw [hcore, ProjectedConesCore.dim] at ih_eq
        split_ifs with hr _ _
        · have hlt := rank_lt_of_residual_ne_zero' hb
            (fun h0 ↦ by rw [h0, norm_zero] at hr; linarith)
          dsimp only [ProjectedConesCore.dim]
          exact ⟨by rw [ih_eq], by rw [ih_eq]; exact hlt,
            by rw [Nat.add_right_comm]; exact Nat.succ_le_succ ih_sum⟩
        · dsimp only [ProjectedConesCore.dim]
          exact ⟨ih_eq, ih_le, by rw [← add_assoc]; exact Nat.succ_le_succ ih_sum⟩
        · exact ⟨by rw [hcore, ProjectedConesCore.dim, ih_eq], ih_le,
            ih_sum.trans (Nat.le_succ k)⟩
        · exact ⟨by rw [hcore, ProjectedConesCore.dim, ih_eq], ih_le,
            ih_sum.trans (Nat.le_succ k)⟩
  exact hinv t

private lemma sequential_snoc_of_residual_gt {d m : ℕ} {η : ℝ} (hη0 : 0 < η)
    {B : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ B)
    {gens : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hg_span : ∀ i, gens i ∈ Submodule.span ℝ (Set.range B))
    (hseq : ∀ i : Fin (m + 1), 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual gens (Finset.univ.filter (· < i)) (gens i)‖ ^ 2)
    {δ : EuclideanSpace ℝ (Fin d)} (hr : η < ‖δ - projVec B δ‖) :
    ∀ i : Fin (m + 2), 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual (Fin.snoc gens δ)
        (Finset.univ.filter (· < i)) ((Fin.snoc gens δ : Fin (m + 2) → _) i)‖ ^ 2 := by
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · intro _hi
    set S := Finset.univ.filter (· < Fin.last (m + 1))
    have hsub_B : Submodule.span ℝ (Fin.snoc gens δ '' (S : Set (Fin (m + 2)))) ≤
        Submodule.span ℝ (Set.range B) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hj
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj.ne
      simpa using hg_span j'
    have hproj_mem : projVec B δ ∈ Submodule.span ℝ (Set.range B) := by
      rw [projVec_def]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have horth_res : ‖δ - projVec B δ‖ ≤ ‖Matrix.orthoProjResidual (Fin.snoc gens δ) S δ‖ := by
      set z := δ - Matrix.orthoProjResidual (Fin.snoc gens δ) S δ
      have hz_mem : z ∈ Submodule.span ℝ (Set.range B) :=
        hsub_B (by dsimp only [z]; exact Matrix.sub_orthoProjResidual_mem_span _ _ _)
      have hdiff_mem : projVec B δ - z ∈ Submodule.span ℝ (Set.range B) :=
        Submodule.sub_mem _ hproj_mem hz_mem
      have horth_d : ⟪δ - projVec B δ, projVec B δ - z⟫_ℝ = 0 :=
        inner_sub_projVec_of_mem_span' hb δ hdiff_mem
      have hpyth : ‖δ - projVec B δ‖ ^ 2 + ‖projVec B δ - z‖ ^ 2 = ‖δ - z‖ ^ 2 := by
        rw [show δ - z = (δ - projVec B δ) + (projVec B δ - z) by abel,
          norm_add_sq_real, horth_d, mul_zero, add_zero]
      have hsq_le : ‖δ - projVec B δ‖ ^ 2 ≤ ‖δ - z‖ ^ 2 := by
        linarith [sq_nonneg ‖projVec B δ - z‖]
      rw [show δ - z = Matrix.orthoProjResidual (Fin.snoc gens δ) S δ by
        dsimp only [z]; abel] at hsq_le
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_le
    rw [Fin.snoc_last]
    exact (pow_le_pow_left₀ hη0.le hr.le 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) horth_res 2)
  · intro hj
    have hj_lt : 0 < j.1 := by simpa using hj
    have himg_eq :
        Fin.snoc gens δ '' (Finset.univ.filter (· < j.castSucc) : Set (Fin (m + 2))) =
          gens '' (Finset.univ.filter (· < j) : Set (Fin (m + 1))) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans (Fin.castSucc_lt_last j)).ne
        exact ⟨k', Fin.castSucc_lt_castSucc_iff.1 hk, by simp⟩
      · rintro ⟨k', hk', rfl⟩
        exact ⟨k'.castSucc, Fin.castSucc_lt_castSucc_iff.2 hk', by simp⟩
    have hle : ‖Matrix.orthoProjResidual gens (Finset.univ.filter (· < j)) (gens j)‖ ≤
        ‖Matrix.orthoProjResidual (Fin.snoc gens δ) (Finset.univ.filter (· < j.castSucc))
          ((Fin.snoc gens δ : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) j.castSucc)‖ := by
      rw [Fin.snoc_castSucc]
      have hmem := Matrix.sub_orthoProjResidual_mem_span (Fin.snoc gens δ)
        (Finset.univ.filter (· < j.castSucc)) (gens j)
      rw [himg_eq] at hmem
      have hbest := Matrix.norm_orthoProjResidual_le_norm_sub gens
        (Finset.univ.filter (· < j)) (gens j) hmem
      rwa [sub_sub_cancel] at hbest
    exact (hseq j hj_lt).trans (pow_le_pow_left₀ (norm_nonneg _) hle 2)

/-- Sequential-residual invariant along a `ProjectedConesTrace`: on any active subspace, every
generator `gens i` (`0 < i`) has orthogonal residual norm at least `η` from prior generators. -/
theorem projectedConesTrace_gens_seq {n d : ℕ} (hd : 2 ≤ d) (ε η : ℝ) (hε : 0 < ε)
    (hη0 : 0 < η) (hη : η ≤ ε / (2 * d)) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    match (projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t).core with
    | .empty => True
    | .active m _hm _B _hb gens _ _ _ _ _ _ _ =>
        ∀ i : Fin (m + 1), 0 < i.1 →
          η ^ 2 ≤ ‖Matrix.orthoProjResidual gens (Finset.univ.filter (· < i)) (gens i)‖ ^ 2 := by
  induction t with
  | zero =>
    rw [projectedConesTrace_zero, initProjectedConesState]; trivial
  | succ t ih =>
    rw [projectedConesTrace_succ]
    set st := projectedConesTrace hd ε η hε hη0 hη Xseq fseq xStarSeq t
    cases hcore : st.core with
    | empty =>
      dsimp only [projectedConesStep]; rw [hcore]; dsimp only
      split_ifs
      · intro i hi; omega
      · trivial
    | active m hm B hb gens hg_unit hg_span hg_li w hw rot hrot =>
      rw [hcore] at ih
      dsimp only [projectedConesStep]; rw [hcore]; dsimp only
      split_ifs with hr _ _
      · exact sequential_snoc_of_residual_gt hη0 hb hg_span ih hr
      · exact ih
      · rw [hcore]; exact ih
      · rw [hcore]; exact ih

/-- Explicit unfolding of `projectedConesStep` in the `.active` `ConeUpdate` branch (`1 ≤ m`,
`‖r‖ ≤ η`, `ε^2 < q`). -/
theorem projectedConesStep_active_coneUpdate_eq {n d m : ℕ} (hd : 2 ≤ d) (hm : m + 1 ≤ d)
    (hm_pos : 1 ≤ m) (basis : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hb : Orthonormal ℝ basis)
    (gens : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hg_unit : ∀ i, ‖gens i‖ = 1)
    (hg_span : ∀ i, gens i ∈ Submodule.span ℝ (Set.range basis))
    (hg_li : LinearIndependent ℝ gens) (weights : Fin m → ℝ) (hw : ∀ i, 0 < weights i)
    (rot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hrot : rotᵀ * rot = 1)
    (subUp coneUp : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η) (hη : η ≤ ε / (2 * d))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n))
    (hr : ‖effectiveDiff f xPi xStar - projVec basis (effectiveDiff f xPi xStar)‖ ≤ η)
    (hq :
      let u := Optimization.ellipsoidalConeUpdateDir rot
        (WithLp.toLp 2 (projCoords basis (effectiveDiff f xPi xStar)))
      ε ^ 2 < u ⬝ᵥ (Matrix.diagonal weights *ᵥ u)) :
    let s : ProjectedConesState d :=
      { core := .active m hm basis hb gens hg_unit hg_span hg_li weights hw rot hrot
        subUpdates := subUp, coneUpdates := coneUp }
    let δ_sub := WithLp.toLp 2 (projCoords basis (effectiveDiff f xPi xStar))
    let s' := projectedConesStep hd ε η hε hη0 hη s f xPi xStar
    ∃ (hw' : ∀ i, 0 < Optimization.ellipsoidalConeUpdateWeights m weights rot δ_sub η i)
      (hrot' : (Optimization.ellipsoidalConeUpdateBasis m weights rot δ_sub η)ᵀ *
        Optimization.ellipsoidalConeUpdateBasis m weights rot δ_sub η = 1),
      s' =
        { core := .active m hm basis hb gens hg_unit hg_span hg_li
            (Optimization.ellipsoidalConeUpdateWeights m weights rot δ_sub η) hw'
            (Optimization.ellipsoidalConeUpdateBasis m weights rot δ_sub η) hrot'
          subUpdates := subUp, coneUpdates := coneUp + 1 } := by
  intro s δ_sub s'
  dsimp only [s', projectedConesStep, s]
  rw [dite_eq_right (not_lt.2 hr), dite_eq_left hm_pos, dite_eq_left hq]
  exact ⟨_, _, rfl⟩

/-- Explicit unfolding and revolution-cone containment of `projectedConesStep` on the `.active`
subspace-update branch (`η < ‖δ - projVec basis δ‖`): increments `subUpdates`, appends `δ` and
`‖r‖⁻¹ • r`, and initializes `E(r₀ I_{m+1}, U')` containing
`projCoords B' '' polyhedralConeK (Fin.snoc gens δ)`. -/
theorem projectedConesStep_subspaceUpdate_revolution_cone {n d m : ℕ} (hd : 2 ≤ d)
    (hm : m + 1 ≤ d) (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη : η ≤ ε / (2 * d))
    (basis : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hb : Orthonormal ℝ basis)
    (gens : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (hg_unit : ∀ i, ‖gens i‖ = 1)
    (hg_span : ∀ i, gens i ∈ Submodule.span ℝ (Set.range basis))
    (hg_li : LinearIndependent ℝ gens)
    (hseq : ∀ i : Fin (m + 1), 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual gens (Finset.univ.filter (· < i)) (gens i)‖ ^ 2)
    (weights : Fin m → ℝ) (hw : ∀ i, 0 < weights i)
    (rot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hrot : rotᵀ * rot = 1)
    (subUp coneUp : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n))
    (hr : η < ‖effectiveDiff f xPi xStar - projVec basis (effectiveDiff f xPi xStar)‖) :
    let s : ProjectedConesState d :=
      { core := .active m hm basis hb gens hg_unit hg_span hg_li weights hw rot hrot
        subUpdates := subUp, coneUpdates := coneUp }
    let δ := effectiveDiff f xPi xStar
    let r := δ - projVec basis δ
    let s' := projectedConesStep hd ε η hε hη0 hη s f xPi xStar
    let r₀ : ℝ := (d : ℝ) ^ 3 / η ^ (2 * (d - 1))
    s'.subUpdates = subUp + 1 ∧ s'.coneUpdates = coneUp ∧
      ∃ (hlt : m + 1 < d) (hb' : Orthonormal ℝ (Fin.snoc basis (‖r‖⁻¹ • r)))
        (hg_unit' : ∀ i : Fin (m + 2),
          ‖(Fin.snoc gens δ : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) i‖ = 1)
        (hg_span' : ∀ i : Fin (m + 2),
          (Fin.snoc gens δ : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) i ∈
            Submodule.span ℝ (Set.range (Fin.snoc basis (‖r‖⁻¹ • r))))
        (hg_li' :
          LinearIndependent ℝ (Fin.snoc gens δ : Fin (m + 2) → EuclideanSpace ℝ (Fin d)))
        (hw' : ∀ _i : Fin (m + 1), 0 < r₀)
        (U' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hU' : U'ᵀ * U' = 1),
        s' =
          { core := .active (m + 1) hlt (Fin.snoc basis (‖r‖⁻¹ • r)) hb' (Fin.snoc gens δ)
              hg_unit' hg_span' hg_li' (fun _ ↦ r₀) hw' U' hU'
            subUpdates := subUp + 1, coneUpdates := coneUp } ∧
        (fun c : EuclideanSpace ℝ (Fin d) ↦
            WithLp.toLp 2 (projCoords (Fin.snoc basis (‖r‖⁻¹ • r)) c)) ''
            polyhedralConeK (Fin.snoc gens δ) ⊆
          Optimization.ellipsoidalCone (Matrix.diagonal fun _ : Fin (m + 1) ↦ r₀) U' := by
  intro s δ r s' r₀
  dsimp only [s', projectedConesStep, s]
  rw [dite_eq_left hr]
  have hr0 : r ≠ 0 := fun h0 ↦ by have hr' : η < ‖r‖ := hr; rw [h0, norm_zero] at hr'; linarith
  have hfne : f xPi ≠ f xStar := fun h ↦ hr0 (by simp [r, δ, h, projVec_def, projCoords_apply])
  have hδ_unit : ‖δ‖ = 1 := norm_effectiveDiff_eq_one_of_ne hfne
  have hlt : m + 1 < d := rank_lt_of_residual_ne_zero' hb hr0
  let B' : Fin (m + 2) → EuclideanSpace ℝ (Fin d) := Fin.snoc basis (‖r‖⁻¹ • r)
  have hb' : Orthonormal ℝ B' := orthonormal_snoc_unit_residual' hb hr0
  let gens' : Fin (m + 2) → EuclideanSpace ℝ (Fin d) := Fin.snoc gens δ
  have hsub_span : Submodule.span ℝ (Set.range basis) ≤ Submodule.span ℝ (Set.range B') := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, by simp [B']⟩
  have hg_span' : ∀ i, gens' i ∈ Submodule.span ℝ (Set.range B') :=
    Fin.lastCases (by
      have hproj_mem : projVec basis δ ∈ Submodule.span ℝ (Set.range B') :=
        hsub_span (by
          rw [projVec_def]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have hr_mem : r ∈ Submodule.span ℝ (Set.range B') := by
        rw [show r = ‖r‖ • (‖r‖⁻¹ • r) by
          rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.2 hr0).ne', one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (m + 1), by simp [B']⟩)
      dsimp only [gens']
      rw [Fin.snoc_last, show δ = r + projVec basis δ from (sub_add_cancel δ _).symm]
      exact Submodule.add_mem _ hr_mem hproj_mem)
      (fun i ↦ by simpa [gens'] using hsub_span (hg_span i))
  have hg_unit' : ∀ i, ‖gens' i‖ = 1 :=
    Fin.lastCases (by simpa [gens'] using hδ_unit) (fun i ↦ by simpa [gens'] using hg_unit i)
  have hg_li' : LinearIndependent ℝ gens' :=
    @linearIndependent_snoc_of_residual_ne_zero d (m + 1) basis hb gens hg_span hg_li δ hr0
  have hg_coords :=
    @linearIndependent_projCoords_of_linearIndependent d (m + 2) B' hb' gens' hg_span' hg_li'
  let u₁ := polyCenterVec (by omega : 1 ≤ (m + 1) + 1) B' gens' hg_coords
  obtain ⟨hU', hU0'⟩ := polyCenterOrthMatrix_spec (by omega : 1 ≤ (m + 1) + 1) u₁
  have hseq' := sequential_snoc_of_residual_gt hη0 hb hg_span hseq hr
  exact ⟨rfl, rfl, hlt, hb', hg_unit', hg_span', hg_li', fun _ ↦ by positivity, _, hU', rfl,
    polyhedralConeK_subset_revolution_ellipsoidalCone (by omega : 1 ≤ m + 1) hlt hη0 hη1 hb'
      hg_span' hg_unit' hseq' hg_coords hU' hU0'⟩


/-- Concrete `d = 3`, `p = 2` non-vacuity witness exercising `lemma_gamma_pointed` and
Algorithm 4 revolution-cone containment with non-orthogonal subspace generators
`δ₀ = (1, 0, 0)`, `δ₁ = (3/5, 4/5, 0)`, `η = 4/5`, and out-of-subspace true cost
`cStar = (1/3, 2/3, 2/3)`. -/
theorem witness_dim_three_subspace_two_gamma_pointed :
    let B : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then !₂[1, 0, 0] else !₂[0, 1, 0]
    let δ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then !₂[1, 0, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5, 0]
    let η : ℝ := 4 / 5
    let r₀ : ℝ := (3 : ℝ) ^ 3 / η ^ (2 * (3 - 1))
    let cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨!₂[(1 : ℝ) / 3, (2 : ℝ) / 3, (2 : ℝ) / 3], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num⟩
    ∃ (hb : Orthonormal ℝ B)
      (hg : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (projCoords B (δ i))))
      (U : Matrix (Fin 2) (Fin 2) ℝ),
      Uᵀ * U = 1 ∧
      WithLp.toLp 2 (U.col 0) =
        (polyCenterVec (by decide : 1 ≤ 2) B δ hg : EuclideanSpace ℝ (Fin 2)) ∧
      IsCircumcenter (polyhedralConeK δ) (polyCenterSubspace (by decide : 1 ≤ 2) B hb δ hg) ∧
      uncertaintyAngle (polyhedralConeK δ) ≤
        Real.arccos (η ^ (3 - 1) / (3 : ℝ) ^ (3 / 2 : ℝ)) ∧
      projVec B cStar.1 ∈ polyhedralConeK δ ∧
      WithLp.toLp 2 (projCoords B cStar.1) ∈
        Optimization.ellipsoidalCone (Matrix.diagonal fun _ : Fin 1 ↦ r₀) U := by
  dsimp only
  let B : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then !₂[1, 0, 0] else !₂[0, 1, 0]
  let δ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ if i = 0 then !₂[1, 0, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5, 0]
  let η : ℝ := 4 / 5
  let cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨!₂[(1 : ℝ) / 3, (2 : ℝ) / 3, (2 : ℝ) / 3], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  have hb : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [B]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, Fin.isValue, ite_true]; norm_num)
  have hspan : ∀ i, δ i ∈ Submodule.span ℝ (Set.range B) := fun i ↦ by
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · change δ 1 ∈ Submodule.span ℝ (Set.range B)
      rw [show δ 1 = ((3 : ℝ) / 5) • B 0 + ((4 : ℝ) / 5) • B 1 by
        ext k; fin_cases k <;> simp [δ, B]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hunit : ∀ i, ‖δ i‖ = 1 := fun i ↦ by
    fin_cases i <;>
      (simp only [δ, Fin.isValue, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)
  have hseq : ∀ i : Fin 2, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual δ (Finset.univ.filter (· < i)) (δ i)‖ ^ 2 := by
    intro i hi; obtain rfl : i = 1 := by omega
    rw [show Finset.univ.filter (· < (1 : Fin 2)) = insert (0 : Fin 2) ∅ by decide,
      Matrix.norm_orthoProjResidual_insert_sq, Matrix.orthoProjResidual_empty,
      Matrix.orthoProjResidual_empty, hunit 1, hunit 0,
      show ⟪δ 1, δ 0⟫_ℝ = (3 : ℝ) / 5 by simp [δ, PiLp.inner_apply, Fin.sum_univ_three]]
    norm_num [η]
  let h : OnlineHistory 3 3 2 :=
    { pastFeasible := fun i ↦ {0, δ i}, pastContext := fun _ x ↦ x, pastChosen := fun i ↦ δ i
      pastOptimal := fun _ ↦ 0, currFeasible := {0}, currContext := fun x ↦ x }
  have hcStar_mem : cStar ∈ onlineKnowledgeSet Set.univ h := by
    rw [mem_onlineKnowledgeSet_iff]; refine ⟨Set.mem_univ _, fun s y hy ↦ ?_⟩
    simp only [h, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    rcases hy with rfl | rfl
    · simp
    · fin_cases s
      · simp [δ, cStar, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [δ, cStar, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  obtain ⟨hsub_K, ⟨hg, hcirc⟩, hangle⟩ := lemma_gamma_pointed (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 3) (by norm_num : 0 < η) (by norm_num : η ≤ 1) hb hspan hunit hseq
    Set.univ h id (fun i ↦ by simp [h, effectiveDiff_def, hunit i]) (fun i ↦ by simp [h])
  let U := polyCenterOrthMatrix (by decide : 1 ≤ 2) (polyCenterVec (by decide : 1 ≤ 2) B δ hg)
  obtain ⟨hU, hU0⟩ := polyCenterOrthMatrix_spec (by decide : 1 ≤ 2)
    (polyCenterVec (by decide : 1 ≤ 2) B δ hg)
  have hrev := polyhedralConeK_subset_revolution_ellipsoidalCone (d := 3) (m := 1) (by decide)
    (by decide) (by norm_num : 0 < η) (by norm_num : η ≤ 1) hb hspan hunit hseq hg hU hU0
  have hproj_mem : projVec B cStar.1 ∈ polyhedralConeK δ :=
    hsub_K (Set.mem_image_of_mem _ (Set.mem_image_of_mem Subtype.val hcStar_mem))
  exact ⟨hb, hg, U, hU, hU0, (hcirc hg).1, hangle, hproj_mem, hrev ⟨projVec B cStar.1,
    hproj_mem, by dsimp only; rw [projCoords_projVec' hb cStar.1]⟩⟩

end SubspaceRestartAndWitness

end Papers.arxiv_2106_14015
