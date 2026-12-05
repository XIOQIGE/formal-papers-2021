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
public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Optimization.Conic.EllipsoidalConeUpdate

import Papers.arxiv_2106_14015.Offline
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pointed Online Contextual Inverse Optimization via Ellipsoidal Cones

Formalization of Sections 4.2–4.3 (`OPL_Section_4.tex` lines 71–252) and `Proof_Appendix.tex`
(lines 347–507) of Besbes, Fonseca, and Lobel (`arXiv:2106.14015v1`) under standard Lean axioms.

## Main declarations

* Dimension bridge & Householder basis: `castSuccIso`, `householderBasisOfUnit`,
  `householderBasisOfUnit_orthogonal`, `householderBasisOfUnit_col_zero`.
* Relaxed update & feedback separation: `relaxedUpdate`,
  `onlineKnowledgeSet_succ_subset_relaxedUpdate`, `feasible_feedback_not_mem_interior`.
* Ellipsoidal cones & `ConeUpdate`: `ellipsoidalConeD`, `coneAxis`, `coneUpdateWeights`,
  `coneUpdateBasis`, `lemma_ellipsoidal_cone_update`, `prop_angle_and_eigenvalue`,
  `isCircumcenter_ellipsoidalConeD`, `lemma_epsilon`.
* Stopping rule & Algorithm 2 (`EllipsoidalCones`): `PointedConeState`, `coneUpdatePolicy`,
  `lemma_stopping_rule`, `initPointedConeState`, `ellipsoidalConesPolicy`, `theorem_regret`,
  `ellipsoidalCones_poly_time`, `exists_pointedOnline_joint_witness`.

## Source correspondence & errata

* `OPL_Section_4.tex` and `Proof_Appendix.tex` lines 347–507.
* Initialization at `r₀ := max ((Real.tan α) ^ 2) (ε ^ 2)` preserves strict positive
  definiteness when `α = 0` or `α ≤ arctan (d / T)` while containing `C₀`.
* `lemma_stopping_rule` is the repaired isotropic statement (assuming `s₀.weights = fun _ ↦ r₀` on
  the zero-update branch; see `README.md#formalization-notes` Item 3 and
  `not_lemma_stopping_rule_nonisotropic`).
* `ConeUpdate` uses the `m = 1` interval reduction (`EllipsoidalConeUpdate`) for `d = 2`.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Dimension Bridge and Householder Orthonormal Basis -/

section DimensionBridge

/-- Isometric isomorphism `EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((d - 1) + 1))`
for `2 ≤ d`. -/
noncomputable def castSuccIso {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((d - 1) + 1)) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (i.cast (by omega)))
  invFun y := WithLp.toLp 2 (fun i ↦ y (i.cast (by omega)))
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (finCongr (by omega : (d - 1) + 1 = d)) _ _ fun _ ↦ rfl

@[simp] theorem castSuccIso_apply {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin ((d - 1) + 1)) : castSuccIso hd x i = x (i.cast (by omega)) := (rfl)
@[simp] theorem castSuccIso_symm_apply {d : ℕ} (hd : 2 ≤ d)
    (y : EuclideanSpace ℝ (Fin ((d - 1) + 1))) (i : Fin d) :
    (castSuccIso hd).symm y i = y (i.cast (by omega)) := (rfl)

/-- `castSuccIso` preserves inner products. -/
theorem castSuccIso_inner {d : ℕ} (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪castSuccIso hd x, castSuccIso hd y⟫_ℝ = ⟪x, y⟫_ℝ := (castSuccIso hd).inner_map_map x y

/-- `castSuccIso` preserves norms. -/
theorem castSuccIso_norm {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖castSuccIso hd x‖ = ‖x‖ := (castSuccIso hd).norm_map x

/-- `castSuccIso` preserves membership in the unit sphere. -/
theorem castSuccIso_mem_sphere_iff {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    castSuccIso hd x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d - 1) + 1))) 1 ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  simp only [mem_sphere_zero_iff_norm, castSuccIso_norm]

/-- `castSuccIso` preserves `uncertaintyAngle`. -/
theorem uncertaintyAngle_image_castSuccIso {d : ℕ} (hd : 2 ≤ d)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    uncertaintyAngle (castSuccIso hd '' C) = uncertaintyAngle C := by
  rw [uncertaintyAngle_def, uncertaintyAngle_def]
  exact InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv (castSuccIso hd) C

/-- `castSuccIso` preserves `IsCircumcenter`. -/
theorem isCircumcenter_image_castSuccIso_iff {d : ℕ} (hd : 2 ≤ d)
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsCircumcenter (castSuccIso hd '' C) ((castSuccIso hd).unitSphereEquiv u) ↔
      IsCircumcenter C u := by
  rw [isCircumcenter_iff, isCircumcenter_iff, InnerProductGeometry.isSphericalCircumcenter_iff,
    InnerProductGeometry.isSphericalCircumcenter_iff,
    InnerProductGeometry.sphericalCapRadius_linearIsometryEquiv,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv]

private lemma norm_toLp_sq_local {k : ℕ} (x : Fin k → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by change |x i| ^ 2 = x i * x i; rw [sq_abs, sq]

private lemma posDef_diagonal {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal w, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.diagonal w i j * xj) =
      x.sum fun j xj ↦ w j * xj ^ 2 := Finsupp.sum_congr fun j _ ↦ by
    rw [Finsupp.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp only [Matrix.diagonal_apply_eq, star_trivial]; ring
  exact hsum ▸ Finsupp.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, hi, mul_pos (hw i) (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩

/-- Orthogonal Householder reflection matrix mapping `e₀` to `u.1`. -/
noncomputable def householderBasisOfUnit {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let v : Fin (m + 1) → ℝ := u.1.ofLp - e₀.ofLp
  @ite _ (u.1 = e₀) (Classical.propDecidable _) 1
    (1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v)
theorem householderBasisOfUnit_def {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    householderBasisOfUnit u =
      let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
      let v : Fin (m + 1) → ℝ := u.1.ofLp - e₀.ofLp
      @ite _ (u.1 = e₀) (Classical.propDecidable _) 1
        (1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v) := (rfl)

/-- `householderBasisOfUnit u` is orthogonal: `Uᵀ * U = 1`. -/
theorem householderBasisOfUnit_orthogonal {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (householderBasisOfUnit u)ᵀ * householderBasisOfUnit u = 1 := by
  dsimp only [householderBasisOfUnit]
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set v : Fin (m + 1) → ℝ := u.1.ofLp - e₀.ofLp
  split_ifs with hu
  · simp
  · have ht : v ⬝ᵥ v ≠ 0 :=
      (norm_toLp_sq_local v ▸ sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hu))).ne'
    set R := Matrix.vecMulVec v v
    have hRT : Rᵀ = R := by ext i j; simp [R, Matrix.vecMulVec_apply, mul_comm]
    have hRR : R * R = (v ⬝ᵥ v) • R := by
      ext i j; simp only [R, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
        smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hUT : (1 - (2 / (v ⬝ᵥ v)) • R)ᵀ = 1 - (2 / (v ⬝ᵥ v)) • R := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul, hRT]
    simp only [hUT, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hRR, smul_smul,
      show (2 / (v ⬝ᵥ v)) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 * (2 / (v ⬝ᵥ v)) by field_simp]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; ring

/-- The first column of `householderBasisOfUnit u` equals `u.1`. -/
theorem householderBasisOfUnit_col_zero {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    WithLp.toLp 2 ((householderBasisOfUnit u).col 0) = u.1 := by
  dsimp only [householderBasisOfUnit]
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set v : Fin (m + 1) → ℝ := u.1.ofLp - e₀.ofLp
  split_ifs with hu
  · rw [hu]; ext i; simp [e₀, Matrix.one_apply, EuclideanSpace.single]
  · have ht : v ⬝ᵥ v ≠ 0 :=
      (norm_toLp_sq_local v ▸ sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hu))).ne'
    have hv0_eq : v ⬝ᵥ v = -2 * v 0 := by
      have hnorm := norm_sub_sq_real u.1 e₀
      have hin : ⟪u.1, e₀⟫_ℝ = u.1 0 := by
        rw [real_inner_comm]; dsimp only [e₀]
        rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      have he0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      rw [norm_eq_of_mem_sphere u, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0,
        hin] at hnorm
      rw [← norm_toLp_sq_local v]
      change ‖u.1 - e₀‖ ^ 2 = -2 * (u.1 0 - e₀ 0)
      rw [hnorm, he0]; ring
    have hv0 : v 0 ≠ 0 := fun h0 ↦ ht (by rw [hv0_eq, h0, mul_zero])
    ext i; change (1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v) i 0 = u.1 i
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hv0_eq]
    rw [show (2 / (-2 * v 0)) * (v i * v 0) = -v i by field_simp, sub_neg_eq_add]
    dsimp only [v, e₀]; split_ifs with hi <;> simp [EuclideanSpace.single, hi]

end DimensionBridge

/-! ### 2. Relaxed Update and Informative Feedback -/

section RelaxedUpdate

/-- Relaxed knowledge-set update retaining only the half-space cut along `δ`. -/
def relaxedUpdate {n d : ℕ} (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {t : ℕ} (h : OnlineHistory n d t) (δ : EuclideanSpace ℝ (Fin d)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  onlineKnowledgeSet C₀ h ∩ {c | 0 ≤ ⟪δ, c.1⟫_ℝ}
theorem relaxedUpdate_def {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {t : ℕ} (h : OnlineHistory n d t) (δ : EuclideanSpace ℝ (Fin d)) :
    relaxedUpdate C₀ h δ = onlineKnowledgeSet C₀ h ∩ {c | 0 ≤ ⟪δ, c.1⟫_ℝ} := (rfl)
@[simp, grind =] theorem mem_relaxedUpdate_iff {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {t : ℕ} {h : OnlineHistory n d t}
    {δ : EuclideanSpace ℝ (Fin d)} {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    c ∈ relaxedUpdate C₀ h δ ↔ c ∈ onlineKnowledgeSet C₀ h ∧ 0 ≤ ⟪δ, c.1⟫_ℝ := Iff.rfl

/-- The full knowledge-set update along `historyAt` is contained in `relaxedUpdate`. -/
theorem onlineKnowledgeSet_succ_subset_relaxedUpdate {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (π : OnlinePolicy n d)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hfeas : playAction π Xseq fseq xStarSeq t ∈ Xseq t) :
    onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t + 1)) ⊆
      relaxedUpdate C₀ (historyAt π Xseq fseq xStarSeq t)
        (effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)) := by
  intro c hc; rw [onlineKnowledgeSet_historyAt_succ] at hc
  refine mem_relaxedUpdate_iff.2 ⟨hc.1, ?_⟩
  rw [effectiveDiff_def, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _))
    (by rw [inner_sub_left, sub_nonneg]; exact hc.2 _ hfeas)

/-- Informative feedback separation: if `δ ≠ 0`, `⟪δ, cPi.1⟫_ℝ ≤ 0`, and
`K ⊆ {c | 0 ≤ ⟪δ, c.1⟫_ℝ}`, then `cPi ∉ interior K`. -/
theorem feasible_feedback_not_mem_interior {d : ℕ}
    {cPi : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ : EuclideanSpace ℝ (Fin d)}
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hδ0 : δ ≠ 0) (hPi : ⟪δ, cPi.1⟫_ℝ ≤ 0)
    (hK : K ⊆ {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | 0 ≤ ⟪δ, c.1⟫_ℝ}) :
    cPi ∉ interior K := by
  intro hcPi
  have hPi_zero : ⟪δ, cPi.1⟫_ℝ = 0 := le_antisymm hPi (hK (interior_subset hcPi))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hcPi)
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.2 hδ0
  set t : ℝ := r / (3 * ‖δ‖)
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  set w : EuclideanSpace ℝ (Fin d) := cPi.1 - t • δ
  have hw_sq : ‖w‖ ^ 2 = 1 + t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere cPi, real_inner_smul_right, real_inner_comm,
      hPi_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]; ring
  have hw_ge_one : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w, sq_nonneg (t * ‖δ‖)]
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw_ge_one
  let c_t : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne'])⟩
  have hdist : dist c_t cPi < r := by
    change ‖‖w‖⁻¹ • w - cPi.1‖ < r
    have hvec : ‖w‖⁻¹ • w - cPi.1 = (‖w‖⁻¹ - 1) • cPi.1 - (‖w‖⁻¹ * t) • δ := by
      simp only [w, smul_sub, sub_smul, one_smul, smul_smul]; abel
    have hw_le : ‖w‖ ≤ 1 + t * ‖δ‖ := by
      have : ‖w‖ ^ 2 ≤ (1 + t * ‖δ‖) ^ 2 := by rw [hw_sq]; nlinarith [ht_pos.le, hδ_pos.le]
      nlinarith [norm_nonneg w, mul_nonneg ht_pos.le hδ_pos.le]
    have h1 : 1 - ‖w‖⁻¹ ≤ t * ‖δ‖ := by
      have : 1 - ‖w‖⁻¹ ≤ ‖w‖ - 1 := by
        rw [← sub_nonneg]; have := mul_nonneg (sub_nonneg.2 hw_ge_one) (sub_nonneg.2 hw_ge_one)
        have hi : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hw_pos.ne'
        nlinarith [inv_pos.2 hw_pos]
      linarith
    have h2 : ‖w‖⁻¹ * t * ‖δ‖ ≤ t * ‖δ‖ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg ht_pos.le hδ_pos.le) (inv_le_one_of_one_le₀ hw_ge_one)
    calc ‖‖w‖⁻¹ • w - cPi.1‖
        ≤ ‖(‖w‖⁻¹ - 1) • cPi.1‖ + ‖(‖w‖⁻¹ * t) • δ‖ := hvec ▸ norm_sub_le _ _
      _ = (1 - ‖w‖⁻¹) + ‖w‖⁻¹ * t * ‖δ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonpos (sub_nonpos.2 (inv_le_one_of_one_le₀
            hw_ge_one)), Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hw_pos.le) ht_pos.le),
            neg_sub, norm_eq_of_mem_sphere cPi, mul_one, mul_assoc]
      _ ≤ 2 * t * ‖δ‖ := by linarith
      _ = (2 / 3 : ℝ) * r := by dsimp only [t]; field_simp [hδ_pos.ne']
      _ < r := by linarith
  have hc_t_neg : ⟪δ, c_t.1⟫_ℝ < 0 := by
    change ⟪δ, ‖w‖⁻¹ • w⟫_ℝ < 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hPi_zero,
      real_inner_self_eq_norm_sq, zero_sub]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hw_pos) (neg_neg_of_pos (mul_pos ht_pos
      (sq_pos_of_pos hδ_pos)))
  exact absurd hc_t_neg (not_lt.2 (hK (hr_ball hdist)))

end RelaxedUpdate

/-! ### 3. Ellipsoidal Cones in `ℝ^d`, Cone Update, Angle, and Low-Regret Lemma -/

section EllipsoidalConeD

/-- Ellipsoidal cone `E(W, U)` in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`). -/
noncomputable def ellipsoidalConeD {d : ℕ} (hd : 2 ≤ d)
    (W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  castSuccIso hd ⁻¹' Optimization.ellipsoidalCone W U
theorem ellipsoidalConeD_def {d : ℕ} (hd : 2 ≤ d) (W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ) :
    ellipsoidalConeD hd W U = castSuccIso hd ⁻¹' Optimization.ellipsoidalCone W U := (rfl)
theorem mem_ellipsoidalConeD_cone_iff {d : ℕ} (hd : 2 ≤ d)
    {W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} {c : EuclideanSpace ℝ (Fin d)} :
    c ∈ ellipsoidalConeD hd W U ↔ castSuccIso hd c ∈ Optimization.ellipsoidalCone W U := Iff.rfl
@[simp, grind =] theorem mem_ellipsoidalConeD_iff {d : ℕ} (hd : 2 ≤ d)
    {W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} {c : EuclideanSpace ℝ (Fin d)} :
    c ∈ ellipsoidalConeD hd W U ↔
      0 ≤ (Uᵀ *ᵥ (castSuccIso hd c).ofLp) 0 ∧
        (Fin.tail (Uᵀ *ᵥ (castSuccIso hd c).ofLp)) ⬝ᵥ
            (W⁻¹ *ᵥ Fin.tail (Uᵀ *ᵥ (castSuccIso hd c).ofLp)) ≤
          ((Uᵀ *ᵥ (castSuccIso hd c).ofLp) 0) ^ 2 := by
  rw [mem_ellipsoidalConeD_cone_iff hd, Optimization.mem_ellipsoidalCone_iff]

private lemma image_symm_ellipsoidalCone_eq {d : ℕ} (hd : 2 ≤ d)
    (W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ) :
    (castSuccIso hd).symm '' Optimization.ellipsoidalCone W U = ellipsoidalConeD hd W U := by
  ext c; refine ⟨?_, fun hc ↦ ⟨castSuccIso hd c, hc, (castSuccIso hd).symm_apply_apply c⟩⟩
  rintro ⟨y, hy, rfl⟩
  rw [mem_ellipsoidalConeD_cone_iff hd, LinearIsometryEquiv.apply_symm_apply]; exact hy

/-- Unit axis vector `(castSuccIso hd).symm (WithLp.toLp 2 (U.col 0))` of `ellipsoidalConeD`. -/
noncomputable def coneAxis {d : ℕ} (hd : 2 ≤ d)
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (castSuccIso hd).symm.unitSphereEquiv
    ⟨WithLp.toLp 2 (U.col 0), Optimization.mem_unitSphere_col_zero hU⟩
theorem coneAxis_coe {d : ℕ} (hd : 2 ≤ d)
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1) :
    ((coneAxis hd hU : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      EuclideanSpace ℝ (Fin d)) = (castSuccIso hd).symm (WithLp.toLp 2 (U.col 0)) :=
  LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _

/-- Central-cut (`η = 0`, `m = d - 1`) updated diagonal cone weights. -/
noncomputable def coneUpdateWeights {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) : Fin (d - 1) → ℝ :=
  Optimization.ellipsoidalConeUpdateWeights (d - 1) w U (castSuccIso hd δ) 0
theorem coneUpdateWeights_def {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    coneUpdateWeights hd w U δ =
      Optimization.ellipsoidalConeUpdateWeights (d - 1) w U (castSuccIso hd δ) 0 := (rfl)

/-- Central-cut (`η = 0`, `m = d - 1`) updated orthonormal cone basis. -/
noncomputable def coneUpdateBasis {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ :=
  Optimization.ellipsoidalConeUpdateBasis (d - 1) w U (castSuccIso hd δ) 0
theorem coneUpdateBasis_def {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ)
    (U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    coneUpdateBasis hd w U δ =
      Optimization.ellipsoidalConeUpdateBasis (d - 1) w U (castSuccIso hd δ) 0 := (rfl)

/-- Ellipsoidal cone update preserves knowledge-set containment and contracts the product of
weights by `exp (-1 / (d - 1))`. -/
theorem lemma_ellipsoidal_cone_update {n d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ}
    (hU : Uᵀ * U = 1) (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (π : OnlinePolicy n d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hsub : (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t) ⊆
      ellipsoidalConeD hd (Matrix.diagonal w) U)
    (hfeas : playAction π Xseq fseq xStarSeq t ∈ Xseq t) (hstar : xStarSeq t ∈ Xseq t)
    (hxPi : playAction π Xseq fseq xStarSeq t ∈
      forwardOptSet (coneAxis hd hU).1 (Xseq t) (fseq t))
    (hq_pos : 0 < Optimization.ellipsoidalConeUpdateDir U
        (castSuccIso hd (effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)))
      ⬝ᵥ (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U
        (castSuccIso hd
          (effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t))))) :
    let δ := effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)
    onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t + 1)) ⊆
        relaxedUpdate C₀ (historyAt π Xseq fseq xStarSeq t) δ ∧
      (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        relaxedUpdate C₀ (historyAt π Xseq fseq xStarSeq t) δ ⊆
        ellipsoidalConeD hd (Matrix.diagonal w) U ∩ {c | 0 ≤ ⟪δ, c⟫_ℝ} ∧
      ellipsoidalConeD hd (Matrix.diagonal w) U ∩ {c | 0 ≤ ⟪δ, c⟫_ℝ} ⊆
        ellipsoidalConeD hd (Matrix.diagonal (coneUpdateWeights hd w U δ))
          (coneUpdateBasis hd w U δ) ∧
      ∏ i : Fin (d - 1), coneUpdateWeights hd w U δ i ≤
        Real.exp (-(1 : ℝ) / ((d : ℝ) - 1)) * ∏ i : Fin (d - 1), w i := by
  intro δ
  have hδ_orth : ⟪castSuccIso hd δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 := by
    have h1 := inner_effectiveDiff_nonpos_of_proxy hxPi hstar
    rwa [coneAxis_coe, ← (castSuccIso hd).inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h1
  have hup := Optimization.subset_ellipsoidalConeUpdate_zero (by omega : 1 ≤ d - 1) hw hU
    hδ_orth hq_pos
  have hprod := Optimization.prod_ellipsoidalConeUpdateWeights_center_le (by omega : 1 ≤ d - 1)
    hw U (castSuccIso hd δ) hq_pos
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hprod
  refine ⟨onlineKnowledgeSet_succ_subset_relaxedUpdate C₀ π Xseq fseq xStarSeq t hfeas, ?_, ?_,
    hprod⟩
  · rintro _ ⟨c, hc, rfl⟩; rw [mem_relaxedUpdate_iff] at hc; exact ⟨hsub ⟨c, hc.1, rfl⟩, hc.2⟩
  · intro c ⟨hcE, hcδ⟩; rw [mem_ellipsoidalConeD_cone_iff hd] at hcE ⊢
    exact hup ⟨hcE, by simpa [castSuccIso_inner] using hcδ⟩

/-- Uncertainty angle of an ellipsoidal cone in `ℝ^d` via the largest diagonal weight. -/
theorem prop_angle_and_eigenvalue {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ} (hw : ∀ i, 0 < w i)
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1) :
    uncertaintyAngle (ellipsoidalConeD hd (Matrix.diagonal w) U) =
      Real.arctan (Real.sqrt (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w)) := by
  rw [← image_symm_ellipsoidalCone_eq hd, uncertaintyAngle_def,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv]
  exact Optimization.sphericalCircumradius_ellipsoidalCone_eq_sup' (by omega) hw hU

/-- Uncertainty angle of an ellipsoidal cone in `ℝ^d` via `eigenvaluesInc`. -/
theorem prop_angle_and_eigenvalue_eigenvaluesInc {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1) :
    uncertaintyAngle (ellipsoidalConeD hd (Matrix.diagonal w) U) =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  rw [← image_symm_ellipsoidalCone_eq hd, uncertaintyAngle_def,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv]
  exact Optimization.sphericalCircumradius_ellipsoidalCone (by omega) hw hU

/-- The unique spherical circumcenter of `ellipsoidalConeD hd (Matrix.diagonal w) U` is
`coneAxis hd hU`. -/
theorem isCircumcenter_ellipsoidalConeD {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsCircumcenter (ellipsoidalConeD hd (Matrix.diagonal w) U) u ↔ u = coneAxis hd hU := by
  conv_lhs => rw [show u = (castSuccIso hd).symm.unitSphereEquiv
    ((castSuccIso hd).unitSphereEquiv u) from Subtype.ext (by simp
      [LinearIsometryEquiv.coe_unitSphereEquiv_apply])]
  rw [← image_symm_ellipsoidalCone_eq hd, isCircumcenter_iff,
    InnerProductGeometry.isSphericalCircumcenter_iff,
    InnerProductGeometry.sphericalCapRadius_linearIsometryEquiv,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv,
    ← InnerProductGeometry.isSphericalCircumcenter_iff,
    Optimization.isSphericalCircumcenter_ellipsoidalCone (by omega) hw hU, Subtype.ext_iff,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, Subtype.ext_iff (a1 := u), coneAxis_coe]
  exact ⟨fun h ↦ by rw [← (castSuccIso hd).symm_apply_apply u.1, h],
    fun h ↦ by rw [h, (castSuccIso hd).apply_symm_apply]⟩

/-- Sufficiency for low one-period regret when `uᵀ W_t u ≤ ε ^ 2`. -/
theorem lemma_epsilon {n d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ} (hw : ∀ i, 0 < w i)
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (π : OnlinePolicy n d)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hcStar : cStar ∈ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t))
    (hsub : (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t) ⊆
      ellipsoidalConeD hd (Matrix.diagonal w) U)
    (hX : IsBoundedCompact n (Xseq t)) (hf : IsUnitLipschitz (fseq t))
    (hxPi : playAction π Xseq fseq xStarSeq t ∈
      forwardOptSet (coneAxis hd hU).1 (Xseq t) (fseq t))
    (hxStar : xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : Optimization.ellipsoidalConeUpdateDir U
        (castSuccIso hd (effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)))
      ⬝ᵥ (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U
        (castSuccIso hd
          (effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)))) ≤
      ε ^ 2) :
    ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ ≤ ε := by
  have h1 := regret_le_inner_effectiveDiff hX hf (mem_forwardOptSet_iff.1 hxPi).1 hxStar
  set δ := effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)
  have hδ_orth : ⟪castSuccIso hd δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 := by
    have hle := inner_effectiveDiff_nonpos_of_proxy hxPi (mem_forwardOptSet_iff.1 hxStar).1
    rwa [coneAxis_coe, ← (castSuccIso hd).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      at hle
  have hsupp := Optimization.inner_le_sqrt_quad_of_mem_ellipsoidalCone
    (posDef_diagonal hw) hU ((mem_ellipsoidalConeD_cone_iff hd).1 (hsub ⟨cStar, hcStar, rfl⟩))
    (by rw [castSuccIso_norm, norm_eq_of_mem_sphere cStar]) hδ_orth
  have hinner : ⟪δ, cStar.1⟫_ℝ = ⟪castSuccIso hd δ, castSuccIso hd cStar.1⟫_ℝ :=
    (castSuccIso_inner hd δ cStar.1).symm
  have hsqrt : Real.sqrt ((Fin.tail (Uᵀ *ᵥ (castSuccIso hd δ).ofLp)) ⬝ᵥ
      (Matrix.diagonal w *ᵥ Fin.tail (Uᵀ *ᵥ (castSuccIso hd δ).ofLp))) ≤ ε :=
    (Real.sqrt_le_sqrt (by simpa [Optimization.ellipsoidalConeUpdateDir_def] using hq)).trans_eq
      (Real.sqrt_sq hε)
  linarith

end EllipsoidalConeD

/-! ### 4. Cone-Update State, Eigenvalue Bounds, and Stopping Rule -/

section StoppingRule

/-- State maintained across periods by the pointed ellipsoidal-cone algorithm. -/
structure PointedConeState (d : ℕ) where
  /-- Positive diagonal eigenvalues `w_t` of `W_t`. -/
  weights : Fin (d - 1) → ℝ
  /-- Positivity of diagonal weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Orthonormal basis matrix `U_t`. -/
  basis : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ
  /-- Orthogonality certificate `U_tᵀ * U_t = 1`. -/
  basis_orth : basisᵀ * basis = 1
  /-- Number of cone updates executed so far (`I_t^π`). -/
  updates : ℕ

/-- Proxy cost vector `U_t e_1 ∈ S^d` induced by `s : PointedConeState d`. -/
noncomputable def pointedConeProxyCost {d : ℕ} (hd : 2 ≤ d) (s : PointedConeState d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := coneAxis hd s.basis_orth
theorem pointedConeProxyCost_def {d : ℕ} (hd : 2 ≤ d) (s : PointedConeState d) :
    pointedConeProxyCost hd s = coneAxis hd s.basis_orth := (rfl)
@[simp] theorem pointedConeProxyCost_coe {d : ℕ} (hd : 2 ≤ d) (s : PointedConeState d) :
    ((pointedConeProxyCost hd s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      EuclideanSpace ℝ (Fin d)) = (castSuccIso hd).symm (WithLp.toLp 2 (s.basis.col 0)) :=
  coneAxis_coe hd s.basis_orth

/-- Single-step state transition given a vector `δ ∈ ℝ^d`. -/
noncomputable def pointedConeStepDir {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) (δ : EuclideanSpace ℝ (Fin d)) : PointedConeState d :=
  let u := Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ)
  if hq : ε ^ 2 < u ⬝ᵥ (Matrix.diagonal s.weights *ᵥ u) then
    have hq_pos := lt_trans (sq_pos_of_pos hε) hq
    { weights := coneUpdateWeights hd s.weights s.basis δ
      weights_pos := Optimization.ellipsoidalConeUpdateWeights_pos (by omega : 1 ≤ d - 1)
        s.weights_pos le_rfl hq_pos (div_pos (Real.sqrt_pos.2 hq_pos) (Nat.cast_pos.2 (by omega)))
      basis := coneUpdateBasis hd s.weights s.basis δ
      basis_orth := Optimization.ellipsoidalConeUpdateBasis_orthogonal (d - 1) s.weights
        s.basis_orth (castSuccIso hd δ) 0
      updates := s.updates + 1 }
  else s
theorem pointedConeStepDir_of_le {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) {δ : EuclideanSpace ℝ (Fin d)}
    (hle : Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ) ⬝ᵥ
      (Matrix.diagonal s.weights *ᵥ
        Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ)) ≤ ε ^ 2) :
    pointedConeStepDir hd ε hε s δ = s := by
  dsimp only [pointedConeStepDir]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hle)
theorem pointedConeStepDir_weights_of_lt {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) {δ : EuclideanSpace ℝ (Fin d)}
    (hlt : ε ^ 2 < Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ) ⬝ᵥ
      (Matrix.diagonal s.weights *ᵥ
        Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ))) :
    (pointedConeStepDir hd ε hε s δ).weights = coneUpdateWeights hd s.weights s.basis δ := by
  dsimp only [pointedConeStepDir]; split_ifs with h; exacts [rfl, absurd hlt h]
theorem pointedConeStepDir_basis_of_lt {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) {δ : EuclideanSpace ℝ (Fin d)}
    (hlt : ε ^ 2 < Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ) ⬝ᵥ
      (Matrix.diagonal s.weights *ᵥ
        Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ))) :
    (pointedConeStepDir hd ε hε s δ).basis = coneUpdateBasis hd s.weights s.basis δ := by
  dsimp only [pointedConeStepDir]; split_ifs with h; exacts [rfl, absurd hlt h]
theorem pointedConeStepDir_updates_of_lt {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) {δ : EuclideanSpace ℝ (Fin d)}
    (hlt : ε ^ 2 < Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ) ⬝ᵥ
      (Matrix.diagonal s.weights *ᵥ
        Optimization.ellipsoidalConeUpdateDir s.basis (castSuccIso hd δ))) :
    (pointedConeStepDir hd ε hε s δ).updates = s.updates + 1 := by
  dsimp only [pointedConeStepDir]; split_ifs with h; exacts [rfl, absurd hlt h]

/-- Single-period state update along `(f, xPi, xStar)`. -/
noncomputable def pointedConeStep {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) : PointedConeState d :=
  pointedConeStepDir hd ε hε s (effectiveDiff f xPi xStar)
theorem pointedConeStep_def {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) :
    pointedConeStep hd ε hε s f xPi xStar =
      pointedConeStepDir hd ε hε s (effectiveDiff f xPi xStar) := (rfl)

/-- Sequence of cone states evolved by `pointedConeStepDir` along `δseq`. -/
noncomputable def coneStepSeq {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (δseq : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → PointedConeState d
  | 0 => s₀
  | t + 1 => pointedConeStepDir hd ε hε (coneStepSeq hd ε hε s₀ δseq t) (δseq t)
@[simp] theorem coneStepSeq_zero {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (δseq : ℕ → EuclideanSpace ℝ (Fin d)) :
    coneStepSeq hd ε hε s₀ δseq 0 = s₀ := (rfl)
@[simp] theorem coneStepSeq_succ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (δseq : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    coneStepSeq hd ε hε s₀ δseq (t + 1) =
      pointedConeStepDir hd ε hε (coneStepSeq hd ε hε s₀ δseq t) (δseq t) := (rfl)

private noncomputable def coneStatePrefix {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) {t : ℕ}
    (fP : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xP xSP : Fin t → EuclideanSpace ℝ (Fin n)) : (k : ℕ) → k ≤ t → PointedConeState d
  | 0, _ => s₀
  | k + 1, hk => pointedConeStep hd ε hε
      (coneStatePrefix hd ε hε s₀ fP xP xSP k (Nat.le_of_succ_le hk))
      (fP ⟨k, hk⟩) (xP ⟨k, hk⟩) (xSP ⟨k, hk⟩)

/-- State reconstructed from an online history starting at `s₀`. -/
noncomputable def coneStateOfHistory {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) {t : ℕ} (h : OnlineHistory n d t) : PointedConeState d :=
  coneStatePrefix hd ε hε s₀ h.pastContext h.pastChosen h.pastOptimal t le_rfl

/-- Cone-update online policy parameterized by threshold `ε` and initial state `s₀`. -/
noncomputable def coneUpdatePolicy (n d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) : OnlinePolicy n d := fun _t h ↦
  let c := (pointedConeProxyCost hd (coneStateOfHistory hd ε hε s₀ h)).1
  @dite _ (forwardOptSet c h.currFeasible h.currContext).Nonempty (Classical.propDecidable _)
    (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0)
theorem coneUpdatePolicy_def (n d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) :
    coneUpdatePolicy n d hd ε hε s₀ = fun _t h ↦
      let c := (pointedConeProxyCost hd (coneStateOfHistory hd ε hε s₀ h)).1
      @dite _ (forwardOptSet c h.currFeasible h.currContext).Nonempty (Classical.propDecidable _)
        (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0) := (rfl)

/-- `coneUpdatePolicy` is unconditionally feasible. -/
theorem isFeasibleOnlinePolicy_coneUpdatePolicy (n d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) : IsFeasibleOnlinePolicy (coneUpdatePolicy n d hd ε hε s₀) := by
  rw [isFeasibleOnlinePolicy_iff]; intro _t h hX hf; dsimp only [coneUpdatePolicy]
  split_ifs with hopt
  · exact (mem_forwardOptSet_iff.1 (Classical.choose_spec hopt)).1
  · exact absurd (forwardOptSet_nonempty _ hX hf) hopt

/-- State trace of `coneUpdatePolicy n d hd ε hε s₀` at period `t`. -/
noncomputable def coneTrace {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : PointedConeState d :=
  coneStateOfHistory hd ε hε s₀
    (historyAt (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t)
theorem coneTrace_def {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    coneTrace hd ε hε s₀ Xseq fseq xStarSeq t =
      coneStateOfHistory hd ε hε s₀
        (historyAt (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t) := (rfl)

private lemma coneStatePrefix_ext {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) {t₁ t₂ : ℕ}
    {f₁ : Fin t₁ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₁ xStar₁ : Fin t₁ → EuclideanSpace ℝ (Fin n)}
    {f₂ : Fin t₂ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₂ xStar₂ : Fin t₂ → EuclideanSpace ℝ (Fin n)}
    (k : ℕ) (hk₁ : k ≤ t₁) (hk₂ : k ≤ t₂)
    (hf : ∀ i : ℕ, (hi : i < k) → f₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = f₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxPi : ∀ i : ℕ, (hi : i < k) →
      xPi₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xPi₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxStar : ∀ i : ℕ, (hi : i < k) →
      xStar₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xStar₂ ⟨i, lt_of_lt_of_le hi hk₂⟩) :
    coneStatePrefix hd ε hε s₀ f₁ xPi₁ xStar₁ k hk₁ =
      coneStatePrefix hd ε hε s₀ f₂ xPi₂ xStar₂ k hk₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [coneStatePrefix]
      rw [ih _ _ (fun i h ↦ hf i (by omega)) (fun i h ↦ hxPi i (by omega))
        (fun i h ↦ hxStar i (by omega)), hf k (by omega), hxPi k (by omega), hxStar k (by omega)]

theorem coneTrace_zero {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    coneTrace hd ε hε s₀ Xseq fseq xStarSeq 0 = s₀ := (rfl)

theorem coneTrace_succ {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    coneTrace hd ε hε s₀ Xseq fseq xStarSeq (t + 1) =
      pointedConeStep hd ε hε (coneTrace hd ε hε s₀ Xseq fseq xStarSeq t) (fseq t)
        (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t) (xStarSeq t) := by
  conv_lhs => dsimp only [coneTrace, coneStateOfHistory, coneStatePrefix]
  congr 1
  · exact coneStatePrefix_ext hd ε hε s₀ t (Nat.le_succ t) le_rfl
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  all_goals simp

theorem playAction_coneUpdatePolicy_mem {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ}
    (hX : IsBoundedCompact n (Xseq t)) (hf : IsUnitLipschitz (fseq t)) :
    playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t ∈
      forwardOptSet (pointedConeProxyCost hd (coneTrace hd ε hε s₀ Xseq fseq xStarSeq t)).1
        (Xseq t) (fseq t) := by
  rw [playAction_def]; dsimp only [coneUpdatePolicy]
  split_ifs with hopt
  · simpa [coneTrace] using Classical.choose_spec hopt
  · exact absurd (forwardOptSet_nonempty _ (by simpa using hX) (by simpa using hf)) hopt

/-- Minimum eigenvalue `λ_1(diag w)` of `Matrix.diagonal w`. -/
noncomputable def minDiagEig {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) : ℝ :=
  (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩
theorem minDiagEig_def {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) :
    minDiagEig hd w =
      (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
  (rfl)

/-- Maximum eigenvalue `λ_{max}(diag w)` of `Matrix.diagonal w`. -/
noncomputable def maxDiagEig {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) : ℝ :=
  (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩
theorem maxDiagEig_def {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) :
    maxDiagEig hd w =
      (Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩ := (rfl)

private lemma minDiagEig_le {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) (i : Fin (d - 1)) :
    minDiagEig hd w ≤ w i := by
  let _ : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have hne : (Pi.single i (1 : ℝ) : Fin (d - 1) → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h i
  have hq := (Matrix.isHermitian_diagonal w).eigenvaluesInc_zero_le_rayleighQuotient hne
  rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin (d - 1)))) =
    ⟨0, by rw [Fintype.card_fin]; omega⟩ from Fin.ext rfl] at hq
  simpa [minDiagEig, Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using hq

private lemma le_maxDiagEig {d : ℕ} (hd : 2 ≤ d) (w : Fin (d - 1) → ℝ) (i : Fin (d - 1)) :
    w i ≤ maxDiagEig hd w := by
  let _ : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have hne : (Pi.single i (1 : ℝ) : Fin (d - 1) → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h i
  have hq := (Matrix.isHermitian_diagonal w).rayleighQuotient_le_eigenvaluesInc_last hne
  rw [show (⟨Fintype.card (Fin (d - 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin (d - 1)))) =
    ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩ from Fin.ext (by simp)] at hq
  simpa [maxDiagEig, Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using hq

private lemma diagEig_const {d : ℕ} (hd : 2 ≤ d) (r : ℝ) {w : Fin (d - 1) → ℝ}
    (hw : w = fun _ ↦ r) : minDiagEig hd w = r ∧ maxDiagEig hd w = r := by
  subst hw
  exact ⟨(Matrix.isHermitian_diagonal (fun _ : Fin (d - 1) ↦ r)).eigenvaluesInc_diagonal
      monotone_const ⟨0, by rw [Fintype.card_fin]; omega⟩,
    (Matrix.isHermitian_diagonal (fun _ : Fin (d - 1) ↦ r)).eigenvaluesInc_diagonal
      monotone_const ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩⟩

private lemma maxDiagEig_eq_sup' {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ} (hw : ∀ i, 0 < w i) :
    maxDiagEig hd w = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w := by
  have htan : Real.sqrt (maxDiagEig hd w) =
      Real.sqrt (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w) :=
    Real.arctan_strictMono.injective
      ((prop_angle_and_eigenvalue_eigenvaluesInc hd hw (U := 1) (by simp)).symm.trans
        (prop_angle_and_eigenvalue hd hw (U := 1) (by simp)))
  have hsup_pos : 0 < Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w :=
    lt_of_lt_of_le (hw ⟨0, by omega⟩) (Finset.le_sup' w (Finset.mem_univ _))
  have hmax_pos := lt_of_lt_of_le (hw ⟨0, by omega⟩) (le_maxDiagEig hd w ⟨0, by omega⟩)
  have hsq := congrArg (· ^ 2) htan
  rwa [Real.sq_sqrt hmax_pos.le, Real.sq_sqrt hsup_pos.le] at hsq

private lemma norm_toLp_coneUpdateDir_le {d : ℕ} (hd : 2 ≤ d)
    {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1) :
    ‖WithLp.toLp 2 (Optimization.ellipsoidalConeUpdateDir U (castSuccIso hd δ))‖ ≤ 1 := by
  have hUUt : U * Uᵀ = 1 := by
    have hdet : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨U.det, by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hU⟩
    rw [← Matrix.inv_eq_left_inv hU]; exact Matrix.mul_nonsing_inv U hdet
  set y := Uᵀ *ᵥ (castSuccIso hd δ).ofLp
  have hy_norm : y ⬝ᵥ y = ‖δ‖ ^ 2 := by
    calc y ⬝ᵥ y = (castSuccIso hd δ).ofLp ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ (castSuccIso hd δ).ofLp)) := by
          dsimp only [y]; rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            dotProduct_comm]
      _ = (castSuccIso hd δ).ofLp ⬝ᵥ (castSuccIso hd δ).ofLp := by
          rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      _ = ‖δ‖ ^ 2 := by rw [← norm_toLp_sq_local]; exact congrArg (· ^ 2) (castSuccIso_norm hd δ)
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_toLp_sq_local,
    Optimization.ellipsoidalConeUpdateDir_def]
  have hy_split : y ⬝ᵥ y = (y 0) ^ 2 + Fin.tail y ⬝ᵥ Fin.tail y := by
    rw [dotProduct, Fin.sum_univ_succ]; simp only [sq]; rfl
  nlinarith [sq_nonneg (y 0), hy_norm, hy_split, show ‖δ‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg δ]]

private lemma quad_coneUpdateDir_le_maxDiagEig {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1) :
    Optimization.ellipsoidalConeUpdateDir U (castSuccIso hd δ) ⬝ᵥ
        (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U (castSuccIso hd δ)) ≤
      maxDiagEig hd w := by
  set u := Optimization.ellipsoidalConeUpdateDir U (castSuccIso hd δ)
  have hu := norm_toLp_coneUpdateDir_le hd hU hδ
  have hu_sq : u ⬝ᵥ u ≤ 1 := by
    rw [← norm_toLp_sq_local]; nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hmax_nn := (hw ⟨0, by omega⟩).le.trans (le_maxDiagEig hd w ⟨0, by omega⟩)
  by_cases hu0 : u = 0
  · simpa [hu0] using hmax_nn
  · let _ : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
    have hq := (Matrix.isHermitian_diagonal w).rayleighQuotient_le_eigenvaluesInc_last hu0
    rw [show (⟨Fintype.card (Fin (d - 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin (d - 1)))) =
      ⟨(d - 1) - 1, by rw [Fintype.card_fin]; omega⟩ from Fin.ext (by simp)] at hq
    exact (Matrix.rayleighQuotient_le_iff hu0 |>.1 hq).trans
      (mul_le_of_le_one_right hmax_nn hu_sq)

private lemma pointedConeStepDir_eig_invariant {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s : PointedConeState d) (δ : EuclideanSpace ℝ (Fin d)) (hδ : ‖δ‖ ≤ 1)
    (hmin : (ε / (10 * (d : ℝ))) ^ 2 ≤ minDiagEig hd s.weights) :
    (ε / (10 * (d : ℝ))) ^ 2 ≤ minDiagEig hd (pointedConeStepDir hd ε hε s δ).weights := by
  dsimp only [pointedConeStepDir]; split_ifs with hq
  · have hu := norm_toLp_coneUpdateDir_le hd s.basis_orth hδ
    have hlow : coneUpdateWeights hd s.weights s.basis δ ⟨0, by omega⟩ =
        minDiagEig hd (coneUpdateWeights hd s.weights s.basis δ) :=
      (Matrix.IsHermitian.eigenvaluesInc_diagonal
        (Optimization.ellipsoidalConeUpdateWeights_mono (d - 1) s.weights s.basis
          (castSuccIso hd δ) 0)
        (Matrix.isHermitian_diagonal (coneUpdateWeights hd s.weights s.basis δ))
        ⟨0, by rw [Fintype.card_fin]; omega⟩).symm
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [Nat.cast_ofNat, ← hlow]
      exact Optimization.ellipsoidalConeUpdateWeights_one_ge s.weights_pos s.basis
        (castSuccIso (by decide) δ) (η := 0) hu hq le_rfl
    · have hm2 : 2 ≤ d - 1 := by omega
      have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hdm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      by_cases hsmall : minDiagEig hd s.weights ≤ (ε / (10 * ((d - 1 : ℕ) : ℝ))) ^ 2
      · exact hmin.trans ((Optimization.ellipsoidalConeUpdateWeights_zero_ge_of_small hm2
          s.weights_pos s.basis (castSuccIso hd δ) (η := 0) hε hu hq le_rfl
          (div_nonneg (Real.sqrt_nonneg _) (by positivity)) hsmall).trans_eq hlow)
      · have hbig := lt_of_not_ge hsmall
        have hq_pos := lt_trans (sq_pos_of_pos hε) hq
        have hmul := (Optimization.ellipsoidalConeUpdateWeights_zero_ge_mul (by omega : 1 ≤ d - 1)
          s.weights_pos s.basis (castSuccIso hd δ) (η := 0) le_rfl hq_pos
          (div_pos (Real.sqrt_pos.2 hq_pos) hdm_pos)).trans_eq hlow
        have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have htel : (((d - 1 : ℕ) : ℝ) / (((d - 1 : ℕ) : ℝ) + 1)) ^ 2 *
            (ε / (10 * ((d - 1 : ℕ) : ℝ))) ^ 2 = (ε / (10 * (d : ℝ))) ^ 2 := by
          rw [hdm, show (d : ℝ) - 1 + 1 = (d : ℝ) by ring]
          field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]
        calc (ε / (10 * (d : ℝ))) ^ 2
            = (((d - 1 : ℕ) : ℝ) / (((d - 1 : ℕ) : ℝ) + 1)) ^ 2 *
                (ε / (10 * ((d - 1 : ℕ) : ℝ))) ^ 2 := htel.symm
          _ ≤ (((d - 1 : ℕ) : ℝ) / (((d - 1 : ℕ) : ℝ) + 1)) ^ 2 * minDiagEig hd s.weights :=
              mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
          _ ≤ minDiagEig hd (coneUpdateWeights hd s.weights s.basis δ) := hmul
  · exact hmin

private lemma prod_ge_maxDiagEig_mul_min_pow {d : ℕ} (hd : 2 ≤ d) {w : Fin (d - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 ≤ c) (hmin : c ≤ minDiagEig hd w) :
    maxDiagEig hd w * c ^ (d - 2) ≤ ∏ i : Fin (d - 1), w i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w
  have hi₀_eq : w i₀ = maxDiagEig hd w := hi₀.symm.trans (maxDiagEig_eq_sup' hd hw).symm
  have hcard : (Finset.univ.erase i₀ : Finset (Fin (d - 1))).card = d - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  have hrest : c ^ (d - 2) ≤ ∏ j ∈ Finset.univ.erase i₀, w j := by
    calc c ^ (d - 2) = ∏ _j ∈ Finset.univ.erase i₀, c := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase i₀, w j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hc) fun j _ ↦ hmin.trans (minDiagEig_le hd w j)
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i₀), hi₀_eq]
  exact mul_le_mul_of_nonneg_left hrest ((hw i₀).le.trans_eq hi₀_eq)

private lemma coneTrace_noop_of_weights_le {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) {r₀ : ℝ} (hw_eq : s₀.weights = fun _ ↦ r₀) (hr₀ : r₀ ≤ ε ^ 2)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    coneTrace hd ε hε s₀ Xseq fseq xStarSeq t = s₀ := by
  have hmax_r₀ : maxDiagEig hd s₀.weights = r₀ := (diagEig_const hd r₀ hw_eq).2
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [coneTrace_succ, ih, pointedConeStep, pointedConeStepDir]
      have hq_le : _ ≤ ε ^ 2 := (quad_coneUpdateDir_le_maxDiagEig hd s₀.weights_pos s₀.basis_orth
        (norm_effectiveDiff_le_one (fseq t)
          (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t)
          (xStarSeq t))).trans (by linarith)
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hq_le)]

/-- **Repaired Lemma 5 (`\label{lemma:stopping_rule}`, isotropic zero-update branch)**:
(a) if `(ε / (10 * (d - 1)))^2 < λ_min(W₁)`, then `λ_min(W_t) ≥ (ε / (10 * d))^2` and
`λ_max(W_t) ≤ (10 * d / ε)^{2(d - 2)} (λ_max(W₁))^{d - 1} exp(-k / (d - 1))`;
(b) if `W₁ = r₀ I_{d-1}` (isotropic, repaired relative to `OPL_Section_4.tex:208`; see
`README.md#formalization-notes` Item 3 and `not_lemma_stopping_rule_nonisotropic`) with
`r₀ ≤ (ε / (10 * (d - 1)))^2`, then `I_T^π = 0` and every period has regret `≤ ε`. -/
theorem lemma_stopping_rule {n d T : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (hs₀_up : s₀.updates = 0) :
    ((ε / (10 * ((d : ℝ) - 1))) ^ 2 < minDiagEig hd s₀.weights →
      ∀ (δseq : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t, ‖δseq t‖ ≤ 1) → ∀ t,
        let st := coneStepSeq hd ε hε s₀ δseq t
        (ε / (10 * (d : ℝ))) ^ 2 ≤ minDiagEig hd st.weights ∧
          maxDiagEig hd st.weights ≤
            (10 * (d : ℝ) / ε) ^ (2 * (d - 2)) * (maxDiagEig hd s₀.weights) ^ (d - 1) *
              Real.exp (-(st.updates : ℝ) / ((d : ℝ) - 1))) ∧
    (∀ (r₀ : ℝ), s₀.weights = (fun _ ↦ r₀) → r₀ ≤ (ε / (10 * ((d : ℝ) - 1))) ^ 2 →
      ∀ {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
        {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
        {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
        {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)},
        cStar ∈ C₀ →
        (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀ ⊆
          ellipsoidalConeD hd (Matrix.diagonal s₀.weights) s₀.basis →
        (∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
          xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) →
        (coneTrace hd ε hε s₀ Xseq fseq xStarSeq T).updates = 0 ∧
          ∀ t < T, ⟪fseq t (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t) -
            fseq t (xStarSeq t), cStar.1⟫_ℝ ≤ ε) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine ⟨fun hs₀_min δseq hδ t ↦ ?_, fun r₀ hw_eq hr₀ C₀ cStar Xseq fseq xStarSeq hcStar hsub₀
      hvalid ↦ ?_⟩
  · let st := coneStepSeq hd ε hε s₀ δseq
    have hinv_min0 : (ε / (10 * (d : ℝ))) ^ 2 ≤ minDiagEig hd s₀.weights :=
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hε.le (by positivity)
        (by linarith)) 2).trans hs₀_min.le
    have hprod0 : ∏ i : Fin (d - 1), s₀.weights i ≤
        Real.exp (-(s₀.updates : ℝ) / ((d : ℝ) - 1)) * (maxDiagEig hd s₀.weights) ^ (d - 1) := by
      rw [hs₀_up, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
      calc ∏ i : Fin (d - 1), s₀.weights i
          ≤ ∏ _i : Fin (d - 1), maxDiagEig hd s₀.weights := Finset.prod_le_prod₀
            (fun i _ ↦ (s₀.weights_pos i).le) fun i _ ↦ le_maxDiagEig hd s₀.weights i
        _ = (maxDiagEig hd s₀.weights) ^ (d - 1) := by simp
    have hinv : ∀ k : ℕ, (ε / (10 * (d : ℝ))) ^ 2 ≤ minDiagEig hd (st k).weights ∧
        ∏ i : Fin (d - 1), (st k).weights i ≤
          Real.exp (-((st k).updates : ℝ) / ((d : ℝ) - 1)) *
            (maxDiagEig hd s₀.weights) ^ (d - 1) := by
      intro k; induction k with
      | zero => exact ⟨hinv_min0, hprod0⟩
      | succ k ih =>
          refine ⟨pointedConeStepDir_eig_invariant hd ε hε (st k) (δseq k) (hδ k) ih.1, ?_⟩
          change ∏ i : Fin (d - 1), (pointedConeStepDir hd ε hε (st k) (δseq k)).weights i ≤
            Real.exp (-((pointedConeStepDir hd ε hε (st k) (δseq k)).updates : ℝ) /
              ((d : ℝ) - 1)) * (maxDiagEig hd s₀.weights) ^ (d - 1)
          dsimp only [pointedConeStepDir]; split_ifs with hq
          · have hstep := Optimization.prod_ellipsoidalConeUpdateWeights_center_le
              (by omega : 1 ≤ d - 1) (st k).weights_pos (st k).basis (castSuccIso hd (δseq k))
              (lt_trans (sq_pos_of_pos hε) hq)
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hstep
            have hexp : Real.exp (-(((st k).updates + 1 : ℕ) : ℝ) / ((d : ℝ) - 1)) =
                Real.exp (-(1 : ℝ) / ((d : ℝ) - 1)) *
                  Real.exp (-((st k).updates : ℝ) / ((d : ℝ) - 1)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp, mul_assoc]
            exact hstep.trans (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le)
          · exact ih.2
    obtain ⟨hmin_t, hprod_t⟩ := hinv t
    refine ⟨hmin_t, ?_⟩
    have hdiv : maxDiagEig hd (st t).weights ≤
        (Real.exp (-((st t).updates : ℝ) / ((d : ℝ) - 1)) * (maxDiagEig hd s₀.weights) ^ (d - 1)) /
          ((ε / (10 * (d : ℝ))) ^ 2) ^ (d - 2) :=
      (le_div_iff₀ (by positivity)).2 ((prod_ge_maxDiagEig_mul_min_pow hd (st t).weights_pos
        (by positivity) hmin_t).trans hprod_t)
    have hinv_eq : (((ε / (10 * (d : ℝ))) ^ 2) ^ (d - 2))⁻¹ =
        (10 * (d : ℝ) / ε) ^ (2 * (d - 2)) := by
      rw [← pow_mul, mul_comm 2 (d - 2), ← inv_pow, inv_div]
    refine hdiv.trans_eq ?_; rw [div_eq_mul_inv, hinv_eq]; ring
  · have hr₀_le : r₀ ≤ ε ^ 2 := hr₀.trans (pow_le_pow_left₀ (by positivity)
      (div_le_self hε.le (by linarith)) 2)
    have hconst := coneTrace_noop_of_weights_le hd ε hε s₀ hw_eq hr₀_le Xseq fseq xStarSeq
    refine ⟨by rw [hconst T, hs₀_up], fun t ht ↦ ?_⟩
    obtain ⟨hXt, hft, hxStar⟩ := hvalid t ht
    have hxPi := playAction_coneUpdatePolicy_mem hd ε hε s₀ Xseq fseq xStarSeq hXt hft
    rw [hconst t] at hxPi
    have hmax_r₀ : maxDiagEig hd s₀.weights = r₀ := (diagEig_const hd r₀ hw_eq).2
    have hq_le : _ ≤ ε ^ 2 := (quad_coneUpdateDir_le_maxDiagEig hd s₀.weights_pos s₀.basis_orth
      (norm_effectiveDiff_le_one (fseq t)
        (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq t)
        (xStarSeq t))).trans (by linarith)
    exact lemma_epsilon hd s₀.weights_pos s₀.basis_orth _ Xseq fseq xStarSeq t
      (mem_onlineKnowledgeSet_true _ hcStar fun s hs ↦ (hvalid s (hs.trans ht)).2.2)
      ((Set.image_mono (onlineKnowledgeSet_subset C₀ _)).trans hsub₀) hXt hft hxPi hxStar hε.le
      hq_le

end StoppingRule

/-! ### 5. Algorithm 2 (`EllipsoidalCones`) and Theorem 3 -/

section PointedAlgorithm

private lemma step_eps_pos_pointed (d T : ℕ) (hd : 2 ≤ d) : 0 < (d : ℝ) / max (T : ℝ) 1 :=
  div_pos (Nat.cast_pos.2 (by omega)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

/-- Initial ellipsoidal-cone state for `EllipsoidalCones`, placing `U₁.col 0` at the
circumcenter of `C₀` and using isotropic weight `r₀ = max ((Real.tan α) ^ 2) (ε ^ 2)`. -/
noncomputable def initPointedConeState {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : PointedConeState d :=
  let α := uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d - 1) + 1))) 1 :=
    @dite _ C₀.Nonempty (Classical.propDecidable _)
      (fun hC₀ ↦ (castSuccIso hd).unitSphereEquiv
        (circumcenterSelect (by omega : 1 ≤ d) (hC₀.image Subtype.val)))
      (fun _ ↦ ⟨EuclideanSpace.single 0 (1 : ℝ),
        mem_sphere_zero_iff_norm.2 ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0)⟩)
  { weights := fun _ ↦ max ((Real.tan α) ^ 2) (ε ^ 2)
    weights_pos := fun _ ↦ lt_of_lt_of_le (sq_pos_of_pos hε) (le_max_right _ _)
    basis := householderBasisOfUnit u₀
    basis_orth := householderBasisOfUnit_orthogonal u₀
    updates := 0 }
@[simp] theorem initPointedConeState_updates {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (initPointedConeState hd ε hε C₀).updates = 0 := (rfl)
theorem initPointedConeState_weights {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (initPointedConeState hd ε hε C₀).weights =
      fun _ ↦ max ((Real.tan
        (uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀))) ^ 2)
        (ε ^ 2) := (rfl)

/-- `EllipsoidalCones` online policy parameterized by horizon `T` and initial set `C₀`. -/
noncomputable def ellipsoidalConesPolicy (n d : ℕ) (hd : 2 ≤ d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : OnlinePolicy n d :=
  coneUpdatePolicy n d hd ((d : ℝ) / max (T : ℝ) 1) (step_eps_pos_pointed d T hd)
    (initPointedConeState hd ((d : ℝ) / max (T : ℝ) 1) (step_eps_pos_pointed d T hd) C₀)
theorem ellipsoidalConesPolicy_def (n d : ℕ) (hd : 2 ≤ d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hε : 0 < (d : ℝ) / max (T : ℝ) 1) :
    ellipsoidalConesPolicy n d hd T C₀ =
      coneUpdatePolicy n d hd ((d : ℝ) / max (T : ℝ) 1) hε
        (initPointedConeState hd ((d : ℝ) / max (T : ℝ) 1) hε C₀) := (rfl)

/-- `ellipsoidalConesPolicy` is unconditionally a feasible online policy. -/
theorem isFeasibleOnlinePolicy_ellipsoidalConesPolicy (n d : ℕ) (hd : 2 ≤ d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsFeasibleOnlinePolicy (ellipsoidalConesPolicy n d hd T C₀) :=
  isFeasibleOnlinePolicy_coneUpdatePolicy n d hd _ _ _

/-- State trace of `ellipsoidalConesPolicy n d hd T C₀` at period `t`. -/
noncomputable def pointedConeTrace {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : PointedConeState d :=
  coneTrace hd ((d : ℝ) / max (T : ℝ) 1) (step_eps_pos_pointed d T hd)
    (initPointedConeState hd ((d : ℝ) / max (T : ℝ) 1) (step_eps_pos_pointed d T hd) C₀)
    Xseq fseq xStarSeq t
theorem pointedConeTrace_def {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hε : 0 < (d : ℝ) / max (T : ℝ) 1) :
    pointedConeTrace hd T C₀ Xseq fseq xStarSeq t =
      coneTrace hd ((d : ℝ) / max (T : ℝ) 1) hε
        (initPointedConeState hd ((d : ℝ) / max (T : ℝ) 1) hε C₀) Xseq fseq xStarSeq t := (rfl)

private lemma initPointedConeState_containment {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hC₀ : C₀.Nonempty)
    (hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) < Real.pi / 2) :
    (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀ ⊆
      ellipsoidalConeD hd (Matrix.diagonal (initPointedConeState hd ε hε C₀).weights)
        (initPointedConeState hd ε hε C₀).basis := by
  set α := uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)
  set s₀ := initPointedConeState hd ε hε C₀
  set u₀ := (castSuccIso hd).unitSphereEquiv
    (circumcenterSelect (by omega : 1 ≤ d) (hC₀.image Subtype.val))
  have hs₀_b : s₀.basis = householderBasisOfUnit u₀ := by
    dsimp only [s₀, initPointedConeState]; split_ifs; rfl
  have htan_nn : 0 ≤ Real.tan α :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (uncertaintyAngle_nonneg _) hα.le
  have hα_le : α ≤ Real.arctan (Real.sqrt (max ((Real.tan α) ^ 2) (ε ^ 2))) := by
    have hneg : -(Real.pi / 2) < α := by
      linarith [Real.pi_pos, uncertaintyAngle_nonneg
        ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)]
    conv_lhs => rw [← Real.arctan_tan hneg hα]
    exact Real.arctan_mono ((Real.sqrt_sq htan_nn).symm.le.trans
      (Real.sqrt_le_sqrt (le_max_left _ _)))
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_ellipsoidalConeD_cone_iff hd, show s₀.weights = fun _ ↦ max ((Real.tan α) ^ 2) (ε ^ 2)
    from rfl, hs₀_b]
  refine Optimization.mem_ellipsoidalCone_diagonal_const_of_angle_le
    (lt_of_lt_of_le (sq_pos_of_pos hε) (le_max_right _ _)) (householderBasisOfUnit_orthogonal u₀)
    (by rw [castSuccIso_norm, norm_eq_of_mem_sphere c]) ?_
  rw [householderBasisOfUnit_col_zero u₀, show u₀.1 = castSuccIso hd (circumcenterSelect
    (by omega : 1 ≤ d) (hC₀.image Subtype.val)).1 from LinearIsometryEquiv.coe_unitSphereEquiv_apply
    _ _, show InnerProductGeometry.sphericalRayAngle (castSuccIso hd c.1)
      (castSuccIso hd (circumcenterSelect (by omega : 1 ≤ d) (hC₀.image Subtype.val)).1) =
    InnerProductGeometry.sphericalRayAngle c.1
      (circumcenterSelect (by omega : 1 ≤ d) (hC₀.image Subtype.val)).1 from
    InnerProductGeometry.sphericalRayAngle_linearIsometry (castSuccIso hd).toLinearIsometry _ _]
  have hcap := InnerProductGeometry.le_sphericalCapRadius_of_mem
    (Set.mem_image_of_mem Subtype.val hc) (circumcenterSelect (by omega : 1 ≤ d)
      (hC₀.image Subtype.val))
  rw [InnerProductGeometry.isSphericalCircumcenter_iff.1 (isCircumcenter_iff.1
    (circumcenterSelect_spec (by omega : 1 ≤ d) (hC₀.image Subtype.val))),
    ← uncertaintyAngle_def] at hcap
  exact hcap.trans hα_le

private lemma coneTrace_regret_le {n d T : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (hs₀_up : s₀.updates = 0)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hcStar : cStar ∈ C₀)
    (hsub₀ : (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀ ⊆
      ellipsoidalConeD hd (Matrix.diagonal s₀.weights) s₀.basis)
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) :
    onlineRegret (coneUpdatePolicy n d hd ε hε s₀) T cStar Xseq fseq xStarSeq ≤
      ((coneTrace hd ε hε s₀ Xseq fseq xStarSeq T).updates : ℝ) + (T : ℝ) * ε := by
  let π := coneUpdatePolicy n d hd ε hε s₀
  let tr := coneTrace hd ε hε s₀ Xseq fseq xStarSeq
  have hboth : ∀ m ≤ T,
      ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq m) ⊆
        ellipsoidalConeD hd (Matrix.diagonal (tr m).weights) (tr m).basis) ∧
      ∑ t ∈ Finset.range m,
        ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ ≤
        ((tr m).updates : ℝ) + (m : ℝ) * ε := by
    intro m hm; induction m with
    | zero =>
        refine ⟨?_, ?_⟩
        · dsimp only [tr]; rw [onlineKnowledgeSet_zero C₀]; exact hsub₀
        · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
          dsimp only [tr]; change (0 : ℝ) ≤ (s₀.updates : ℝ); rw [hs₀_up]; norm_num
    | succ m ih =>
        obtain ⟨ih_sub, ih_sum⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨hXm, hfm, hxStar⟩ := hvalid m hm
        have hxPi := playAction_coneUpdatePolicy_mem hd ε hε s₀ Xseq fseq xStarSeq hXm hfm
        have hcStar_m : cStar ∈ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq m) :=
          mem_onlineKnowledgeSet_true π hcStar fun s hs ↦ (hvalid s (hs.trans hm)).2.2
        have hsucc : tr (m + 1) = pointedConeStep hd ε hε (tr m) (fseq m)
            (playAction π Xseq fseq xStarSeq m) (xStarSeq m) := coneTrace_succ ..
        rw [Finset.sum_range_succ, hsucc, pointedConeStep, pointedConeStepDir]
        dsimp only; split_ifs with hq
        · have hlem := lemma_ellipsoidal_cone_update hd (tr m).weights_pos (tr m).basis_orth C₀ π
            Xseq fseq xStarSeq m ih_sub (mem_forwardOptSet_iff.1 hxPi).1
            (mem_forwardOptSet_iff.1 hxStar).1 hxPi (lt_trans (sq_pos_of_pos hε) hq)
          have hle1 : ⟪fseq m (playAction π Xseq fseq xStarSeq m) - fseq m (xStarSeq m),
              cStar.1⟫_ℝ ≤ 1 := by
            have h1 := regret_le_inner_effectiveDiff hXm hfm (mem_forwardOptSet_iff.1 hxPi).1 hxStar
            have hcs := real_inner_le_norm (effectiveDiff (fseq m)
              (playAction π Xseq fseq xStarSeq m) (xStarSeq m)) cStar.1
            nlinarith [norm_effectiveDiff_le_one (fseq m) (playAction π Xseq fseq xStarSeq m)
              (xStarSeq m), norm_eq_of_mem_sphere cStar]
          refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact hlem.2.2.1 (hlem.2.1 ⟨c, hlem.1 hc, rfl⟩), ?_⟩
          push_cast; linarith [hε.le]
        · have hreg_eps := lemma_epsilon hd (tr m).weights_pos (tr m).basis_orth π Xseq fseq
            xStarSeq m hcStar_m ih_sub hXm hfm hxPi hxStar hε.le (not_lt.1 hq)
          refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact ih_sub ⟨c, onlineKnowledgeSet_antitone (π := π)
            (Xseq := Xseq) (fseq := fseq) (xStarSeq := xStarSeq) C₀ (Nat.le_succ m) hc, rfl⟩,
            ?_⟩
          push_cast; linarith
  rw [onlineRegret_def]; exact (hboth T le_rfl).2

private lemma exists_last_update_step {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (hs₀_up : s₀.updates = 0)
    (δseq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ T : ℕ, 1 ≤ (coneStepSeq hd ε hε s₀ δseq T).updates →
      ∃ t₀ < T, (coneStepSeq hd ε hε s₀ δseq t₀).updates =
          (coneStepSeq hd ε hε s₀ δseq T).updates - 1 ∧
        ε ^ 2 < Optimization.ellipsoidalConeUpdateDir (coneStepSeq hd ε hε s₀ δseq t₀).basis
            (castSuccIso hd (δseq t₀)) ⬝ᵥ
          (Matrix.diagonal (coneStepSeq hd ε hε s₀ δseq t₀).weights *ᵥ
            Optimization.ellipsoidalConeUpdateDir (coneStepSeq hd ε hε s₀ δseq t₀).basis
              (castSuccIso hd (δseq t₀))) := by
  intro T; induction T with
  | zero => intro h1; simp [coneStepSeq, hs₀_up] at h1
  | succ T ih =>
      intro h1; set st := coneStepSeq hd ε hε s₀ δseq
      by_cases hq : ε ^ 2 < Optimization.ellipsoidalConeUpdateDir (st T).basis
          (castSuccIso hd (δseq T)) ⬝ᵥ (Matrix.diagonal (st T).weights *ᵥ
            Optimization.ellipsoidalConeUpdateDir (st T).basis (castSuccIso hd (δseq T)))
      · refine ⟨T, Nat.lt_succ_self T, ?_, hq⟩
        have hup : (st (T + 1)).updates = (st T).updates + 1 := by
          change (pointedConeStepDir hd ε hε (st T) (δseq T)).updates = (st T).updates + 1
          dsimp only [pointedConeStepDir]; split_ifs with hq'
          · rfl
          · exact absurd hq hq'
        omega
      · have hsame : (st (T + 1)).updates = (st T).updates := by
          change (pointedConeStepDir hd ε hε (st T) (δseq T)).updates = (st T).updates
          dsimp only [pointedConeStepDir]; split_ifs with hq'
          · exact absurd hq' hq
          · rfl
        rw [hsame] at h1 ⊢; obtain ⟨t₀, ht₀, hup, hqt₀⟩ := ih h1
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hup, hqt₀⟩

private lemma ellipsoidalCones_updates_le_of_gt {n d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hα_lt : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) < Real.pi / 2)
    (hα_gt : Real.arctan ((d : ℝ) / (T : ℝ)) <
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀))
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ((pointedConeTrace hd T C₀ Xseq fseq xStarSeq T).updates : ℝ) ≤
      2 * ((d : ℝ) - 1) ^ 2 * Real.log (10 * (T : ℝ) *
        Real.tan (uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀))) := by
  set α := uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  set ε : ℝ := (d : ℝ) / max (T : ℝ) 1
  have hε_eq : ε = (d : ℝ) / (T : ℝ) := by simp [ε, max_eq_left hT1]
  have hε : 0 < ε := step_eps_pos_pointed d T hd
  have hα_pos : 0 < α := lt_trans (Real.arctan_pos.2 (div_pos (by positivity) hT_pos)) hα_gt
  have htan_gt : ε < Real.tan α := by
    rw [hε_eq, ← Real.tan_arctan ((d : ℝ) / (T : ℝ))]
    exact Real.strictMonoOn_tan ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      ⟨by linarith [Real.pi_pos, hα_pos], hα_lt⟩ hα_gt
  have htan_pos : 0 < Real.tan α := hε.trans htan_gt
  set s₀ := initPointedConeState hd ε hε C₀
  have hs₀_w : s₀.weights = fun _ ↦ (Real.tan α) ^ 2 := by
    dsimp only [s₀, initPointedConeState]; rw [max_eq_left (pow_le_pow_left₀ hε.le htan_gt.le 2)]
  have hmax_s₀ : maxDiagEig hd s₀.weights = (Real.tan α) ^ 2 := (diagEig_const hd _ hs₀_w).2
  have hs₀_min : (ε / (10 * ((d : ℝ) - 1))) ^ 2 < minDiagEig hd s₀.weights := by
    rw [(diagEig_const hd _ hs₀_w).1]
    exact pow_lt_pow_left₀ ((div_le_self hε.le (by linarith)).trans_lt htan_gt)
      (div_nonneg hε.le (by linarith)) (by decide)
  let δseq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    effectiveDiff (fseq t) (playAction (ellipsoidalConesPolicy n d hd T C₀) Xseq fseq xStarSeq t)
      (xStarSeq t)
  have htr_eq : ∀ t, pointedConeTrace hd T C₀ Xseq fseq xStarSeq t =
      coneStepSeq hd ε hε s₀ δseq t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => dsimp only [pointedConeTrace] at ih ⊢; rw [coneTrace_succ, ih]; rfl
  set k := (pointedConeTrace hd T C₀ Xseq fseq xStarSeq T).updates
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, Nat.cast_zero]
    have : (d : ℝ) < Real.tan α * (T : ℝ) := by rwa [hε_eq, div_lt_iff₀ hT_pos] at htan_gt
    exact mul_nonneg (by positivity) (Real.log_pos (by nlinarith)).le
  · obtain ⟨t₀, _, hup_t₀, hq_t₀⟩ :=
      exists_last_update_step hd ε hε s₀ rfl δseq T (by rwa [← htr_eq T])
    have hlt_bound := (hq_t₀.trans_le (quad_coneUpdateDir_le_maxDiagEig hd
      (coneStepSeq hd ε hε s₀ δseq t₀).weights_pos (coneStepSeq hd ε hε s₀ δseq t₀).basis_orth
      (norm_effectiveDiff_le_one _ _ _))).trans_le
      (((lemma_stopping_rule (n := n) (T := T) hd ε hε s₀ rfl).1 hs₀_min δseq
        (fun t ↦ norm_effectiveDiff_le_one _ _ _) t₀).2)
    rw [hmax_s₀, hup_t₀, ← htr_eq T, show 10 * (d : ℝ) / ε = 10 * (T : ℝ) by
      rw [hε_eq]; field_simp [show (d : ℝ) ≠ 0 by linarith],
      show Real.exp (-((k - 1 : ℕ) : ℝ) / ((d : ℝ) - 1)) =
        (Real.exp (((k : ℝ) - 1) / ((d : ℝ) - 1)))⁻¹ by
          rw [← Real.exp_neg, Nat.cast_sub hk_pos, Nat.cast_one]; ring_nf] at hlt_bound
    have hpow_eq : (10 * (T : ℝ)) ^ (2 * (d - 2)) * ((Real.tan α) ^ 2) ^ (d - 1) / ε ^ 2 =
        (10 * (T : ℝ) * Real.tan α) ^ (2 * (d - 1)) / (10 * (d : ℝ)) ^ 2 := by
      have h2d : 2 * (d - 2) + 2 = 2 * (d - 1) := by omega
      have hTp : (T : ℝ) ^ (2 * (d - 2)) * (T : ℝ) ^ 2 = (T : ℝ) ^ (2 * (d - 1)) := by
        rw [← pow_add, h2d]
      have h10p : (10 : ℝ) ^ (2 * (d - 2)) * (10 : ℝ) ^ 2 = (10 : ℝ) ^ (2 * (d - 1)) := by
        rw [← pow_add, h2d]
      rw [hε_eq, ← pow_mul, mul_pow, mul_pow, mul_pow, ← hTp, ← h10p]
      field_simp [hT_pos.ne', show (d : ℝ) ≠ 0 by linarith]
    have hexp_lt : Real.exp (((k : ℝ) - 1) / ((d : ℝ) - 1)) <
        (10 * (T : ℝ) * Real.tan α) ^ (2 * (d - 1)) / (10 * (d : ℝ)) ^ 2 := by
      rw [← hpow_eq, lt_div_iff₀ (sq_pos_of_pos hε)]
      have h1 := mul_lt_mul_of_pos_right hlt_bound (Real.exp_pos (((k : ℝ) - 1) / ((d : ℝ) - 1)))
      rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h1; rwa [mul_comm]
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at hlog_lt
    have hmul_dm := (div_lt_iff₀ (show (0 : ℝ) < (d : ℝ) - 1 by linarith)).1 hlog_lt
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at hmul_dm
    have hslack : 1 < 2 * ((d : ℝ) - 1) * Real.log (10 * (d : ℝ)) := by
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
      have hexp : Real.exp 1 ≤ 4 := by
        have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlog : 1 < Real.log (10 * (d : ℝ)) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith)
      nlinarith
    nlinarith

/-- Regret bound for `ellipsoidalConesPolicy` in the pointed case. -/
theorem theorem_regret (n d T : ℕ) (_hn : 1 ≤ n) (hd : 2 ≤ d) (hT : 1 ≤ T)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hC₀ : C₀.Nonempty)
    (hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) < Real.pi / 2) :
    let α := uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)
    (Real.arctan ((d : ℝ) / (T : ℝ)) < α →
      onlineWorstCaseRegret (ellipsoidalConesPolicy n d hd T C₀) T C₀ ≤
        2 * ((d : ℝ) - 1) ^ 2 * Real.log (10 * (T : ℝ) * Real.tan α) + (d : ℝ)) ∧
    (α ≤ Real.arctan ((d : ℝ) / (T : ℝ)) →
      onlineWorstCaseRegret (ellipsoidalConesPolicy n d hd T C₀) T C₀ ≤ (d : ℝ)) := by
  intro α
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  set ε : ℝ := (d : ℝ) / max (T : ℝ) 1
  have hε_eq : ε = (d : ℝ) / (T : ℝ) := by simp [ε, max_eq_left hT1]
  have hε : 0 < ε := step_eps_pos_pointed d T hd
  have hTeps : (T : ℝ) * ε = (d : ℝ) := by rw [hε_eq]; field_simp [hT_pos.ne']
  set s₀ := initPointedConeState hd ε hε C₀
  have hsub₀ := initPointedConeState_containment hd ε hε hC₀ hα
  refine ⟨fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · have hα_pos : 0 < α := lt_trans (Real.arctan_pos.2 (div_pos (by positivity) hT_pos)) hgt
    have htan_gt : ε < Real.tan α := by
      rw [hε_eq, ← Real.tan_arctan ((d : ℝ) / (T : ℝ))]
      exact Real.strictMonoOn_tan ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        ⟨by linarith [Real.pi_pos, hα_pos], hα⟩ hgt
    have hlog_pos : 0 < Real.log (10 * (T : ℝ) * Real.tan α) := by
      have h1 : (d : ℝ) < Real.tan α * (T : ℝ) := by rwa [hε_eq, div_lt_iff₀ hT_pos] at htan_gt
      exact Real.log_pos (by nlinarith)
    rw [onlineWorstCaseRegret_def]; refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨cStar, hcStar, Xseq, fseq, xStarSeq, hvalid, rfl⟩
    have hreg := coneTrace_regret_le hd ε hε s₀ rfl hcStar hsub₀ hvalid
    have hup := ellipsoidalCones_updates_le_of_gt (n := n) hd hT hα hgt Xseq fseq xStarSeq
    change onlineRegret (ellipsoidalConesPolicy n d hd T C₀) T cStar Xseq fseq xStarSeq ≤
      ((pointedConeTrace hd T C₀ Xseq fseq xStarSeq T).updates : ℝ) + (T : ℝ) * ε at hreg
    linarith
  · have hα_neg : -(Real.pi / 2) < α := by
      linarith [Real.pi_pos, uncertaintyAngle_nonneg
        ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)]
    have htan_le : Real.tan α ≤ ε := by
      rw [hε_eq, ← Real.tan_arctan ((d : ℝ) / (T : ℝ))]
      exact Real.strictMonoOn_tan.monotoneOn ⟨hα_neg, hα⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hle
    have htan_nn : 0 ≤ Real.tan α :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (uncertaintyAngle_nonneg _) hα.le
    have hw_eq : s₀.weights = fun _ ↦ ε ^ 2 := by
      dsimp only [s₀, initPointedConeState]; rw [max_eq_right (pow_le_pow_left₀ htan_nn htan_le 2)]
    rw [onlineWorstCaseRegret_def]; refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨cStar, hcStar, Xseq, fseq, xStarSeq, hvalid, rfl⟩
    have hreg := coneTrace_regret_le hd ε hε s₀ rfl hcStar hsub₀ hvalid
    rw [coneTrace_noop_of_weights_le hd ε hε s₀ hw_eq le_rfl Xseq fseq xStarSeq T] at hreg
    change onlineRegret (ellipsoidalConesPolicy n d hd T C₀) T cStar Xseq fseq xStarSeq ≤
      (s₀.updates : ℝ) + (T : ℝ) * ε at hreg
    have hs₀_up : (s₀.updates : ℝ) = 0 := by simp [s₀, initPointedConeState]
    linarith

end PointedAlgorithm

/-! ### 6. Polynomial-Time Complexity and Joint Non-Vacuity Witness -/

section ComplexityAndWitness

private lemma coneTrace_updates_le_self {n d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (s₀ : PointedConeState d) (hs₀ : s₀.updates = 0)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (coneTrace hd ε hε s₀ Xseq fseq xStarSeq t).updates ≤ t := by
  induction t with
  | zero => change s₀.updates ≤ 0; rw [hs₀]
  | succ t ih =>
      rw [coneTrace_succ, pointedConeStep, pointedConeStepDir]
      split_ifs
      · exact Nat.succ_le_succ ih
      · exact ih.trans (Nat.le_succ t)

/-- Structural step and update complexity of `ellipsoidalConesPolicy`:
every round evaluates one `forwardOptSet` oracle query at the fixed `d`-dimensional proxy
`pointedConeProxyCost` (`(d - 1)` diagonal weights and `d × d` basis), leaves the state
strictly unchanged on low-regret rounds (`q ≤ ε^2`) with zero spectral lifts, performs at most
one `(d × d)` spectral lift on cone-update rounds (`(tr T).updates ≤ T`), and (for `1 ≤ T`,
`α < π / 2`) executes either `≤ 2 * (d - 1)^2 * ln (10 * T * tan α)` spectral lifts
(`arctan (d / T) < α`) or `0` spectral lifts (`α ≤ arctan (d / T)`). Because matrix rotations
and `EigenvectorUnitary` are defined noncomputably over `ℝ`, each cone-update lift models the
exact `(d × d)` spectral operation carrying standard `O(d^3)` arithmetic cost. -/
theorem ellipsoidalCones_poly_time (n d T : ℕ) (hd : 2 ≤ d)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    let ε : ℝ := (d : ℝ) / max (T : ℝ) 1
    let tr := pointedConeTrace hd T C₀ Xseq fseq xStarSeq
    let π := ellipsoidalConesPolicy n d hd T C₀
    (∀ t, IsBoundedCompact n (Xseq t) → IsUnitLipschitz (fseq t) →
      playAction π Xseq fseq xStarSeq t ∈
        forwardOptSet (pointedConeProxyCost hd (tr t)).1 (Xseq t) (fseq t)) ∧
      (∀ t,
        let δ := effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)
        let u := Optimization.ellipsoidalConeUpdateDir (tr t).basis (castSuccIso hd δ)
        (u ⬝ᵥ (Matrix.diagonal (tr t).weights *ᵥ u) ≤ ε ^ 2 → tr (t + 1) = tr t) ∧
          (ε ^ 2 < u ⬝ᵥ (Matrix.diagonal (tr t).weights *ᵥ u) →
            (tr (t + 1)).updates = (tr t).updates + 1)) ∧
      (tr T).updates ≤ T ∧
      (1 ≤ T → uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) <
          Real.pi / 2 →
        (Real.arctan ((d : ℝ) / (T : ℝ)) <
            uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) →
          ((tr T).updates : ℝ) ≤ 2 * ((d : ℝ) - 1) ^ 2 * Real.log (10 * (T : ℝ) * Real.tan
            (uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)))) ∧
        (uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀) ≤
            Real.arctan ((d : ℝ) / (T : ℝ)) →
          (tr T).updates = 0 ∧ ∀ t, tr t = tr 0)) := by
  dsimp only
  set ε : ℝ := (d : ℝ) / max (T : ℝ) 1
  have hε : 0 < ε := step_eps_pos_pointed d T hd
  refine ⟨fun t hX hF ↦ playAction_coneUpdatePolicy_mem hd ε hε _ Xseq fseq xStarSeq hX hF,
    fun t ↦ ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩,
    coneTrace_updates_le_self hd ε hε _ rfl Xseq fseq xStarSeq T, fun hT hα_lt ↦ ⟨fun hgt ↦ ?_,
      fun hle ↦ ?_⟩⟩
  · dsimp only [pointedConeTrace]; rw [coneTrace_succ, pointedConeStep]
    exact pointedConeStepDir_of_le hd ε hε _ hle
  · dsimp only [pointedConeTrace]; rw [coneTrace_succ, pointedConeStep]
    exact pointedConeStepDir_updates_of_lt hd ε hε _ hlt
  · exact ellipsoidalCones_updates_le_of_gt hd hT hα_lt hgt Xseq fseq xStarSeq
  · set α := uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hε_eq : ε = (d : ℝ) / (T : ℝ) := by simp [ε, max_eq_left hT1]
    have hα_neg : -(Real.pi / 2) < α := by
      linarith [Real.pi_pos, uncertaintyAngle_nonneg
        ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C₀)]
    have htan_le : Real.tan α ≤ ε := by
      rw [hε_eq, ← Real.tan_arctan ((d : ℝ) / (T : ℝ))]
      exact Real.strictMonoOn_tan.monotoneOn ⟨hα_neg, hα_lt⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hle
    have htan_nn : 0 ≤ Real.tan α :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (uncertaintyAngle_nonneg _) hα_lt.le
    have hw_eq : (initPointedConeState hd ε hε C₀).weights = fun _ ↦ ε ^ 2 := by
      dsimp only [initPointedConeState]
      rw [max_eq_right (pow_le_pow_left₀ htan_nn htan_le 2)]
    have hnoop := coneTrace_noop_of_weights_le hd ε hε _ hw_eq le_rfl Xseq fseq xStarSeq
    exact ⟨by change (coneTrace hd ε hε _ Xseq fseq xStarSeq T).updates = 0; rw [hnoop T]; rfl,
      fun t ↦ hnoop t⟩

/-- Joint non-vacuity witness at `d = 3`, `n = 1`, `T = 10`, `α = π / 4` satisfying all
hypotheses of `theorem_regret`, together with closedness and weak geodesic convexity of `C₀`. -/
theorem exists_pointedOnline_joint_witness :
    ∃ (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (1 ≤ 1 ∧ 2 ≤ 3 ∧ 1 ≤ 10) ∧
      C₀.Nonempty ∧ IsClosed C₀ ∧ InnerProductGeometry.IsWeaklyGeodesicallyConvex C₀ ∧
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) '' C₀) = Real.pi / 4 ∧
      Real.arctan ((3 : ℝ) / 10) < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 ∧
      onlineWorstCaseRegret (ellipsoidalConesPolicy 1 3 (by decide) 10 C₀) 10 C₀ ≤
        2 * ((3 : ℝ) - 1) ^ 2 * Real.log (10 * (10 : ℝ) * Real.tan (Real.pi / 4)) + (3 : ℝ) := by
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {c | (c : EuclideanSpace ℝ (Fin 3)) ∈ Optimization.stdEllipsoidalCone (Matrix.diagonal w)}
  have hC₀_ne : C₀.Nonempty := ⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.2
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0)⟩, by
      change EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
        Optimization.stdEllipsoidalCone (Matrix.diagonal w)
      rw [Optimization.mem_stdEllipsoidalCone_iff]; simp [EuclideanSpace.single, Fin.tail]⟩
  have hC₀_closed : IsClosed C₀ :=
    (Optimization.isClosed_stdEllipsoidalCone (Matrix.diagonal w)).preimage continuous_subtype_val
  have hC₀_conv : InnerProductGeometry.IsWeaklyGeodesicallyConvex C₀ :=
    Optimization.isWeaklyGeodesicallyConvex_sphere_inter_stdEllipsoidalCone
      (posDef_diagonal fun _ ↦ zero_lt_one)
  have himg : (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) '' C₀ =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
        Optimization.stdEllipsoidalCone (Matrix.diagonal w) := by
    ext x; exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨h ▸ c.2, h ▸ hc⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, hx2, rfl⟩⟩
  have hα_eq : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) '' C₀) =
      Real.pi / 4 := by
    rw [himg, uncertaintyAngle_def,
      Optimization.sphericalCircumradius_sphere_inter_stdEllipsoidalCone_eq_sup'
        (by decide : 1 ≤ 2) (fun _ ↦ zero_lt_one)]
    have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ w = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' w (Finset.mem_univ ⟨0, by decide⟩))
    rw [hsup, Real.sqrt_one, Real.arctan_one]
  have hgt : Real.arctan ((3 : ℝ) / 10) < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have hlt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hreg := (theorem_regret 1 3 10 (by decide) (by decide) (by decide) hC₀_ne
    (hα_eq.symm ▸ hlt)).1 (hα_eq.symm ▸ hgt)
  rw [hα_eq] at hreg
  exact ⟨C₀, ⟨le_rfl, by decide, by decide⟩, hC₀_ne, hC₀_closed, hC₀_conv, hα_eq, hgt, hlt,
    by simpa using hreg⟩

end ComplexityAndWitness

end Papers.arxiv_2106_14015
