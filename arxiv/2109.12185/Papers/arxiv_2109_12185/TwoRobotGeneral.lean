module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2109_12185.TwoRobotSource

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Offline Algorithm for Two Robots (General Starting Positions)

Formalization of Section 2.2 (`main.tex:558-798`) of
*Message Delivery in the Plane by Robots with Different Speeds* (`arXiv:2109.12185`):
homothety/similitude of Apollonius centers (Lemma 2.4), the algebraic handover locus (Lemma 2.5)
with counterexample to the unconstrained squared equation and sharp sign-constrained repair,
symmetries and biquadratic reduction of `(eq:par3a)`, counterexamples to literal Algorithm 2 lines
756–758, and exact optimality of repaired Algorithm 2 (Theorem 2.2).

## Main definitions

* `par3Eq`: the squared algebraic locus equation `(eq:par3)` (`main.tex:661-666`).
* `par3SignCond`: the nonnegative branch condition restoring equivalence with `handoverLocus`.
* `alg2Repaired`: repaired Algorithm 2 (`alg:two_robot_opt`, `main.tex:752-767`).

## Main results

* `lm_similitude` (Lemma 2.4, `\label{lm:similitude}`, `main.tex:608-619`): `S` is the center of
  similitude (`AffineMap.homothety S (-1 / (v^2 - 1))`) mapping `Metric.sphere K (v * dist L S)`
  onto `Metric.sphere C (v * dist L S / (v^2 - 1))`, with exact coordinate formula for `C_β`.
* `lm_trajectory1_unconstrained_counterexample`: counterexample showing unconstrained `(eq:par3)`
  in Lemma 2.5 (`main.tex:648-668`) admits a spurious root achieving strictly less than `optEucl`.
* `lm_trajectory1_repaired` (repaired Lemma 2.5): equivalence of `handoverLocus` with `par3Eq`
  plus `par3SignCond` and exact Case-3 optimality.
* `par3a_symm_horizontal`, `par3a_symm_vertical`, `par3a_biquadratic`: symmetries and biquadratic
  form of `(eq:par3a)` (`main.tex:725-749`).
* `alg2_literal_case1_counterexample`, `alg2_literal_case2_counterexample`: counterexamples to
  literal lines 756 and 757–758 of Algorithm 2 (`main.tex:752-767`).
* `thm_optimal_trajectory_2_repaired` (Theorem 2.2, `\label{thm:optimal_trajectory_2}`,
  `main.tex:769-774`): repaired Algorithm 2 returns exact `optEucl` for every two-robot instance.
* `twoRobot_case3_nonvacuous`: joint non-vacuity witness for Section 2 standing hypotheses.
-/

public section

namespace Papers.arxiv_2109_12185

/-! ### Section 1: Lemma 2.4 (Center of Similitude of Apollonius Circles) -/

/-- **Lemma 2.4** (`\label{lm:similitude}`, `main.tex:608-619`):
Let `C` be the center of `apolloniusCircle S K v` (`v > 1`). Then:
1. The homothety `h := AffineMap.homothety S (-1 / (v^2 - 1))` centered at `S` maps every point
   `Q` to `(apolloniusCircle S Q v).center`.
2. `h` maps `Metric.sphere K (v * dist L S)` onto `Metric.sphere C (v * dist L S / (v^2 - 1))`,
   so `S` is the center of similitude of the two circles.
3. For any `β : ℝ` and `Q = K - (v * dist L S) • mkPlane (cos β) (sin β)`, the Apollonius center
   of `(S, Q)` is `C_β = C + (v * dist L S / (v^2 - 1)) • mkPlane (cos β) (sin β)`. -/
theorem lm_similitude (S L K : Plane) {v : ℝ} (hv : 1 < v) :
    let C := (apolloniusCircle S K v).center
    let h : Plane →ᵃ[ℝ] Plane := AffineMap.homothety S (-(1 / (v ^ 2 - 1)))
    (∀ Q : Plane, h Q = (apolloniusCircle S Q v).center) ∧
      h '' Metric.sphere K (v * dist L S) = Metric.sphere C (v * dist L S / (v ^ 2 - 1)) ∧
      (∀ β : ℝ,
        let Q := K - (v * dist L S) • mkPlane (Real.cos β) (Real.sin β)
        (apolloniusCircle S Q v).center =
          C + (v * dist L S / (v ^ 2 - 1)) • mkPlane (Real.cos β) (Real.sin β)) := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v ^ 2 - 1 := by nlinarith
  let C := (apolloniusCircle S K v).center
  let h : Plane →ᵃ[ℝ] Plane := AffineMap.homothety S (-(1 / (v ^ 2 - 1)))
  have hC_eq : C = S + (1 / (v ^ 2 - 1)) • (S - K) := (lm_apollonius S K hv).1
  have hmap : ∀ Q : Plane, h Q = (apolloniusCircle S Q v).center := by
    intro Q
    rw [(lm_apollonius S Q hv).1]
    change (-(1 / (v ^ 2 - 1))) • (Q - S) + S = S + (1 / (v ^ 2 - 1)) • (S - Q)
    rw [add_comm, neg_smul, ← smul_neg, neg_sub]
  have himg : h '' Metric.sphere K (v * dist L S) =
      Metric.sphere C (v * dist L S / (v ^ 2 - 1)) := by
    ext P
    simp only [Set.mem_image, Metric.mem_sphere]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [hmap Q, (lm_apollonius S Q hv).1, hC_eq, dist_eq_norm_sub]
      have hsub : S + (1 / (v ^ 2 - 1)) • (S - Q) - (S + (1 / (v ^ 2 - 1)) • (S - K)) =
          (1 / (v ^ 2 - 1)) • (K - Q) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
        congr 1; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hv2.le),
        ← dist_eq_norm_sub K Q, dist_comm, hQ, one_div_mul_eq_div]
    · intro hP
      let Q : Plane := S - (v ^ 2 - 1) • (P - S)
      refine ⟨Q, ?_, ?_⟩
      · rw [dist_eq_norm_sub]
        have hQK : Q - K = (v ^ 2 - 1) • (C - P) := by
          dsimp [Q]; rw [hC_eq]
          have h1 : (v ^ 2 - 1) • (S + (1 / (v ^ 2 - 1)) • (S - K) - P) =
              (v ^ 2 - 1) • (S - P) + (v ^ 2 - 1) • ((1 / (v ^ 2 - 1)) • (S - K)) := by
            rw [show S + (1 / (v ^ 2 - 1)) • (S - K) - P =
              (S - P) + (1 / (v ^ 2 - 1)) • (S - K) by abel, smul_add]
          rw [h1, smul_smul, mul_one_div_cancel hv2.ne', one_smul]
          have h2 : (v ^ 2 - 1) • (S - P) = -((v ^ 2 - 1) • (P - S)) := by
            rw [← smul_neg, neg_sub]
          rw [h2]; abel
        rw [hQK, norm_smul, Real.norm_of_nonneg hv2.le, ← dist_eq_norm_sub C P, dist_comm, hP]
        field_simp [hv2.ne']
      · rw [hmap Q, (lm_apollonius S Q hv).1]
        dsimp [Q]
        have hSQ : S - (S - (v ^ 2 - 1) • (P - S)) = (v ^ 2 - 1) • (P - S) := by abel
        rw [hSQ, smul_smul, one_div_mul_cancel hv2.ne', one_smul, add_sub_cancel]
  refine ⟨hmap, himg, fun β ↦ ?_⟩
  dsimp only
  let u := mkPlane (Real.cos β) (Real.sin β)
  rw [(lm_apollonius S (K - (v * dist L S) • u) hv).1, (lm_apollonius S K hv).1]
  have hSQ : S - (K - (v * dist L S) • u) = (S - K) + (v * dist L S) • u := by abel
  rw [hSQ, smul_add, smul_smul, one_div_mul_eq_div, add_assoc]

/-! ### Section 2: Lemma 2.5 (Algebraic Locus `(eq:par3)`, Counterexample, and Repair) -/

/-- The squared algebraic constraint `(eq:par3)` of Lemma 2.5 (`main.tex:661-666`):
`(|MK|^2 / (2 a v^2) - |MS|^2 / (2 a) - a / 2)^2 = |MS|^2`. -/
def par3Eq (S K : Plane) (a v : ℝ) (M : Plane) : Prop :=
  (dist M K ^ 2 / (2 * a * v ^ 2) - dist M S ^ 2 / (2 * a) - a / 2) ^ 2 = dist M S ^ 2

/-- Coordinate form of `par3Eq`, matching `(eq:par3)` in `main.tex:662-666` literally. -/
theorem par3Eq_iff_coords (S K : Plane) (a v : ℝ) (M : Plane) :
    par3Eq S K a v M ↔
      (((M 0 - K 0) ^ 2 + (M 1 - K 1) ^ 2) / (2 * a * v ^ 2) -
        ((M 0 - S 0) ^ 2 + (M 1 - S 1) ^ 2) / (2 * a) - a / 2) ^ 2 =
        (M 0 - S 0) ^ 2 + (M 1 - S 1) ^ 2 := by
  simp only [par3Eq, dist_sq_plane]

/-- Nonnegative branch condition eliminating the spurious negative-time root of `(eq:par3)`. -/
def par3SignCond (S K : Plane) (a v : ℝ) (M : Plane) : Prop :=
  0 ≤ dist M K ^ 2 / (2 * a * v ^ 2) - dist M S ^ 2 / (2 * a) - a / 2

/-- **Counterexample to Unconstrained Lemma 2.5 (`eq:par3`, `main.tex:648-668`)**:
For `S = (0, 0)`, `L = (1, 0)` (`a = 1`), `K = (3, 0)`, `D = (1, 0)`, `v = 2`:
* The instance is in Case 3 (`dist L S < dist K S / 2` and `dist K D / 2 < dist L S + dist S D`).
* The spurious point `M_spur = (5/3, 0)` satisfies `(eq:par3)` identically (`(-5/3)^2 = (5/3)^2`)
  with objective `(dist K M_spur + dist M_spur D) / 2 = 1`.
* Yet `M_spur ∉ handoverLocus S L K 2`, and the true optimal delivery time is `5 / 3 > 1`. -/
theorem lm_trajectory1_unconstrained_counterexample :
    let S : Plane := mkPlane 0 0
    let L : Plane := mkPlane 1 0
    let K : Plane := mkPlane 3 0
    let D : Plane := mkPlane 1 0
    let Mspur : Plane := mkPlane (5 / 3) 0
    let hv : (1 : ℝ) < 2 := by norm_num
    dist L S < dist K S / 2 ∧
      dist K D / 2 < dist L S + dist S D ∧
      par3Eq S K (dist L S) 2 Mspur ∧
      Mspur ∉ handoverLocus S L K 2 ∧
      (dist K Mspur + dist Mspur D) / 2 = 1 ∧
      optEucl (twoRobotInstance S D L K 2 hv) = 5 / 3 := by
  let S : Plane := mkPlane 0 0
  let L : Plane := mkPlane 1 0
  let K : Plane := mkPlane 3 0
  let D : Plane := mkPlane 1 0
  let Mspur : Plane := mkPlane (5 / 3) 0
  have hv : (1 : ℝ) < 2 := by norm_num
  have hLS : dist L S = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [L, S, mkPlane_zero, mkPlane_one]; norm_num
  have hKS : dist K S = 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, S, mkPlane_zero, mkPlane_one]; norm_num
  have hKD : dist K D = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, D, mkPlane_zero, mkPlane_one]; norm_num
  have hSD : dist S D = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [S, D, mkPlane_zero, mkPlane_one]; norm_num
  have hMS : dist Mspur S = 5 / 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [Mspur, S, mkPlane_zero, mkPlane_one]; norm_num
  have hMK : dist Mspur K = 4 / 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [Mspur, K, mkPlane_zero, mkPlane_one]; norm_num
  have hMD : dist Mspur D = 2 / 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [Mspur, D, mkPlane_zero, mkPlane_one]; norm_num
  have hc1 : dist L S < dist K S / 2 := by rw [hLS, hKS]; norm_num
  have hc2 : dist K D / 2 < dist L S + dist S D := by rw [hKD, hLS, hSD]; norm_num
  have hpar : par3Eq S K (dist L S) 2 Mspur := by
    rw [par3Eq, hLS, hMK, hMS]; norm_num
  have hnot_loc : Mspur ∉ handoverLocus S L K 2 := by
    intro hmem
    have heq : dist L S + dist S Mspur = dist K Mspur / 2 := mem_handoverLocus_iff.mp hmem
    rw [hLS, dist_comm S Mspur, hMS, dist_comm K Mspur, hMK] at heq
    norm_num at heq
  have hobj_spur : (dist K Mspur + dist Mspur D) / 2 = 1 := by
    rw [dist_comm K Mspur, hMK, hMD]; norm_num
  have hopt_eq : optEucl (twoRobotInstance S D L K 2 hv) = 5 / 3 := by
    obtain ⟨Mstar, hMstar_loc, hMstar_min, hopt, _⟩ := lm_optimal_m (D := D) hv hc1 hc2
    rw [hopt]
    refine le_antisymm ?_ ?_
    · let Mopt : Plane := mkPlane (1 / 3) 0
      have hMopt_S : dist S Mopt = 1 / 3 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
        simp only [S, Mopt, mkPlane_zero, mkPlane_one]; norm_num
      have hMopt_K : dist K Mopt = 8 / 3 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
        simp only [K, Mopt, mkPlane_zero, mkPlane_one]; norm_num
      have hMopt_D : dist Mopt D = 2 / 3 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
        simp only [Mopt, D, mkPlane_zero, mkPlane_one]; norm_num
      have hMopt_loc : Mopt ∈ handoverLocus S L K 2 := by
        rw [mem_handoverLocus_iff, hLS, hMopt_S, hMopt_K]; norm_num
      have hle := hMstar_min Mopt hMopt_loc
      rw [hMopt_K, hMopt_D] at hle
      linarith
    · have hloc : dist L S + dist S Mstar = dist K Mstar / 2 := mem_handoverLocus_iff.mp hMstar_loc
      rw [hLS] at hloc
      have hKM_eq : dist K Mstar = 2 + 2 * dist S Mstar := by linarith
      have htri1 : dist K S ≤ dist K Mstar + dist Mstar S := dist_triangle K Mstar S
      rw [hKS, dist_comm Mstar S] at htri1
      have hSM_ge : 1 / 3 ≤ dist S Mstar := by linarith
      have htri2 : dist S D ≤ dist S Mstar + dist Mstar D := dist_triangle S Mstar D
      rw [hSD] at htri2
      linarith
  exact ⟨hc1, hc2, hpar, hnot_loc, hobj_spur, hopt_eq⟩

/-- **Sharp Repaired Lemma 2.5** (`\label{lm:trajectory1}`, `main.tex:648-668`):
For `a = dist L S > 0` and `v > 1`:
1. `M ∈ handoverLocus S L K v` if and only if `M` satisfies both `(eq:par3)` (`par3Eq`) and the
   sign condition `par3SignCond`.
2. In Case 3, `optEucl` is attained by the minimizer `M*` of `dist K M + dist M D` subject to
   `par3Eq S K (dist L S) v M ∧ par3SignCond S K (dist L S) v M`. -/
theorem lm_trajectory1_repaired {S D L K : Plane} {v : ℝ} (hv : 1 < v) (hLS : L ≠ S) :
    (∀ M : Plane,
      M ∈ handoverLocus S L K v ↔
        par3Eq S K (dist L S) v M ∧ par3SignCond S K (dist L S) v M) ∧
    (dist L S < dist K S / v → dist K D / v < dist L S + dist S D →
      ∃ Mstar : Plane,
        par3Eq S K (dist L S) v Mstar ∧ par3SignCond S K (dist L S) v Mstar ∧
        (∀ M : Plane, par3Eq S K (dist L S) v M → par3SignCond S K (dist L S) v M →
          dist K Mstar + dist Mstar D ≤ dist K M + dist M D) ∧
        optEucl (twoRobotInstance S D L K v hv) = (dist K Mstar + dist Mstar D) / v) := by
  have hv0 : 0 < v := by linarith
  have ha_pos : 0 < dist L S := dist_pos.mpr hLS
  have hiff : ∀ M : Plane, M ∈ handoverLocus S L K v ↔
      par3Eq S K (dist L S) v M ∧ par3SignCond S K (dist L S) v M := by
    intro M
    let a := dist L S
    have ha_ne : a ≠ 0 := ha_pos.ne'
    let X := dist M K ^ 2 / (2 * a * v ^ 2) - dist M S ^ 2 / (2 * a) - a / 2
    rw [mem_handoverLocus_iff]
    change a + dist S M = dist K M / v ↔ X ^ 2 = dist M S ^ 2 ∧ 0 ≤ X
    rw [dist_comm S M, dist_comm K M]
    constructor
    · intro h
      have hsq : (dist M K / v) ^ 2 = (a + dist M S) ^ 2 := by rw [← h]
      have hX_eq : X = dist M S := by
        dsimp [X]
        rw [div_pow] at hsq
        have hmul : 2 * a * (dist M K ^ 2 / (2 * a * v ^ 2) - dist M S ^ 2 / (2 * a) - a / 2) =
            dist M K ^ 2 / v ^ 2 - dist M S ^ 2 - a ^ 2 := by
          field_simp [ha_ne, hv0.ne']
        have hmul2 : 2 * a * (dist M K ^ 2 / (2 * a * v ^ 2) - dist M S ^ 2 / (2 * a) - a / 2) =
            2 * a * dist M S := by linarith
        exact mul_left_cancel₀ (by positivity : 2 * a ≠ 0) hmul2
      exact ⟨by rw [hX_eq], by rw [hX_eq]; exact dist_nonneg⟩
    · rintro ⟨hsq, hnn⟩
      have hX_eq : X = dist M S := (sq_eq_sq₀ hnn dist_nonneg).mp hsq
      have hmul : 2 * a * X = 2 * a * dist M S := congr_arg (2 * a * ·) hX_eq
      have hX_expand : 2 * a * X = dist M K ^ 2 / v ^ 2 - dist M S ^ 2 - a ^ 2 := by
        dsimp [X]; field_simp [ha_ne, hv0.ne']
      have hsq2 : (a + dist M S) ^ 2 = (dist M K / v) ^ 2 := by
        rw [div_pow]; linarith
      exact (sq_eq_sq₀ (add_nonneg ha_pos.le dist_nonneg) (div_nonneg dist_nonneg hv0.le)).mp hsq2
  refine ⟨hiff, fun hc1 hc2 ↦ ?_⟩
  obtain ⟨Mstar, hMstar_loc, hMstar_min, hopt, _⟩ := lm_optimal_m (D := D) hv hc1 hc2
  obtain ⟨hpar, hsign⟩ := (hiff Mstar).mp hMstar_loc
  refine ⟨Mstar, hpar, hsign, fun M hMp hMs ↦ ?_, hopt⟩
  have hle := hMstar_min M ((hiff M).mpr ⟨hMp, hMs⟩)
  exact (div_le_div_iff_of_pos_right hv0).mp hle

/-! ### Section 3: Symmetries and Biquadratic Form of `(eq:par3a)` (`main.tex:725-749`) -/

/-- **First Symmetry** (`main.tex:729-740`): when `K = (0, 0)` and `S = (s₁, 0)` lie on the
horizontal axis, `(eq:par3a)` is symmetric about the `x₁`-axis: `(x₁, x₂)` is a solution iff
`(x₁, -x₂)` is a solution. -/
theorem par3a_symm_horizontal (s₁ a v x₁ x₂ : ℝ) :
    par3Eq (mkPlane s₁ 0) (mkPlane 0 0) a v (mkPlane x₁ (-x₂)) ↔
      par3Eq (mkPlane s₁ 0) (mkPlane 0 0) a v (mkPlane x₁ x₂) := by
  simp only [par3Eq_iff_coords, mkPlane_zero, mkPlane_one, sub_zero, even_two, Even.neg_pow]

/-- **Second Symmetry** (`main.tex:745-749`): when `K = (0, 0)` and `S = (0, s₂)` lie on the
vertical axis, `(eq:par3a)` is symmetric about the `x₂`-axis: `(x₁, x₂)` is a solution iff
`(-x₁, x₂)` is a solution. -/
theorem par3a_symm_vertical (s₂ a v x₁ x₂ : ℝ) :
    par3Eq (mkPlane 0 s₂) (mkPlane 0 0) a v (mkPlane (-x₁) x₂) ↔
      par3Eq (mkPlane 0 s₂) (mkPlane 0 0) a v (mkPlane x₁ x₂) := by
  simp only [par3Eq_iff_coords, mkPlane_zero, mkPlane_one, sub_zero, even_two, Even.neg_pow]

/-- **Biquadratic Reduction of `(eq:par3a)`** (`main.tex:741-744`):
When `K = (0, 0)` and `S = (s₁, 0)` with `a > 0` and `v > 1`, `(eq:par3a)` is a nondegenerate
quadratic equation in `y = x₂ ^ 2` with strictly positive leading coefficient
`((1 - v^2) / (2 * a * v^2))^2`. -/
theorem par3a_biquadratic (s₁ a v x₁ x₂ : ℝ) (ha : 0 < a) (hv : 1 < v) :
    let α : ℝ := (1 - v ^ 2) / (2 * a * v ^ 2)
    let β : ℝ := x₁ ^ 2 / (2 * a * v ^ 2) - (x₁ - s₁) ^ 2 / (2 * a) - a / 2
    0 < α ^ 2 ∧
      (par3Eq (mkPlane s₁ 0) (mkPlane 0 0) a v (mkPlane x₁ x₂) ↔
        α ^ 2 * (x₂ ^ 2) ^ 2 + (2 * α * β - 1) * (x₂ ^ 2) + (β ^ 2 - (x₁ - s₁) ^ 2) = 0) := by
  have hv0 : 0 < v := by linarith
  have hv2 : 1 - v ^ 2 ≠ 0 := by nlinarith
  let α : ℝ := (1 - v ^ 2) / (2 * a * v ^ 2)
  let β : ℝ := x₁ ^ 2 / (2 * a * v ^ 2) - (x₁ - s₁) ^ 2 / (2 * a) - a / 2
  have hα_ne : α ≠ 0 := div_ne_zero hv2 (by positivity)
  refine ⟨sq_pos_of_ne_zero hα_ne, ?_⟩
  rw [par3Eq_iff_coords]
  simp only [mkPlane_zero, mkPlane_one, sub_zero]
  have hid : (x₁ ^ 2 + x₂ ^ 2) / (2 * a * v ^ 2) - ((x₁ - s₁) ^ 2 + x₂ ^ 2) / (2 * a) - a / 2 =
      α * x₂ ^ 2 + β := by
    dsimp [α, β]
    field_simp [ha.ne', hv0.ne']
    ring
  rw [hid, ← sub_eq_zero]
  have hring : (α * x₂ ^ 2 + β) ^ 2 - ((x₁ - s₁) ^ 2 + x₂ ^ 2) =
      α ^ 2 * (x₂ ^ 2) ^ 2 + (2 * α * β - 1) * x₂ ^ 2 + (β ^ 2 - (x₁ - s₁) ^ 2) := by ring
  rw [hring]

/-! ### Section 4: Literal Algorithm 2 Counterexamples and Theorem 2.2 (Repaired Algorithm 2) -/

/-- **Counterexample to Literal Algorithm 2 Line 756** (`alg:two_robot_opt`, `main.tex:755-756`):
For `S = (0, 0)`, `L = (10, 0)`, `K = (1, 0)`, `D = (1, 0)`, `v = 2`, Case 1 holds
(`dist K S / 2 = 1/2 ≤ 10 = dist L S`), and literal line 756 returns
`(dist K S + dist K D) / 2 = 1/2`, whereas `optEucl = (dist K S + dist S D) / 2 = 1`. -/
theorem alg2_literal_case1_counterexample :
    let S : Plane := mkPlane 0 0
    let L : Plane := mkPlane 10 0
    let K : Plane := mkPlane 1 0
    let D : Plane := mkPlane 1 0
    let hv : (1 : ℝ) < 2 := by norm_num
    dist K S / 2 ≤ dist L S ∧
      (dist K S + dist K D) / 2 = 1 / 2 ∧
      optEucl (twoRobotInstance S D L K 2 hv) = 1 ∧
      (dist K S + dist K D) / 2 ≠ optEucl (twoRobotInstance S D L K 2 hv) := by
  let S : Plane := mkPlane 0 0
  let L : Plane := mkPlane 10 0
  let K : Plane := mkPlane 1 0
  let D : Plane := mkPlane 1 0
  have hv : (1 : ℝ) < 2 := by norm_num
  have hKS : dist K S = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, S, mkPlane_zero, mkPlane_one]; norm_num
  have hLS : dist L S = 10 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [L, S, mkPlane_zero, mkPlane_one]; norm_num
  have hSD : dist S D = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [S, D, mkPlane_zero, mkPlane_one]; norm_num
  have hKD : dist K D = 0 := by simp [K, D]
  have hc1 : dist K S / 2 ≤ dist L S := by rw [hKS, hLS]; norm_num
  have hopt : optEucl (twoRobotInstance S D L K 2 hv) = 1 := by
    rw [twoRobot_opt_case1 hv hc1, hKS, hSD]; norm_num
  refine ⟨hc1, by rw [hKS, hKD]; norm_num, hopt, by rw [hKS, hKD, hopt]; norm_num⟩

/-- **Counterexample to Literal Algorithm 2 Lines 757–758** (`alg:two_robot_opt`,
`main.tex:757-758`):
For `S = (0, 0)`, `L = (1, 0)`, `K = (5, 0)`, `D = (1, 0)`, `v = 2`, Case 1 fails
(`dist K S / 2 = 5/2 > 1 = dist L S`), literal line 757 triggers
(`dist K D / 2 = 2 ≥ 1 = dist S D`) and returns `dist S D = 1`, whereas `optEucl = 2`. -/
theorem alg2_literal_case2_counterexample :
    let S : Plane := mkPlane 0 0
    let L : Plane := mkPlane 1 0
    let K : Plane := mkPlane 5 0
    let D : Plane := mkPlane 1 0
    let hv : (1 : ℝ) < 2 := by norm_num
    dist L S < dist K S / 2 ∧
      dist S D ≤ dist K D / 2 ∧
      dist S D = 1 ∧
      optEucl (twoRobotInstance S D L K 2 hv) = 2 ∧
      dist S D ≠ optEucl (twoRobotInstance S D L K 2 hv) := by
  let S : Plane := mkPlane 0 0
  let L : Plane := mkPlane 1 0
  let K : Plane := mkPlane 5 0
  let D : Plane := mkPlane 1 0
  have hv : (1 : ℝ) < 2 := by norm_num
  have hKS : dist K S = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, S, mkPlane_zero, mkPlane_one]; norm_num
  have hLS : dist L S = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [L, S, mkPlane_zero, mkPlane_one]; norm_num
  have hSD : dist S D = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [S, D, mkPlane_zero, mkPlane_one]; norm_num
  have hKD : dist K D = 4 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, D, mkPlane_zero, mkPlane_one]; norm_num
  have hc1 : dist L S < dist K S / 2 := by rw [hLS, hKS]; norm_num
  have hlit : dist S D ≤ dist K D / 2 := by rw [hSD, hKD]; norm_num
  have hc2 : dist L S + dist S D ≤ dist K D / 2 := by rw [hLS, hSD, hKD]; norm_num
  have hopt : optEucl (twoRobotInstance S D L K 2 hv) = 2 := by
    rw [twoRobot_opt_case2 hv hc2, hLS, hSD]; norm_num
  refine ⟨hc1, hlit, hSD, hopt, by rw [hSD, hopt]; norm_num⟩

/-- Repaired Algorithm 2 (`alg:two_robot_opt`, `main.tex:752-767`):
* Case 1 (`dist K S / v ≤ dist L S`): returns `(dist K S + dist S D) / v`.
* Case 2 (`dist L S + dist S D ≤ dist K D / v`): returns `dist L S + dist S D`.
* Case 3 (otherwise): returns `sInf {(dist K M + dist M D) / v | M ∈ handoverLocus S L K v}`
  (equivalent to minimizing `(dist K M + dist M D) / v` over repaired `(eq:par3)` when `L ≠ S`,
  and over `apolloniusCircle S K v` when `L = S`). -/
noncomputable def alg2Repaired (S D L K : Plane) (v : ℝ) : ℝ :=
  by
    classical
    exact
      if dist K S / v ≤ dist L S then (dist K S + dist S D) / v
      else if dist L S + dist S D ≤ dist K D / v then dist L S + dist S D
      else sInf {T : ℝ | ∃ M ∈ handoverLocus S L K v, T = (dist K M + dist M D) / v}

/-- **Theorem 2.2 (Repaired Algorithm 2 Optimality)** (`\label{thm:optimal_trajectory_2}`,
`main.tex:769-774`):
For every two-robot planar instance with `r₁` at `L` (speed `1`) and `r_v` at `K` (speed `v > 1`),
`alg2Repaired S D L K v` equals the exact optimal Euclidean delivery time
`optEucl (twoRobotInstance S D L K v hv)`. -/
theorem thm_optimal_trajectory_2_repaired (S D L K : Plane) {v : ℝ} (hv : 1 < v) :
    alg2Repaired S D L K v = optEucl (twoRobotInstance S D L K v hv) := by
  have hv0 : 0 < v := by linarith
  classical
  unfold alg2Repaired
  split_ifs with hc1 hc2
  · exact (twoRobot_opt_case1 hv hc1).symm
  · exact (twoRobot_opt_case2 hv hc2).symm
  · push Not at hc1 hc2
    obtain ⟨Mstar, hMstar_loc, hMstar_min, hopt, _⟩ := lm_optimal_m (D := D) hv hc1 hc2
    rw [hopt]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨Mstar, hMstar_loc, rfl⟩
      rintro T ⟨M, _, rfl⟩
      positivity
    · refine le_csInf ⟨(dist K Mstar + dist Mstar D) / v, Mstar, hMstar_loc, rfl⟩ ?_
      rintro T ⟨M, hM, rfl⟩
      exact hMstar_min M hM

/-- **Joint Non-Vacuity Witness for Section 2**:
Exhibits a concrete non-degenerate planar instance satisfying all standing hypotheses of Section 2
simultaneously (`1 < v`, `L ≠ S`, `K ≠ S`, `S ≠ D`, Case 3 inequalities, and both source-starting
and general-case non-intersection). -/
theorem twoRobot_case3_nonvacuous :
    ∃ (S D L K : Plane) (v : ℝ) (hv : 1 < v),
      L ≠ S ∧ K ≠ S ∧ S ≠ D ∧
      dist L S < dist K S / v ∧
      dist K D / v < dist L S + dist S D ∧
      ¬ segIntersectsApollonius S K D v ∧
      0 < optEucl (twoRobotInstance S D L K v hv) := by
  let S : Plane := mkPlane 0 0
  let L : Plane := mkPlane 1 0
  let K : Plane := mkPlane 3 0
  let D : Plane := mkPlane 3 2
  have hv : (1 : ℝ) < 2 := by norm_num
  have hLS_ne : L ≠ S := fun h ↦ by
    have h0 := congr_arg (fun p : Plane ↦ p 0) h; simp [L, S] at h0
  have hKS_ne : K ≠ S := fun h ↦ by
    have h0 := congr_arg (fun p : Plane ↦ p 0) h; simp [K, S] at h0
  have hSD_ne : S ≠ D := fun h ↦ by
    have h0 := congr_arg (fun p : Plane ↦ p 0) h; simp [S, D] at h0
  have hLS : dist L S = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [L, S, mkPlane_zero, mkPlane_one]; norm_num
  have hKS : dist K S = 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, S, mkPlane_zero, mkPlane_one]; norm_num
  have hKD : dist K D = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]
    simp only [K, D, mkPlane_zero, mkPlane_one]; norm_num
  have hSD_gt : 3 < dist S D := by
    rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, dist_sq_plane]
    simp only [S, D, mkPlane_zero, mkPlane_one]; norm_num
  have hc1 : dist L S < dist K S / 2 := by rw [hLS, hKS]; norm_num
  have hc2 : dist K D / 2 < dist L S + dist S D := by rw [hKD, hLS]; linarith
  -- Show segment `[K, D]` (`x = 3`, `y ∈ [0, 2]`) never meets `closedBall ((-1, 0), 2)` (`x ≤ 1`)
  have hno_seg : ¬ segIntersectsApollonius S K D 2 := by
    rw [segIntersectsApollonius_iff]
    rintro ⟨s, hs0, hsD, hmem⟩
    have hC : (apolloniusCircle S K 2).center = mkPlane (-1) 0 := by
      rw [(lm_apollonius S K hv).1]
      apply plane_ext <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, S, K,
          mkPlane_zero, mkPlane_one]; norm_num)
    have hR : (apolloniusCircle S K 2).radius = 2 := by
      rw [(lm_apollonius S K hv).2.1, dist_comm, hKS]; norm_num
    rw [Metric.mem_closedBall, hC, hR] at hmem
    have hsq := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr hmem
    rw [dist_sq_plane] at hsq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, K, D,
      mkPlane_zero, mkPlane_one, sub_self, mul_zero, zero_add] at hsq
    nlinarith [sq_nonneg (s / dist (mkPlane 3 0) (mkPlane 3 2) * 2)]
  have hSD_ne' :
      (twoRobotInstance S D L K 2 hv).source ≠ (twoRobotInstance S D L K 2 hv).dest := by
    rw [twoRobotInstance_source, twoRobotInstance_dest]; exact hSD_ne
  have hopt_pos : 0 < optEucl (twoRobotInstance S D L K 2 hv) :=
    optEucl_pos hSD_ne' (twoRobotInstance_exists_speed_pos S D L K 2 hv)
  exact ⟨S, D, L, K, 2, hv, hLS_ne, hKS_ne, hSD_ne, hc1, hc2, hno_seg, hopt_pos⟩

end Papers.arxiv_2109_12185
