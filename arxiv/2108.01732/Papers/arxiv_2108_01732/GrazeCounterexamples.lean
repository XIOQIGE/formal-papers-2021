module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Morales-Amaya, J. Jerónimo-Castro, D.
   J. Verdusco-Hernández, "A characterization of centrally symmetric convex bodies in terms of
   visual cones", arXiv:2108.01732, https://arxiv.org/abs/2108.01732, DOI:
   https://doi.org/10.1515/advgeom-2022-0006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01732.MainTheorem
public import Papers.arxiv_2108_01732.PlanarCounterexample

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proof-Step Counterexamples for Lemma 7 and Lemma 8

Two compiling counterexamples to auxiliary proof deductions in Morales-Amaya, Jerónimo-Castro,
and Verdusco-Hernández (`conos_simetricos.tex`,
`arXiv:2108.01732v1`) under standard Lean axioms:

- `not_common_supportingHyperplane_of_nontrivial_graze_inter`: for the non-smooth strictly convex
  3D lens `lensBody3D` enclosed by `Metric.sphere 0 3` (which satisfies all hypotheses of
  Theorem 1, including unit-ratio graze inverse homothety at $x$), two exterior points
  $x, \bar{x} \in L$ can share two distinct graze points
  $k_1, k_2 \in \Omega_x \cap \Omega_{\bar{x}}$ without admitting any common supporting hyperplane
  of $K$ containing both $x$ and $\bar{x}$ (cf. Lemma 7 proof at `conos_simetricos.tex:257`).
- `not_graze_inter_nonempty_of_disjoint_segment`: for $K = \overline{B}_1(0) \subset \mathbb{R}^3$
  and a centrally symmetric star-shaped embedded $2$-sphere $L$ enclosing $K$ (satisfying the
  standing opposite-cone hypothesis of Theorem 1), two distinct points $u \in
  \mathrm{unitRatioLocus}\;K\;L$
  and $a \in L$ can have segment $[u, a]$ disjoint from $K$ while
  $\Omega_a \cap \Omega_u = \emptyset$ (cf. Lemma 8 proof at `conos_simetricos.tex:267`).
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

private noncomputable def vec3G (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

private lemma vec3G_apply (a b c : ℝ) :
    vec3G a b c 0 = a ∧ vec3G a b c 1 = b ∧ vec3G a b c 2 = c := by
  simp [vec3G]

private lemma vec3G_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3G a₁ b₁ c₁, vec3G a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  obtain ⟨h0, h1, h2⟩ := vec3G_apply a₂ b₂ c₂
  nth_rw 1 [vec3G]; simp only [inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, h0, h1, h2]

private lemma vec3G_norm_sq (a b c : ℝ) : ‖vec3G a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec3G_inner]; ring

private lemma norm_eq_of_sq_eq {E : Type*} [NormedAddCommGroup E] {v : E} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖v‖ ^ 2 = r ^ 2) : ‖v‖ = r := by
  nlinarith [norm_nonneg v]

private lemma closedBall_inner_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c k z : E} {r : ℝ} (hk : ‖k - c‖ = r) (hz : z ∈ closedBall c r) :
    ⟪k - c, z - k⟫ ≤ 0 := by
  have hz' : ‖z - c‖ ≤ r := dist_eq_norm z c ▸ mem_closedBall.mp hz
  have h1 : ⟪k - c, z - c⟫ ≤ r * r := (real_inner_le_norm _ _).trans (by
    rw [hk]; exact mul_le_mul_of_nonneg_left hz' (hk ▸ norm_nonneg (k - c)))
  rw [show z - k = (z - c) - (k - c) by abel, inner_sub_right, real_inner_self_eq_norm_sq, hk]
  linarith [sq r]

private lemma mem_graze_of_supporting {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsConvexBody K)
    {x k u : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) (hu : u ≠ 0) (hk : k ∈ K)
    (hle : ∀ z ∈ K, ⟪u, z⟫ ≤ ⟪u, k⟫) (hxk : ⟪u, x⟫ = ⟪u, k⟫) : k ∈ graze K x := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine (mem_graze_iff_exists_supporting_unit (by norm_num : 2 ≤ 3) hK hx).mpr
    ⟨hk, ‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']),
      fun z hz ↦ ?_, by rw [real_inner_smul_left, real_inner_smul_left, hxk]⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hle z hz) (inv_nonneg.mpr hu_pos.le)

private lemma lens_ridge_graze_mem {b sgn : ℝ} (hb : b = 1 ∨ b = -1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let k := vec3G (Real.sqrt 2) b 0
    let x := vec3G 1 0 (sgn * Real.sqrt 8)
    k ∈ graze lensBody3D x := by
  intro k x
  have hK : IsStrictlyConvexBody lensBody3D := joint_nonvacuous_nonSmooth_lens_3d.1
  have hencl := joint_nonvacuous_nonSmooth_lens_3d.2.1.2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hkK : k ∈ lensBody3D := by
    rw [mem_lensBody3D_iff, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
    constructor
    · have h1 : ‖k - EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 = 2 ^ 2 := by
        rw [show k - EuclideanSpace.single 2 (1 : ℝ) = vec3G (Real.sqrt 2) b (-1) by
          simp [k, vec3G]; module, vec3G_norm_sq, hsq2, hb2]; norm_num
      exact (norm_eq_of_sq_eq zero_le_two h1).le
    · have h2 : ‖k - -EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 = 2 ^ 2 := by
        rw [show k - -EuclideanSpace.single 2 (1 : ℝ) = vec3G (Real.sqrt 2) b 1 by
          simp [k, vec3G], vec3G_norm_sq, hsq2, hb2]; norm_num
      exact (norm_eq_of_sq_eq zero_le_two h2).le
  have hx_norm : ‖x‖ = 3 := norm_eq_of_sq_eq (by norm_num) (by
    dsimp [x]; rw [vec3G_norm_sq, mul_pow, hsgn2, hsq8]; norm_num)
  have hxK : x ∉ lensBody3D := fun hx ↦ (hencl hx).2 (mem_sphere_zero_iff_norm.mpr hx_norm)
  let nP : EuclideanSpace ℝ (Fin 3) := k - (-EuclideanSpace.single 2 (1 : ℝ))
  let nM : EuclideanSpace ℝ (Fin 3) := k - EuclideanSpace.single 2 (1 : ℝ)
  have hnP_norm : ‖nP‖ = 2 := norm_eq_of_sq_eq zero_le_two (by
    rw [show nP = vec3G (Real.sqrt 2) b 1 by simp [nP, k, vec3G],
      vec3G_norm_sq, hsq2, hb2]; norm_num)
  have hnM_norm : ‖nM‖ = 2 := norm_eq_of_sq_eq zero_le_two (by
    rw [show nM = vec3G (Real.sqrt 2) b (-1) by simp [nM, k, vec3G]; module,
      vec3G_norm_sq, hsq2, hb2]; norm_num)
  let c : ℝ := sgn * (3 - Real.sqrt 2) / Real.sqrt 8
  have hlt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2_3 : Real.sqrt 2 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt8 : (2 : ℝ) < Real.sqrt 8 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_abs : |c| < 1 := by
    rw [abs_div, abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
      abs_of_pos (by linarith : 0 < 3 - Real.sqrt 2),
      abs_of_pos (by linarith : 0 < Real.sqrt 8)]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let t : ℝ := (1 - c) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_lt.mp hc_abs).2]
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith [(abs_lt.mp hc_abs).1]
  let u : EuclideanSpace ℝ (Fin 3) := (1 - t) • nP + t • nM
  have hu_eq : u = vec3G (Real.sqrt 2) b c := by
    dsimp [u, nP, nM, k, t]
    ext i; fin_cases i <;> simp [vec3G] <;> ring
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (· 0) h0
    rw [hu_eq, (vec3G_apply _ _ _).1] at h0'
    simp only [PiLp.zero_apply] at h0'
    linarith
  have hle_u : ∀ z ∈ lensBody3D, ⟪u, z⟫ ≤ ⟪u, k⟫ := fun z hz ↦ by
    have h1 := closedBall_inner_sub_le hnP_norm (mem_lensBody3D_iff.mp hz).2
    have h2 := closedBall_inner_sub_le hnM_norm (mem_lensBody3D_iff.mp hz).1
    have hsub : ⟪u, z - k⟫ ≤ 0 := by
      dsimp [u]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ht1 h1) (mul_nonpos_of_nonneg_of_nonpos ht0 h2)
    rw [inner_sub_right] at hsub; linarith
  have hux : ⟪u, x⟫ = ⟪u, k⟫ := by
    rw [hu_eq]; dsimp [x, k]; rw [vec3G_inner, vec3G_inner]
    have hc_mul : c * (sgn * Real.sqrt 8) = 3 - Real.sqrt 2 := by
      dsimp [c]; field_simp; exact hsgn2
    rw [hc_mul, show Real.sqrt 2 * Real.sqrt 2 = Real.sqrt 2 ^ 2 by ring, hsq2,
      show b * b = b ^ 2 by ring, hb2]; ring
  exact mem_graze_of_supporting hK.isConvexBody hxK hu_ne hkK hle_u hux

private lemma graze_neg_of_isSymmetricAbout_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hsym : IsSymmetricAbout (0 : E) K) (x : E) :
    graze K (-x) = -graze K x := by
  have hnegK : -K = K := isSymmetricAbout_zero_iff.mp hsym
  have hfrK : -frontier K = frontier K := by
    calc -frontier K = (Homeomorph.neg E) '' frontier K := by
          simp [Homeomorph.neg, image_neg_eq_neg]
      _ = frontier (-K) := by
          simpa [Homeomorph.neg, image_neg_eq_neg] using (Homeomorph.neg E).image_frontier K
      _ = frontier K := by rw [hnegK]
  rw [graze_def, graze_def]
  calc supportDoubleCone K (-x) ∩ frontier K
      = supportDoubleCone (-K) (-x) ∩ (-frontier K) := by rw [hnegK, hfrK]
    _ = (-supportDoubleCone K x) ∩ (-frontier K) := by rw [supportDoubleCone_neg]
    _ = -(supportDoubleCone K x ∩ frontier K) := by ext z; simp

/-- **Lemma 7 proof-step counterexample (`conos_simetricos.tex:257`)**: on the non-smooth
strictly convex body `lensBody3D` enclosed by `Metric.sphere 0 3` (which satisfies all standing
hypotheses of Theorem 1, with unit-ratio inverse homothety `IsInverseHomotheticWith 0 1` between
`graze K x` and `graze K y`), the exterior points $x = (1, 0, \sqrt{8})$ and
$\bar{x} = (1, 0, -\sqrt{8})$ share two distinct graze points $(\sqrt{2}, \pm 1, 0)$ yet admit no
common supporting hyperplane of `lensBody3D` containing both $x$ and $\bar{x}$. -/
theorem not_common_supportingHyperplane_of_nontrivial_graze_inter :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 3)), ∃ x y xbar ybar p q : EuclideanSpace ℝ (Fin 3),
      IsStrictlyConvexBody K ∧ IsEmbeddedSphereOfDim 3 L ∧ K ⊆ TauCeti.filledHull L \ L ∧
      (∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ r : EuclideanSpace ℝ (Fin 3),
        supportDoubleCone K w = r +ᵥ supportDoubleCone K z) ∧
      x ∈ L ∧ y ∈ L ∧ y ≠ x ∧ xbar ∈ L ∧ ybar ∈ L ∧ ybar ≠ xbar ∧
      supportDoubleCone K y = p +ᵥ supportDoubleCone K x ∧
      supportDoubleCone K ybar = q +ᵥ supportDoubleCone K xbar ∧
      (∃ c : EuclideanSpace ℝ (Fin 3), IsInverseHomotheticWith c 1 (graze K x) (graze K y)) ∧
      (graze K x ∩ graze K xbar).Nontrivial ∧
      ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
        TauCeti.PDE.IsSupportingHyperplane K P ∧ x ∈ P ∧ xbar ∈ P := by
  have hK := joint_nonvacuous_nonSmooth_lens_3d.1
  have hL := joint_nonvacuous_nonSmooth_lens_3d.2.1.1
  have hencl := joint_nonvacuous_nonSmooth_lens_3d.2.1.2
  have hcone_raw := joint_nonvacuous_nonSmooth_lens_3d.2.2.1
  have hcone : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
      ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3, w ≠ z ∧
        ∃ r : EuclideanSpace ℝ (Fin 3),
          supportDoubleCone lensBody3D w = r +ᵥ supportDoubleCone lensBody3D z := fun z hz ↦ by
    obtain ⟨w, hwL, r, hwz, _, hC⟩ := hcone_raw z hz
    exact ⟨w, hwL, hwz, r, hC⟩
  let x := vec3G 1 0 (Real.sqrt 8)
  let xbar := vec3G 1 0 (-Real.sqrt 8)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hx_norm : ‖x‖ = 3 := norm_eq_of_sq_eq (by norm_num) (by
    dsimp [x]; rw [vec3G_norm_sq, hsq8]; norm_num)
  have hxbar_norm : ‖xbar‖ = 3 := norm_eq_of_sq_eq (by norm_num) (by
    dsimp [xbar]; rw [vec3G_norm_sq, neg_sq, hsq8]; norm_num)
  have hxL : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3 :=
    mem_sphere_zero_iff_norm.mpr hx_norm
  have hxbarL : xbar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3 :=
    mem_sphere_zero_iff_norm.mpr hxbar_norm
  obtain ⟨y, hyL, hyx, p, hC⟩ := hcone x hxL
  obtain ⟨ybar, hybarL, hyxbar, q, hCbar⟩ := hcone xbar hxbarL
  obtain ⟨c₀, hc₀K, hc₀L⟩ := areConcentricSymmetric_iff.mp joint_nonvacuous_nonSmooth_lens_3d.2.2.2
  have hc₀0 : c₀ = 0 := eq_of_isSymmetricAbout_of_isBounded (hL.nonempty (by omega)) hL.isBounded
    hc₀L (isSymmetricAbout_iff_forall.mpr fun z hz ↦ by
      simpa only [smul_zero, zero_sub, mem_sphere_zero_iff_norm, norm_neg] using hz)
  have hsymK : IsSymmetricAbout (0 : EuclideanSpace ℝ (Fin 3)) lensBody3D := hc₀0 ▸ hc₀K
  have hy_eq : y = -x := by
    simpa only [smul_zero, zero_sub] using eq_sub_of_isSymmetricAbout_of_supportDoubleCone_eq_vadd
      (by omega) hK.isConvexBody hsymK (fun h ↦ (hencl h).2 hxL) (fun h ↦ (hencl h).2 hyL) hyx hC
  have hratio : ∃ c : EuclideanSpace ℝ (Fin 3),
      IsInverseHomotheticWith c 1 (graze lensBody3D x) (graze lensBody3D y) := by
    refine ⟨0, isInverseHomotheticWith_one_iff.mpr ?_⟩
    rw [hy_eq, graze_neg_of_isSymmetricAbout_zero hsymK x]
    simp [Set.image_neg_eq_neg]
  refine ⟨lensBody3D, Metric.sphere 0 3, x, y, xbar, ybar, p, q, hK, hL, hencl, hcone,
    hxL, hyL, hyx, hxbarL, hybarL, hyxbar, hC, hCbar, hratio, ?_, ?_⟩
  · refine ⟨vec3G (Real.sqrt 2) 1 0,
      ⟨by simpa [x] using lens_ridge_graze_mem (Or.inl rfl) (Or.inl rfl),
       by simpa [xbar] using lens_ridge_graze_mem (Or.inl rfl) (Or.inr rfl)⟩,
      vec3G (Real.sqrt 2) (-1) 0,
      ⟨by simpa [x] using lens_ridge_graze_mem (Or.inr rfl) (Or.inl rfl),
       by simpa [xbar] using lens_ridge_graze_mem (Or.inr rfl) (Or.inr rfl)⟩,
      fun hEq ↦ by
        have h1 := congrArg (· 1) hEq
        rw [(vec3G_apply _ _ _).2.1, (vec3G_apply _ _ _).2.1] at h1; norm_num at h1⟩
  · rintro ⟨P, hP, hxP, hxbarP⟩
    obtain ⟨u, α, hu, rfl, hle, _⟩ :=
      (TauCeti.PDE.isSupportingHyperplane_iff lensBody3D P).mp hP
    have hmid_mem : ⟪u, midpoint ℝ x xbar⟫ = α := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, real_inner_smul_right, inner_add_right,
        show ⟪u, x⟫ = α from hxP, show ⟪u, xbar⟫ = α from hxbarP]; ring
    have hmid_eq : midpoint ℝ x xbar = vec3G 1 0 0 := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      ext i; fin_cases i <;> simp [x, xbar, vec3G]; ring
    have hmid_int : midpoint ℝ x xbar ∈ interior lensBody3D := by
      rw [hmid_eq, lensBody3D_def, interior_inter]
      refine ⟨ball_subset_interior_closedBall ?_, ball_subset_interior_closedBall ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hsq : ‖vec3G 1 0 0 - EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 = 2 := by
          rw [show vec3G 1 0 0 - EuclideanSpace.single 2 (1 : ℝ) = vec3G 1 0 (-1) by
            simp [vec3G]; module, vec3G_norm_sq]; norm_num
        nlinarith [norm_nonneg (vec3G 1 0 0 - EuclideanSpace.single 2 (1 : ℝ))]
      · rw [mem_ball, dist_eq_norm]
        have hsq : ‖vec3G 1 0 0 - -EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 = 2 := by
          rw [show vec3G 1 0 0 - -EuclideanSpace.single 2 (1 : ℝ) = vec3G 1 0 1 by
            simp [vec3G], vec3G_norm_sq]; norm_num
        nlinarith [norm_nonneg (vec3G 1 0 0 - -EuclideanSpace.single 2 (1 : ℝ))]
    linarith [inner_lt_of_mem_interior_of_supportingHyperplane hu hle hmid_int]

/-- **Lemma 8 proof-step counterexample (`conos_simetricos.tex:267`)**: for
$K = \overline{B}_1(0) \subset \mathbb{R}^3$ and a centrally symmetric star-shaped embedded
$2$-sphere $L$ enclosing $K$ (satisfying the standing opposite-cone hypothesis of Theorem 1),
two distinct points $u \in \mathrm{unitRatioLocus}\;K\;L$ and $a \in L$ can satisfy
$[u, a] \cap K = \emptyset$ while $\Omega_a \cap \Omega_u = \emptyset$. -/
theorem not_graze_inter_nonempty_of_disjoint_segment :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 3)), ∃ u a : EuclideanSpace ℝ (Fin 3),
      IsStrictlyConvexBody K ∧ IsEmbeddedSphereOfDim 3 L ∧ K ⊆ TauCeti.filledHull L \ L ∧
      (∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ p : EuclideanSpace ℝ (Fin 3),
        supportDoubleCone K w = p +ᵥ supportDoubleCone K z) ∧
      u ∈ L ∧ u ∈ unitRatioLocus K L ∧ a ∈ L ∧ a ≠ u ∧
      Disjoint (segment ℝ u a) K ∧ Disjoint (graze K a) (graze K u) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
  let v₁ : EuclideanSpace ℝ (Fin 3) := vec3G 0 0 1
  let v₂ : EuclideanSpace ℝ (Fin 3) := vec3G (1 / 4) 0 (Real.sqrt 15 / 4)
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hv₁_norm : ‖v₁‖ = 1 :=
    norm_eq_of_sq_eq zero_le_one (by dsimp [v₁]; rw [vec3G_norm_sq]; norm_num)
  have hv₂_norm : ‖v₂‖ = 1 := norm_eq_of_sq_eq zero_le_one (by
    dsimp [v₂]; rw [vec3G_norm_sq]; ring_nf; rw [hsq15]; norm_num)
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    (11 / 10 : ℝ) + (9 / 10 : ℝ) * max (max 0 (1 - 5 * ‖v - v₁‖)) (max 0 (1 - 5 * ‖v + v₁‖))
  have hρ_cont : Continuous ρ := by fun_prop
  have hρ_symm : ∀ v, ρ (-v) = ρ v := fun v ↦ by
    dsimp [ρ]
    rw [show ‖-v - v₁‖ = ‖v + v₁‖ by rw [← norm_neg]; congr 1; module,
      show ‖-v + v₁‖ = ‖v - v₁‖ by rw [← norm_neg]; congr 1; module, max_comm]
  have hρ_ge : ∀ v, (11 / 10 : ℝ) ≤ ρ v := fun v ↦ by
    dsimp [ρ]
    have hmax : (0 : ℝ) ≤ max (max 0 (1 - 5 * ‖v - v₁‖)) (max 0 (1 - 5 * ‖v + v₁‖)) :=
      le_trans (le_max_left (0 : ℝ) _) (le_max_left _ _)
    linarith
  have hρ_le : ∀ v, ρ v ≤ 2 := fun v ↦ by
    dsimp [ρ]
    have hmax : max (max 0 (1 - 5 * ‖v - v₁‖)) (max 0 (1 - 5 * ‖v + v₁‖)) ≤ 1 :=
      max_le (max_le zero_le_one (by linarith [norm_nonneg (v - v₁)]))
        (max_le zero_le_one (by linarith [norm_nonneg (v + v₁)]))
    linarith
  have hρ₁ : ρ v₁ = 2 := by
    dsimp [ρ]
    have hnorm2 : ‖v₁ + v₁‖ = 2 := by
      rw [show v₁ + v₁ = (2 : ℝ) • v₁ by module, norm_smul, Real.norm_of_nonneg zero_le_two,
        hv₁_norm, mul_one]
    rw [sub_self, norm_zero, hnorm2]
    norm_num
  have hv₂_dist : 1 / 4 ≤ ‖v₂ - v₁‖ := by
    have h0 := PiLp.norm_apply_le (v₂ - v₁) 0
    have hsub : (v₂ - v₁) 0 = 1 / 4 := by simp [v₂, v₁, vec3G]
    rwa [hsub, Real.norm_of_nonneg (by norm_num)] at h0
  have hv₂_add_dist : 1 ≤ ‖v₂ + v₁‖ := by
    have h2 := PiLp.norm_apply_le (v₂ + v₁) 2
    have hadd : (v₂ + v₁) 2 = Real.sqrt 15 / 4 + 1 := by simp [v₂, v₁, vec3G]
    have hnonneg : 0 ≤ Real.sqrt 15 / 4 + 1 := by positivity
    rw [hadd, Real.norm_of_nonneg hnonneg] at h2
    linarith [Real.sqrt_nonneg 15]
  have hρ₂ : ρ v₂ = 11 / 10 := by
    dsimp [ρ]
    have h1 : max (0 : ℝ) (1 - 5 * ‖v₂ - v₁‖) = 0 := max_eq_left (by linarith)
    have h2 : max (0 : ℝ) (1 - 5 * ‖v₂ + v₁‖) = 0 := max_eq_left (by linarith)
    rw [h1, h2, max_self]; norm_num
  let α : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ ρ v.1 • v.1
  let L : Set (EuclideanSpace ℝ (Fin 3)) := Set.range α
  have hα_norm : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖α v‖ = ρ v.1 := fun v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hρ_ge v.1]),
      mem_sphere_zero_iff_norm.mp v.2, mul_one]
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hα_inj : Function.Injective α := fun w₁ w₂ hEq ↦ by
    have hρ_eq : ρ w₁.1 = ρ w₂.1 := by rw [← hα_norm w₁, ← hα_norm w₂, hEq]
    have hne : ρ w₁.1 ≠ 0 := by linarith [hρ_ge w₁.1]
    exact Subtype.ext (smul_right_injective _ hne (by simpa [α, hρ_eq] using hEq))
  have hL : IsEmbeddedSphereOfDim 3 L :=
    isEmbeddedSphereOfDim_iff.mpr
      ⟨α, ((hρ_cont.comp continuous_subtype_val).smul
        continuous_subtype_val).isClosedEmbedding hα_inj |>.isEmbedding, rfl⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ ρ (‖w‖⁻¹ • w)
  have hg_cont : ∀ {z : EuclideanSpace ℝ (Fin 3)}, z ≠ 0 → ContinuousAt g z := fun {z} hz0 ↦
    hρ_cont.continuousAt.comp
      ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hz0)).smul continuousAt_id)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | z = 0 ∨ (z ≠ 0 ∧ ‖z‖ < g z)}
  have hball_U : ball (0 : EuclideanSpace ℝ (Fin 3)) (11 / 10) ⊆ U := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl rfl
    · exact Or.inr ⟨hz0, (mem_ball_zero_iff.mp hz).trans_le (hρ_ge _)⟩
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Filter.mem_of_superset
        (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 11 / 10)) hball_U
    · have hz_lt : 0 < g z - ‖z‖ := sub_pos.mpr (hz.resolve_left hz0).2
      have hlt_nhds : ∀ᶠ w in 𝓝 z, ‖w‖ < g w := by
        filter_upwards [((hg_cont hz0).sub continuousAt_id.norm).eventually
          (Ioi_mem_nhds hz_lt)] with w hw
        exact sub_pos.mp hw
      filter_upwards [isOpen_ne.mem_nhds hz0, hlt_nhds] with w hw0 hwlt
      exact Or.inr ⟨hw0, hwlt⟩
  have hU_bdd : Bornology.IsBounded U :=
    (isBounded_closedBall : Bornology.IsBounded
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)).subset fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      rcases hz with rfl | ⟨_, hlt⟩
      · norm_num
      · exact hlt.le.trans (hρ_le _)
  have hU_fr : frontier U ⊆ L := fun z hz ↦ by
    have hz_cl : z ∈ closure U := hz.1
    have hz_notU : z ∉ U := hU_open.interior_eq ▸ hz.2
    have hz0 : z ≠ 0 := fun h0 ↦ hz_notU (h0 ▸ Or.inl rfl)
    have hz_le : ‖z‖ ≤ g z := not_lt.mp fun hgt ↦ by
      have hlt_nhds : ∀ᶠ w in 𝓝 z, g w < ‖w‖ := by
        filter_upwards [(continuousAt_id.norm.sub (hg_cont hz0)).eventually
          (Ioi_mem_nhds (sub_pos.mpr hgt))] with w hw
        exact sub_pos.mp hw
      obtain ⟨w, hw_lt, hwU⟩ := ((hlt_nhds.and (isOpen_ne.mem_nhds hz0)).and_frequently
        (mem_closure_iff_frequently.mp hz_cl)).exists
      rcases hwU with rfl | ⟨_, hwU⟩
      · exact hw_lt.2 rfl
      · linarith [hw_lt.1]
    have hz_ge : g z ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz_notU (Or.inr ⟨hz0, hlt⟩)
    have hz_eq : ρ (‖z‖⁻¹ • z) = ‖z‖ := (le_antisymm hz_le hz_ge).symm
    have hunit_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    refine ⟨⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr hunit_norm⟩, ?_⟩
    dsimp [α]; rw [hz_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
  have hKL : K ⊆ TauCeti.filledHull L \ L := fun z hz ↦ by
    refine ⟨TauCeti.subset_filledHull_of_frontier_subset hU_bdd hU_fr
      (hball_U (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz]))), ?_⟩
    rintro ⟨v, rfl⟩
    have hnorm := hα_norm v
    linarith [hρ_ge v.1, mem_closedBall_zero_iff.mp hz]
  let u : EuclideanSpace ℝ (Fin 3) := α ⟨v₁, mem_sphere_zero_iff_norm.mpr hv₁_norm⟩
  let a : EuclideanSpace ℝ (Fin 3) := α ⟨v₂, mem_sphere_zero_iff_norm.mpr hv₂_norm⟩
  have hu_eq : u = vec3G 0 0 2 := by
    dsimp [u, α]; rw [hρ₁]
    ext i; fin_cases i <;> simp [v₁, vec3G]
  have ha_eq : a = vec3G (11 / 40) 0 (11 * Real.sqrt 15 / 40) := by
    dsimp [a, α]; rw [hρ₂]
    ext i; fin_cases i <;> simp [v₂, vec3G] <;> ring
  have hau : a ≠ u := fun hEq ↦ by
    have h0 := congrArg (· 0) hEq
    rw [ha_eq, hu_eq, (vec3G_apply _ _ _).1, (vec3G_apply _ _ _).1] at h0
    norm_num at h0
  have hlt_a2 : 1 < a 2 := by
    rw [ha_eq, (vec3G_apply _ _ _).2.2]
    have h15 : (40 / 11 : ℝ) < Real.sqrt 15 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40 / 11)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdisj_seg : Disjoint (segment ℝ u a) K := Set.disjoint_left.mpr fun z hz_seg hzK ↦ by
    rw [segment_eq_image'] at hz_seg
    obtain ⟨t, ht, rfl⟩ := hz_seg
    have hu2 : u 2 = 2 := by rw [hu_eq, (vec3G_apply _ _ _).2.2]
    have h2_gt : 1 < (u + t • (a - u)) 2 := by
      change 1 < u 2 + t * (a 2 - u 2)
      rw [hu2]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · norm_num
      · have hmul : 0 < t * a 2 - t := by nlinarith [ht_pos, hlt_a2]
        rw [mul_sub]; linarith [ht.2]
    have hle1 : |(u + t • (a - u)) 2| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (u + t • (a - u)) (2 : Fin 3)).trans (mem_closedBall_zero_iff.mp hzK)
    linarith [(abs_le.mp hle1).2]
  have hK_ball : IsStrictlyConvexBody K := isStrictlyConvexBody_closedBall 0 zero_lt_one
  have hgraze_ball : ∀ {x k : EuclideanSpace ℝ (Fin 3)}, x ∉ K → k ∈ graze K x →
      ‖k‖ = 1 ∧ ⟪k, x⟫ = 1 := fun {x k} hxK hk ↦ by
    obtain ⟨hkK, w, hw_sph, hle, heq⟩ :=
      (mem_graze_iff_exists_supporting_unit (by norm_num : 2 ≤ 3) hK_ball.isConvexBody hxK).mp hk
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hwk1 : ⟪w, k⟫ = 1 := by
      have h1 : 1 ≤ ⟪w, k⟫ := by
        calc (1 : ℝ) = ‖w‖ ^ 2 := by rw [hw_norm, one_pow]
          _ = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
          _ ≤ ⟪w, k⟫ := hle w (mem_closedBall_zero_iff.mpr hw_norm.le)
      have h2 : ⟪w, k⟫ ≤ 1 := (real_inner_le_norm w k).trans (by
        rw [hw_norm, one_mul]; exact mem_closedBall_zero_iff.mp hkK)
      exact le_antisymm h2 h1
    have hkw_sub : ‖k - w‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm, real_inner_comm w k] at *
      have hk_le := mem_closedBall_zero_iff.mp hkK
      nlinarith [norm_nonneg k]
    have hkw : k = w :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hkw_sub (sq_nonneg _))))
    exact ⟨hkw ▸ hw_norm, by rw [hkw, heq]; exact hwk1⟩
  have hdisj_gr : Disjoint (graze K a) (graze K u) := Set.disjoint_left.mpr fun k hka hku ↦ by
    obtain ⟨hk_norm, hka_in⟩ := hgraze_ball (fun h ↦ (hKL h).2 ⟨_, rfl⟩) hka
    obtain ⟨_, hku_in⟩ := hgraze_ball (fun h ↦ (hKL h).2 ⟨_, rfl⟩) hku
    have hk_vec : k = vec3G (k 0) (k 1) (k 2) := by
      ext i; fin_cases i <;> simp [vec3G]
    have hk2 : k 2 = 1 / 2 := by
      have hinner : ⟪k, u⟫ = 2 * k 2 := by
        conv_lhs => rw [hk_vec, hu_eq]
        rw [vec3G_inner]; ring
      linarith
    have hk0_le : k 0 ≤ 1 :=
      (abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le k 0).trans hk_norm.le)).2
    have hsq15_lt : Real.sqrt 15 < 4 := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hka_lt : ⟪k, a⟫ < 1 := by
      have hinner : ⟪k, a⟫ = k 0 * (11 / 40) + k 2 * (11 * Real.sqrt 15 / 40) := by
        conv_lhs => rw [hk_vec, ha_eq]
        rw [vec3G_inner]; ring
      rw [hinner, hk2]; nlinarith
    linarith
  have hsymK : IsSymmetricAbout (0 : EuclideanSpace ℝ (Fin 3)) K :=
    isSymmetricAbout_zero_iff.mpr (by ext w; simp [K])
  have hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ p : EuclideanSpace ℝ (Fin 3),
      supportDoubleCone K w = p +ᵥ supportDoubleCone K z := by
    rintro z ⟨v, rfl⟩
    have hneg_v : -v.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa only [mem_sphere_zero_iff_norm, norm_neg] using v.2
    have hneg_eq : α ⟨-v.1, hneg_v⟩ = -α v := by
      dsimp [α]; rw [hρ_symm, smul_neg]
    have hne : -α v ≠ α v := fun hEq ↦ by
      have h0 : (2 : ℝ) • α v = 0 := by
        calc (2 : ℝ) • α v = α v - (-α v) := by module
          _ = 0 := by rw [hEq, sub_self]
      have hz0 : α v = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
      have hnorm := hα_norm v
      rw [hz0, norm_zero] at hnorm
      linarith [hρ_ge v.1]
    refine ⟨-α v, ⟨⟨-v.1, hneg_v⟩, hneg_eq⟩, hne, -(2 • α v), ?_⟩
    simpa only [smul_zero, zero_sub] using supportDoubleCone_isSymmetricAbout hsymK (α v)
  have huL : u ∈ L := ⟨_, rfl⟩
  have hu_locus : u ∈ unitRatioLocus K L := by
    refine mem_unitRatioLocus_iff.mpr ⟨huL, fun y hyL hyu ⟨p, hp⟩ ↦ ?_⟩
    have hy_eq : y = -u := by
      simpa only [smul_zero, zero_sub] using eq_sub_of_isSymmetricAbout_of_supportDoubleCone_eq_vadd
        (by omega) hK_ball.isConvexBody hsymK (fun h ↦ (hKL h).2 huL) (fun h ↦ (hKL h).2 hyL) hyu hp
    refine ⟨0, isInverseHomotheticWith_one_iff.mpr ?_⟩
    rw [hy_eq, graze_neg_of_isSymmetricAbout_zero hsymK u]
    simp [Set.image_neg_eq_neg]
  exact ⟨K, L, u, a, hK_ball, hL, hKL, hcone, huL, hu_locus, ⟨_, rfl⟩, hau, hdisj_seg, hdisj_gr⟩

end Papers.arxiv_2108_01732
