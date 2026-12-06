module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360v1, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00360.SyncAlgorithm
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.Linter.Style
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Diffeomorphism Property and Critical-Point Differential of `hSM`

Formalization of `Lemma 4.3` (`bare_jrnl.tex:1176-1196`), distributed
consequences via `Lemma 4.1`, the tangent-space isometric identification on
`(S^{p'})^n`, and the explicit block Gauss–Seidel differential recursion at critical points
for *Distributed synchronous and asynchronous algorithms for semi-definite programming with
diagonal constraints* (`arXiv:2104.00360v1`).

Use `open scoped Papers.arxiv_2104_00360` when taking norms or linear operations directly on
`TangentSpace (sphereProdModel p' n) V` or `{U // IsTangentConfig V U}`.

## Main declarations

- `Papers.arxiv_2104_00360.sphereProdModel`: product sphere model
  `ModelWithCorners.pi (fun _ : Fin n ↦ 𝓡 p')` on `SphereConfig (p' + 1) n`.
- `Papers.arxiv_2104_00360.gsCoordDiffeo`: coordinate Gauss–Seidel diffeomorphism `ψ_i` on
  `SphereConfig (p' + 1) n` with explicit smooth inverse.
- `Papers.arxiv_2104_00360.hSM_diffeo`, `Papers.arxiv_2104_00360.coe_hSM_diffeo_apply`,
  `Papers.arxiv_2104_00360.hSM_diffeo_distributed`: global diffeomorphism `hSM`
  (`Lemma 4.3`) and its distributed realization via `dsaStep`.
- `Papers.arxiv_2104_00360.tangentConfigSubmodule`,
  `Papers.arxiv_2104_00360.configTangentEquiv`,
  `Papers.arxiv_2104_00360.dhSM_tangent`,
  `Papers.arxiv_2104_00360.dhSM_tangent_bijective`,
  `Papers.arxiv_2104_00360.coe_configTangentEquiv_dhSM_tangent_apply`: tangent-space
  identification and exact block Gauss–Seidel differential recursion at a critical point `V*`.

## Source correspondence

- `bare_jrnl.tex`:
  `Lemma 4.3` (`bare_jrnl.tex:1176-1196`), `Lemma 4.1`, and the
  tangent-space Jacobian `Dh_{SM}(V*)` used in `Definition 4.1` and
  `Lemma 4.2` (`bare_jrnl.tex:1136-1159`).

## Formalization Notes

- `hSM_diffeo_distributed` and `hSM_diffeo_distributed_iterate` inherit the local zero-diagonal
  hypothesis `∀ i j, d.Mbar i j j = 0` from `cmp_lem` (`Lemma 4.1`); see
  `Papers.arxiv_2104_00360.cmp_lem_without_local_diag_counterexample`.
-/

public section

open Matrix Set
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2104_00360

section ProductSphereManifold

/-- Product model with corners `ModelWithCorners.pi (fun _ : Fin n ↦ 𝓡 p')` for the product
sphere manifold `SphereConfig (p' + 1) n = (S^{p'})^n`. -/
@[nolint defsWithUnderscore] noncomputable abbrev sphereProdModel (p' n : ℕ) :=
  ModelWithCorners.pi (fun _ : Fin n ↦ 𝓡 p')

end ProductSphereManifold

section GaussSeidelCoordDiffeo

private noncomputable def gsCoordBias {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n) (V : SphereConfig p n) : EuclideanSpace ℝ (Fin p) :=
  θ i • ∑ l : Fin n with l ≠ i, M i l • (V l : EuclideanSpace ℝ (Fin p))

private lemma gsCoordBias_norm_le {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i) (V : SphereConfig p n) :
    ‖gsCoordBias M θ i V‖ ≤ θ i * ∑ l : Fin n with l ≠ i, |M i l| := by
  rw [gsCoordBias, norm_smul, Real.norm_eq_abs, abs_of_pos hθi]
  refine mul_le_mul_of_nonneg_left ?_ hθi.le
  calc ‖∑ l : Fin n with l ≠ i, M i l • (V l : EuclideanSpace ℝ (Fin p))‖
      ≤ ∑ l : Fin n with l ≠ i, ‖M i l • (V l : EuclideanSpace ℝ (Fin p))‖ := norm_sum_le _ _
    _ = ∑ l : Fin n with l ≠ i, |M i l| := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]

private lemma gsCoordBias_norm_lt_one {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig p n) :
    ‖gsCoordBias M θ i V‖ < 1 :=
  lt_of_le_of_lt (gsCoordBias_norm_le M θ i hθi.1 V) hθi.2

private lemma gsCoordBias_sub_pos {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig p n) :
    0 < ‖(V i : EuclideanSpace ℝ (Fin p)) - gsCoordBias M θ i V‖ := by
  have hlt := gsCoordBias_norm_lt_one M θ i hθi V
  have htri := norm_sub_norm_le (V i : EuclideanSpace ℝ (Fin p)) (gsCoordBias M θ i V)
  rw [norm_coe_sphereVec] at htri
  linarith

private lemma gsCoordBias_update {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (V : SphereConfig p n) (w : SphereVec p) :
    gsCoordBias M θ i (Function.update V i w) = gsCoordBias M θ i V := by
  rw [gsCoordBias, gsCoordBias]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  rw [Function.update_of_ne hl]

private noncomputable def gsCoordInvScalar {p : ℕ}
    (u c : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -⟪c, u⟫_ℝ + Real.sqrt (⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2)

private lemma gsCoordInvScalar_radicand_pos {p : ℕ} {c : EuclideanSpace ℝ (Fin p)}
    (hc : ‖c‖ < 1) (u : EuclideanSpace ℝ (Fin p)) :
    0 < ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 := by
  have h1 : ‖c‖ ^ 2 < 1 := by nlinarith [norm_nonneg c]
  nlinarith [sq_nonneg ⟪c, u⟫_ℝ]

private lemma gsCoordInvScalar_pos {p : ℕ} {c : EuclideanSpace ℝ (Fin p)}
    (hc : ‖c‖ < 1) (u : EuclideanSpace ℝ (Fin p)) :
    0 < gsCoordInvScalar u c := by
  rw [gsCoordInvScalar]
  have hrad : ⟪c, u⟫_ℝ ^ 2 < ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 := by
    have h1 : ‖c‖ ^ 2 < 1 := by nlinarith [norm_nonneg c]
    linarith
  have hsq : |⟪c, u⟫_ℝ| < Real.sqrt (⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad
  linarith [neg_abs_le ⟪c, u⟫_ℝ, le_abs_self ⟪c, u⟫_ℝ]

private noncomputable def gsCoordInvVec {p : ℕ}
    (u c : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  c + gsCoordInvScalar u c • u

private lemma gsCoordInvVec_norm_eq_one {p : ℕ} {u c : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (hc : ‖c‖ < 1) :
    ‖gsCoordInvVec u c‖ = 1 := by
  let t := gsCoordInvScalar u c
  have hrad_nn : 0 ≤ ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 :=
    (gsCoordInvScalar_radicand_pos hc u).le
  have ht_sq : (t + ⟪c, u⟫_ℝ) ^ 2 = ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 := by
    have hteq : t + ⟪c, u⟫_ℝ = Real.sqrt (⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2) := by
      simp only [t, gsCoordInvScalar]
      ring
    rw [hteq, Real.sq_sqrt hrad_nn]
  have hnorm_sq : ‖gsCoordInvVec u c‖ ^ 2 = 1 := by
    rw [gsCoordInvVec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one,
      real_inner_smul_right]
    have ht_nn : 0 ≤ t := (gsCoordInvScalar_pos hc u).le
    rw [abs_of_nonneg ht_nn]
    nlinarith [ht_sq]
  nlinarith [norm_nonneg (gsCoordInvVec u c)]

private lemma gsCoordInv_left_inv_coord {p : ℕ} {v c : EuclideanSpace ℝ (Fin p)}
    (hv : ‖v‖ = 1) (hc : ‖c‖ < 1) :
    gsCoordInvVec (normalizeVec (v - c)) c = v := by
  let y := ‖v - c‖
  have hy_ge : 1 - ‖c‖ ≤ y := by have h := norm_sub_norm_le v c; rwa [hv] at h
  have hy_pos : 0 < y := by linarith
  let u := normalizeVec (v - c)
  have hu_smul : y • u = v - c := by
    rw [show u = normalizeVec (v - c) from rfl, normalizeVec_def, smul_smul,
      mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = normalizeVec (v - c) from rfl, normalizeVec_def, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hy_pos.ne'
  have hy_mul_pos : 0 < y * (y + ⟪c, u⟫_ℝ) := by
    have h1 : y * (y + ⟪c, u⟫_ℝ) = ⟪v - c, v - c⟫_ℝ + ⟪c, v - c⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, ← hu_smul, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos hy_pos, hu_norm, mul_one]; ring
    have h2 : ⟪v - c, v - c⟫_ℝ + ⟪c, v - c⟫_ℝ = ⟪v, v⟫_ℝ - ⟪v, c⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v c]; ring
    have hinner : ⟪v, c⟫_ℝ ≤ ‖c‖ := by
      have h := abs_real_inner_le_norm v c; rw [hv, one_mul] at h; exact (le_abs_self _).trans h
    rw [h1, h2, real_inner_self_eq_norm_sq, hv, one_pow]; linarith
  have hy_plus_pos : 0 < y + ⟪c, u⟫_ℝ := by nlinarith
  have hsq : (y + ⟪c, u⟫_ℝ) ^ 2 = ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 := by
    have h1 : (1 : ℝ) = ‖c + y • u‖ ^ 2 := by
      rw [show c + y • u = v from by rw [hu_smul]; abel, hv, one_pow]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hy_pos, hu_norm, mul_one,
      real_inner_smul_right] at h1
    linarith
  have ht_eq : gsCoordInvScalar u c = y := by
    rw [gsCoordInvScalar, ← hsq, Real.sqrt_sq hy_plus_pos.le]; ring
  rw [gsCoordInvVec, ht_eq, hu_smul]; abel

private lemma gsCoordInv_right_inv_coord {p : ℕ} {u c : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (hc : ‖c‖ < 1) :
    normalizeVec (gsCoordInvVec u c - c) = u := by
  have hsub : gsCoordInvVec u c - c = gsCoordInvScalar u c • u := by
    rw [gsCoordInvVec]; abel
  have ht_pos : 0 < gsCoordInvScalar u c := gsCoordInvScalar_pos hc u
  rw [hsub, normalizeVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one,
    smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]

private lemma contMDiff_coordCoe {p' n : ℕ} (l : Fin n) :
    ContMDiff (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1))) ∞
      (fun V : SphereConfig (p' + 1) n ↦ (V l : EuclideanSpace ℝ (Fin (p' + 1)))) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact p'
  have hproj : ContMDiff (sphereProdModel p' n) (𝓡 p') ∞
      (fun V : SphereConfig (p' + 1) n ↦ V l) :=
    contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓡 p') (Mi := fun _ : Fin n ↦ SphereVec (p' + 1))
  exact (contMDiff_coe_sphere (m := ∞)).comp hproj

private lemma contMDiff_gsCoordBias {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n) :
    ContMDiff (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1))) ∞
      (gsCoordBias (p := p' + 1) M θ i) := by
  have hsum : ContMDiff (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1))) ∞
      (fun V : SphereConfig (p' + 1) n ↦
        ∑ l : Fin n with l ≠ i, M i l • (V l : EuclideanSpace ℝ (Fin (p' + 1)))) :=
    ContMDiff.sum fun l _ ↦
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ)) (M i l)).comp (contMDiff_coordCoe l)
  exact (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ)) (θ i)).comp hsum

private lemma contMDiff_gsCoordStep {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1) :
    ContMDiff (sphereProdModel p' n) (sphereProdModel p' n) ∞
      (fun V : SphereConfig (p' + 1) n ↦
        Function.update V i ⟨normalizeVec ((V i : EuclideanSpace ℝ (Fin (p' + 1))) -
          gsCoordBias M θ i V), by
          rw [Metric.mem_sphere, dist_zero_right, normalizeVec_def, norm_smul, norm_inv,
            norm_norm]
          exact inv_mul_cancel₀ (gsCoordBias_sub_pos M θ i hθi V).ne'⟩) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact p'
  rw [contMDiff_pi_iff]
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self]
    refine ContMDiff.codRestrict_sphere ?_ _
    intro V
    have hdenom : (V j : EuclideanSpace ℝ (Fin (p' + 1))) - gsCoordBias M θ j V ≠ 0 :=
      norm_ne_zero_iff.mp (gsCoordBias_sub_pos M θ j hθi V).ne'
    have hnorm : ContDiffAt ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (p' + 1)) ↦ ‖x‖⁻¹ • x)
        ((V j : EuclideanSpace ℝ (Fin (p' + 1))) - gsCoordBias M θ j V) :=
      ((contDiffAt_norm ℝ hdenom).inv (norm_ne_zero_iff.mpr hdenom)).smul contDiffAt_id
    have hnorm' : ContDiffAt ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (p' + 1)) ↦ normalizeVec x)
        ((V j : EuclideanSpace ℝ (Fin (p' + 1))) - gsCoordBias M θ j V) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin (p' + 1)) ↦ normalizeVec x) =
          fun x ↦ ‖x‖⁻¹ • x := funext fun x ↦ normalizeVec_def x
      rw [heq]
      exact hnorm
    exact hnorm'.contMDiffAt.comp V
      ((contMDiff_coordCoe j V).sub (contMDiff_gsCoordBias M θ j V))
  · simpa [Function.update_of_ne hji] using
      (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓡 p')
        (Mi := fun _ : Fin n ↦ SphereVec (p' + 1)) (i := j) (n := ∞))

private lemma contDiffAt_gsCoordInvVec {p : ℕ} {c u : EuclideanSpace ℝ (Fin p)}
    (hc : ‖c‖ < 1) :
    ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ gsCoordInvVec q.2 q.1)
      (c, u) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hcd_inner : ContDiff ℝ ∞ (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hcd_normsq : ContDiff ℝ ∞ (fun q : E × E ↦ ‖q.1‖ ^ 2) :=
    contDiff_fst.norm_sq ℝ
  have hcd_rad : ContDiff ℝ ∞ (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ ^ 2 + 1 - ‖q.1‖ ^ 2) :=
    ((hcd_inner.pow 2).add (contDiff_const (c := (1 : ℝ)))).sub hcd_normsq
  have hrad : ⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2 ≠ 0 :=
    (gsCoordInvScalar_radicand_pos hc u).ne'
  have hcd_sqrt : ContDiffAt ℝ ∞ (fun q : E × E ↦ √(⟪q.1, q.2⟫_ℝ ^ 2 + 1 - ‖q.1‖ ^ 2)) (c, u) :=
    hcd_rad.contDiffAt.sqrt hrad
  have hcd_eq : (fun q : E × E ↦ gsCoordInvVec q.2 q.1) =
      fun q : E × E ↦ q.1 + (-⟪q.1, q.2⟫_ℝ + √(⟪q.1, q.2⟫_ℝ ^ 2 + 1 - ‖q.1‖ ^ 2)) • q.2 := by
    funext q; rfl
  rw [hcd_eq]
  exact contDiff_fst.contDiffAt.add
    ((hcd_inner.neg.contDiffAt.add hcd_sqrt).smul contDiff_snd.contDiffAt)

private lemma contMDiff_gsCoordInv {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1) :
    ContMDiff (sphereProdModel p' n) (sphereProdModel p' n) ∞
      (fun W : SphereConfig (p' + 1) n ↦
        Function.update W i ⟨gsCoordInvVec (W i : EuclideanSpace ℝ (Fin (p' + 1)))
          (gsCoordBias M θ i W), by
          rw [Metric.mem_sphere, dist_zero_right]
          exact gsCoordInvVec_norm_eq_one (norm_coe_sphereVec (W i))
            (gsCoordBias_norm_lt_one M θ i hθi W)⟩) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact p'
  rw [contMDiff_pi_iff]
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self]
    refine ContMDiff.codRestrict_sphere ?_ _
    intro W
    let E := EuclideanSpace ℝ (Fin (p' + 1))
    let fInv : E × E → E := fun q ↦ gsCoordInvVec q.2 q.1
    have hcd_aux : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ fInv
        (gsCoordBias M θ j W, (W j : E)) :=
      (contDiffAt_gsCoordInvVec (u := (W j : E))
        (gsCoordBias_norm_lt_one M θ j hθi W)).contMDiffAt
    have hcomp : (fun x : SphereConfig (p' + 1) n ↦
        gsCoordInvVec (x j : E) (gsCoordBias M θ j x)) =
        fInv ∘ fun x : SphereConfig (p' + 1) n ↦ (gsCoordBias M θ j x, (x j : E)) := rfl
    rw [hcomp]
    exact hcd_aux.comp W
      ((contMDiff_gsCoordBias M θ j W).prodMk_space (contMDiff_coordCoe j W))
  · simpa [Function.update_of_ne hji] using
      (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓡 p')
        (Mi := fun _ : Fin n ↦ SphereVec (p' + 1)) (i := j) (n := ∞))

/-- Single-coordinate Gauss–Seidel diffeomorphism `ψ_i` on `SphereConfig (p' + 1) n` with
explicit smooth inverse from `[wang2017mixing, Lemma C.2]` (`bare_jrnl.tex:1184-1195`). -/
@[nolint defsWithUnderscore]
noncomputable def gsCoordDiffeo {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1) :
    SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n where
  toFun V := Function.update V i ⟨normalizeVec ((V i : EuclideanSpace ℝ (Fin (p' + 1))) -
      gsCoordBias M θ i V), by
    rw [Metric.mem_sphere, dist_zero_right, normalizeVec_def, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (gsCoordBias_sub_pos M θ i hθi V).ne'⟩
  invFun W := Function.update W i ⟨gsCoordInvVec (W i : EuclideanSpace ℝ (Fin (p' + 1)))
      (gsCoordBias M θ i W), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact gsCoordInvVec_norm_eq_one (norm_coe_sphereVec (W i))
      (gsCoordBias_norm_lt_one M θ i hθi W)⟩
  left_inv V := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · apply Subtype.ext; simp only [Function.update_self]; rw [gsCoordBias_update]
      exact gsCoordInv_left_inv_coord (norm_coe_sphereVec (V j))
        (gsCoordBias_norm_lt_one M θ j hθi V)
    · simp [Function.update_of_ne hji]
  right_inv W := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · apply Subtype.ext; simp only [Function.update_self]; rw [gsCoordBias_update]
      exact gsCoordInv_right_inv_coord (norm_coe_sphereVec (W j))
        (gsCoordBias_norm_lt_one M θ j hθi W)
    · simp [Function.update_of_ne hji]
  contMDiff_toFun := contMDiff_gsCoordStep M θ i hθi
  contMDiff_invFun := contMDiff_gsCoordInv M θ i hθi

@[simp]
theorem coe_gsCoordDiffeo_apply {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig (p' + 1) n) (j : Fin n) :
    (gsCoordDiffeo M θ i hθi V j : EuclideanSpace ℝ (Fin (p' + 1))) =
      gsCoordStep M θ i (configVecs V) j := by
  change (Function.update V i _ j : EuclideanSpace ℝ (Fin (p' + 1))) = _
  rcases eq_or_ne j i with rfl | hji
  · simp [Function.update_self, gsCoordBias]
  · rw [Function.update_of_ne hji, gsCoordStep_apply_ne M θ hji, configVecs_apply]

theorem configVecs_gsCoordDiffeo {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    configVecs (gsCoordDiffeo M θ i hθi V) = gsCoordStep M θ i (configVecs V) := by
  funext j
  rw [configVecs_apply, coe_gsCoordDiffeo_apply]

@[simp]
theorem gsCoordDiffeo_apply_ne {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig (p' + 1) n) {j : Fin n} (hji : j ≠ i) :
    gsCoordDiffeo M θ i hθi V j = V j := by
  apply Subtype.ext
  rw [coe_gsCoordDiffeo_apply, gsCoordStep_apply_ne M θ hji, configVecs_apply]

@[simp]
theorem coe_gsCoordDiffeo_symm_apply_self {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (W : SphereConfig (p' + 1) n) :
    ((gsCoordDiffeo M θ i hθi).symm W i : EuclideanSpace ℝ (Fin (p' + 1))) =
      let c := θ i • ∑ l : Fin n with l ≠ i, M i l • (W l : EuclideanSpace ℝ (Fin (p' + 1)))
      let u := (W i : EuclideanSpace ℝ (Fin (p' + 1)))
      c + (-⟪c, u⟫_ℝ + Real.sqrt (⟪c, u⟫_ℝ ^ 2 + 1 - ‖c‖ ^ 2)) • u := by
  change (Function.update W i _ i : EuclideanSpace ℝ (Fin (p' + 1))) = _
  simp [Function.update_self, gsCoordInvVec, gsCoordInvScalar, gsCoordBias]

@[simp]
theorem gsCoordDiffeo_symm_apply_ne {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (W : SphereConfig (p' + 1) n) {j : Fin n} (hji : j ≠ i) :
    (gsCoordDiffeo M θ i hθi).symm W j = W j := by
  have heq : ((gsCoordDiffeo M θ i hθi).symm W j : EuclideanSpace ℝ (Fin (p' + 1))) =
      (W j : EuclideanSpace ℝ (Fin (p' + 1))) := by
    change (Function.update W i _ j : EuclideanSpace ℝ (Fin (p' + 1))) = _
    rw [Function.update_of_ne hji]
  exact Subtype.ext heq

end GaussSeidelCoordDiffeo

section GlobalHSMDiffeo

/-- Global Gauss–Seidel map `hSM` packaged as a `C^∞` diffeomorphism of `SphereConfig (p' + 1) n`
(`Lemma 4.3`, `bare_jrnl.tex:1176-1196`). -/
@[nolint defsWithUnderscore]
noncomputable def hSM_diffeo {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n :=
  (List.finRange n).foldl (fun Φ j ↦ Φ.trans (gsCoordDiffeo M θ j (hθ j)))
    (Diffeomorph.refl (sphereProdModel p' n) (SphereConfig (p' + 1) n) ∞)

theorem hSM_diffeo_def {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    hSM_diffeo (p' := p') M θ hθ =
      (List.finRange n).foldl (fun Φ j ↦ Φ.trans (gsCoordDiffeo M θ j (hθ j)))
        (Diffeomorph.refl (sphereProdModel p' n) (SphereConfig (p' + 1) n) ∞) := by
  rfl

private lemma configVecs_foldl_gsCoordDiffeo {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    ∀ (L : List (Fin n))
      (Φ₀ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
        SphereConfig (p' + 1) n)
      (V : SphereConfig (p' + 1) n),
      configVecs ((L.foldl (fun Φ j ↦ Φ.trans (gsCoordDiffeo M θ j (hθ j))) Φ₀) V) =
        L.foldl (fun acc j ↦ gsCoordStep M θ j acc) (configVecs (Φ₀ V))
  | [], _, _ => rfl
  | j :: L, Φ₀, V => by
      simp only [List.foldl_cons]
      rw [configVecs_foldl_gsCoordDiffeo M θ hθ L _ V, Diffeomorph.coe_trans,
        Function.comp_apply, configVecs_gsCoordDiffeo]

/-- `hSM_diffeo` acts on `SphereConfig (p' + 1) n` identically to `hSM`. -/
@[simp]
theorem coe_hSM_diffeo_apply {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    hSM_diffeo M θ hθ V = hSM M θ hθ V := by
  funext j
  apply Subtype.ext
  have hcfg : configVecs (hSM_diffeo M θ hθ V) = configVecs (hSM M θ hθ V) := by
    rw [hSM_diffeo_def, configVecs_foldl_gsCoordDiffeo, Diffeomorph.coe_refl, id_eq,
      ← hSMVec_def, configVecs_hSM]
  simpa only [configVecs_apply] using congrFun hcfg j

theorem coe_hSM_diffeo_coord {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (j : Fin n) :
    (hSM_diffeo M θ hθ V j : EuclideanSpace ℝ (Fin (p' + 1))) =
      (hSM M θ hθ V j : EuclideanSpace ℝ (Fin (p' + 1))) := by
  rw [coe_hSM_diffeo_apply]

/-- For every `p ≥ 1`, `p = p' + 1` and `hSM` agrees with the diffeomorphism `hSM_diffeo`. -/
theorem exists_hSM_diffeo_of_one_le {p n : ℕ} (hp : 1 ≤ p) (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    ∃ p' : ℕ, p = p' + 1 ∧
      ∃ Φ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
          SphereConfig (p' + 1) n,
        ∀ V : SphereConfig (p' + 1) n, Φ V = hSM M θ hθ V := by
  cases p with
  | zero => simp at hp
  | succ p' => exact ⟨p', rfl, hSM_diffeo M θ hθ, coe_hSM_diffeo_apply M θ hθ⟩

/-- Bijectivity of `hSM` for arbitrary ambient dimension `p : ℕ`. -/
theorem hSM_bijective {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    Function.Bijective (hSM (p := p) M θ hθ) := by
  cases p with
  | zero =>
    have hempty : IsEmpty (SphereVec 0) := ⟨fun v ↦ by
      have h1 := norm_coe_sphereVec v
      rw [Subsingleton.eq_zero (v : EuclideanSpace ℝ (Fin 0)), norm_zero] at h1
      exact zero_ne_one h1⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun V ↦ ⟨V, Subsingleton.elim _ _⟩⟩
    · have hemptyCfg : IsEmpty (SphereConfig 0 n) := ⟨fun V ↦ hempty.false (V ⟨0, hn⟩)⟩
      exact ⟨fun V _ _ ↦ hemptyCfg.elim V, fun V ↦ hemptyCfg.elim V⟩
  | succ p' =>
    rw [show hSM (p := p' + 1) M θ hθ = hSM_diffeo M θ hθ from
      funext fun V ↦ (coe_hSM_diffeo_apply M θ hθ V).symm]
    exact (hSM_diffeo M θ hθ).bijective

/-- Distributed diffeomorphism corollary (`Lemma 4.3` + `Lemma 4.1`):
one step of `dsaStep` agrees on every local block `J i` with the diffeomorphism `hSM_diffeo`. -/
theorem hSM_diffeo_distributed {m n p' : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin (p' + 1))}
    {V : SphereConfig (p' + 1) n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i,
      Vloc i j = (V j : EuclideanSpace ℝ (Fin (p' + 1)))) :
    let Φ := hSM_diffeo (p' := p') d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ)
    DistributedFeasible d (dsaStep d θ Vloc) ∧
      ∀ i : Fin m, ∀ j ∈ d.J i,
        dsaStep d θ Vloc i j = (Φ V j : EuclideanSpace ℝ (Fin (p' + 1))) := by
  intro Φ
  have hcmp := cmp_lem htree hSR htwo hMbar_diag hθ hagree
  exact ⟨hcmp.1, fun i j hj ↦ by rw [hcmp.2 i j hj, coe_hSM_diffeo_apply]⟩

/-- Iterated distributed diffeomorphism corollary linking `dsaStep^[t]` to `hSM_diffeo^[t]`. -/
theorem hSM_diffeo_distributed_iterate {m n p' : ℕ} {d : AgentDecomposition m n}
    {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin (p' + 1))}
    {V : SphereConfig (p' + 1) n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i,
      Vloc i j = (V j : EuclideanSpace ℝ (Fin (p' + 1)))) (t : ℕ) :
    let Φ := hSM_diffeo (p' := p') d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ)
    DistributedFeasible d ((dsaStep d θ)^[t] Vloc) ∧
      ∀ i : Fin m, ∀ j ∈ d.J i,
        ((dsaStep d θ)^[t] Vloc) i j = ((Φ^[t] V) j : EuclideanSpace ℝ (Fin (p' + 1))) := by
  intro Φ
  have hiter : Φ^[t] V =
      (hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ))^[t] V := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coe_hSM_diffeo_apply]
  have hcmp := cmp_lem_iterate htree hSR htwo hMbar_diag hθ hagree t
  exact ⟨hcmp.1, fun i j hj ↦ by rw [hcmp.2 i j hj, hiter]⟩

end GlobalHSMDiffeo

section ConfigTangentSpace

/-- Submodule of ambient tangent configurations `{U : Fin n → ℝ^{p'+1} | IsTangentConfig V U}`
at a sphere configuration `V`. -/
@[nolint defsWithUnderscore]
def tangentConfigSubmodule {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    Submodule ℝ (Fin n → EuclideanSpace ℝ (Fin (p' + 1))) where
  carrier := {U | IsTangentConfig V U}
  zero_mem' := by rw [Set.mem_ofPred_eq, isTangentConfig_def]; intro j; simp
  add_mem' {U W} hU hW := by
    rw [Set.mem_ofPred_eq, isTangentConfig_def] at hU hW ⊢
    intro j; rw [Pi.add_apply, inner_add_right, hU j, hW j, add_zero]
  smul_mem' c {U} hU := by
    rw [Set.mem_ofPred_eq, isTangentConfig_def] at hU ⊢
    intro j; rw [Pi.smul_apply, real_inner_smul_right, hU j, mul_zero]

@[simp]
theorem mem_tangentConfigSubmodule_iff {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (U : Fin n → EuclideanSpace ℝ (Fin (p' + 1))) :
    U ∈ tangentConfigSubmodule V ↔ IsTangentConfig V U := Iff.rfl

/-- Scoped `AddCommGroup` on `{U // IsTangentConfig V U}` inherited from ambient coordinates. -/
@[nolint defsWithUnderscore] scoped instance instAddCommGroupTangentConfig {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    AddCommGroup {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
  let S := tangentConfigSubmodule V
  let T := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}
  let _ : Zero T := ⟨⟨0, (mem_tangentConfigSubmodule_iff V _).mp S.zero_mem⟩⟩
  let _ : Add T := ⟨fun U W ↦ ⟨U.1 + W.1, (mem_tangentConfigSubmodule_iff V _).mp
    (S.add_mem ((mem_tangentConfigSubmodule_iff V _).mpr U.2)
      ((mem_tangentConfigSubmodule_iff V _).mpr W.2))⟩⟩
  let _ : Neg T := ⟨fun U ↦ ⟨-U.1, (mem_tangentConfigSubmodule_iff V _).mp
    (S.neg_mem ((mem_tangentConfigSubmodule_iff V _).mpr U.2))⟩⟩
  let _ : Sub T := ⟨fun U W ↦ ⟨U.1 - W.1, (mem_tangentConfigSubmodule_iff V _).mp
    (S.sub_mem ((mem_tangentConfigSubmodule_iff V _).mpr U.2)
      ((mem_tangentConfigSubmodule_iff V _).mpr W.2))⟩⟩
  let _ : SMul ℕ T := ⟨fun k U ↦ ⟨k • U.1, (mem_tangentConfigSubmodule_iff V _).mp
    (S.toAddSubmonoid.nsmul_mem ((mem_tangentConfigSubmodule_iff V _).mpr U.2) k)⟩⟩
  let _ : SMul ℤ T := ⟨fun k U ↦ ⟨k • U.1, (mem_tangentConfigSubmodule_iff V _).mp
    (S.toAddSubgroup.zsmul_mem ((mem_tangentConfigSubmodule_iff V _).mpr U.2) k)⟩⟩
  Function.Injective.addCommGroup Subtype.val Subtype.val_injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scoped `Module ℝ` on `{U // IsTangentConfig V U}` inherited from ambient coordinates. -/
@[nolint defsWithUnderscore]
scoped instance instModuleTangentConfig {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    Module ℝ {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
  let _ : SMul ℝ {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
    ⟨fun c U ↦ ⟨c • U.1, (mem_tangentConfigSubmodule_iff V _).mp
      ((tangentConfigSubmodule V).smul_mem c
        ((mem_tangentConfigSubmodule_iff V _).mpr U.2))⟩⟩
  Function.Injective.module ℝ
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    Subtype.val_injective (fun _ _ ↦ rfl)

/-- Scoped `Norm` on `{U // IsTangentConfig V U}` inherited from ambient sup norm. -/
@[nolint defsWithUnderscore] noncomputable scoped instance instNormTangentConfig {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    Norm {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
  ⟨fun U ↦ ‖U.1‖⟩

/-- Scoped `NormedAddCommGroup` on `{U // IsTangentConfig V U}` preserving the subtype
topology without diamonds. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance (priority := 80) instNormedAddCommGroupTangentConfig {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    NormedAddCommGroup {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
  let core : NormedSpace.Core ℝ
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
    { norm_nonneg := fun U ↦ norm_nonneg U.1
      norm_smul := fun c U ↦ norm_smul c U.1
      norm_triangle := fun U W ↦ norm_add_le U.1 W.1
      norm_eq_zero_iff := fun U ↦ by
        change ‖U.1‖ = 0 ↔ U = 0; rw [norm_eq_zero, Subtype.ext_iff]; rfl }
  NormedAddCommGroup.ofCoreReplaceTopology core <| by
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
    let M₁ := PseudoMetricSpace.ofSeminormedSpaceCore core.toCore
    have hdist : ∀ x y : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U},
        @dist _ M₁.toDist x y = @dist _ Subtype.pseudoMetricSpace.toDist x y := fun x y ↦ by
      have h1 : @dist _ M₁.toDist x y = ‖(-x + y).1‖ := rfl
      rw [h1, show (-x + y).1 = y.1 - x.1 from neg_add_eq_sub x.1 y.1, ← dist_eq_norm,
        dist_comm]
      exact (Subtype.dist_eq (x := x) (y := y)).symm
    have htop : (instTopologicalSpaceSubtype :
        TopologicalSpace {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) =
        Subtype.pseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      let Upi := Pi.uniformSpace (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin (p' + 1)))
      have h2 : (Subtype.pseudoMetricSpace (α := Fin n → EuclideanSpace ℝ (Fin (p' + 1)))
          (p := IsTangentConfig V)).toUniformSpace.toTopologicalSpace =
          TopologicalSpace.induced Subtype.val Upi.toTopologicalSpace :=
        UniformSpace.toTopologicalSpace_comap
      rw [h2]
      congr 2
    have hl : @IsOpen _ instTopologicalSpaceSubtype s ↔
        ∀ x ∈ s, ∃ ε > 0, @Metric.ball _ Subtype.pseudoMetricSpace x ε ⊆ s := by
      rw [htop]
      exact @Metric.isOpen_iff _ Subtype.pseudoMetricSpace s
    have hr : @IsOpen _ M₁.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace s ↔
        ∀ x ∈ s, ∃ ε > 0, @Metric.ball _ M₁ x ε ⊆ s := @Metric.isOpen_iff _ M₁ s
    rw [hl, hr]
    constructor <;> intro h x hx <;> obtain ⟨ε, hε, hb⟩ := h x hx <;>
      refine ⟨ε, hε, fun y hy ↦ hb ?_⟩
    · rw [@Metric.mem_ball _ M₁] at hy
      rw [@Metric.mem_ball _ Subtype.pseudoMetricSpace, ← hdist]; exact hy
    · rw [@Metric.mem_ball _ Subtype.pseudoMetricSpace] at hy
      rw [@Metric.mem_ball _ M₁, hdist]; exact hy

/-- Scoped `NormedSpace ℝ` on `{U // IsTangentConfig V U}`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance (priority := 80) instNormedSpaceTangentConfig {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    NormedSpace ℝ {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  norm_smul_le c U := (norm_smul c U.1).le

section ConfigTangentMetric

open scoped Bundle

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Scoped norm on `TangentSpace (sphereProdModel p' n) V` induced by the coordinatewise
round norms on `(S^{p'})^n`. -/
@[nolint defsWithUnderscore] noncomputable scoped instance instNormConfigTangent {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    Norm (TangentSpace (sphereProdModel p' n) V) :=
  ⟨fun v ↦ ‖fun j : Fin n ↦
    (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1)))‖⟩

private lemma configTangentMap_add {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (v w : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    (TauCeti.sphereTangentEquiv (V j) ((v + w) j) : EuclideanSpace ℝ (Fin (p' + 1))) =
      (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))) +
        (TauCeti.sphereTangentEquiv (V j) (w j) : EuclideanSpace ℝ (Fin (p' + 1))) :=
  congrArg Subtype.val <| (TauCeti.sphereTangentEquiv (V j)).map_add (v j) (w j)

private lemma configTangentMap_smul {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (r : ℝ) (v : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    (TauCeti.sphereTangentEquiv (V j) ((r • v) j) : EuclideanSpace ℝ (Fin (p' + 1))) =
      r • (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))) :=
  congrArg Subtype.val <| (TauCeti.sphereTangentEquiv (V j)).map_smul r (v j)

private lemma configTangentMap_neg {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (v : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    (TauCeti.sphereTangentEquiv (V j) ((-v) j) : EuclideanSpace ℝ (Fin (p' + 1))) =
      -(TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))) :=
  congrArg Subtype.val <| (TauCeti.sphereTangentEquiv (V j)).map_neg (v j)

private noncomputable def configTangentHomeo {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    TangentSpace (sphereProdModel p' n) V ≃ₜ
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun v := ⟨fun j ↦
    (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))),
    (isTangentConfig_def V _).mpr fun j ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (TauCeti.sphereTangentEquiv (V j) (v j)).2⟩
  invFun U j :=
    (TauCeti.sphereTangentEquiv (V j)).symm ⟨U.1 j,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((isTangentConfig_def V U.1).mp U.2 j)⟩
  left_inv v := funext fun j ↦ (TauCeti.sphereTangentEquiv (V j)).symm_apply_apply (v j)
  right_inv U := Subtype.ext <| funext fun j ↦ congrArg Subtype.val <|
    (TauCeti.sphereTangentEquiv (V j)).apply_symm_apply
      ⟨U.1 j, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((isTangentConfig_def V U.1).mp U.2 j)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦ continuous_subtype_val.comp
    ((TauCeti.sphereTangentEquiv (V j)).continuous.comp (continuous_apply j))) _
  continuous_invFun := continuous_pi fun j ↦
    (TauCeti.sphereTangentEquiv (V j)).symm.continuous.comp
      (Continuous.subtype_mk ((continuous_apply j).comp continuous_subtype_val) _)

/-- Scoped `NormedAddCommGroup` on `TangentSpace (sphereProdModel p' n) V` matching the
preexisting tangent-space topology without diamonds. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance (priority := 80) instNormedAddCommGroupConfigTangent {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    NormedAddCommGroup (TangentSpace (sphereProdModel p' n) V) :=
  let core : NormedSpace.Core ℝ (TangentSpace (sphereProdModel p' n) V) :=
    { norm_nonneg := fun v ↦ norm_nonneg (fun j : Fin n ↦
        (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))))
      norm_smul := fun r v ↦ by
        change ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((r • v) j) :
          EuclideanSpace ℝ (Fin (p' + 1)))‖ = ‖r‖ * ‖fun j : Fin n ↦
            (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1)))‖
        rw [show (fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((r • v) j) :
            EuclideanSpace ℝ (Fin (p' + 1)))) = r • fun j : Fin n ↦
              (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1)))
            from funext fun j ↦ configTangentMap_smul V r v j, norm_smul]
      norm_triangle := fun v w ↦ by
        change ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((v + w) j) :
          EuclideanSpace ℝ (Fin (p' + 1)))‖ ≤
          ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) (v j) :
            EuclideanSpace ℝ (Fin (p' + 1)))‖ +
          ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) (w j) :
            EuclideanSpace ℝ (Fin (p' + 1)))‖
        rw [show (fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((v + w) j) :
            EuclideanSpace ℝ (Fin (p' + 1)))) =
            (fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) (v j) :
              EuclideanSpace ℝ (Fin (p' + 1)))) + fun j : Fin n ↦
              (TauCeti.sphereTangentEquiv (V j) (w j) : EuclideanSpace ℝ (Fin (p' + 1)))
            from funext fun j ↦ configTangentMap_add V v w j]
        exact norm_add_le _ _
      norm_eq_zero_iff := fun v ↦ by
        change ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) (v j) :
          EuclideanSpace ℝ (Fin (p' + 1)))‖ = 0 ↔ v = 0
        rw [norm_eq_zero, funext_iff]
        refine ⟨fun h ↦ funext fun j ↦
          (TauCeti.sphereTangentEquiv (V j)).map_eq_zero_iff.mp (Subtype.ext (h j)), ?_⟩
        rintro rfl j
        have h0 : ((0 : TangentSpace (sphereProdModel p' n) V) j :
            TangentSpace (𝓡 p') (V j)) = 0 := rfl
        exact (congrArg (fun z : TangentSpace (𝓡 p') (V j) ↦
          (TauCeti.sphereTangentEquiv (V j) z : EuclideanSpace ℝ (Fin (p' + 1)))) h0).trans
            (congrArg Subtype.val (TauCeti.sphereTangentEquiv (V j)).map_zero) }
  NormedAddCommGroup.ofCoreReplaceTopology core <| by
    let homeo := configTangentHomeo V
    let M₁ := PseudoMetricSpace.ofSeminormedSpaceCore core.toCore
    have hdist : ∀ x y : TangentSpace (sphereProdModel p' n) V,
        M₁.dist x y = dist (homeo x) (homeo y) := fun x y ↦ by
      have heq : (homeo (-x + y)).1 = (homeo y).1 - (homeo x).1 := by
        funext j
        change (TauCeti.sphereTangentEquiv (V j) ((-x + y) j) :
          EuclideanSpace ℝ (Fin (p' + 1))) = _
        rw [configTangentMap_add V (-x) y j, configTangentMap_neg V x j, neg_add_eq_sub]
        rfl
      change ‖(homeo (-x + y)).1‖ = dist (homeo x).1 (homeo y).1
      rw [heq, dist_comm, dist_eq_norm]
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
    have hl : IsOpen s ↔ ∀ x ∈ ⇑homeo.symm ⁻¹' s,
        ∃ ε > 0, Metric.ball x ε ⊆ ⇑homeo.symm ⁻¹' s :=
      (homeo.symm.isOpen_preimage (s := s)).symm.trans Metric.isOpen_iff
    have hr : @IsOpen _ M₁.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace s ↔
        ∀ x ∈ s, ∃ ε > 0, @Metric.ball _ M₁ x ε ⊆ s := @Metric.isOpen_iff _ M₁ s
    rw [hl, hr]
    refine ⟨fun hs x hx ↦ ?_, fun hs u hu ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ := hs (homeo x) (by simpa [homeo.symm_apply_apply] using hx)
      exact ⟨ε, hε, fun y hy ↦ by
        change M₁.dist y x < ε at hy
        rw [hdist] at hy
        simpa [homeo.symm_apply_apply] using hball hy⟩
    · obtain ⟨ε, hε, hball⟩ := hs (homeo.symm u) hu
      refine ⟨ε, hε, fun w hw ↦ hball ?_⟩
      rw [Metric.mem_ball] at hw
      change M₁.dist (homeo.symm w) (homeo.symm u) < ε
      rwa [hdist, homeo.apply_symm_apply, homeo.apply_symm_apply]

/-- Scoped `NormedSpace ℝ` on `TangentSpace (sphereProdModel p' n) V`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance (priority := 80) instNormedSpaceConfigTangent {p' n : ℕ}
    (V : SphereConfig (p' + 1) n) :
    NormedSpace ℝ (TangentSpace (sphereProdModel p' n) V) where
  norm_smul_le r v := by
    change ‖fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((r • v) j) :
      EuclideanSpace ℝ (Fin (p' + 1)))‖ ≤ ‖r‖ * ‖fun j : Fin n ↦
        (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1)))‖
    rw [show (fun j : Fin n ↦ (TauCeti.sphereTangentEquiv (V j) ((r • v) j) :
        EuclideanSpace ℝ (Fin (p' + 1)))) = r • fun j : Fin n ↦
          (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1)))
        from funext fun j ↦ configTangentMap_smul V r v j, norm_smul]

/-- Linear isometric identification of `TangentSpace (sphereProdModel p' n) V` with the ambient
orthogonal-complement subspace `{U // IsTangentConfig V U}`. -/
@[nolint defsWithUnderscore]
noncomputable def configTangentEquiv {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    TangentSpace (sphereProdModel p' n) V ≃ₗᵢ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun v := ⟨fun j ↦
    (TauCeti.sphereTangentEquiv (V j) (v j) : EuclideanSpace ℝ (Fin (p' + 1))),
    (isTangentConfig_def V _).mpr fun j ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (TauCeti.sphereTangentEquiv (V j) (v j)).2⟩
  invFun U j :=
    (TauCeti.sphereTangentEquiv (V j)).symm ⟨U.1 j,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((isTangentConfig_def V U.1).mp U.2 j)⟩
  left_inv v := funext fun j ↦ (TauCeti.sphereTangentEquiv (V j)).symm_apply_apply (v j)
  right_inv U := Subtype.ext <| funext fun j ↦ congrArg Subtype.val <|
    (TauCeti.sphereTangentEquiv (V j)).apply_symm_apply
      ⟨U.1 j, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((isTangentConfig_def V U.1).mp U.2 j)⟩
  map_add' v w := Subtype.ext <| funext fun j ↦ configTangentMap_add V v w j
  map_smul' c v := Subtype.ext <| funext fun j ↦ configTangentMap_smul V c v j
  norm_map' _ := rfl

end ConfigTangentMetric

open TauCeti in
@[simp]
theorem configTangentEquiv_apply_coord {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (v : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    (configTangentEquiv V v).1 j =
      mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
        ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) (v j) := by
  have := finrank_euclideanSpace_fin_succ_fact p'
  exact coe_sphereTangentEquiv_apply (V j) (v j)

@[simp]
theorem mfderiv_coe_configTangentEquiv_symm {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) (j : Fin n) :
    mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j)
      (((configTangentEquiv V).symm U) j) = U.1 j := by
  rw [← configTangentEquiv_apply_coord]
  exact congrFun (congrArg Subtype.val ((configTangentEquiv V).apply_symm_apply U)) j

private lemma configTangentEquiv_tangentSpaceCast_val {p' n : ℕ}
    {V W : SphereConfig (p' + 1) n} (hWV : W = V)
    (w : TangentSpace (sphereProdModel p' n) W) :
    (configTangentEquiv V (tangentSpaceCast (I := sphereProdModel p' n) W V w)).1 =
      (configTangentEquiv W w).1 := by
  subst hWV
  rfl

end ConfigTangentSpace

section CriticalPointDifferential

private lemma gsCoordBias_eq_smul_of_isCriticalPoint {p n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    {Vstar : SphereConfig p n} (hcrit : IsCriticalPoint M Vstar) (j : Fin n) :
    ∃ a : ℝ, |a| ≤ (∑ l : Fin n with l ≠ j, |M j l|) ∧
      ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin p)) =
        a • (Vstar j : EuclideanSpace ℝ (Fin p)) := by
  rw [isCriticalPoint_iff_smul] at hcrit
  have hj := hcrit j
  simp only [gradVec_apply, configVecs_apply] at hj
  have hsplit : ∑ l : Fin n, M j l • (Vstar l : EuclideanSpace ℝ (Fin p)) =
      M j j • (Vstar j : EuclideanSpace ℝ (Fin p)) +
        ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin p)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.filter_ne']
  let a := ⟪(Vstar j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs Vstar) j⟫_ℝ - M j j
  have heq : ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin p)) =
      a • (Vstar j : EuclideanSpace ℝ (Fin p)) := by
    simp only [a, gradVec_apply, configVecs_apply, sub_smul]; rw [← hj, hsplit]; abel
  refine ⟨a, ?_, heq⟩
  calc |a| = ‖a • (Vstar j : EuclideanSpace ℝ (Fin p))‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
    _ = ‖∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin p))‖ := by rw [heq]
    _ ≤ ∑ l : Fin n with l ≠ j, ‖M j l • (Vstar l : EuclideanSpace ℝ (Fin p))‖ := norm_sum_le _ _
    _ = ∑ l : Fin n with l ≠ j, |M j l| := Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]

/-- Every coordinate Gauss–Seidel diffeomorphism fixes every critical point of `bmObjective M`. -/
theorem gsCoordDiffeo_fix_of_isCriticalPoint {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ} (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    gsCoordDiffeo M θ i hθi Vstar = Vstar := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · apply Subtype.ext
    rw [coe_gsCoordDiffeo_apply, gsCoordStep_apply_self, configVecs_apply]
    obtain ⟨a, ha_le, ha_eq⟩ := gsCoordBias_eq_smul_of_isCriticalPoint hcrit j
    have ha_eq' : (∑ l : Fin n with l ≠ j, M j l • configVecs Vstar l) =
        a • (Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) := by
      simpa only [configVecs_apply] using ha_eq
    have hcoeff_pos : 0 < 1 - θ j * a := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self a) hθi.1.le,
        mul_le_mul_of_nonneg_left ha_le hθi.1.le, hθi.2]
    have hsub : (Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) -
        θ j • ∑ l : Fin n with l ≠ j, M j l • configVecs Vstar l =
        (1 - θ j * a) • (Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) := by
      rw [ha_eq', smul_smul, sub_smul, one_smul]
    rw [hsub, normalizeVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos,
      norm_coe_sphereVec, mul_one, smul_smul, inv_mul_cancel₀ hcoeff_pos.ne', one_smul]
  · exact gsCoordDiffeo_apply_ne M θ i hθi Vstar hji

/-- Every critical point of `bmObjective M` is fixed by `hSM_diffeo`. -/
theorem hSM_diffeo_fix_of_isCriticalPoint {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    hSM_diffeo M θ hθ Vstar = Vstar := by
  have hfold : ∀ (L : List (Fin n)) (Φ₀ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n,
      sphereProdModel p' n⟯ SphereConfig (p' + 1) n), Φ₀ Vstar = Vstar →
      (L.foldl (fun Φ j ↦ Φ.trans (gsCoordDiffeo M θ j (hθ j))) Φ₀) Vstar = Vstar := by
    intro L
    induction L with
    | nil => exact fun _ h₀ ↦ h₀
    | cons j L ih =>
      intro Φ₀ h₀
      rw [List.foldl_cons]
      refine ih _ ?_
      rw [Diffeomorph.coe_trans, Function.comp_apply, h₀]
      exact gsCoordDiffeo_fix_of_isCriticalPoint j (hθ j) hcrit
  rw [hSM_diffeo_def]; exact hfold (List.finRange n) _ rfl

/-- Every critical point of `bmObjective M` is fixed by `hSM`. -/
theorem hSM_fix_of_isCriticalPoint {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    hSM M θ hθ Vstar = Vstar := by
  rw [← coe_hSM_diffeo_apply]; exact hSM_diffeo_fix_of_isCriticalPoint hθ hcrit

/-- Strict positivity of the Gauss–Seidel normalization denominator `y_j` at any configuration
`V`. -/
theorem gsCritDenom_pos {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {j : Fin n} (hθj : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    0 < ‖(V j : EuclideanSpace ℝ (Fin (p' + 1))) -
      θ j • ∑ l : Fin n with l ≠ j, M j l • (V l : EuclideanSpace ℝ (Fin (p' + 1)))‖ := by
  have h := gsCoordDenom_pos (V := configVecs V)
    (fun l ↦ by rw [configVecs_apply]; exact norm_coe_sphereVec (V l)) hθj
  simpa [configVecs_apply] using h

/-- Explicit value `y_j = 1 - θ_j ⟨V*_j, g_j(V*)⟩` of the Gauss–Seidel normalization
denominator at a critical point `V*` when `M` has zero diagonal. -/
theorem gsCritDenom_eq_sub_inner {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    {j : Fin n} (hθj : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    ‖(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) -
      θ j • ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin (p' + 1)))‖ =
      1 - θ j * ⟪(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))),
        gradVec M (configVecs Vstar) j⟫_ℝ := by
  obtain ⟨a, ha_le, ha_eq⟩ := gsCoordBias_eq_smul_of_isCriticalPoint hcrit j
  have hgrad : gradVec M (configVecs Vstar) j =
      ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin (p' + 1))) := by
    simp only [gradVec_apply, configVecs_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hM_diag j, zero_smul, zero_add,
      Finset.filter_ne']
  have ha_inner : a = ⟪(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))),
      gradVec M (configVecs Vstar) j⟫_ℝ := by
    rw [hgrad, ha_eq, real_inner_smul_right, real_inner_self_sphereVec, mul_one]
  have hcoeff_pos : 0 < 1 - θ j * a := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self a) hθj.1.le,
      mul_le_mul_of_nonneg_left ha_le hθj.1.le, hθj.2]
  rw [ha_eq, smul_smul]
  conv_lhs => arg 1; arg 1; rw [← one_smul ℝ (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))]
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, norm_coe_sphereVec,
    mul_one, ha_inner]

/-- Invertible continuous linear equivalence given by `mfderiv` of `hSM_diffeo` at any point
`V`. -/
@[nolint defsWithUnderscore]
noncomputable def hSM_diffeo_continuousLinearEquiv_mfderiv {p' n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    TangentSpace (sphereProdModel p' n) V ≃L[ℝ]
      TangentSpace (sphereProdModel p' n) (hSM_diffeo M θ hθ V) :=
  (hSM_diffeo M θ hθ).mfderivToContinuousLinearEquiv (by simp) V

theorem coe_hSM_diffeo_continuousLinearEquiv_mfderiv {p' n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    (hSM_diffeo_continuousLinearEquiv_mfderiv M θ hθ V :
      TangentSpace (sphereProdModel p' n) V →L[ℝ]
        TangentSpace (sphereProdModel p' n) (hSM_diffeo M θ hθ V)) =
      mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (hSM_diffeo M θ hθ) V :=
  (hSM_diffeo M θ hθ).mfderivToContinuousLinearEquiv_coe (by simp)

theorem mfderiv_hSM_diffeo_bijective {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    Function.Bijective
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (hSM_diffeo M θ hθ) V) := by
  rw [← coe_hSM_diffeo_continuousLinearEquiv_mfderiv]
  exact (hSM_diffeo_continuousLinearEquiv_mfderiv M θ hθ V).bijective

/-- Tangent-space differential `Dh_{SM}(V)` at a fixed point `V` of `hSM`, viewed as a
continuous linear endomorphism of `TangentSpace (sphereProdModel p' n) V`. -/
@[nolint defsWithUnderscore]
noncomputable def dhSM_tangent {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) :
    TangentSpace (sphereProdModel p' n) V →L[ℝ] TangentSpace (sphereProdModel p' n) V :=
  let hfix' : hSM_diffeo M θ hθ V = V := (coe_hSM_diffeo_apply M θ hθ V).trans hfix
  @Eq.ndrec (SphereConfig (p' + 1) n) (hSM_diffeo M θ hθ V)
    (fun W ↦ TangentSpace (sphereProdModel p' n) V →L[ℝ] TangentSpace (sphereProdModel p' n) W)
    (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (hSM_diffeo M θ hθ) V) V hfix'

theorem dhSM_tangent_def {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) :
    dhSM_tangent M θ hθ V hfix =
      @Eq.ndrec (SphereConfig (p' + 1) n) (hSM_diffeo M θ hθ V)
        (fun W ↦ TangentSpace (sphereProdModel p' n) V →L[ℝ]
          TangentSpace (sphereProdModel p' n) W)
        (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (hSM_diffeo M θ hθ) V) V
        ((coe_hSM_diffeo_apply M θ hθ V).trans hfix) := by
  rfl

theorem dhSM_tangent_eq_tangentSpaceCast_comp {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) :
    dhSM_tangent M θ hθ V hfix =
      (tangentSpaceCast (I := sphereProdModel p' n)
        (hSM_diffeo M θ hθ V) V).toContinuousLinearMap.comp
        (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (hSM_diffeo M θ hθ) V) := by
  have hkey : ∀ (W : SphereConfig (p' + 1) n) (hW : W = V)
      (L : TangentSpace (sphereProdModel p' n) V →L[ℝ] TangentSpace (sphereProdModel p' n) W),
      @Eq.ndrec (SphereConfig (p' + 1) n) W
        (fun X ↦ TangentSpace (sphereProdModel p' n) V →L[ℝ]
          TangentSpace (sphereProdModel p' n) X) L V hW =
      (tangentSpaceCast (I := sphereProdModel p' n) W V).toContinuousLinearMap.comp L := by
    rintro _ rfl L; ext v; rfl
  exact hkey (hSM_diffeo M θ hθ V) ((coe_hSM_diffeo_apply M θ hθ V).trans hfix) _

/-- The tangent-space differential `dhSM_tangent` at any fixed point is bijective. -/
theorem dhSM_tangent_bijective {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) :
    Function.Bijective (dhSM_tangent M θ hθ V hfix) := by
  rw [dhSM_tangent_eq_tangentSpaceCast_comp]
  exact (tangentSpaceCast (I := sphereProdModel p' n)
    (hSM_diffeo M θ hθ V) V).bijective.comp (mfderiv_hSM_diffeo_bijective M θ hθ V)

private lemma hasFDerivAt_normalizeVec {p : ℕ} {z₀ : EuclideanSpace ℝ (Fin p)}
    (hz₀ : z₀ ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ normalizeVec x)
      ((‖z₀‖⁻¹ : ℝ) •
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) -
          (innerSL ℝ (normalizeVec z₀)).smulRight (normalizeVec z₀))) z₀ := by
  let E := EuclideanSpace ℝ (Fin p)
  have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hsq_pos : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hnorm_fderiv : HasFDerivAt (fun x : E ↦ ‖x‖) ((‖z₀‖⁻¹ : ℝ) • innerSL ℝ z₀) z₀ := by
    have hsqrt : HasFDerivAt (fun x : E ↦ √(‖x‖ ^ 2))
        ((1 / (2 * √(‖z₀‖ ^ 2))) • (2 • innerSL ℝ z₀)) z₀ :=
      (hasStrictFDerivAt_norm_sq z₀).hasFDerivAt.sqrt hsq_pos.ne'
    rw [show (fun x : E ↦ √(‖x‖ ^ 2)) = fun x : E ↦ ‖x‖ from
      funext fun x ↦ Real.sqrt_sq (norm_nonneg x)] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext ξ; simp only [Real.sqrt_sq hnorm_pos.le, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']; ring
  have hinv_fderiv : HasFDerivAt (fun x : E ↦ ‖x‖⁻¹)
      ((-(‖z₀‖ ^ 2)⁻¹ : ℝ) • ((‖z₀‖⁻¹ : ℝ) • innerSL ℝ z₀)) z₀ :=
    (hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt z₀ hnorm_fderiv
  have hsmul := hinv_fderiv.smul (hasFDerivAt_id z₀)
  rw [show (fun x : E ↦ normalizeVec x) = fun x : E ↦ ‖x‖⁻¹ • x from funext normalizeVec_def]
  refine hsmul.congr_fderiv ?_
  ext ξ r
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply,
    innerSL_apply_apply, normalizeVec_def, real_inner_smul_left, id_eq, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnorm_pos.ne']; ring

private lemma mfderiv_coord_coe {p' n : ℕ} (l : Fin n) (V : SphereConfig (p' + 1) n)
    (v : TangentSpace (sphereProdModel p' n) V) :
    mfderiv (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      (fun X : SphereConfig (p' + 1) n ↦ (X l : EuclideanSpace ℝ (Fin (p' + 1)))) V v =
      (configTangentEquiv V v).1 l := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact p'
  let E := EuclideanSpace ℝ (Fin (p' + 1))
  have h1 : MDifferentiableAt (𝓡 p') 𝓘(ℝ, E) ((↑) : SphereVec (p' + 1) → E) (V l) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (sphereProdModel p' n) (𝓡 p')
      (fun X : SphereConfig (p' + 1) n ↦ X l) V :=
    (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓡 p')
      (Mi := fun _ : Fin n ↦ SphereVec (p' + 1)) (i := l) (n := ∞)).mdifferentiableAt (by simp)
  have hproj : mfderiv (sphereProdModel p' n) (𝓡 p')
      (fun X : SphereConfig (p' + 1) n ↦ X l) V v = v l :=
    DFunLike.congr_fun (TauCeti.mfderiv_apply (I := fun _ : Fin n ↦ 𝓡 p') l V) v
  rw [show (fun X : SphereConfig (p' + 1) n ↦ (X l : E)) =
      ((↑) : SphereVec (p' + 1) → E) ∘ (fun X : SphereConfig (p' + 1) n ↦ X l) from rfl,
    mfderiv_comp_apply V h1 h2 v, hproj, ← configTangentEquiv_apply_coord]

private lemma mfderiv_gsCoordBias {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) (V : SphereConfig (p' + 1) n) (v : TangentSpace (sphereProdModel p' n) V) :
    mfderiv (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      (gsCoordBias M θ i) V v =
      θ i • ∑ l : Fin n with l ≠ i, M i l • (configTangentEquiv V v).1 l := by
  let E := EuclideanSpace ℝ (Fin (p' + 1))
  let f' : Fin n → (TangentSpace (sphereProdModel p' n) V →L[ℝ] E) := fun l ↦
    mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
      (fun X : SphereConfig (p' + 1) n ↦ M i l • (X l : E)) V
  have hsum : HasMFDerivAt (sphereProdModel p' n) 𝓘(ℝ, E)
      (∑ l ∈ Finset.univ.filter (· ≠ i),
        fun X : SphereConfig (p' + 1) n ↦ M i l • (X l : E)) V
      (∑ l ∈ Finset.univ.filter (· ≠ i), f' l) :=
    HasMFDerivAt.sum fun l _ ↦
      (((contMDiff_coordCoe l).mdifferentiableAt (by simp)).const_smul (M i l)).hasMFDerivAt
  have hbias_eq : gsCoordBias (p := p' + 1) M θ i =
      θ i • ∑ l ∈ Finset.univ.filter (· ≠ i),
        fun X : SphereConfig (p' + 1) n ↦ M i l • (X l : E) := by
    funext X; simp [gsCoordBias, Finset.sum_apply]
  have hsmul : HasMFDerivAt (sphereProdModel p' n) 𝓘(ℝ, E) (gsCoordBias M θ i) V
      (θ i • ∑ l ∈ Finset.univ.filter (· ≠ i), f' l) := by
    rw [hbias_eq]; exact hsum.const_smul (θ i)
  have hsmul_v : mfderiv (sphereProdModel p' n) 𝓘(ℝ, E) (gsCoordBias M θ i) V v =
      (θ i • ∑ l ∈ Finset.univ.filter (· ≠ i), f' l) v :=
    congrArg (fun L : TangentSpace (sphereProdModel p' n) V →L[ℝ] E ↦ L v) hsmul.mfderiv
  rw [hsmul_v, smul_apply]
  refine congrArg (θ i • ·) ?_
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcl : HasMFDerivAt (sphereProdModel p' n) 𝓘(ℝ, E)
      (fun X : SphereConfig (p' + 1) n ↦ M i l • (X l : E)) V
      (M i l • mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
        (fun X : SphereConfig (p' + 1) n ↦ (X l : E)) V) :=
    ((contMDiff_coordCoe l).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (M i l)
  have hcl_v : f' l v =
      (M i l • mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
        (fun X : SphereConfig (p' + 1) n ↦ (X l : E)) V) v :=
    congrArg (fun L : TangentSpace (sphereProdModel p' n) V →L[ℝ] E ↦ L v) hcl.mfderiv
  rw [hcl_v, smul_apply, mfderiv_coord_coe]
  rfl

private lemma coe_configTangentEquiv_mfderiv_coord {p' n : ℕ}
    (Φ : SphereConfig (p' + 1) n → SphereConfig (p' + 1) n)
    (V : SphereConfig (p' + 1) n) (hΦ : MDifferentiableAt (sphereProdModel p' n)
      (sphereProdModel p' n) Φ V)
    (v : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    (configTangentEquiv (Φ V)
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v)).1 j =
      mfderiv (sphereProdModel p' n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
        (fun X : SphereConfig (p' + 1) n ↦ (Φ X j : EuclideanSpace ℝ (Fin (p' + 1)))) V v := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact p'
  let E := EuclideanSpace ℝ (Fin (p' + 1))
  have hcomp_coord : MDifferentiableAt (sphereProdModel p' n) (𝓡 p')
      (fun X : SphereConfig (p' + 1) n ↦ Φ X j) V :=
    (mdifferentiableAt_pi_iff.mp hΦ) j
  have hcoe : MDifferentiableAt (𝓡 p') 𝓘(ℝ, E) ((↑) : SphereVec (p' + 1) → E) (Φ V j) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt (sphereProdModel p' n) (𝓡 p')
      (fun Y : SphereConfig (p' + 1) n ↦ Y j) (Φ V) :=
    (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓡 p')
      (Mi := fun _ : Fin n ↦ SphereVec (p' + 1)) (i := j) (n := ∞)).mdifferentiableAt (by simp)
  have hcomp_pi : (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v) j =
      mfderiv (sphereProdModel p' n) (𝓡 p')
        (fun X : SphereConfig (p' + 1) n ↦ Φ X j) V v := by
    have hproj_eq := DFunLike.congr_fun
      (TauCeti.mfderiv_apply (I := fun _ : Fin n ↦ 𝓡 p') j (Φ V))
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v)
    rw [show (fun X : SphereConfig (p' + 1) n ↦ Φ X j) =
        (fun Y : SphereConfig (p' + 1) n ↦ Y j) ∘ Φ from rfl,
      mfderiv_comp_apply V hproj hΦ v]
    exact hproj_eq.symm
  rw [configTangentEquiv_apply_coord, hcomp_pi, ← mfderiv_comp_apply V hcoe hcomp_coord v]
  rfl

private lemma configTangentEquiv_val_trans {p' n : ℕ}
    (Φ Ψ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n)
    (V : SphereConfig (p' + 1) n) (v : TangentSpace (sphereProdModel p' n) V) :
    (configTangentEquiv ((Φ.trans Ψ) V)
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) (Φ.trans Ψ) V v)).1 =
    (configTangentEquiv (Ψ (Φ V))
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Ψ (Φ V)
        (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v))).1 := by
  funext j
  have hΦ : MDifferentiableAt (sphereProdModel p' n) (sphereProdModel p' n) Φ V :=
    (Φ.mdifferentiable (by simp)).mdifferentiableAt
  have hΨ : MDifferentiableAt (sphereProdModel p' n) (sphereProdModel p' n) Ψ (Φ V) :=
    (Ψ.mdifferentiable (by simp)).mdifferentiableAt
  rw [coe_configTangentEquiv_mfderiv_coord (Φ.trans Ψ) V (hΨ.comp V hΦ) v j,
    coe_configTangentEquiv_mfderiv_coord Ψ (Φ V) hΨ _ j]
  have hΨj : MDifferentiableAt (sphereProdModel p' n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      (fun Y : SphereConfig (p' + 1) n ↦ (Ψ Y j : EuclideanSpace ℝ (Fin (p' + 1)))) (Φ V) :=
    ((contMDiff_coordCoe j).mdifferentiableAt (by simp)).comp (Φ V) hΨ
  exact mfderiv_comp_apply V hΨj hΦ v

private lemma coe_configTangentEquiv_gsCoordDiffeo_mfderiv {p' n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    (V : SphereConfig (p' + 1) n)
    (v : TangentSpace (sphereProdModel p' n) V) (j : Fin n) :
    let Φ := gsCoordDiffeo (p' := p') M θ i hθi
    let U := (configTangentEquiv V v).1
    (configTangentEquiv (Φ V)
      (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v)).1 j =
      if j = i then
        let z₀ := (V i : EuclideanSpace ℝ (Fin (p' + 1))) - gsCoordBias M θ i V
        ‖z₀‖⁻¹ • tangentProj (normalizeVec z₀)
          (U i - θ i • ∑ l : Fin n with l ≠ i, M i l • U l)
      else
        U j := by
  intro Φ U
  let E := EuclideanSpace ℝ (Fin (p' + 1))
  have hΦ : MDifferentiableAt (sphereProdModel p' n) (sphereProdModel p' n) Φ V :=
    (Φ.mdifferentiable (by simp)).mdifferentiableAt
  rw [coe_configTangentEquiv_mfderiv_coord Φ V hΦ v j]
  let d : (SphereConfig (p' + 1) n → E) → E := fun f ↦
    mfderiv (sphereProdModel p' n) 𝓘(ℝ, E) f V v
  change d (fun X : SphereConfig (p' + 1) n ↦ (Φ X j : E)) = _
  rcases eq_or_ne j i with rfl | hji
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    let raw : SphereConfig (p' + 1) n → E := fun X ↦ (X j : E) - gsCoordBias M θ j X
    have hfun : (fun X : SphereConfig (p' + 1) n ↦ (Φ X j : E)) = normalizeVec ∘ raw := by
      funext X; simp [Φ, raw, coe_gsCoordDiffeo_apply, gsCoordStep_apply_self, gsCoordBias]
    have hz₀ : raw V ≠ 0 := by
      simpa [raw, gsCoordBias] using norm_ne_zero_iff.mp (gsCritDenom_pos hθi V).ne'
    have hnorm_deriv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) normalizeVec (raw V) :=
      (hasFDerivAt_normalizeVec hz₀).hasMFDerivAt.mdifferentiableAt
    have hraw_deriv : MDifferentiableAt (sphereProdModel p' n) 𝓘(ℝ, E) raw V :=
      ((contMDiff_coordCoe j).mdifferentiableAt (by simp)).sub
        ((contMDiff_gsCoordBias M θ j).mdifferentiableAt (by simp))
    have hraw_v : mfderiv (sphereProdModel p' n) 𝓘(ℝ, E) raw V v =
        U j - θ j • ∑ l : Fin n with l ≠ j, M j l • U l := by
      let f1' : TangentSpace (sphereProdModel p' n) V →L[ℝ] E :=
        mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
          (fun X : SphereConfig (p' + 1) n ↦ (X j : E)) V
      let f2' : TangentSpace (sphereProdModel p' n) V →L[ℝ] E :=
        mfderiv (sphereProdModel p' n) 𝓘(ℝ, E) (gsCoordBias M θ j) V
      have hsub : mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
          ((fun X : SphereConfig (p' + 1) n ↦ (X j : E)) - gsCoordBias M θ j) V =
          f1' - f2' :=
        mfderiv_sub ((contMDiff_coordCoe j).mdifferentiableAt (by simp))
          ((contMDiff_gsCoordBias M θ j).mdifferentiableAt (by simp))
      have hsub_v : mfderiv (sphereProdModel p' n) 𝓘(ℝ, E)
          ((fun X : SphereConfig (p' + 1) n ↦ (X j : E)) - gsCoordBias M θ j) V v =
          (f1' - f2') v :=
        congrArg (fun L : TangentSpace (sphereProdModel p' n) V →L[ℝ] E ↦ L v) hsub
      have hraw_eq : raw = (fun X : SphereConfig (p' + 1) n ↦ (X j : E)) - gsCoordBias M θ j :=
        rfl
      rw [hraw_eq, hsub_v, sub_apply, show f1' v = U j from mfderiv_coord_coe j V v,
        show f2' v = θ j • ∑ l : Fin n with l ≠ j, M j l • U l from
          mfderiv_gsCoordBias M θ j V v]
    have hnorm_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) normalizeVec (raw V) =
        (‖raw V‖⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ E -
          (innerSL ℝ (normalizeVec (raw V))).smulRight (normalizeVec (raw V))) :=
      (hasFDerivAt_normalizeVec hz₀).hasMFDerivAt.mfderiv
    have hnorm_apply : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) normalizeVec (raw V) w =
        ‖raw V‖⁻¹ • (w - ⟪normalizeVec (raw V), w⟫_ℝ • normalizeVec (raw V)) := fun w ↦ by
      rw [hnorm_eq]; rfl
    rw [congrArg d hfun]
    change mfderiv (sphereProdModel p' n) 𝓘(ℝ, E) (normalizeVec ∘ raw) V v = _
    rw [mfderiv_comp_apply V hnorm_deriv hraw_deriv v, hraw_v, hnorm_apply]
    dsimp only [raw]; rw [← tangentProj_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hji h)]
    have hfun : (fun X : SphereConfig (p' + 1) n ↦ (Φ X j : E)) = fun X ↦ (X j : E) := by
      funext X; rw [gsCoordDiffeo_apply_ne M θ i hθi X hji]
    rw [congrArg d hfun]; exact mfderiv_coord_coe j V v

private lemma gsCoordDiffeo_normalize_self {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ} (i : Fin n)
    (hθi : 0 < θ i ∧ θ i * (∑ l : Fin n with l ≠ i, |M i l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    normalizeVec ((Vstar i : EuclideanSpace ℝ (Fin (p' + 1))) - gsCoordBias M θ i Vstar) =
      (Vstar i : EuclideanSpace ℝ (Fin (p' + 1))) := by
  have h := congrArg (fun X : SphereConfig (p' + 1) n ↦
    (X i : EuclideanSpace ℝ (Fin (p' + 1)))) (gsCoordDiffeo_fix_of_isCriticalPoint i hθi hcrit)
  simpa [coe_gsCoordDiffeo_apply, gsCoordStep_apply_self, gsCoordBias] using h

private noncomputable def foldlGS {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (L : List (Fin n))
    (Φ₀ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n) :
    SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n :=
  L.foldl (fun Φ k ↦ Φ.trans (gsCoordDiffeo M θ k (hθ k))) Φ₀

private noncomputable def tangentDerivVec {p' n : ℕ}
    (Φ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n)
    (V : SphereConfig (p' + 1) n) (v : TangentSpace (sphereProdModel p' n) V) :
    Fin n → EuclideanSpace ℝ (Fin (p' + 1)) :=
  (configTangentEquiv (Φ V)
    (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ V v)).1

private lemma tangentDerivVec_trans_gsCoordDiffeo_fix {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ} (a : Fin n)
    (hθa : 0 < θ a ∧ θ a * (∑ l : Fin n with l ≠ a, |M a l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (Φ₀ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
      SphereConfig (p' + 1) n)
    (hΦ₀ : Φ₀ Vstar = Vstar)
    (v : TangentSpace (sphereProdModel p' n) Vstar) (q : Fin n) :
    tangentDerivVec (Φ₀.trans (gsCoordDiffeo M θ a hθa)) Vstar v q =
      if q = a then
        let y := ‖(Vstar a : EuclideanSpace ℝ (Fin (p' + 1))) -
          θ a • ∑ l : Fin n with l ≠ a, M a l •
            (Vstar l : EuclideanSpace ℝ (Fin (p' + 1)))‖
        y⁻¹ • tangentProj (Vstar a : EuclideanSpace ℝ (Fin (p' + 1)))
          (tangentDerivVec Φ₀ Vstar v a -
            θ a • ∑ l : Fin n with l ≠ a, M a l • tangentDerivVec Φ₀ Vstar v l)
      else tangentDerivVec Φ₀ Vstar v q := by
  have htrans :=
    congrFun (configTangentEquiv_val_trans Φ₀ (gsCoordDiffeo M θ a hθa) Vstar v) q
  have hstep := coe_configTangentEquiv_gsCoordDiffeo_mfderiv M θ a hθa (Φ₀ Vstar)
    (mfderiv (sphereProdModel p' n) (sphereProdModel p' n) Φ₀ Vstar v) q
  have hcoord : (Φ₀ Vstar a : EuclideanSpace ℝ (Fin (p' + 1))) =
      (Vstar a : EuclideanSpace ℝ (Fin (p' + 1))) := by rw [hΦ₀]
  have hbias : gsCoordBias M θ a (Φ₀ Vstar) = gsCoordBias M θ a Vstar := by rw [hΦ₀]
  rw [tangentDerivVec, htrans, hstep]
  dsimp only [tangentDerivVec]
  rw [hcoord, hbias, gsCoordDiffeo_normalize_self a hθa hcrit]
  simp only [gsCoordBias]

private lemma mfderiv_foldl_gsCoordDiffeo_fix {p' n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    ∀ (L : List (Fin n)), L.Nodup →
      ∀ (Φ₀ : SphereConfig (p' + 1) n ≃ₘ⟮sphereProdModel p' n, sphereProdModel p' n⟯
          SphereConfig (p' + 1) n), Φ₀ Vstar = Vstar →
      ∀ (v : TangentSpace (sphereProdModel p' n) Vstar) (j : Fin n),
        (j ∉ L → tangentDerivVec (foldlGS M θ hθ L Φ₀) Vstar v j =
          tangentDerivVec Φ₀ Vstar v j) ∧
        (j ∈ L →
          let y := ‖(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) -
            θ j • ∑ l : Fin n with l ≠ j, M j l •
              (Vstar l : EuclideanSpace ℝ (Fin (p' + 1)))‖
          tangentDerivVec (foldlGS M θ hθ L Φ₀) Vstar v j =
            y⁻¹ • tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
              (tangentDerivVec Φ₀ Vstar v j -
                θ j • ∑ l : Fin n with l ≠ j, M j l •
                  if l ∈ L ∧ L.idxOf l < L.idxOf j then
                    tangentDerivVec (foldlGS M θ hθ L Φ₀) Vstar v l
                  else tangentDerivVec Φ₀ Vstar v l)) := by
  intro L
  induction L with
  | nil => intro _ Φ₀ _ v j; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | cons a L ih =>
    intro hnd Φ₀ hΦ₀_fix v j
    obtain ⟨ha_notin, hL_nd⟩ := List.nodup_cons.mp hnd
    have hΦ₁_fix : (Φ₀.trans (gsCoordDiffeo M θ a (hθ a))) Vstar = Vstar := by
      rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ₀_fix]
      exact gsCoordDiffeo_fix_of_isCriticalPoint a (hθ a) hcrit
    have ih' := ih hL_nd (Φ₀.trans (gsCoordDiffeo M θ a (hθ a))) hΦ₁_fix v
    have hfold_eq : foldlGS M θ hθ (a :: L) Φ₀ =
        foldlGS M θ hθ L (Φ₀.trans (gsCoordDiffeo M θ a (hθ a))) := rfl
    have hw₁ := tangentDerivVec_trans_gsCoordDiffeo_fix a (hθ a) hcrit Φ₀ hΦ₀_fix v
    rw [hfold_eq]
    constructor
    · intro hj_notin
      have hj_ne : j ≠ a := fun h ↦ hj_notin (h ▸ List.mem_cons_self)
      have hj_notinL : j ∉ L := fun h ↦ hj_notin (List.mem_cons_of_mem a h)
      rw [(ih' j).1 hj_notinL, hw₁ j, ite_eq_right_iff.mpr fun h ↦ False.elim (hj_ne h)]
    · intro hj_in
      rcases List.mem_cons.mp hj_in with rfl | hj_inL
      · rw [(ih' j).1 ha_notin, hw₁ j, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        refine congrArg (fun z ↦ _ • tangentProj _ (_ - θ j • z)) ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hcond : ¬ (l ∈ j :: L ∧ (j :: L).idxOf l < (j :: L).idxOf j) := by simp
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
      · have hj_ne : j ≠ a := fun h ↦ ha_notin (h ▸ hj_inL)
        rw [(ih' j).2 hj_inL, hw₁ j, ite_eq_right_iff.mpr fun h ↦ False.elim (hj_ne h)]
        refine congrArg (fun z ↦ _ • tangentProj _ (_ - θ j • z)) ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1
        by_cases hla : l = a
        · rw [hla]
          have hl_idx : (a :: L).idxOf a < (a :: L).idxOf j := by
            rw [List.idxOf_cons_self, List.idxOf_cons_ne L hj_ne.symm]
            exact Nat.zero_lt_succ _
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha_notin h.1),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨List.mem_cons_self, hl_idx⟩)]
          exact ((ih' a).1 ha_notin).symm
        · have hiff : (l ∈ L ∧ L.idxOf l < L.idxOf j) ↔
              (l ∈ a :: L ∧ (a :: L).idxOf l < (a :: L).idxOf j) := by
            rw [List.mem_cons, List.idxOf_cons_ne L (Ne.symm hla),
              List.idxOf_cons_ne L hj_ne.symm]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Nat.succ_lt_succ h2⟩, fun ⟨h1, h2⟩ ↦
              ⟨h1.resolve_left hla, Nat.lt_of_succ_lt_succ h2⟩⟩
          by_cases hc : l ∈ L ∧ L.idxOf l < L.idxOf j
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hc),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mp hc))]
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hc (hiff.mpr h)),
              hw₁ l, ite_eq_right_iff.mpr fun h ↦ False.elim (hla h)]

private lemma configTangentEquiv_dhSM_tangent_val {p' n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (Vstar : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ Vstar = Vstar)
    (v : TangentSpace (sphereProdModel p' n) Vstar) :
    let Φ₀ := Diffeomorph.refl (sphereProdModel p' n) (SphereConfig (p' + 1) n) ∞
    (configTangentEquiv Vstar (dhSM_tangent M θ hθ Vstar hfix v)).1 =
      tangentDerivVec (foldlGS M θ hθ (List.finRange n) Φ₀) Vstar v := by
  intro Φ₀
  have hcast : dhSM_tangent M θ hθ Vstar hfix v =
      tangentSpaceCast (I := sphereProdModel p' n) (hSM_diffeo M θ hθ Vstar) Vstar
        (mfderiv (sphereProdModel p' n) (sphereProdModel p' n)
          (hSM_diffeo M θ hθ) Vstar v) := by
    rw [dhSM_tangent_eq_tangentSpaceCast_comp]; rfl
  rw [hcast, configTangentEquiv_tangentSpaceCast_val
    ((coe_hSM_diffeo_apply M θ hθ Vstar).trans hfix)]
  rfl

/-- **Block Gauss–Seidel recursion for the differential `Dh_{SM}(V*)`** at any critical point
`V*`: under `configTangentEquiv V*`, `W = dhSM_tangent V* v` satisfies
`W j = y_j⁻¹ • tangentProj (V* j) (U j - θ j • (∑ l < j, M j l • W l + ∑ l > j, M j l • U l))`,
where `y_j = ‖(V* j : E) - θ j • ∑ l ≠ j, M j l • (V* l : E)‖ > 0`. -/
theorem coe_configTangentEquiv_dhSM_tangent_apply {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (v : TangentSpace (sphereProdModel p' n) Vstar) (j : Fin n) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    let U := (configTangentEquiv Vstar v).1
    let W := (configTangentEquiv Vstar (dhSM_tangent M θ hθ Vstar hfix v)).1
    let y := ‖(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) -
      θ j • ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin (p' + 1)))‖
    W j = y⁻¹ • tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
      (U j - θ j • (∑ l : Fin n with l < j, M j l • W l +
        ∑ l : Fin n with j < l, M j l • U l)) := by
  intro hfix U W y
  let Φ₀ := Diffeomorph.refl (sphereProdModel p' n) (SphereConfig (p' + 1) n) ∞
  have hfold := (mfderiv_foldl_gsCoordDiffeo_fix M θ hθ hcrit (List.finRange n)
    (List.nodup_finRange n) Φ₀ rfl v j).2 (List.mem_finRange j)
  have hw₀_eq : tangentDerivVec Φ₀ Vstar v = U := by
    funext q
    rw [tangentDerivVec, coe_configTangentEquiv_mfderiv_coord Φ₀ Vstar
      ((Φ₀.mdifferentiable (by simp)).mdifferentiableAt) v q]
    exact mfderiv_coord_coe q Vstar v
  have hwL_eq := configTangentEquiv_dhSM_tangent_val M θ hθ Vstar hfix v
  rw [show W j = (configTangentEquiv Vstar (dhSM_tangent M θ hθ Vstar hfix v)).1 j from rfl,
    congrFun hwL_eq j, hfold, hw₀_eq]
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) =
      Finset.univ.filter (· ≠ j) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  have hsum_split :
      (∑ l : Fin n with l ≠ j, M j l •
        if l ∈ List.finRange n ∧ (List.finRange n).idxOf l < (List.finRange n).idxOf j then
          tangentDerivVec (foldlGS M θ hθ (List.finRange n) Φ₀) Vstar v l
        else U l) =
      ∑ l : Fin n with l < j, M j l • W l + ∑ l : Fin n with j < l, M j l • U l := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hcond : l ∈ List.finRange n ∧
          (List.finRange n).idxOf l < (List.finRange n).idxOf j :=
        ⟨List.mem_finRange l, by simpa [List.idxOf_finRange] using hl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond), ← congrFun hwL_eq l]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hcond : ¬ (l ∈ List.finRange n ∧
          (List.finRange n).idxOf l < (List.finRange n).idxOf j) := fun ⟨_, hlt⟩ ↦ by
        rw [List.idxOf_finRange, List.idxOf_finRange] at hlt; exact lt_asymm hl hlt
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
  rw [hsum_split]

/-- Ambient tangent-space form of the block Gauss–Seidel recursion, acting directly on
`U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V* U}`. -/
theorem coe_configTangentEquiv_dhSM_tangent_symm_apply {p' n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U})
    (j : Fin n) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    let W := (configTangentEquiv Vstar
      (dhSM_tangent M θ hθ Vstar hfix ((configTangentEquiv Vstar).symm U))).1
    let y := ‖(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) -
      θ j • ∑ l : Fin n with l ≠ j, M j l • (Vstar l : EuclideanSpace ℝ (Fin (p' + 1)))‖
    W j = y⁻¹ • tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
      (U.1 j - θ j • (∑ l : Fin n with l < j, M j l • W l +
        ∑ l : Fin n with j < l, M j l • U.1 l)) := by
  have h := coe_configTangentEquiv_dhSM_tangent_apply hθ hcrit
    ((configTangentEquiv Vstar).symm U) j
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

end CriticalPointDifferential

end Papers.arxiv_2104_00360
