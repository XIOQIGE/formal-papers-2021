module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.GegenbauerBounds
public import PaperLib.MeasureTheory.Group.OrthogonalHaar
public import Papers.arxiv_2101_03658.SphericalPoly

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Lebesgue Constants and Projection Lower Bounds for `S_n`

Formalizes the kernel decay estimates, the Marcinkiewicz–Berman / Daugavet projection lower bound
(`‖S_n‖ ≤ ‖P‖` for any continuous projection `P` onto `Π_n^d`), and the exact Lebesgue constant
formula and sharp asymptotic `‖S_n‖ ≍ (n + 1)^{(d-1)/2}` for the orthogonal projection `S_n` on
`C(𝕊^d, ℝ)` (`main.tex:900-903`) of Wanting Lu and Heping Wang, arXiv:2101.03658.

## Main declarations

* `Papers.arxiv_2101_03658.abs_reproducingKernel_cos_le`,
  `Papers.arxiv_2101_03658.abs_reproducingKernel_le_rpow`
* `Papers.arxiv_2101_03658.IsSpherePolyProj`,
  `Papers.arxiv_2101_03658.rotActC`, `Papers.arxiv_2101_03658.avgProjCLM`,
  `Papers.arxiv_2101_03658.exists_orthogonalGroup_swap`,
  `Papers.arxiv_2101_03658.norm_sphereProjOp_le_of_isSpherePolyProj`
* `Papers.arxiv_2101_03658.norm_sphereProjOp_eq_integral_abs_reproducingKernel`,
  `Papers.arxiv_2101_03658.norm_sphereProjOp_bounds`,
  `Papers.arxiv_2101_03658.norm_sphereProjOp_bounds_pos`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Polynomial Set TauCeti TauCeti.Probability
open scoped ENNReal Nat RealInnerProductSpace Topology

/-! ### 1. Kernel decay bounds for `reproducingKernel` -/

private lemma abs_gegenbauerPoly_succ_cos_le {d : ℕ} (hd : 2 ≤ d) {n j : ℕ}
    (hn : 1 ≤ n) (hjn : j ≤ n) (hnj : n - 1 ≤ j) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    |(Polynomial.gegenbauerPoly ℝ (((d : ℝ) + 1) / 2) j).eval (Real.cos θ)| ≤
      (Real.exp (d : ℝ) * 2 ^ d * MvPolynomial.sphericalLegendreDecayConst (d + 3) *
        2 ^ (((d : ℝ) + 1) / 2)) *
        (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) := by
  set lam' : ℝ := ((d : ℝ) + 1) / 2
  have hlam'_pos : 0 < lam' := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [lam']; linarith
  have hlam'_eq : (((d + 3 : ℕ) : ℝ) - 2) / 2 = lam' := by
    dsimp [lam']; push_cast; ring
  have hdiv := MvPolynomial.eval_sphericalLegendrePoly_eq_div (d + 3) j (Real.cos θ)
  rw [hlam'_eq] at hdiv
  have hev1_pos : 0 < (Polynomial.gegenbauerPoly ℝ lam' j).eval 1 :=
    Polynomial.eval_one_gegenbauerPoly_pos hlam'_pos j
  have heq_mul : |(Polynomial.gegenbauerPoly ℝ lam' j).eval (Real.cos θ)| =
      (Polynomial.gegenbauerPoly ℝ lam' j).eval 1 *
        |(MvPolynomial.sphericalLegendrePoly (d + 3) j).eval (Real.cos θ)| := by
    rw [hdiv, abs_div, abs_of_pos hev1_pos, mul_div_cancel₀ _ hev1_pos.ne']
  have hev1_le : (Polynomial.gegenbauerPoly ℝ lam' j).eval 1 ≤
      Real.exp (d : ℝ) * 2 ^ d * (n : ℝ) ^ d := by
    have hb := Polynomial.eval_one_gegenbauerPoly_le_rpow hlam'_pos j
    have h2lam : 2 * lam' - 1 = (d : ℝ) := by dsimp [lam']; ring
    rw [h2lam, max_eq_left (Nat.cast_nonneg d), Real.rpow_natCast] at hb
    have hjn_r : (j : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      linarith
    have hpow : ((j : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d := by
      calc ((j : ℝ) + 1) ^ d
          ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hjn_r d
        _ = 2 ^ d * (n : ℝ) ^ d := mul_pow _ _ _
    exact hb.trans (by
      calc Real.exp (d : ℝ) * ((j : ℝ) + 1) ^ d
          ≤ Real.exp (d : ℝ) * (2 ^ d * (n : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = Real.exp (d : ℝ) * 2 ^ d * (n : ℝ) ^ d := by ring)
  have hbern := MvPolynomial.abs_eval_sphericalLegendrePoly_cos_le (n := d + 3) (j := j)
    (by omega) hθ
  rw [hlam'_eq] at hbern
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_lb : ((n : ℝ) / 2) * Real.sin θ ≤ ((j : ℝ) + lam') * Real.sin θ := by
    have hj_lb : (n : ℝ) - 1 ≤ (j : ℝ) := by
      have : n - 1 ≤ j := hnj
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hn, Nat.cast_one] at hcast
      exact hcast
    have hlam'_ge : (1 : ℝ) ≤ lam' := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [lam']; linarith
    have hsum_lb : (n : ℝ) / 2 ≤ (j : ℝ) + lam' := by linarith
    exact mul_le_mul_of_nonneg_right hsum_lb hsin_pos.le
  have hrpow_le : (((j : ℝ) + lam') * Real.sin θ) ^ (-lam') ≤
      (((n : ℝ) / 2) * Real.sin θ) ^ (-lam') :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprod_lb (neg_nonpos.mpr hlam'_pos.le)
  have hrpow_eq : (((n : ℝ) / 2) * Real.sin θ) ^ (-lam') =
      2 ^ lam' * (n : ℝ) ^ (-lam') * (Real.sin θ) ^ (-lam') := by
    rw [Real.mul_rpow (by positivity) hsin_pos.le,
      Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hn_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      inv_div_inv, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hbern2 : |(MvPolynomial.sphericalLegendrePoly (d + 3) j).eval (Real.cos θ)| ≤
      MvPolynomial.sphericalLegendreDecayConst (d + 3) * 2 ^ lam' *
        (n : ℝ) ^ (-lam') * (Real.sin θ) ^ (-lam') := by
    refine hbern.trans ?_
    have hdec := (MvPolynomial.sphericalLegendreDecayConst_pos (by omega : 3 ≤ d + 3)).le
    calc MvPolynomial.sphericalLegendreDecayConst (d + 3) *
          (((j : ℝ) + lam') * Real.sin θ) ^ (-lam')
        ≤ MvPolynomial.sphericalLegendreDecayConst (d + 3) *
            (((n : ℝ) / 2) * Real.sin θ) ^ (-lam') :=
          mul_le_mul_of_nonneg_left hrpow_le hdec
      _ = MvPolynomial.sphericalLegendreDecayConst (d + 3) * 2 ^ lam' *
            (n : ℝ) ^ (-lam') * (Real.sin θ) ^ (-lam') := by
          rw [hrpow_eq]; ring
  rw [heq_mul]
  have hprod_le : (Polynomial.gegenbauerPoly ℝ lam' j).eval 1 *
        |(MvPolynomial.sphericalLegendrePoly (d + 3) j).eval (Real.cos θ)| ≤
      (Real.exp (d : ℝ) * 2 ^ d * (n : ℝ) ^ d) *
        (MvPolynomial.sphericalLegendreDecayConst (d + 3) * 2 ^ lam' *
          (n : ℝ) ^ (-lam') * (Real.sin θ) ^ (-lam')) :=
    mul_le_mul hev1_le hbern2 (abs_nonneg _) (by positivity)
  refine hprod_le.trans_eq ?_
  have hnpow : (n : ℝ) ^ d * (n : ℝ) ^ (-lam') = (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hn_pos]
    congr 1; dsimp [lam']; ring
  calc (Real.exp (d : ℝ) * 2 ^ d * (n : ℝ) ^ d) *
        (MvPolynomial.sphericalLegendreDecayConst (d + 3) * 2 ^ lam' *
          (n : ℝ) ^ (-lam') * (Real.sin θ) ^ (-lam'))
      = (Real.exp (d : ℝ) * 2 ^ d * MvPolynomial.sphericalLegendreDecayConst (d + 3) *
          2 ^ lam') * ((n : ℝ) ^ d * (n : ℝ) ^ (-lam')) * (Real.sin θ) ^ (-lam') := by ring
    _ = _ := by rw [hnpow]

/-- Bernstein decay bound away from the poles for `reproducingKernel`. -/
theorem abs_reproducingKernel_cos_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      ∀ x y : Sphere d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          Real.cos θ →
        |reproducingKernel d n x y| ≤
          C * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) := by
  let C₀ : ℝ := Real.exp (d : ℝ) * 2 ^ d * MvPolynomial.sphericalLegendreDecayConst (d + 3) *
    2 ^ (((d : ℝ) + 1) / 2)
  have hdec_pos : 0 < MvPolynomial.sphericalLegendreDecayConst (d + 3) :=
    MvPolynomial.sphericalLegendreDecayConst_pos (by omega)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨2 * C₀, by positivity, fun {n} hn {θ} hθ x y hxy ↦ ?_⟩
  rw [reproducingKernel_eq_gegenbauer_succ_add hd n x y]
  dsimp only
  have hn_ne : n ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_ne), hxy,
    show (((d : ℝ) - 1) / 2 + 1) = ((d : ℝ) + 1) / 2 by ring]
  have h1 := abs_gegenbauerPoly_succ_cos_le hd hn le_rfl (Nat.sub_le n 1) hθ
  have h2 := abs_gegenbauerPoly_succ_cos_le hd hn (Nat.sub_le n 1) le_rfl hθ
  refine (abs_add_le _ _).trans ?_
  calc |(Polynomial.gegenbauerPoly ℝ (((d : ℝ) + 1) / 2) n).eval (Real.cos θ)| +
        |(Polynomial.gegenbauerPoly ℝ (((d : ℝ) + 1) / 2) (n - 1)).eval (Real.cos θ)|
      ≤ C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) +
          C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) :=
        add_le_add h1 h2
    _ = 2 * C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) := by
        ring

/-- Global uniform bound `|E_n(x, y)| ≤ C * n^d` for `reproducingKernel`. -/
theorem abs_reproducingKernel_le_rpow {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x y : Sphere d,
      |reproducingKernel d n x y| ≤ C * (n : ℝ) ^ d := by
  rcases reproducingKernel_diag_bounds_pos hd with ⟨_, _, c₂, hc₂, hdiag⟩
  refine ⟨c₂, hc₂, fun {n} hn x y ↦ ?_⟩
  have hle := abs_reproducingKernel_le_finrank d n x y
  rw [← reproducingKernel_self_eq_finrank d n x] at hle
  exact hle.trans (hdiag hn x).2

/-! ### 2. Marcinkiewicz–Berman / Daugavet projection lower bound -/

/-- Predicate asserting that `P : C(𝕊^d, ℝ) →L[ℝ] C(𝕊^d, ℝ)` is a continuous linear projection
onto the spherical polynomial space `Π_n^d`. -/
def IsSpherePolyProj (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) : Prop :=
  (∀ f : C(Sphere d, ℝ), P f ∈ spherePolySubmodule d n) ∧
    ∀ p : C(Sphere d, ℝ), p ∈ spherePolySubmodule d n → P p = p

theorem isSpherePolyProj_def (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) :
    IsSpherePolyProj d n P =
      ((∀ f : C(Sphere d, ℝ), P f ∈ spherePolySubmodule d n) ∧
        ∀ p : C(Sphere d, ℝ), p ∈ spherePolySubmodule d n → P p = p) := (rfl)

@[simp]
theorem isSpherePolyProj_iff {d n : ℕ} {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)} :
    IsSpherePolyProj d n P ↔
      (∀ f : C(Sphere d, ℝ), P f ∈ spherePolySubmodule d n) ∧
        ∀ p : C(Sphere d, ℝ), p ∈ spherePolySubmodule d n → P p = p := Iff.rfl

/-- Right-action pullback of a continuous function on `𝕊^d` by `g ∈ O(d + 1)`. -/
def rotActC {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) : C(Sphere d, ℝ) :=
  f.comp ⟨Matrix.OrthogonalGroup.actSphere g,
    Matrix.OrthogonalGroup.continuous_actSphere_right g⟩

theorem rotActC_def {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) :
    rotActC g f =
      f.comp ⟨Matrix.OrthogonalGroup.actSphere g,
        Matrix.OrthogonalGroup.continuous_actSphere_right g⟩ := (rfl)

@[simp]
theorem rotActC_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) (x : Sphere d) :
    rotActC g f x = f (Matrix.OrthogonalGroup.actSphere g x) := (rfl)

@[simp]
theorem rotActC_one {d : ℕ} (f : C(Sphere d, ℝ)) :
    rotActC (1 : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) f = f := by
  ext x; simp

theorem rotActC_mul {d : ℕ} (g₁ g₂ : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) :
    rotActC (g₁ * g₂) f = rotActC g₂ (rotActC g₁ f) := by
  ext x; simp [Matrix.OrthogonalGroup.actSphere_mul]

theorem rotActC_add {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f₁ f₂ : C(Sphere d, ℝ)) :
    rotActC g (f₁ + f₂) = rotActC g f₁ + rotActC g f₂ := by
  ext x; simp

theorem rotActC_smul {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (c : ℝ) (f : C(Sphere d, ℝ)) :
    rotActC g (c • f) = c • rotActC g f := by
  ext x; simp

theorem norm_rotActC {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) : ‖rotActC g f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
    simpa [rotActC_apply] using f.norm_coe_le_norm (Matrix.OrthogonalGroup.actSphere g x)
  · refine (ContinuousMap.norm_le _ (norm_nonneg (rotActC g f))).mpr fun x ↦ ?_
    have hx : f x = rotActC g f (Matrix.OrthogonalGroup.actSphere g⁻¹ x) := by
      rw [rotActC_apply, Matrix.OrthogonalGroup.actSphere_actSphere_inv]
    calc ‖f x‖ = ‖rotActC g f (Matrix.OrthogonalGroup.actSphere g⁻¹ x)‖ := by rw [hx]
      _ ≤ ‖rotActC g f‖ := (rotActC g f).norm_coe_le_norm _

/-- Continuous linear map induced by `rotActC g` on `C(𝕊^d, ℝ)`. -/
def rotActCLM {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := rotActC g
      map_add' := rotActC_add g
      map_smul' := rotActC_smul g }
    1 (fun f ↦ by simp [norm_rotActC])

theorem rotActCLM_def {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    rotActCLM g =
      LinearMap.mkContinuous
        { toFun := rotActC g
          map_add' := rotActC_add g
          map_smul' := rotActC_smul g }
        1 (fun f ↦ by simp [norm_rotActC]) := (rfl)

@[simp]
theorem rotActCLM_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (f : C(Sphere d, ℝ)) : rotActCLM g f = rotActC g f := (rfl)

theorem rotActC_mem_spherePolySubmodule {d n : ℕ}
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) :
    rotActC g p ∈ spherePolySubmodule d n := by
  rcases mem_spherePolySubmodule_iff.mp hp with ⟨Q, hQ, rfl⟩
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := g
  refine mem_spherePolySubmodule_iff.mpr ⟨MvPolynomial.linearSubst M Q, ?_, ?_⟩
  · have hQeq : Q = ∑ m ∈ Finset.range (Q.totalDegree + 1),
        MvPolynomial.homogeneousComponent m Q :=
      (@MvPolynomial.sum_homogeneousComponent (Fin (d + 1)) ℝ _ Q).symm
    have hsum : MvPolynomial.linearSubst M Q =
        ∑ m ∈ Finset.range (Q.totalDegree + 1),
          MvPolynomial.linearSubst M (MvPolynomial.homogeneousComponent m Q) := by
      conv_lhs => rw [hQeq]
      rw [map_sum]
    rw [hsum]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
    have hhom :
        (MvPolynomial.linearSubst M (MvPolynomial.homogeneousComponent m Q)).IsHomogeneous m :=
      (MvPolynomial.homogeneousComponent_isHomogeneous m Q).linearSubst M
    exact hhom.totalDegree_le.trans hm_le
  · ext u
    simp only [rotActC_apply, MvPolynomial.sphereEval_apply, MvPolynomial.eval_linearSubst]
    have hcoe : (Matrix.OrthogonalGroup.actSphere g u : EuclideanSpace ℝ (Fin (d + 1))).ofLp =
        Matrix.mulVec M (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp := by
      rw [Matrix.OrthogonalGroup.coe_actSphere,
        Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
    rw [hcoe]

private lemma continuous_rotActC_left {d : ℕ} (f : C(Sphere d, ℝ)) :
    Continuous (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦ rotActC g f) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : Matrix.orthogonalGroup (Fin (d + 1)) ℝ × Sphere d ↦
    f (Matrix.OrthogonalGroup.actSphere p.1 p.2))
  exact f.continuous.comp Matrix.OrthogonalGroup.continuous_actSphere

private lemma continuous_avgProjIntegrand {d : ℕ}
    (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) (f : C(Sphere d, ℝ)) :
    Continuous (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      rotActC g⁻¹ (P (rotActC g f))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦ P (rotActC g f)) :=
    P.continuous.comp (continuous_rotActC_left f)
  have h2 : Continuous (fun p : Matrix.orthogonalGroup (Fin (d + 1)) ℝ × Sphere d ↦
      Matrix.OrthogonalGroup.actSphere p.1⁻¹ p.2) :=
    Matrix.OrthogonalGroup.continuous_actSphere.comp (continuous_inv.prodMap continuous_id)
  exact continuous_eval.comp ((h1.comp continuous_fst).prodMk h2)

private lemma integrable_avgProjIntegrand {d : ℕ}
    (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) (f : C(Sphere d, ℝ)) :
    Integrable (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      rotActC g⁻¹ (P (rotActC g f))) (Matrix.OrthogonalGroup.haarProbMeasure (d + 1)) := by
  refine Integrable.of_bound (continuous_avgProjIntegrand P f).aestronglyMeasurable
    (‖P‖ * ‖f‖) (ae_of_all _ fun g ↦ ?_)
  rw [norm_rotActC]
  exact (P.le_opNorm (rotActC g f)).trans_eq (by rw [norm_rotActC])

private lemma avgProjFun_bound {d : ℕ}
    (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) (f : C(Sphere d, ℝ)) :
    ‖∫ g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ,
        rotActC g⁻¹ (P (rotActC g f)) ∂Matrix.OrthogonalGroup.haarProbMeasure (d + 1)‖ ≤
      ‖P‖ * ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_norm : Integrable (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
        ‖rotActC g⁻¹ (P (rotActC g f))‖)
      (Matrix.OrthogonalGroup.haarProbMeasure (d + 1)) :=
    (integrable_avgProjIntegrand P f).norm
  have hmono := integral_mono hint_norm (integrable_const (‖P‖ * ‖f‖)) fun g ↦ by
    dsimp only
    rw [norm_rotActC]
    exact (P.le_opNorm (rotActC g f)).trans_eq (by rw [norm_rotActC])
  refine hmono.trans_eq ?_
  simp [probReal_univ]

/-- Haar-averaged rotation-invariant projection `P̄` associated to `P`. -/
def avgProjCLM (d _n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) :
    C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ,
        rotActC g⁻¹ (P (rotActC g f)) ∂Matrix.OrthogonalGroup.haarProbMeasure (d + 1)
      map_add' := fun f₁ f₂ ↦ by
        have hfun : (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
              rotActC g⁻¹ (P (rotActC g (f₁ + f₂)))) =
            fun g ↦ rotActC g⁻¹ (P (rotActC g f₁)) + rotActC g⁻¹ (P (rotActC g f₂)) := by
          funext g; simp only [rotActC_add, map_add]
        rw [hfun]
        exact integral_add (integrable_avgProjIntegrand P f₁) (integrable_avgProjIntegrand P f₂)
      map_smul' := fun c f ↦ by
        have hfun : (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
              rotActC g⁻¹ (P (rotActC g (c • f)))) =
            fun g ↦ c • rotActC g⁻¹ (P (rotActC g f)) := by
          funext g; simp only [rotActC_smul, map_smul]
        rw [hfun, integral_smul]
        rfl }
    ‖P‖ (avgProjFun_bound P)

theorem avgProjCLM_def (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ))
    (f : C(Sphere d, ℝ)) :
    avgProjCLM d n P f =
      ∫ g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ,
        rotActC g⁻¹ (P (rotActC g f)) ∂Matrix.OrthogonalGroup.haarProbMeasure (d + 1) := (rfl)

@[simp]
theorem avgProjCLM_apply (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ))
    (f : C(Sphere d, ℝ)) :
    avgProjCLM d n P f =
      ∫ g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ,
        rotActC g⁻¹ (P (rotActC g f)) ∂Matrix.OrthogonalGroup.haarProbMeasure (d + 1) := (rfl)

theorem norm_avgProjCLM_le (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) :
    ‖avgProjCLM d n P‖ ≤ ‖P‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg P) (avgProjFun_bound P)

theorem avgProjCLM_mem_spherePolySubmodule {d n : ℕ}
    {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)} (hP : IsSpherePolyProj d n P)
    (f : C(Sphere d, ℝ)) :
    avgProjCLM d n P f ∈ spherePolySubmodule d n := by
  have hcomm := ContinuousLinearMap.integral_comp_comm (sphereProjOp d n)
    (integrable_avgProjIntegrand P f)
  have hfix : (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      sphereProjOp d n (rotActC g⁻¹ (P (rotActC g f)))) =
      fun g ↦ rotActC g⁻¹ (P (rotActC g f)) := by
    funext g
    rw [sphereProjOp_apply]
    exact sphereProjCont_of_mem (rotActC_mem_spherePolySubmodule g⁻¹ (hP.1 (rotActC g f)))
  rw [hfix, ← avgProjCLM_apply d n P f] at hcomm
  rw [hcomm, sphereProjOp_apply]
  exact sphereProjCont_mem d n (avgProjCLM d n P f)

theorem avgProjCLM_of_mem {d n : ℕ} {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)}
    (hP : IsSpherePolyProj d n P) {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n) :
    avgProjCLM d n P p = p := by
  rw [avgProjCLM_apply]
  have hconst : (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      rotActC g⁻¹ (P (rotActC g p))) = fun _ ↦ p := by
    funext g
    rw [hP.2 _ (rotActC_mem_spherePolySubmodule g hp), ← rotActC_mul, mul_inv_cancel, rotActC_one]
  rw [hconst, integral_const, probReal_univ, one_smul]

theorem rotActC_avgProjCLM (d n : ℕ) (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ))
    (h : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) (f : C(Sphere d, ℝ)) :
    rotActC h (avgProjCLM d n P f) = avgProjCLM d n P (rotActC h f) := by
  rw [avgProjCLM_apply, avgProjCLM_apply]
  have hcomm := ContinuousLinearMap.integral_comp_comm (rotActCLM h)
    (integrable_avgProjIntegrand P f)
  simp only [rotActCLM_apply] at hcomm
  rw [← hcomm]
  have hrewrite : (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      rotActC h (rotActC g⁻¹ (P (rotActC g f)))) =
      fun g ↦ rotActC (h⁻¹ * g)⁻¹ (P (rotActC (h⁻¹ * g) (rotActC h f))) := by
    funext g
    rw [← rotActC_mul, ← rotActC_mul]
    simp [mul_inv_rev]
  rw [hrewrite]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      rotActC g⁻¹ (P (rotActC g (rotActC h f)))) h⁻¹

/-- Householder reflection in `O(d + 1)` exchanging two unit vectors `u, v ∈ 𝕊^d`. -/
theorem exists_orthogonalGroup_swap {d : ℕ} (u v : Sphere d) :
    ∃ g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ,
      Matrix.OrthogonalGroup.actSphere g u = v ∧
        Matrix.OrthogonalGroup.actSphere g v = u := by
  let U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) -
      (v : EuclideanSpace ℝ (Fin (d + 1)))))ᗮ.reflection
  have hnorm : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ =
      ‖(v : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v]
  have hUuv : U (u : EuclideanSpace ℝ (Fin (d + 1))) = (v : EuclideanSpace ℝ (Fin (d + 1))) :=
    Submodule.reflection_sub hnorm
  have hUvu : U (v : EuclideanSpace ℝ (Fin (d + 1))) = (u : EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← hUuv]
    exact Submodule.reflection_reflection _ _
  obtain ⟨g, hg⟩ := Matrix.OrthogonalGroup.toLinearIsometryEquiv_surjective (d + 1) U
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Matrix.OrthogonalGroup.coe_actSphere, hg, hUuv]
  · rw [Matrix.OrthogonalGroup.coe_actSphere, hg, hUvu]

theorem rotActC_zonalHarmonic {d : ℕ} (m : ℕ)
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) (u : Sphere d) :
    rotActC g (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ)) =
      (MvPolynomial.zonalHarmonic m (Matrix.OrthogonalGroup.actSphere g⁻¹ u) :
        C(Sphere d, ℝ)) := by
  ext x
  let U := Matrix.OrthogonalGroup.toLinearIsometryEquiv g
  have hinv : U.unitSphereEquiv (Matrix.OrthogonalGroup.actSphere g⁻¹ u) = u := by
    refine Subtype.ext ?_
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← Matrix.OrthogonalGroup.coe_actSphere g]
    exact congrArg Subtype.val (Matrix.OrthogonalGroup.actSphere_actSphere_inv g u)
  have hx : U.unitSphereEquiv x = Matrix.OrthogonalGroup.actSphere g x := by
    refine Subtype.ext ?_
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, Matrix.OrthogonalGroup.coe_actSphere]
  have hz := MvPolynomial.zonalHarmonic_map_linearIsometryEquiv m U
    (Matrix.OrthogonalGroup.actSphere g⁻¹ u) x
  rw [hinv, hx] at hz
  simpa [rotActC_apply] using hz

theorem avgProjCLM_zonalHarmonic_symm (d n m : ℕ)
    (P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)) (u v : Sphere d) :
    avgProjCLM d n P (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ)) v =
      avgProjCLM d n P (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ)) u := by
  obtain ⟨g, hgu, hgv⟩ := exists_orthogonalGroup_swap u v
  have hgv_inv : Matrix.OrthogonalGroup.actSphere g⁻¹ v = u :=
    (Matrix.OrthogonalGroup.actSphere_eq_iff g u v).mp hgu |>.symm
  have h1 : avgProjCLM d n P (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ)) u =
      rotActC g (avgProjCLM d n P (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ))) v := by
    rw [rotActC_apply, hgv]
  rw [h1, rotActC_avgProjCLM, rotActC_zonalHarmonic, hgv_inv]

private lemma continuous_zonalHarmonic_pole {d : ℕ} (m : ℕ) :
    Continuous (fun u : Sphere d ↦ (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ))) := by
  let b := stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)
  let Yb (j) : C(Sphere d, ℝ) := (MvPolynomial.sphericalHarmonicEquivLp m).symm (b j)
  have hfun : (fun u : Sphere d ↦ (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ))) =
      fun u ↦ ∑ j, Yb j u • Yb j := by
    funext u
    ext v
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis m b u v]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (Yb j).continuous.smul continuous_const

private lemma eq_integral_smul_zonalHarmonic {d m : ℕ}
    {Y : C(Sphere d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    Y = ∫ u : Sphere d, Y u • (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ))
      ∂sphereMeasure d := by
  have hint : Integrable (fun u : Sphere d ↦
      Y u • (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ))) (sphereMeasure d) :=
    (Y.continuous.smul (continuous_zonalHarmonic_pole m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext v
  have heval := ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ v) hint
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at heval
  rw [← heval]
  have hsymm : (fun u : Sphere d ↦
      Y u * (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ)) v) =
      fun u ↦ (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ)) u * Y u := by
    funext u
    rw [MvPolynomial.zonalHarmonic_symm m u v, mul_comm]
  rw [hsymm]
  exact (MvPolynomial.integral_zonalHarmonic_mul m v ⟨Y, hY⟩).symm

private lemma avgProjCLM_eq_zero_of_gt {d n m : ℕ}
    {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)} (hP : IsSpherePolyProj d n P)
    (hm : n < m) {Y : C(Sphere d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    avgProjCLM d n P Y = 0 := by
  have hint : Integrable (fun u : Sphere d ↦
      Y u • (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ))) (sphereMeasure d) :=
    (Y.continuous.smul (continuous_zonalHarmonic_pole m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQcomm := ContinuousLinearMap.integral_comp_comm (avgProjCLM d n P) hint
  rw [← eq_integral_smul_zonalHarmonic hY] at hQcomm
  simp only [map_smul] at hQcomm
  ext v
  have hintQ : Integrable (fun u : Sphere d ↦
      Y u • avgProjCLM d n P (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ)))
      (sphereMeasure d) :=
    (Y.continuous.smul ((avgProjCLM d n P).continuous.comp
      (continuous_zonalHarmonic_pole m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heval := ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ v) hintQ
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at heval
  rw [← hQcomm, ← heval]
  have hflip : (fun u : Sphere d ↦
      Y u * avgProjCLM d n P (MvPolynomial.zonalHarmonic m u : C(Sphere d, ℝ)) v) =
      fun u ↦ Y u * avgProjCLM d n P (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ)) u := by
    funext u; rw [avgProjCLM_zonalHarmonic_symm]
  rw [hflip]
  let p := avgProjCLM d n P (MvPolynomial.zonalHarmonic m v : C(Sphere d, ℝ))
  have hp : p ∈ spherePolySubmodule d n := avgProjCLM_mem_spherePolySubmodule hP _
  change ∫ u : Sphere d, Y u * p u ∂sphereMeasure d = 0
  rw [← sphereL2Inner_def, sphereL2Inner_cont_eq_inner_toLp]
  let YLp := ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y
  let W : Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) :=
    { carrier := {q | ⟪YLp, q⟫ = 0}
      zero_mem' := by simp
      add_mem' := fun {u w} hu hw ↦ by
        change ⟪YLp, u + w⟫ = 0
        rw [inner_add_right, hu, hw, add_zero]
      smul_mem' := fun c {u} hu ↦ by
        change ⟪YLp, c • u⟫ = 0
        rw [inner_smul_right, hu, mul_zero] }
  have hYLp : YLp ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m :=
    MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩
  have hle : spherePolyLpSubmodule d n ≤ W := by
    rw [spherePolyLpSubmodule_def]
    refine iSup₂_le fun ℓ hℓ q hq ↦ ?_
    exact MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (by omega : m ≠ ℓ)
      ⟨YLp, hYLp⟩ ⟨q, hq⟩
  have hpLp : ContinuousMap.toLp 2 (sphereMeasure d) ℝ p ∈ spherePolyLpSubmodule d n := by
    rw [spherePolyLpSubmodule_eq_map]
    exact Submodule.mem_map_of_mem hp
  exact hle hpLp

theorem avgProjCLM_eq_sphereProjOp {d n : ℕ}
    {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)} (hP : IsSpherePolyProj d n P) :
    avgProjCLM d n P = sphereProjOp d n := by
  let T : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ) := avgProjCLM d n P - sphereProjOp d n
  have hle : (⨆ m : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) ≤ T.ker := by
    refine iSup_le fun m Y hY ↦ ?_
    change avgProjCLM d n P Y - sphereProjOp d n Y = 0
    rw [sub_eq_zero]
    rcases le_or_gt m n with hmn | hmn
    · have hYm : Y ∈ spherePolySubmodule d n := mem_spherePolySubmodule_of_mem_harmonic hmn hY
      rw [avgProjCLM_of_mem hP hYm, sphereProjOp_apply, sphereProjCont_of_mem hYm]
    · rw [avgProjCLM_eq_zero_of_gt hP hmn hY, sphereProjOp_apply]
      ext x
      rw [sphereProjCont_apply, sphereProjFun_apply, ContinuousMap.zero_apply]
      have hsum : (fun y : Sphere d ↦ Y y * reproducingKernel d n x y) =
          fun y ↦ ∑ ℓ ∈ Finset.range (n + 1),
            Y y * (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y := by
        funext y
        simp only [reproducingKernel_apply, Finset.mul_sum]
      rw [hsum, integral_finsetSum (Finset.range (n + 1))
        (f := fun ℓ (y : Sphere d) ↦
          Y y * (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y) fun ℓ _ ↦
        (Y.continuous.mul (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)).continuous
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), eq_comm]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hℓ_lt : ℓ ≠ m := by have := Finset.mem_range.mp hℓ; omega
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨pY, hpY, hpY_eq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (MvPolynomial.zonalHarmonic ℓ x).2 with ⟨pZ, hpZ, hpZ_eq⟩
      rw [← hpY_eq, ← hpZ_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
        hpY hpZ hℓ_lt.symm
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have htop := MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule (σ := Fin (d + 1))
  have hmem : f ∈ ((⊤ : Submodule ℝ C(Sphere d, ℝ)) : Set C(Sphere d, ℝ)) := trivial
  rw [← htop] at hmem
  change f ∈ closure ((⨆ m : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m :
      Submodule ℝ C(Sphere d, ℝ)) : Set C(Sphere d, ℝ)) at hmem
  have hsub : ((⨆ m : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m :
      Submodule ℝ C(Sphere d, ℝ)) : Set C(Sphere d, ℝ)) ⊆ (T.ker : Set C(Sphere d, ℝ)) := hle
  have hf : f ∈ T.ker := closure_minimal hsub T.isClosed_ker hmem
  exact sub_eq_zero.mp hf

/-- **Marcinkiewicz–Berman / Daugavet lower bound**: the orthogonal projection `S_n` minimizes
operator norm among all continuous linear projections `C(𝕊^d, ℝ) →L[ℝ] C(𝕊^d, ℝ)` onto `Π_n^d`. -/
theorem norm_sphereProjOp_le_of_isSpherePolyProj {d n : ℕ}
    {P : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ)} (hP : IsSpherePolyProj d n P) :
    ‖sphereProjOp d n‖ ≤ ‖P‖ := by
  rw [← avgProjCLM_eq_sphereProjOp hP]
  exact norm_avgProjCLM_le d n P

/-! ### 3. Exact Lebesgue constant formula and `n^{(d-1)/2}` asymptotics for `S_n` -/

private lemma integral_abs_reproducingKernel_eq (d n : ℕ) (x₁ x₂ : Sphere d) :
    ∫ y : Sphere d, |reproducingKernel d n x₁ y| ∂sphereMeasure d =
      ∫ y : Sphere d, |reproducingKernel d n x₂ y| ∂sphereMeasure d := by
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq (Matrix.orthogonalGroup (Fin (d + 1)) ℝ) x₁ x₂
  have hact : Matrix.OrthogonalGroup.actSphere g x₁ = x₂ := hg
  have hinv (y : Sphere d) :
      reproducingKernel d n x₂ (Matrix.OrthogonalGroup.actSphere g y) =
        reproducingKernel d n x₁ y := by
    simp only [reproducingKernel_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    let U := Matrix.OrthogonalGroup.toLinearIsometryEquiv g
    have hx₁ : U.unitSphereEquiv x₁ = x₂ := Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← Matrix.OrthogonalGroup.coe_actSphere g,
        hact]
    have hy : U.unitSphereEquiv y = Matrix.OrthogonalGroup.actSphere g y := Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, Matrix.OrthogonalGroup.coe_actSphere g]
    rw [← hx₁, ← hy]
    exact MvPolynomial.zonalHarmonic_map_linearIsometryEquiv ℓ U x₁ y
  have hmp : Measure.map (Matrix.OrthogonalGroup.actSphere g) (sphereMeasure d) =
      sphereMeasure d :=
    (Matrix.OrthogonalGroup.measurePreserving_actSphere g).map_eq
  have hcont : Continuous (fun y : Sphere d ↦ |reproducingKernel d n x₂ y|) :=
    (continuous_reproducingKernel_right d n x₂).abs
  rw [show (fun y : Sphere d ↦ |reproducingKernel d n x₁ y|) =
      fun y ↦ |reproducingKernel d n x₂ (Matrix.OrthogonalGroup.actSphere g y)| from
        funext fun y ↦ by rw [hinv y]]
  conv_rhs =>
    rw [← hmp, integral_map (Matrix.OrthogonalGroup.continuous_actSphere_right g
      ).measurable.aemeasurable hcont.aestronglyMeasurable]

/-- Exact Lebesgue constant formula for the spherical projection `S_n` on `C(𝕊^d, ℝ)`. -/
theorem norm_sphereProjOp_eq_integral_abs_reproducingKernel (d n : ℕ) (x : Sphere d) :
    ‖sphereProjOp d n‖ = ∫ y : Sphere d, |reproducingKernel d n x y| ∂sphereMeasure d := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (norm_nonneg f))).mpr fun z ↦ ?_
    rw [sphereProjOp_apply, sphereProjCont_apply, sphereProjFun_apply, Real.norm_eq_abs,
      ← Real.norm_eq_abs]
    have hint : Integrable (fun y : Sphere d ↦ f y * reproducingKernel d n z y)
        (sphereMeasure d) :=
      (f.continuous.mul (continuous_reproducingKernel_right d n z)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbound : Integrable (fun y : Sphere d ↦ ‖f‖ * |reproducingKernel d n z y|)
        (sphereMeasure d) :=
      ((continuous_const.mul (continuous_reproducingKernel_right d n z).abs)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hint.norm hbound fun y ↦ ?_).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
        (abs_nonneg _)
    · rw [integral_const_mul, integral_abs_reproducingKernel_eq d n z x, mul_comm]
  · let F : ℕ → C(Sphere d, ℝ) := fun k ↦
      ⟨fun y ↦ max (-1) (min 1 ((k : ℝ) * reproducingKernel d n x y)), by
        exact continuous_const.max (continuous_const.min
          (continuous_const.mul (continuous_reproducingKernel_right d n x)))⟩
    have hF_norm : ∀ k : ℕ, ‖F k‖ ≤ 1 := fun k ↦
      (ContinuousMap.norm_le _ zero_le_one).mpr fun y ↦ by
        simp only [F, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_le]
        constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (min_le_left _ _)
    have hF_le : ∀ k : ℕ,
        ∫ y : Sphere d, F k y * reproducingKernel d n x y ∂sphereMeasure d ≤
          ‖sphereProjOp d n‖ := fun k ↦ by
      have heval : ∫ y : Sphere d, F k y * reproducingKernel d n x y ∂sphereMeasure d =
          (sphereProjOp d n (F k)) x := by
        rw [sphereProjOp_apply, sphereProjCont_apply, sphereProjFun_apply]
      rw [heval]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((sphereProjOp d n (F k)).norm_coe_le_norm x).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hF_norm k)))
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable
        (fun y : Sphere d ↦ F k y * reproducingKernel d n x y) (sphereMeasure d) := fun k ↦
      ((F k).continuous.mul (continuous_reproducingKernel_right d n x)).aestronglyMeasurable
    have hbound_int : Integrable (fun y : Sphere d ↦ |reproducingKernel d n x y|)
        (sphereMeasure d) :=
      (continuous_reproducingKernel_right d n x).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdom : ∀ k : ℕ, ∀ᵐ y ∂sphereMeasure d,
        ‖F k y * reproducingKernel d n x y‖ ≤ |reproducingKernel d n x y| := fun k ↦
      ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hFy : |F k y| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (F k).norm_coe_le_norm y |>.trans (hF_norm k)
        exact mul_le_of_le_one_left (abs_nonneg _) hFy
    have hlim : ∀ᵐ y ∂sphereMeasure d,
        Filter.Tendsto (fun k : ℕ ↦ F k y * reproducingKernel d n x y)
          Filter.atTop (𝓝 |reproducingKernel d n x y|) := by
      refine ae_of_all _ fun y ↦ ?_
      let t := reproducingKernel d n x y
      change Filter.Tendsto (fun k : ℕ ↦ F k y * t) Filter.atTop (𝓝 |t|)
      rcases lt_trichotomy t 0 with ht | ht | ht
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-t))
        have hN_ev : ∀ᶠ k : ℕ in Filter.atTop, F k y * t = -t := by
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hkt : (k : ℝ) * t ≤ -1 := by
            have h1 : 1 / (-t) < (k : ℝ) := hN.trans_le hkN
            have h2 : 1 < (k : ℝ) * (-t) := (div_lt_iff₀ (neg_pos.mpr ht)).mp h1
            linarith
          have hmin : min 1 ((k : ℝ) * t) = (k : ℝ) * t := min_eq_right (by linarith)
          have hmax : max (-1) (min 1 ((k : ℝ) * t)) = -1 := by
            rw [hmin]; exact max_eq_left hkt
          change max (-1) (min 1 ((k : ℝ) * t)) * t = -t
          rw [hmax]; ring
        rw [abs_of_neg ht]
        exact tendsto_const_nhds.congr' (hN_ev.mono fun k hk ↦ hk.symm)
      · have h0 : (fun k : ℕ ↦ F k y * t) = fun _ ↦ 0 := funext fun k ↦ by simp [ht]
        rw [h0, ht, abs_zero]
        exact tendsto_const_nhds
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
        have hN_ev : ∀ᶠ k : ℕ in Filter.atTop, F k y * t = t := by
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hkt : 1 ≤ (k : ℝ) * t := by
            have h1 : 1 / t < (k : ℝ) := hN.trans_le hkN
            have h2 : 1 < (k : ℝ) * t := (div_lt_iff₀ ht).mp h1
            linarith
          have hmin : min 1 ((k : ℝ) * t) = 1 := min_eq_left hkt
          have hmax : max (-1) (min 1 ((k : ℝ) * t)) = 1 := by
            rw [hmin]; exact max_eq_right (by norm_num)
          change max (-1) (min 1 ((k : ℝ) * t)) * t = t
          rw [hmax, one_mul]
        rw [abs_of_pos ht]
        exact tendsto_const_nhds.congr' (hN_ev.mono fun k hk ↦ hk.symm)
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y ↦ |reproducingKernel d n x y|) hmeas hbound_int hdom hlim
    exact le_of_tendsto htend (Filter.Eventually.of_forall hF_le)

private def kernelPoly (d n : ℕ) : Polynomial ℝ :=
  Polynomial.gegenbauerPoly ℝ (((d : ℝ) + 1) / 2) n +
    if n = 0 then 0 else Polynomial.gegenbauerPoly ℝ (((d : ℝ) + 1) / 2) (n - 1)

private lemma reproducingKernel_eq_eval_kernelPoly {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (x y : Sphere d) :
    reproducingKernel d n x y =
      (kernelPoly d n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rw [reproducingKernel_eq_gegenbauer_succ_add hd n x y]
  dsimp only [kernelPoly]
  split_ifs with hn
  · simp [hn, show (((d : ℝ) - 1) / 2 + 1) = ((d : ℝ) + 1) / 2 by ring]
  · simp [show (((d : ℝ) - 1) / 2 + 1) = ((d : ℝ) + 1) / 2 by ring]

private lemma exists_sphere_inner_eq_cos (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    ∃ x y : Sphere d,
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        Real.cos θ := by
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₁ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hne]
  have he10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, he01]
  let v : EuclideanSpace ℝ (Fin (d + 1)) := Real.cos θ • e₀ + Real.sin θ • e₁
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he01, he10, mul_zero, zero_add]
    rw [real_inner_self_eq_norm_sq e₀, real_inner_self_eq_norm_sq e₁, he₀, he₁]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  refine ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩,
    ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩, ?_⟩
  simp only [v, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, he01,
    one_pow, mul_one, mul_zero, add_zero]

private lemma norm_sphereProjOp_eq_zonal_integral {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ‖sphereProjOp d n‖ =
      sphereZonalNormConst (d + 1) *
        ∫ θ in (0 : ℝ)..Real.pi,
          |(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1) := by
  let x₀ : Sphere d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  rw [norm_sphereProjOp_eq_integral_abs_reproducingKernel d n x₀]
  have hfun : (fun y : Sphere d ↦ |reproducingKernel d n x₀ y|) =
      fun y : Sphere d ↦ |(kernelPoly d n).eval
        ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫| :=
    funext fun y ↦ by rw [reproducingKernel_eq_eval_kernelPoly hd n x₀ y]
  rw [hfun]
  have hcont : Continuous (fun t : ℝ ↦ |(kernelPoly d n).eval t|) :=
    (kernelPoly d n).continuous.abs
  have hzon := MeasureTheory.integral_zonal_uniformSphereMeasure (d := d + 1) (by omega) x₀
    hcont.aestronglyMeasurable
  simpa [Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega] using hzon

private lemma norm_sphereProjOp_upper_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
      ‖sphereProjOp d n‖ ≤ c₂ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨Cdiag, hCdiag, hdiag⟩ := abs_reproducingKernel_le_rpow hd
  obtain ⟨Ccos, hCcos, hcos⟩ := abs_reproducingKernel_cos_le hd
  let K : ℝ := 2 * Cdiag + 2 * Real.pi * Ccos
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨sphereZonalNormConst (d + 1) * K,
    mul_pos (sphereZonalNormConst_pos (d := d + 1) (by omega)) hK, fun {n} hn ↦ ?_⟩
  rw [norm_sphereProjOp_eq_zonal_integral hd n]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sphereZonalNormConst_pos (d := d + 1) (by omega)).le
  let F : ℝ → ℝ := fun θ ↦ |(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1)
  have hF_cont : Continuous F :=
    (((kernelPoly d n).continuous.comp Real.continuous_cos).abs).mul
      (Real.continuous_sin.pow (d - 1))
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
    fun a b ↦ hF_cont.intervalIntegrable a b
  let a : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le_one : a ≤ 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [a]; rw [div_le_one hn_pos]; exact this
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ha_lt_half : a < Real.pi / 2 := by linarith
  have hhalf_lt_sub : Real.pi / 2 < Real.pi - a := by linarith
  have hsub_lt_pi : Real.pi - a < Real.pi := by linarith
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, F θ =
      (∫ θ in (0 : ℝ)..a, F θ) + (∫ θ in a..(Real.pi / 2), F θ) +
        (∫ θ in (Real.pi / 2)..(Real.pi - a), F θ) + (∫ θ in (Real.pi - a)..Real.pi, F θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int 0 a) (hF_int a Real.pi)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int a (Real.pi / 2))
      (hF_int (Real.pi / 2) Real.pi)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF_int (Real.pi / 2) (Real.pi - a)) (hF_int (Real.pi - a) Real.pi)]
    ring
  have hkernel_diag : ∀ θ : ℝ, |(kernelPoly d n).eval (Real.cos θ)| ≤ Cdiag * (n : ℝ) ^ d :=
    fun θ ↦ by
      obtain ⟨x, y, hxy⟩ := exists_sphere_inner_eq_cos d hd θ
      rw [← hxy, ← reproducingKernel_eq_eval_kernelPoly hd n x y]
      exact hdiag hn x y
  have hkernel_cos : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      |(kernelPoly d n).eval (Real.cos θ)| ≤
        Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) :=
    fun {θ} hθ ↦ by
      obtain ⟨x, y, hxy⟩ := exists_sphere_inner_eq_cos d hd θ
      rw [← hxy, ← reproducingKernel_eq_eval_kernelPoly hd n x y]
      exact hcos hn hθ x y hxy
  have hnpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact Real.one_le_rpow h1 hexp
  have ha_pow_eq : a * (Cdiag * (n : ℝ) ^ d * a ^ (d - 1)) = Cdiag := by
    dsimp [a]
    have hd1 : d - 1 + 1 = d := by omega
    calc (1 / (n : ℝ)) * (Cdiag * (n : ℝ) ^ d * (1 / (n : ℝ)) ^ (d - 1))
        = Cdiag * ((n : ℝ) ^ d * ((1 / (n : ℝ)) ^ (d - 1) * (1 / (n : ℝ)))) := by ring
      _ = Cdiag * ((n : ℝ) ^ d * (1 / (n : ℝ)) ^ (d - 1 + 1)) := by rw [← pow_succ]
      _ = Cdiag * ((n : ℝ) ^ d * (1 / (n : ℝ)) ^ d) := by rw [hd1]
      _ = Cdiag * (((n : ℝ) * (1 / (n : ℝ))) ^ d) := by rw [← mul_pow]
      _ = Cdiag := by rw [mul_one_div_cancel hn_pos.ne', one_pow, mul_one]
  have hpiece1 : ∫ θ in (0 : ℝ)..a, F θ ≤ Cdiag * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    have hmono := intervalIntegral.integral_mono_on ha_pos.le (hF_int 0 a)
      (intervalIntegrable_const (c := Cdiag * (n : ℝ) ^ d * a ^ (d - 1))) fun θ hθ ↦ ?_
    · refine hmono.trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ha_pow_eq]
      exact le_mul_of_one_le_right hCdiag.le hnpow_ge_one
    · have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, ha_lt_half, Real.pi_pos])
      have hsin_le : Real.sin θ ≤ a := (Real.sin_le hθ.1).trans hθ.2
      have hpow_le : (Real.sin θ) ^ (d - 1) ≤ a ^ (d - 1) :=
        pow_le_pow_left₀ hsin_nonneg hsin_le _
      exact mul_le_mul (hkernel_diag θ) hpow_le (pow_nonneg hsin_nonneg _) (by positivity)
  have hpiece4 : ∫ θ in (Real.pi - a)..Real.pi, F θ ≤
      Cdiag * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : Real.pi - a ≤ Real.pi)
      (hF_int (Real.pi - a) Real.pi)
      (intervalIntegrable_const (c := Cdiag * (n : ℝ) ^ d * a ^ (d - 1))) fun θ hθ ↦ ?_
    · refine hmono.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - (Real.pi - a) = a by ring, ha_pow_eq]
      exact le_mul_of_one_le_right hCdiag.le hnpow_ge_one
    · have hpi_sub_nonneg : 0 ≤ Real.pi - θ := by linarith [hθ.2]
      have hsin_eq : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
      have hsin_nonneg : 0 ≤ Real.sin θ := by
        rw [hsin_eq]
        exact Real.sin_nonneg_of_nonneg_of_le_pi hpi_sub_nonneg
          (by linarith [hθ.1, ha_lt_half, Real.pi_pos])
      have hsin_le : Real.sin θ ≤ a := by
        rw [hsin_eq]
        exact (Real.sin_le hpi_sub_nonneg).trans (by linarith [hθ.1])
      have hpow_le : (Real.sin θ) ^ (d - 1) ≤ a ^ (d - 1) :=
        pow_le_pow_left₀ hsin_nonneg hsin_le _
      exact mul_le_mul (hkernel_diag θ) hpow_le (pow_nonneg hsin_nonneg _) (by positivity)
  have hmid_bound : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      F θ ≤ Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) *
        (Real.sin θ) ^ (((d : ℝ) - 3) / 2) := fun {θ} hθ ↦ by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hmul := mul_le_mul_of_nonneg_right (hkernel_cos hθ)
      (pow_nonneg hsin_pos.le (d - 1))
    refine hmul.trans_eq ?_
    have hrpow_sin : (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)) * (Real.sin θ) ^ (d - 1) =
        (Real.sin θ) ^ (((d : ℝ) - 3) / 2) := by
      rw [← Real.rpow_natCast (Real.sin θ) (d - 1), ← Real.rpow_add hsin_pos,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      congr 1; ring
    rw [mul_assoc, hrpow_sin]
  have hpiece23 :
      (∫ θ in a..(Real.pi / 2), F θ) + (∫ θ in (Real.pi / 2)..(Real.pi - a), F θ) ≤
        2 * Real.pi * Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have hexp_eq : (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) := by norm_num
      have hhalf_int : ∀ b c : ℝ, 0 < b → b ≤ c →
          IntervalIntegrable (fun (θ : ℝ) ↦ θ ^ (-(1 / 2 : ℝ))) volume b c := fun b c hb hbc ↦
        (ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦ by
          rw [Set.uIcc_of_le hbc] at hθ
          exact Or.inl (hb.trans_le hθ.1).ne').intervalIntegrable
      have hrpow_int : ∫ θ in a..(Real.pi / 2), θ ^ (-(1 / 2 : ℝ)) ≤
          2 * (Real.pi / 2) ^ (1 / 2 : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
          show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        have ha_nonneg : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le _
        linarith [show ((Real.pi / 2) ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) / (1 / 2) =
          2 * (Real.pi / 2) ^ (1 / 2 : ℝ) - 2 * a ^ (1 / 2 : ℝ) by ring]
      have hpi2_sq : (Real.pi / 2) ^ (1 / 2 : ℝ) * (2 * (Real.pi / 2) ^ (1 / 2 : ℝ)) =
          Real.pi := by
        have hp : 0 < Real.pi / 2 := by positivity
        calc (Real.pi / 2) ^ (1 / 2 : ℝ) * (2 * (Real.pi / 2) ^ (1 / 2 : ℝ))
            = 2 * ((Real.pi / 2) ^ (1 / 2 : ℝ) * (Real.pi / 2) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (Real.pi / 2) ^ (1 / 2 + 1 / 2 : ℝ) := by rw [← Real.rpow_add hp]
          _ = 2 * (Real.pi / 2) := by norm_num
          _ = Real.pi := by ring
      have h2_le : ∫ θ in a..(Real.pi / 2), F θ ≤
          Real.pi * Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) := by
        let G : ℝ → ℝ := fun θ ↦
          Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ) *
            θ ^ (-(1 / 2 : ℝ))
        have hG_int : IntervalIntegrable G volume a (Real.pi / 2) :=
          (hhalf_int a (Real.pi / 2) ha_pos ha_lt_half.le).const_mul _
        have hmono := intervalIntegral.integral_mono_on ha_lt_half.le
          (hF_int a (Real.pi / 2)) hG_int fun θ hθ ↦ ?_
        · refine hmono.trans ?_
          dsimp only [G]
          rw [intervalIntegral.integral_const_mul]
          calc (Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ)) *
                ∫ θ in a..(Real.pi / 2), θ ^ (-(1 / 2 : ℝ))
              ≤ (Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ)) *
                  (2 * (Real.pi / 2) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow_int (by positivity)
            _ = Real.pi * Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) := by
                rw [mul_assoc _ _ (2 * _), hpi2_sq]; ring
        · have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
            ⟨ha_pos.trans_le hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
          have hsin_lb : (2 / Real.pi) * θ ≤ Real.sin θ :=
            Real.mul_le_sin (ha_pos.le.trans hθ.1) hθ.2
          have hsin_rpow : (Real.sin θ) ^ (-(1 / 2 : ℝ)) ≤
              ((2 / Real.pi) * θ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (ha_pos.trans_le hθ.1))
              hsin_lb (by norm_num)
          have hrpow_split : ((2 / Real.pi) * θ) ^ (-(1 / 2 : ℝ)) =
              (Real.pi / 2) ^ (1 / 2 : ℝ) * θ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (ha_pos.le.trans hθ.1),
              Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          have hmid := hmid_bound hθ_Ioo
          rw [hexp_eq] at hmid
          refine hmid.trans ?_
          calc Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.sin θ) ^ (-(1 / 2 : ℝ))
              ≤ Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) *
                  ((2 / Real.pi) * θ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
            _ = G θ := by dsimp only [G]; rw [hrpow_split]; ring
      have h3_le : ∫ θ in (Real.pi / 2)..(Real.pi - a), F θ ≤
          Real.pi * Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) := by
        let G : ℝ → ℝ := fun θ ↦
          Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ) *
            (Real.pi - θ) ^ (-(1 / 2 : ℝ))
        have hG_int : IntervalIntegrable G volume (Real.pi / 2) (Real.pi - a) := by
          have hsub := ((hhalf_int a (Real.pi / 2) ha_pos ha_lt_half.le).symm.comp_sub_left
            Real.pi).const_mul
            (Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ))
          rwa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
        have hmono := intervalIntegral.integral_mono_on hhalf_lt_sub.le
          (hF_int (Real.pi / 2) (Real.pi - a)) hG_int fun θ hθ ↦ ?_
        · refine hmono.trans ?_
          dsimp only [G]
          rw [intervalIntegral.integral_const_mul]
          have hcomp : ∫ x in (Real.pi / 2)..(Real.pi - a), (Real.pi - x) ^ (-(1 / 2 : ℝ)) =
              ∫ t in a..(Real.pi / 2), t ^ (-(1 / 2 : ℝ)) := by
            have h := intervalIntegral.integral_comp_sub_left (a := Real.pi / 2)
              (b := Real.pi - a) (fun (t : ℝ) ↦ t ^ (-(1 / 2 : ℝ))) Real.pi
            rwa [show Real.pi - (Real.pi - a) = a by ring,
              show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
          rw [hcomp]
          calc (Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ)) *
                ∫ t in a..(Real.pi / 2), t ^ (-(1 / 2 : ℝ))
              ≤ (Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.pi / 2) ^ (1 / 2 : ℝ)) *
                  (2 * (Real.pi / 2) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow_int (by positivity)
            _ = Real.pi * Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) := by
                rw [mul_assoc _ _ (2 * _), hpi2_sq]; ring
        · have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
            ⟨lt_of_lt_of_le (by positivity) hθ.1, hθ.2.trans_lt hsub_lt_pi⟩
          have hphi_ge : a ≤ Real.pi - θ := by linarith [hθ.2]
          have hphi_le : Real.pi - θ ≤ Real.pi / 2 := by linarith [hθ.1]
          have hsin_lb : (2 / Real.pi) * (Real.pi - θ) ≤ Real.sin θ := by
            rw [← Real.sin_pi_sub θ]
            exact Real.mul_le_sin (ha_pos.le.trans hphi_ge) hphi_le
          have hsin_rpow : (Real.sin θ) ^ (-(1 / 2 : ℝ)) ≤
              ((2 / Real.pi) * (Real.pi - θ)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (ha_pos.trans_le hphi_ge))
              hsin_lb (by norm_num)
          have hrpow_split : ((2 / Real.pi) * (Real.pi - θ)) ^ (-(1 / 2 : ℝ)) =
              (Real.pi / 2) ^ (1 / 2 : ℝ) * (Real.pi - θ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (ha_pos.le.trans hphi_ge),
              Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          have hmid := hmid_bound hθ_Ioo
          rw [hexp_eq] at hmid
          refine hmid.trans ?_
          calc Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) * (Real.sin θ) ^ (-(1 / 2 : ℝ))
              ≤ Ccos * (n : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) *
                  ((2 / Real.pi) * (Real.pi - θ)) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
            _ = G θ := by dsimp only [G]; rw [hrpow_split]; ring
      linarith
    · have hexp_nonneg : (0 : ℝ) ≤ ((d : ℝ) - 3) / 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have hmid_const : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
          F θ ≤ Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := fun {θ} hθ ↦ by
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hsin_rpow : (Real.sin θ) ^ (((d : ℝ) - 3) / 2) ≤ 1 :=
          Real.rpow_le_one hsin_pos.le (Real.sin_le_one θ) hexp_nonneg
        exact (hmid_bound hθ).trans (mul_le_of_le_one_right (by positivity) hsin_rpow)
      have h2_le : ∫ θ in a..(Real.pi / 2), F θ ≤
          Real.pi * Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
        have hmono := intervalIntegral.integral_mono_on ha_lt_half.le
          (hF_int a (Real.pi / 2))
          (intervalIntegrable_const (c := Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2))) fun θ hθ ↦
            hmid_const ⟨ha_pos.trans_le hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
        refine hmono.trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : Real.pi / 2 - a ≤ Real.pi := by linarith
        exact mul_le_mul_of_nonneg_right hlen (by positivity) |>.trans_eq (by ring)
      have h3_le : ∫ θ in (Real.pi / 2)..(Real.pi - a), F θ ≤
          Real.pi * Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
        have hmono := intervalIntegral.integral_mono_on hhalf_lt_sub.le
          (hF_int (Real.pi / 2) (Real.pi - a))
          (intervalIntegrable_const (c := Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2))) fun θ hθ ↦
            hmid_const ⟨lt_of_lt_of_le (by positivity) hθ.1, hθ.2.trans_lt hsub_lt_pi⟩
        refine hmono.trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : Real.pi - a - Real.pi / 2 ≤ Real.pi := by linarith
        exact mul_le_mul_of_nonneg_right hlen (by positivity) |>.trans_eq (by ring)
      linarith
  rw [hsplit]
  calc (∫ θ in (0 : ℝ)..a, F θ) + (∫ θ in a..(Real.pi / 2), F θ) +
        (∫ θ in (Real.pi / 2)..(Real.pi - a), F θ) + (∫ θ in (Real.pi - a)..Real.pi, F θ)
      ≤ Cdiag * (n : ℝ) ^ (((d : ℝ) - 1) / 2) +
          2 * Real.pi * Ccos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) +
          Cdiag * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by linarith [hpiece1, hpiece23, hpiece4]
    _ = K * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by dsimp [K]; ring

private lemma rpow_mul_factorial_le_factorial_add (n d : ℕ) :
    (n : ℝ) ^ d * (n ! : ℝ) ≤ ((n + d)! : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
    have hn_le : (n : ℝ) ≤ ((n + d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ n + d + 1)
    exact mul_le_mul hn_le ih (by positivity) (by positivity)

private lemma norm_sphereProjOp_lower_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ ‖sphereProjOp d n‖ := by
  let lam' : ℝ := ((d : ℝ) + 1) / 2
  have hlam'_pos : 0 < lam' := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [lam']; linarith
  let c₀ : ℝ := Real.pi * (2 : ℝ) ^ (1 - 2 * lam') / ((1 + lam') * (Real.Gamma lam') ^ 2)
  have hc₀_pos : 0 < c₀ := by
    have hgam : 0 < Real.Gamma lam' := Real.Gamma_pos_of_pos hlam'_pos
    dsimp [c₀]; positivity
  obtain ⟨K₀, hK₀, hcos⟩ := abs_reproducingKernel_cos_le hd
  let δ : ℝ := min (Real.pi / 4) (c₀ / (4 * K₀ ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_K : δ * K₀ ^ 2 ≤ c₀ / 4 := by
    have h1 : δ ≤ c₀ / (4 * K₀ ^ 2) := min_le_right _ _
    have hK2 : 0 < 4 * K₀ ^ 2 := by positivity
    nlinarith [(le_div_iff₀ hK2).mp h1]
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [hδ_le_pi4, Real.pi_pos])
  let Mδ : ℝ := K₀ * (Real.sin δ) ^ (-lam')
  have hMδ_pos : 0 < Mδ := by dsimp [Mδ]; positivity
  refine ⟨sphereZonalNormConst (d + 1) * ((c₀ / 2) / Mδ),
    mul_pos (sphereZonalNormConst_pos (d := d + 1) (by omega)) (by positivity), fun {n} hn ↦ ?_⟩
  rw [norm_sphereProjOp_eq_zonal_integral hd n]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sphereZonalNormConst_pos (d := d + 1) (by omega)).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI2_lb : c₀ * (n : ℝ) ^ (d - 1) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) ^ (d + 1) * ((kernelPoly d n).eval (Real.cos θ)) ^ 2 := by
    let p₁ : ℝ → ℝ := fun θ ↦ (Polynomial.gegenbauerPoly ℝ lam' n).eval (Real.cos θ)
    let p₂ : ℝ → ℝ := fun θ ↦ (Polynomial.gegenbauerPoly ℝ lam' (n - 1)).eval (Real.cos θ)
    have hp₁_cont : Continuous p₁ := (Polynomial.gegenbauerPoly ℝ lam' n).continuous.comp
      Real.continuous_cos
    have hp₂_cont : Continuous p₂ := (Polynomial.gegenbauerPoly ℝ lam' (n - 1)).continuous.comp
      Real.continuous_cos
    have hsin_cont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ (d + 1)) :=
      Real.continuous_sin.pow (d + 1)
    have hi₁ : IntervalIntegrable (fun θ ↦ (Real.sin θ) ^ (d + 1) * (p₁ θ) ^ 2)
        volume 0 Real.pi :=
      (hsin_cont.mul (hp₁_cont.pow 2)).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun θ ↦ (Real.sin θ) ^ (d + 1) * (p₂ θ) ^ 2)
        volume 0 Real.pi :=
      (hsin_cont.mul (hp₂_cont.pow 2)).intervalIntegrable _ _
    have hi₁₂ : IntervalIntegrable (fun θ ↦ 2 * ((Real.sin θ) ^ (d + 1) * p₁ θ * p₂ θ))
        volume 0 Real.pi :=
      (continuous_const.mul ((hsin_cont.mul hp₁_cont).mul hp₂_cont)).intervalIntegrable _ _
    have hexpand : (fun θ : ℝ ↦ (Real.sin θ) ^ (d + 1) *
          ((kernelPoly d n).eval (Real.cos θ)) ^ 2) =
        fun θ ↦ ((Real.sin θ) ^ (d + 1) * (p₁ θ) ^ 2 +
          2 * ((Real.sin θ) ^ (d + 1) * p₁ θ * p₂ θ)) +
          (Real.sin θ) ^ (d + 1) * (p₂ θ) ^ 2 := by
      funext θ
      have hn_ne : n ≠ 0 := by omega
      dsimp only [kernelPoly, p₁, p₂]
      rw [Polynomial.eval_add, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_ne)]
      ring
    rw [hexpand, intervalIntegral.integral_add (hi₁.add hi₁₂) hi₂,
      intervalIntegral.integral_add hi₁ hi₁₂]
    have h2lam : 2 * lam' = ((d + 1 : ℕ) : ℝ) := by
      dsimp [lam']; push_cast; ring
    have hsin_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) Real.pi →
        (Real.sin θ) ^ (d + 1) = (Real.sin θ) ^ (2 * lam') := by
      refine ae_of_all _ fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
      rw [h2lam, Real.rpow_natCast]
    have hcross : ∫ θ in (0 : ℝ)..Real.pi, 2 * ((Real.sin θ) ^ (d + 1) * p₁ θ * p₂ θ) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d + 1) * p₁ θ * p₂ θ =
          ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam') * p₁ θ * p₂ θ := by
        refine intervalIntegral.integral_congr_ae (hsin_ae.mono fun θ hθ hmem ↦ ?_)
        rw [hθ hmem]
      rw [hcongr, Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero hlam'_pos
        (by omega : n ≠ n - 1), mul_zero]
    have hsq2_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d + 1) * (p₂ θ) ^ 2 := by
      refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_
      exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _) (sq_nonneg _)
    have hsq1_eq : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d + 1) * (p₁ θ) ^ 2 =
        Real.pi * (2 : ℝ) ^ (1 - 2 * lam') * Real.Gamma ((n : ℝ) + 2 * lam') /
          ((n ! : ℝ) * ((n : ℝ) + lam') * (Real.Gamma lam') ^ 2) := by
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d + 1) * (p₁ θ) ^ 2 =
          ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam') * (p₁ θ) ^ 2 := by
        refine intervalIntegral.integral_congr_ae (hsin_ae.mono fun θ hθ hmem ↦ ?_)
        rw [hθ hmem]
      rw [hcongr, Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq hlam'_pos n]
    have hsq1_lb : c₀ * (n : ℝ) ^ (d - 1) ≤
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d + 1) * (p₁ θ) ^ 2 := by
      rw [hsq1_eq]
      have hgam_eq : Real.Gamma ((n : ℝ) + 2 * lam') = ((n + d)! : ℝ) := by
        rw [show (n : ℝ) + 2 * lam' = (((n + d : ℕ) : ℝ) + 1) by
          rw [h2lam]; push_cast; ring, Real.Gamma_nat_eq_factorial]
      have hfact := rpow_mul_factorial_le_factorial_add n d
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnlam_le : (n : ℝ) + lam' ≤ (1 + lam') * (n : ℝ) := by nlinarith
      have hgam_pos : 0 < (Real.Gamma lam') ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hlam'_pos)
      have hnf_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
      have hden_le : (n ! : ℝ) * ((n : ℝ) + lam') * (Real.Gamma lam') ^ 2 ≤
          (n ! : ℝ) * ((1 + lam') * (n : ℝ)) * (Real.Gamma lam') ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnlam_le hnf_pos.le) hgam_pos.le
      have hfrac1 : Real.pi * (2 : ℝ) ^ (1 - 2 * lam') * ((n : ℝ) ^ d * (n ! : ℝ)) /
            ((n ! : ℝ) * ((1 + lam') * (n : ℝ)) * (Real.Gamma lam') ^ 2) ≤
          Real.pi * (2 : ℝ) ^ (1 - 2 * lam') * Real.Gamma ((n : ℝ) + 2 * lam') /
            ((n ! : ℝ) * ((n : ℝ) + lam') * (Real.Gamma lam') ^ 2) := by
        rw [hgam_eq]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hden_le
        exact mul_le_mul_of_nonneg_left hfact (by positivity)
      refine le_trans ?_ hfrac1
      have hpow_d : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow_d]
      dsimp only [c₀]
      field_simp [hn_pos.ne', hnf_pos.ne', (by positivity : 1 + lam' ≠ 0),
        (by positivity : (Real.Gamma lam') ^ 2 ≠ 0)]
      exact le_rfl
    linarith
  have hpoint_upper : ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) Real.pi →
      (Real.sin θ) ^ (d + 1) * ((kernelPoly d n).eval (Real.cos θ)) ^ 2 ≤
        K₀ ^ 2 * (n : ℝ) ^ (d - 1) := fun {θ} hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simp only [Real.sin_zero, zero_pow (by omega : d + 1 ≠ 0), zero_mul]
      positivity
    · rcases eq_or_lt_of_le hθ.2 with rfl | hpi
      · simp only [Real.sin_pi, zero_pow (by omega : d + 1 ≠ 0), zero_mul]
        positivity
      · obtain ⟨x, y, hxy⟩ := exists_sphere_inner_eq_cos d hd θ
        have hk := hcos hn ⟨h0, hpi⟩ x y hxy
        rw [reproducingKernel_eq_eval_kernelPoly hd n x y, hxy] at hk
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
        have hmul := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hsin_pos.le lam')
        have hrpow_cancel : (Real.sin θ) ^ lam' * (Real.sin θ) ^ (-lam') = 1 := by
          rw [← Real.rpow_add hsin_pos, add_neg_cancel, Real.rpow_zero]
        have hlin : (Real.sin θ) ^ lam' * |(kernelPoly d n).eval (Real.cos θ)| ≤
            K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
          refine hmul.trans_eq ?_
          dsimp only [lam']
          calc (Real.sin θ) ^ (((d : ℝ) + 1) / 2) *
                (K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)))
              = K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) *
                  ((Real.sin θ) ^ (((d : ℝ) + 1) / 2) *
                    (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2))) := by ring
            _ = K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * 1 := by rw [hrpow_cancel]
            _ = K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by ring
        have hsq := pow_le_pow_left₀ (by positivity) hlin 2
        have hsin_sq : ((Real.sin θ) ^ lam') ^ 2 = (Real.sin θ) ^ (d + 1) := by
          rw [← Real.rpow_natCast ((Real.sin θ) ^ lam') 2, ← Real.rpow_mul hsin_pos.le,
            show lam' * (2 : ℕ) = ((d + 1 : ℕ) : ℝ) by dsimp [lam']; push_cast; ring,
            Real.rpow_natCast]
        have hn_sq : ((n : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 = (n : ℝ) ^ (d - 1) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
            show (((d : ℝ) - 1) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring,
            Real.rpow_natCast]
        rw [mul_pow, mul_pow, sq_abs, hsin_sq, hn_sq] at hsq
        exact hsq
  let G : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ (d + 1) * ((kernelPoly d n).eval (Real.cos θ)) ^ 2
  have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
    ((Real.continuous_sin.pow (d + 1)).mul
      (((kernelPoly d n).continuous.comp Real.continuous_cos).pow 2)).intervalIntegrable a b
  have hG_split : ∫ θ in (0 : ℝ)..Real.pi, G θ =
      (∫ θ in (0 : ℝ)..δ, G θ) + (∫ θ in δ..(Real.pi - δ), G θ) +
        (∫ θ in (Real.pi - δ)..Real.pi, G θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int 0 δ) (hG_int δ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hG_int δ (Real.pi - δ))
        (hG_int (Real.pi - δ) Real.pi)]
    ring
  have hG_left : ∫ θ in (0 : ℝ)..δ, G θ ≤ (c₀ / 4) * (n : ℝ) ^ (d - 1) := by
    have hmono := intervalIntegral.integral_mono_on hδ_pos.le (hG_int 0 δ)
      intervalIntegrable_const fun θ hθ ↦
        hpoint_upper ⟨hθ.1, by linarith [hθ.2, hδ_le_pi4, Real.pi_pos]⟩
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
  have hG_right : ∫ θ in (Real.pi - δ)..Real.pi, G θ ≤ (c₀ / 4) * (n : ℝ) ^ (d - 1) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : Real.pi - δ ≤ Real.pi)
      (hG_int (Real.pi - δ) Real.pi) intervalIntegrable_const fun θ hθ ↦
        hpoint_upper ⟨by linarith [hθ.1, hδ_le_pi4, Real.pi_pos], hθ.2⟩
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - (Real.pi - δ) = δ by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
  have hG_mid : (c₀ / 2) * (n : ℝ) ^ (d - 1) ≤ ∫ θ in δ..(Real.pi - δ), G θ := by
    linarith [hI2_lb, hG_split, hG_left, hG_right]
  let F : ℝ → ℝ := fun θ ↦ |(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1)
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    ((((kernelPoly d n).continuous.comp Real.continuous_cos).abs).mul
      (Real.continuous_sin.pow (d - 1))).intervalIntegrable a b
  have hmid_le_F : ∫ θ in δ..(Real.pi - δ), G θ ≤
      (Mδ * (n : ℝ) ^ (((d : ℝ) - 1) / 2)) * ∫ θ in δ..(Real.pi - δ), F θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [hδ_le_pi4, Real.pi_pos])
      (hG_int δ (Real.pi - δ)) ((hF_int δ (Real.pi - δ)).const_mul _) fun θ hθ ↦ ?_
    have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_lt_of_le hδ_pos hθ.1, by linarith [hθ.2, hδ_pos]⟩
    have hsin_ge : Real.sin δ ≤ Real.sin θ := by
      by_cases hle : θ ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hδ_pos, Real.pi_pos], by linarith [hδ_le_pi4, Real.pi_pos]⟩
          ⟨by linarith [hθ_Ioo.1], hle⟩ hθ.1
      · rw [← Real.sin_pi_sub θ]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hδ_pos, Real.pi_pos], by linarith [hδ_le_pi4, Real.pi_pos]⟩
          ⟨by linarith [hθ_Ioo.2], by linarith⟩ (by linarith [hθ.2])
    have hsin_rpow : (Real.sin θ) ^ (-lam') ≤ (Real.sin δ) ^ (-lam') :=
      Real.rpow_le_rpow_of_nonpos hsin_δ_pos hsin_ge (neg_nonpos.mpr hlam'_pos.le)
    obtain ⟨x, y, hxy⟩ := exists_sphere_inner_eq_cos d hd θ
    have hk := hcos hn hθ_Ioo x y hxy
    rw [reproducingKernel_eq_eval_kernelPoly hd n x y, hxy] at hk
    have hk_bound : |(kernelPoly d n).eval (Real.cos θ)| ≤
        Mδ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      refine hk.trans ?_
      dsimp only [Mδ, lam'] at hsin_rpow ⊢
      calc K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2))
          ≤ K₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin δ) ^ (-(((d : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
        _ = K₀ * (Real.sin δ) ^ (-(((d : ℝ) + 1) / 2)) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
            ring
    have hsin_sq : (Real.sin θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have hsin_pow : (Real.sin θ) ^ (d + 1) = (Real.sin θ) ^ 2 * (Real.sin θ) ^ (d - 1) := by
      rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]
    dsimp only [G, F]
    rw [hsin_pow]
    calc (Real.sin θ) ^ 2 * (Real.sin θ) ^ (d - 1) * ((kernelPoly d n).eval (Real.cos θ)) ^ 2
        = (Real.sin θ) ^ 2 * |(kernelPoly d n).eval (Real.cos θ)| *
            (|(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1)) := by
          rw [← sq_abs ((kernelPoly d n).eval (Real.cos θ))]; ring
      _ ≤ (1 * (Mδ * (n : ℝ) ^ (((d : ℝ) - 1) / 2))) *
            (|(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hsin_sq hk_bound (abs_nonneg _)
            zero_le_one) (mul_nonneg (abs_nonneg _) (pow_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi hθ_Ioo.1.le hθ_Ioo.2.le) _))
      _ = Mδ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) *
            (|(kernelPoly d n).eval (Real.cos θ)| * (Real.sin θ) ^ (d - 1)) := by ring
  have hF_mid_le_full : ∫ θ in δ..(Real.pi - δ), F θ ≤ ∫ θ in (0 : ℝ)..Real.pi, F θ := by
    have hF_split : ∫ θ in (0 : ℝ)..Real.pi, F θ =
        (∫ θ in (0 : ℝ)..δ, F θ) + (∫ θ in δ..(Real.pi - δ), F θ) +
          (∫ θ in (Real.pi - δ)..Real.pi, F θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int 0 δ) (hF_int δ Real.pi),
        ← intervalIntegral.integral_add_adjacent_intervals (hF_int δ (Real.pi - δ))
          (hF_int (Real.pi - δ) Real.pi)]
      ring
    have hF1 : 0 ≤ ∫ θ in (0 : ℝ)..δ, F θ :=
      intervalIntegral.integral_nonneg hδ_pos.le fun θ hθ ↦ mul_nonneg (abs_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
          (by linarith [hθ.2, hδ_le_pi4, Real.pi_pos])) _)
    have hF3 : 0 ≤ ∫ θ in (Real.pi - δ)..Real.pi, F θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦ mul_nonneg (abs_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hθ.1, hδ_le_pi4, Real.pi_pos]) hθ.2) _)
    linarith
  have hchain : (c₀ / 2) * (n : ℝ) ^ (d - 1) ≤
      (Mδ * (n : ℝ) ^ (((d : ℝ) - 1) / 2)) * ∫ θ in (0 : ℝ)..Real.pi, F θ :=
    hG_mid.trans (hmid_le_F.trans (mul_le_mul_of_nonneg_left hF_mid_le_full (by positivity)))
  have hnpow_sq : (n : ℝ) ^ (d - 1) =
      (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) (d - 1),
      Nat.cast_sub (by omega : 1 ≤ d)]
    congr 1; ring
  have hnhalf_pos : 0 < (n : ℝ) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [hnpow_sq] at hchain
  have hdiv1 : (c₀ / 2) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ Mδ * ∫ θ in (0 : ℝ)..Real.pi, F θ := by
    have hcancel : (c₀ / 2) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤
        (Mδ * ∫ θ in (0 : ℝ)..Real.pi, F θ) * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      linarith
    exact le_of_mul_le_mul_right hcancel hnhalf_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hMδ_pos]
  linarith

/-- Sharp two-sided asymptotic `‖S_n‖ ≍ n^{(d-1)/2}` for `n ≥ 1` (`d ≥ 2`). -/
theorem norm_sphereProjOp_bounds_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ ‖sphereProjOp d n‖ ∧
        ‖sphereProjOp d n‖ ≤ c₂ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c₁, hc₁, hlo⟩ := norm_sphereProjOp_lower_pos hd
  obtain ⟨c₂, hc₂, hhi⟩ := norm_sphereProjOp_upper_pos hd
  exact ⟨c₁, hc₁, c₂, hc₂, fun {n} hn ↦ ⟨hlo hn, hhi hn⟩⟩

private lemma norm_sphereProjOp_zero (d : ℕ) : ‖sphereProjOp d 0‖ = 1 := by
  let x₀ : Sphere d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  rw [norm_sphereProjOp_eq_integral_abs_reproducingKernel d 0 x₀]
  have h1 : (fun y : Sphere d ↦ |reproducingKernel d 0 x₀ y|) = fun _ ↦ (1 : ℝ) := by
    funext y
    simp [reproducingKernel_apply, MvPolynomial.zonalHarmonic_zero]
  rw [h1, integral_const, probReal_univ, one_smul]

/-- Sharp two-sided asymptotic `‖S_n‖ ≍ (n + 1)^{(d-1)/2}` for all `n : ℕ` (`d ≥ 2`). -/
theorem norm_sphereProjOp_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) ≤ ‖sphereProjOp d n‖ ∧
        ‖sphereProjOp d n‖ ≤ c₂ * ((n : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos⟩ := norm_sphereProjOp_bounds_pos hd
  let α : ℝ := ((d : ℝ) - 1) / 2
  have hα_nonneg : 0 ≤ α := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [α]; linarith
  refine ⟨min 1 (c₁ / 2 ^ α), lt_min zero_lt_one (by positivity), max 1 c₂,
    lt_max_of_lt_left zero_lt_one, fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, mul_one, norm_sphereProjOp_zero d]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hn1 : 1 ≤ n + 1 := by omega
    obtain ⟨hlo, hhi⟩ := hpos hn1
    have hnpos : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    have hn_le2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      linarith
    have hrpow1 : ((n + 1 : ℕ) : ℝ) ^ α ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ α :=
      Real.rpow_le_rpow hnpos hn_le hα_nonneg
    have hrpow2 : (((n + 1 : ℕ) : ℝ) + 1) ^ α ≤ 2 ^ α * ((n + 1 : ℕ) : ℝ) ^ α := by
      calc (((n + 1 : ℕ) : ℝ) + 1) ^ α
          ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hn_le2 hα_nonneg
        _ = 2 ^ α * ((n + 1 : ℕ) : ℝ) ^ α := Real.mul_rpow (by norm_num) hnpos
    constructor
    · calc min 1 (c₁ / 2 ^ α) * (((n + 1 : ℕ) : ℝ) + 1) ^ α
          ≤ (c₁ / 2 ^ α) * (2 ^ α * ((n + 1 : ℕ) : ℝ) ^ α) :=
            mul_le_mul (min_le_right _ _) hrpow2 (by positivity) (by positivity)
        _ = c₁ * ((n + 1 : ℕ) : ℝ) ^ α := by
            have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
            field_simp [h2a]
        _ ≤ ‖sphereProjOp d (n + 1)‖ := hlo
    · calc ‖sphereProjOp d (n + 1)‖
          ≤ c₂ * ((n + 1 : ℕ) : ℝ) ^ α := hhi
        _ ≤ max 1 c₂ * (((n + 1 : ℕ) : ℝ) + 1) ^ α :=
            mul_le_mul (le_max_right _ _) hrpow1 (by positivity) (by positivity)

end Papers.arxiv_2101_03658
