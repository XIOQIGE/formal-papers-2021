module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2109_09835.CuttingPlane
public import Papers.arxiv_2109_09835.Defs

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General-Initial-Volume Cutting Plane and Shor–Yudin–Nemirovski Ellipsoid Method

General-initial-volume approximate cutting-plane convergence and the genuine $m$-dimensional
Shor–Yudin–Nemirovski rank-1 matrix-update Ellipsoid Method (`2 ≤ m`) with unconditional volume
contraction rate $\theta = 1 / (2(m + 1))$ on `dualBox m R` for `arXiv:2109.09835v1`, proved in Lean
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.dualBoxCenter`, `Papers.arxiv_2109_09835.volume_dualBox`,
  `Papers.arxiv_2109_09835.cuttingPlane_approx_convergence_of_vol`,
  `Papers.arxiv_2109_09835.cuttingPlaneOutput_approx_convergence_of_vol`: dual box center, exact
  box volume $R^m$, and general-initial-volume approximate cutting-plane convergence.
* `Papers.arxiv_2109_09835.ellipsoidSet`, `Papers.arxiv_2109_09835.volume_ellipsoidSet`,
  `Papers.arxiv_2109_09835.ellipsoidFactorMat`, `Papers.arxiv_2109_09835.ellipsoidSeq`,
  `Papers.arxiv_2109_09835.hasCuttingPlaneRate_ellipsoidSeq`,
  `Papers.arxiv_2109_09835.isCuttingPlaneExec_ellipsoidSeq`,
  `Papers.arxiv_2109_09835.ellipsoid_cuttingPlaneOutput_approx_convergence`: genuine rank-1
  Shor–Yudin–Nemirovski Ellipsoid Method on $\mathbb{R}^m$ ($m \ge 2$) with $\theta = 1/(2m+2)$.

## Source correspondence

From `main.tex` (`arXiv:2109.09835v1`):
* `main.tex:405-408, 463-499` (Lemma 3.1): `dualBoxCenter`,
  `volume_dualBox`, `cuttingPlane_approx_convergence_of_vol`,
  `cuttingPlaneOutput_approx_convergence_of_vol`.
* `main.tex:386-388, 457, 636-637`: `ellipsoidSet`, `volume_ellipsoidSet`, `ellipsoidFactorMat`,
  `ellipsoidSeq`, `hasCuttingPlaneRate_ellipsoidSeq`, `isCuttingPlaneExec_ellipsoidSeq`,
  `ellipsoid_cuttingPlaneOutput_approx_convergence`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2109_09835

/-! ### 1. General-Initial-Volume Cutting-Plane Convergence and Dual Box Center -/

/-- Center $[R/2, \dots, R/2]^\top$ of the bounded $\ell_\infty$ dual box `dualBox m R`. -/
def dualBoxCenter (m : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ R / 2)

/-- Definitional unfolding of `dualBoxCenter`. -/
theorem dualBoxCenter_def (m : ℕ) (R : ℝ) :
    dualBoxCenter m R = WithLp.toLp 2 (fun _ ↦ R / 2) := by rfl

@[simp, grind =]
theorem dualBoxCenter_apply (m : ℕ) (R : ℝ) (i : Fin m) : dualBoxCenter m R i = R / 2 := by rfl

/-- For `0 ≤ R`, `dualBoxCenter m R` belongs to `dualBox m R`. -/
theorem dualBoxCenter_mem_dualBox {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    dualBoxCenter m R ∈ dualBox m R := fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩

/-- `dualBox m R` coincides with `linfBall (dualBoxCenter m R) (R / 2)`. -/
theorem dualBox_eq_linfBall_dualBoxCenter (m : ℕ) (R : ℝ) :
    dualBox m R = linfBall (dualBoxCenter m R) (R / 2) := icc_zero_eq_linfBall R

/-- Exact $m$-dimensional Lebesgue volume `R ^ m` of `dualBox m R` when `0 ≤ R`. -/
theorem volume_dualBox {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (dualBox m R) = ENNReal.ofReal (R ^ m) := by
  rw [dualBox_eq_linfBall_dualBoxCenter, volume_linfBall _ (by positivity),
    show 2 * (R / 2) = R by ring]

/-- **General-Initial-Volume Approximate Cutting-Plane Convergence**: allows `volume (seq.M 0) ≤
R0 ^ m` (`0 < R`, `R ≤ R0`, e.g. an enclosing ball of radius `√m * R / 2`) while `D ⊆ linfBall lam1
(R / 2)` keeps gradient tolerance at `εg ≤ ε / (R * √m)` and rounds at
`((m : ℝ) / θ) * log (R0 / r)`. -/
theorem cuttingPlane_approx_convergence_of_vol {m T : ℕ} {R R0 r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c lamBar : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hR0 : R ≤ R0) (hr : 0 < r) (hD_sub : D ⊆ linfBall lam1 (R / 2))
    (hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R0 ^ m))
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫_ℝ)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R0 / r) < (T : ℝ))
    (hout : IsCuttingPlaneOutput D Ov T seq lamBar) :
    lamBar ∈ D ∧ d lamStar - d lamBar ≤ 4 * ε := by
  have hR0_pos : 0 < R0 := hR.trans_le hR0
  rcases hout with ⟨⟨tBar, _, hlamBarD, rfl⟩, hBarMax⟩
  refine ⟨hlamBarD, ?_⟩
  by_cases hcase1 : ∃ t < T, seq.lam t ∈ D ∧
      ∃ lamEps ∈ epsOptSet D d lamStar ε, 0 ≤ ⟪Og (seq.lam t), seq.lam t - lamEps⟫_ℝ
  · rcases hcase1 with ⟨t, htT, hlamtD, lamEps, ⟨hlamEpsD, hlamEpsOpt⟩, hgt_nonneg⟩
    have hconc_rev : d (seq.lam t) ≥ d lamEps + ⟪gradD (seq.lam t), seq.lam t - lamEps⟫_ℝ := by
      have hc := hconc (seq.lam t) hlamtD lamEps hlamEpsD
      rw [show lamEps - seq.lam t = -(seq.lam t - lamEps) by abel, inner_neg_right] at hc; linarith
    have hsplit : ⟪gradD (seq.lam t), seq.lam t - lamEps⟫_ℝ =
        ⟪Og (seq.lam t), seq.lam t - lamEps⟫_ℝ +
          ⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hdist := norm_sub_le_of_mem_linfBall_half hR.le (hD_sub hlamtD) (hD_sub hlamEpsD)
    have herr_norm := (hOg (seq.lam t) hlamtD).trans hεg
    have hRsqrt_pos : 0 < R * Real.sqrt m := mul_pos hR (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
    have habs : |⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫_ℝ| ≤ ε := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul herr_norm hdist (norm_nonneg _)
        ((norm_nonneg _).trans herr_norm)).trans_eq (div_mul_cancel₀ ε hRsqrt_pos.ne'))
    linarith [(abs_le.1 habs).1, (abs_le.1 (hOv (seq.lam t) hlamtD)).2,
      (abs_le.1 (hOv (seq.lam tBar) hlamBarD)).1, hBarMax t htT hlamtD]
  · exfalso; push Not at hcase1
    have hsub_all : ∀ t ≤ T, epsOptSet D d lamStar ε ⊆ seq.M t := fun t ht ↦ by
      induction t with
      | zero => exact (epsOptSet_subset D d lamStar ε).trans hexec.2.1
      | succ k ih =>
        have hkT : k < T := Nat.lt_of_succ_le ht
        refine fun z hz ↦ (hexec.2.2 k hkT).2 ⟨ih hkT.le hz, ?_⟩
        by_cases hkD : seq.lam k ∈ D
        · rw [cuttingPlaneCutVec_of_mem hkD, inner_neg_left,
            show z - seq.lam k = -(seq.lam k - z) by abel, inner_neg_right]
          linarith [hcase1 k hkT hkD z hz]
        · rw [cuttingPlaneCutVec_of_notMem hkD]; exact hOs (seq.lam k) hkD z hz.1
    have hvol_low : ENNReal.ofReal (r ^ m) ≤ MeasureTheory.volume (seq.M T) := by
      have hv := volume_linfBall c (show 0 ≤ r / 2 by positivity)
      rw [show 2 * (r / 2) = r by ring] at hv; rw [← hv]
      exact MeasureTheory.measure_mono (hball_opt.trans (hsub_all T le_rfl))
    have hreal_ineq : r ^ m ≤ Real.exp (-θ * (T : ℝ)) * R0 ^ m := by
      have hcomb : ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ)) * R0 ^ m) :=
        calc ENNReal.ofReal (r ^ m)
            ≤ MeasureTheory.volume (seq.M T) := hvol_low
          _ ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ))) * MeasureTheory.volume (seq.M 0) := hrate.2 T
          _ ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ))) * ENNReal.ofReal (R0 ^ m) := by gcongr
          _ = ENNReal.ofReal (Real.exp (-θ * (T : ℝ)) * R0 ^ m) :=
              (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
    have hexp_le : Real.exp (θ * (T : ℝ)) ≤ (R0 / r) ^ m := by
      rw [div_pow, le_div_iff₀ (pow_pos hr m)]
      refine (mul_le_mul_of_nonneg_left hreal_ineq (Real.exp_nonneg _)).trans_eq ?_
      rw [neg_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_pow] at hlog
    have hT_le : (T : ℝ) ≤ ((m : ℝ) / θ) * Real.log (R0 / r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrate.1]; linarith
    linarith

/-- End-to-end guarantee for `cuttingPlaneOutput D Ov T seq` under `volume (seq.M 0) ≤ R0 ^ m`. -/
theorem cuttingPlaneOutput_approx_convergence_of_vol {m T : ℕ} {R R0 r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hR0 : R ≤ R0) (hr : 0 < r) (hD_sub : D ⊆ linfBall lam1 (R / 2))
    (hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R0 ^ m))
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫_ℝ)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R0 / r) < (T : ℝ)) :
    cuttingPlaneOutput D Ov T seq ∈ D ∧
      d lamStar - d (cuttingPlaneOutput D Ov T seq) ≤ 4 * ε := by
  have hrR : r ≤ R := by
    have hsub : linfBall c (r / 2) ⊆ linfBall lam1 (R / 2) :=
      (hball_opt.trans (epsOptSet_subset D d lamStar ε)).trans hD_sub
    have hvol_le : MeasureTheory.volume (linfBall c (r / 2)) ≤
        MeasureTheory.volume (linfBall lam1 (R / 2)) := MeasureTheory.measure_mono hsub
    rw [volume_linfBall c (by positivity), volume_linfBall lam1 (by positivity),
      show 2 * (r / 2) = r by ring, show 2 * (R / 2) = R by ring] at hvol_le
    have hpow : r ^ m ≤ R ^ m := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol_le
    by_contra! hgt; exact not_lt.2 hpow (pow_lt_pow_left₀ hgt hR.le hm.ne')
  have hlhs_nn : 0 ≤ ((m : ℝ) / θ) * Real.log (R0 / r) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) hrate.1.le)
      (Real.log_nonneg ((one_le_div hr).2 (hrR.trans hR0)))
  exact cuttingPlane_approx_convergence_of_vol hm hR hR0 hr hD_sub hM0_vol hball_opt hconc hOg hεg
    hOv hεv hOs hexec hrate hT
    (isCuttingPlaneOutput_cuttingPlaneOutput (Nat.cast_pos.1 (hlhs_nn.trans_lt hT)) hexec.1)

/-! ### 2. Genuine $m$-Dimensional Shor–Yudin–Nemirovski Ellipsoid Method ($m \ge 2$) -/

/-- Closed ellipsoid $\{c + B u \mid \|u\|_2 \le 1\} \subseteq \mathbb{R}^m$ with center `c` and
shape factor matrix `B`. -/
def ellipsoidSet {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  (fun u ↦ c + Matrix.toEuclideanLin B u) '' Metric.closedBall 0 1

/-- Definitional unfolding of `ellipsoidSet`. -/
theorem ellipsoidSet_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin m) ℝ) :
    ellipsoidSet c B = (fun u ↦ c + Matrix.toEuclideanLin B u) '' Metric.closedBall 0 1 := by rfl

@[simp, grind =]
theorem mem_ellipsoidSet_iff {m : ℕ} {c z : EuclideanSpace ℝ (Fin m)}
    {B : Matrix (Fin m) (Fin m) ℝ} :
    z ∈ ellipsoidSet c B ↔
      ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
        c + Matrix.toEuclideanLin B u = z := by rfl

/-- The center `c` always belongs to `ellipsoidSet c B`. -/
theorem center_mem_ellipsoidSet {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin m) ℝ) : c ∈ ellipsoidSet c B :=
  ⟨0, mem_closedBall_self zero_le_one, by simp⟩

/-- Exact $m$-dimensional Lebesgue volume of `ellipsoidSet c B`:
`volume (ellipsoidSet c B) = |det B| * volume (closedBall 0 1)`. -/
theorem volume_ellipsoidSet {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin m) ℝ) :
    MeasureTheory.volume (ellipsoidSet c B) =
      ENNReal.ofReal |B.det| *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have himg : (fun u ↦ c + Matrix.toEuclideanLin B u) '' Metric.closedBall 0 1 =
      (c + ·) '' (Matrix.toEuclideanLin B '' Metric.closedBall 0 1) :=
    (Set.image_image (c + ·) (Matrix.toEuclideanLin B) _).symm
  rw [ellipsoidSet_def, himg, Set.image_add_left, measure_preimage_add,
    MeasureTheory.Measure.addHaar_image_linearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

/-- Transverse stretch factor $\alpha_m = m / \sqrt{m^2 - 1}$ of the Shor–Yudin–Nemirovski
Ellipsoid Method ($m \ge 2$). -/
def ellipsoidAlpha (m : ℕ) : ℝ := (m : ℝ) / Real.sqrt ((m : ℝ) ^ 2 - 1)

/-- Definitional unfolding of `ellipsoidAlpha`. -/
theorem ellipsoidAlpha_def (m : ℕ) :
    ellipsoidAlpha m = (m : ℝ) / Real.sqrt ((m : ℝ) ^ 2 - 1) := by rfl

/-- Axial contraction factor $\beta_m = m / (m + 1)$ of the Shor–Yudin–Nemirovski Ellipsoid
Method. -/
def ellipsoidBeta (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) + 1)

/-- Definitional unfolding of `ellipsoidBeta`. -/
theorem ellipsoidBeta_def (m : ℕ) : ellipsoidBeta m = (m : ℝ) / ((m : ℝ) + 1) := by rfl

/-- Rank-1 matrix update factor $M_p = \alpha_m I + (\beta_m - \alpha_m) p p^\top$ along a unit
vector `p : EuclideanSpace ℝ (Fin m)`. -/
def ellipsoidFactorMat (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  ellipsoidAlpha m • (1 : Matrix (Fin m) (Fin m) ℝ) +
    (ellipsoidBeta m - ellipsoidAlpha m) •
      (Matrix.replicateCol Unit p.ofLp * Matrix.replicateRow Unit p.ofLp)

/-- Definitional unfolding of `ellipsoidFactorMat`. -/
theorem ellipsoidFactorMat_def (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    ellipsoidFactorMat m p =
      ellipsoidAlpha m • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (ellipsoidBeta m - ellipsoidAlpha m) •
          (Matrix.replicateCol Unit p.ofLp * Matrix.replicateRow Unit p.ofLp) := by rfl

private lemma ellipsoidAlpha_pos {m : ℕ} (hm : 2 ≤ m) : 0 < ellipsoidAlpha m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [ellipsoidAlpha_def]
  exact div_pos (by linarith) (Real.sqrt_pos.2 (by nlinarith))

private lemma ellipsoidBeta_pos {m : ℕ} (hm : 2 ≤ m) : 0 < ellipsoidBeta m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [ellipsoidBeta_def]; positivity

/-- Action of `Matrix.toEuclideanLin (ellipsoidFactorMat m p)` on `v : EuclideanSpace ℝ (Fin m)`:
$M_p v = \alpha_m v + (\beta_m - \alpha_m) \langle p, v \rangle p$. -/
theorem toEuclideanLin_ellipsoidFactorMat_apply {m : ℕ} (p v : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (ellipsoidFactorMat m p) v =
      ellipsoidAlpha m • v + (ellipsoidBeta m - ellipsoidAlpha m) • (⟪p, v⟫_ℝ • p) := by
  ext i
  simp only [ellipsoidFactorMat_def, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hmul : ((Matrix.replicateCol Unit p.ofLp *
      Matrix.replicateRow Unit p.ofLp) *ᵥ v.ofLp) i = (∑ j : Fin m, v j * p j) * p i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul]

private lemma toEuclideanLin_transpose_inner {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (w u : EuclideanSpace ℝ (Fin m)) :
    ⟪w, Matrix.toEuclideanLin B u⟫_ℝ = ⟪Matrix.toEuclideanLin Bᵀ w, u⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ i : Fin m, (∑ j : Fin m, B i j * u j) * w i
      = ∑ i : Fin m, ∑ j : Fin m, B i j * u j * w i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j : Fin m, ∑ i : Fin m, B i j * w i * u j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : Fin m, u j * ∑ i : Fin m, B i j * w i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Half-Unit-Ball Containment**: for `2 ≤ m`, unit vector `‖p‖ = 1`, and any `u` in the half
unit ball (`‖u‖ ≤ 1`, `⟪p, u⟫_ℝ ≤ 0`), there exists `v` with `‖v‖ ≤ 1` such that
`-(1 / (m + 1)) • p + M_p v = u`. -/
theorem halfBall_mem_ellipsoidFactor {m : ℕ} (hm : 2 ≤ m) {p u : EuclideanSpace ℝ (Fin m)}
    (hp : ‖p‖ = 1) (hu : ‖u‖ ≤ 1) (hcut : ⟪p, u⟫_ℝ ≤ 0) :
    ∃ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      -(1 / ((m : ℝ) + 1)) • p + Matrix.toEuclideanLin (ellipsoidFactorMat m p) v = u := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα_pos := ellipsoidAlpha_pos hm
  have hβ_pos := ellipsoidBeta_pos hm
  set τ : ℝ := ⟪p, u⟫_ℝ
  have hτ_ge : -1 ≤ τ := by
    have hcs := abs_real_inner_le_norm p u; rw [hp, one_mul] at hcs
    exact (abs_le.1 (hcs.trans hu)).1
  set uPerp : EuclideanSpace ℝ (Fin m) := u - τ • p
  have hp_sq : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have horth : ⟪uPerp, p⟫_ℝ = 0 := by
    simp only [uPerp, inner_sub_left, real_inner_smul_left, hp_sq, mul_one,
      real_inner_comm u p, τ, sub_self]
  have horth' : ⟪p, uPerp⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have huPerp_sq : ‖uPerp‖ ^ 2 ≤ 1 - τ ^ 2 := by
    have hexp : ‖u‖ ^ 2 = ‖uPerp‖ ^ 2 + τ ^ 2 := by
      conv_lhs => rw [show u = uPerp + τ • p by simp [uPerp]]
      rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs]
    nlinarith [norm_nonneg u]
  set c2 : ℝ := (τ + 1 / ((m : ℝ) + 1)) / ellipsoidBeta m
  set v : EuclideanSpace ℝ (Fin m) := (1 / ellipsoidAlpha m) • uPerp + c2 • p
  refine ⟨v, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg v) zero_le_one).1 ?_
    have hv_sq : ‖v‖ ^ 2 = (1 / ellipsoidAlpha m) ^ 2 * ‖uPerp‖ ^ 2 + c2 ^ 2 := by
      dsimp only [v]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs]
    have hα_inv_sq : (1 / ellipsoidAlpha m) ^ 2 = ((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 2 := by
      rw [ellipsoidAlpha_def, one_div_div, div_pow, Real.sq_sqrt (by nlinarith)]
    have hc2_eq : c2 = (((m : ℝ) + 1) * τ + 1) / (m : ℝ) := by
      dsimp only [c2]; rw [ellipsoidBeta_def]
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    rw [hv_sq, hα_inv_sq, hc2_eq]
    have h1 := mul_le_mul_of_nonneg_left huPerp_sq
      (div_nonneg (by nlinarith : 0 ≤ (m : ℝ) ^ 2 - 1) (by positivity : 0 ≤ (m : ℝ) ^ 2))
    have hid : (((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 2) * (1 - τ ^ 2) +
        ((((m : ℝ) + 1) * τ + 1) / (m : ℝ)) ^ 2 =
        1 + 2 * ((m : ℝ) + 1) * τ * (τ + 1) / (m : ℝ) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hnonpos : 2 * ((m : ℝ) + 1) * τ * (τ + 1) / (m : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hcut) (by linarith)) (sq_nonneg _)
    linarith
  · rw [toEuclideanLin_ellipsoidFactorMat_apply]
    have hpv : ⟪p, v⟫_ℝ = c2 := by
      dsimp only [v]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth', hp_sq]; ring
    have h1 : ellipsoidAlpha m * (1 / ellipsoidAlpha m) = 1 := mul_one_div_cancel hα_pos.ne'
    have h2 : ellipsoidAlpha m * c2 + (ellipsoidBeta m - ellipsoidAlpha m) * c2 =
        τ + 1 / ((m : ℝ) + 1) := by
      rw [show ellipsoidAlpha m * c2 + (ellipsoidBeta m - ellipsoidAlpha m) * c2 =
        ellipsoidBeta m * c2 by ring]
      exact mul_div_cancel₀ _ hβ_pos.ne'
    rw [hpv]; ext i
    simp only [v, uPerp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    calc -(1 / ((m : ℝ) + 1)) * p i + (ellipsoidAlpha m * (1 / ellipsoidAlpha m * (u i - τ * p i) +
            c2 * p i) + (ellipsoidBeta m - ellipsoidAlpha m) * (c2 * p i))
        = (ellipsoidAlpha m * (1 / ellipsoidAlpha m)) * (u i - τ * p i) +
            (-(1 / ((m : ℝ) + 1)) +
              (ellipsoidAlpha m * c2 + (ellipsoidBeta m - ellipsoidAlpha m) * c2)) * p i := by ring
      _ = u i := by rw [h1, h2]; ring

/-- **Determinant and Contraction of `ellipsoidFactorMat`**: for `2 ≤ m` and `‖p‖ = 1`,
`0 < (ellipsoidFactorMat m p).det` and
`(ellipsoidFactorMat m p).det ≤ Real.exp (-(1 / (2 * ((m : ℝ) + 1))))`. -/
theorem det_ellipsoidFactorMat_pos_and_le {m : ℕ} (hm : 2 ≤ m) {p : EuclideanSpace ℝ (Fin m)}
    (hp : ‖p‖ = 1) :
    0 < (ellipsoidFactorMat m p).det ∧
      (ellipsoidFactorMat m p).det ≤ Real.exp (-(1 / (2 * ((m : ℝ) + 1)))) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα_pos := ellipsoidAlpha_pos hm
  have hβ_pos := ellipsoidBeta_pos hm
  have hα_ne : ellipsoidAlpha m ≠ 0 := hα_pos.ne'
  set γ : ℝ := (ellipsoidBeta m - ellipsoidAlpha m) / ellipsoidAlpha m
  have hmat_eq : ellipsoidFactorMat m p =
      ellipsoidAlpha m • ((1 : Matrix (Fin m) (Fin m) ℝ) +
        Matrix.replicateCol Unit (γ • p.ofLp) * Matrix.replicateRow Unit p.ofLp) := by
    ext i j
    simp only [ellipsoidFactorMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
      smul_eq_mul, γ]; field_simp
  have hdot : p.ofLp ⬝ᵥ (γ • p.ofLp) = γ := by
    have hp_sq : ∑ i : Fin m, (p i) ^ 2 = 1 := by
      have h1 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq] at h1
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : Fin m, p i * (γ * p i)
        = γ * ∑ i : Fin m, (p i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = γ := by rw [hp_sq, mul_one]
  have hdet_eq : (ellipsoidFactorMat m p).det = ellipsoidAlpha m ^ (m - 1) * ellipsoidBeta m := by
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one_add_replicateCol_mul_replicateRow, hdot,
      show ellipsoidAlpha m ^ m = ellipsoidAlpha m ^ (m - 1) * ellipsoidAlpha m by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)], mul_assoc]
    congr 1; dsimp only [γ]; field_simp; ring
  have hdet_pos : 0 < (ellipsoidFactorMat m p).det := by
    rw [hdet_eq]; exact mul_pos (pow_pos hα_pos _) hβ_pos
  refine ⟨hdet_pos, ?_⟩
  have hsq_eq : ((ellipsoidFactorMat m p).det) ^ 2 =
      (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ (m - 1) * (1 - 1 / ((m : ℝ) + 1)) ^ 2 := by
    rw [hdet_eq, mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul]
    congr 1
    · congr 1; rw [ellipsoidAlpha_def, div_pow, Real.sq_sqrt (by nlinarith)]
      have : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    · congr 1; rw [ellipsoidBeta_def]
      have : (m : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
  have h1 : (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ (m - 1) ≤ Real.exp (1 / ((m : ℝ) + 1)) := by
    have hnn : 0 ≤ 1 + 1 / ((m : ℝ) ^ 2 - 1) := by
      linarith [div_nonneg zero_le_one (by nlinarith : 0 ≤ (m : ℝ) ^ 2 - 1)]
    have hpow := (pow_le_pow_left₀ hnn
      (by linarith [Real.add_one_le_exp (1 / ((m : ℝ) ^ 2 - 1))]) (m - 1)).trans_eq
      (Real.exp_nat_mul _ (m - 1)).symm
    have hcast : ((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) = 1 / ((m : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
        show (m : ℝ) ^ 2 - 1 = ((m : ℝ) - 1) * ((m : ℝ) + 1) by ring]
      have : (m : ℝ) - 1 ≠ 0 := by linarith
      have : (m : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    rwa [hcast] at hpow
  have h2 : (1 - 1 / ((m : ℝ) + 1)) ^ 2 ≤ Real.exp (-(2 / ((m : ℝ) + 1))) := by
    have hbase : 1 - 1 / ((m : ℝ) + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
      linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))]
    have hnn : 0 ≤ 1 - 1 / ((m : ℝ) + 1) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) (by positivity)]
    exact (pow_le_pow_left₀ hnn hbase 2).trans_eq (by
      rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_ofNat]; ring)
  have hsq_le : ((ellipsoidFactorMat m p).det) ^ 2 ≤
      (Real.exp (-(1 / (2 * ((m : ℝ) + 1))))) ^ 2 := by
    rw [hsq_eq]
    refine (mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; rw [Nat.cast_ofNat]; field_simp; ring
  exact (sq_le_sq₀ hdet_pos.le (Real.exp_nonneg _)).1 hsq_le

/-- Unit cut direction for the Ellipsoid Method: `(1 / ‖q‖) • q` when `q ≠ 0`, and `e_0` when
`q = 0`. -/
def ellipsoidUnitDir {m : ℕ} (hm : 2 ≤ m) (q : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  @ite _ (q = 0) (Classical.propDecidable _)
    (WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))) ((1 / ‖q‖) • q)

private lemma norm_ellipsoidUnitDir {m : ℕ} (hm : 2 ≤ m) (q : EuclideanSpace ℝ (Fin m)) :
    ‖ellipsoidUnitDir hm q‖ = 1 := by
  classical
  unfold ellipsoidUnitDir; split_ifs with hq
  · set e0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e0]
      · intro j _ hj; simp [e0, hj]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e0]
  · rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg q)),
      one_div_mul_cancel (norm_ne_zero_iff.2 hq)]

private lemma ellipsoidUnitDir_of_ne_zero {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m)}
    (hq : q ≠ 0) : ellipsoidUnitDir hm q = (1 / ‖q‖) • q := by
  classical
  unfold ellipsoidUnitDir; split_ifs with h
  · exact absurd h hq
  · rfl

/-- Single step `(c, B) ↦ (c', B')` of the Shor–Yudin–Nemirovski Ellipsoid Method (`2 ≤ m`). -/
def ellipsoidStep {m : ℕ} (hm : 2 ≤ m) (w : EuclideanSpace ℝ (Fin m))
    (cB : EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ :=
  let p := ellipsoidUnitDir hm (Matrix.toEuclideanLin cB.2ᵀ w)
  (cB.1 - (1 / ((m : ℝ) + 1)) • Matrix.toEuclideanLin cB.2 p, cB.2 * ellipsoidFactorMat m p)

/-- Recursive `(c_t, B_t)` state sequence of the Ellipsoid Method initialized at
`c_0 = dualBoxCenter m R` and `B_0 = (√m * R / 2) • 1`. -/
def ellipsoidState {m : ℕ} (hm : 2 ≤ m) (R : ℝ)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ
  | 0 => (dualBoxCenter m R, (Real.sqrt m * R / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
  | t + 1 =>
    let cB := ellipsoidState hm R Og t
    ellipsoidStep hm (cuttingPlaneCutVec (dualBox m R) Og (boxSepOracle R) cB.1) cB

/-- Genuine $m$-dimensional Shor–Yudin–Nemirovski Ellipsoid Method trajectory (`2 ≤ m`). -/
def ellipsoidSeq {m : ℕ} (hm : 2 ≤ m) (R : ℝ)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : CuttingPlaneSeq m where
  M t := ellipsoidSet (ellipsoidState hm R Og t).1 (ellipsoidState hm R Og t).2
  lam t := (ellipsoidState hm R Og t).1

/-- Definitional unfolding of `ellipsoidSeq`. -/
theorem ellipsoidSeq_def {m : ℕ} (hm : 2 ≤ m) (R : ℝ)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ellipsoidSeq hm R Og =
      { M := fun t ↦ ellipsoidSet (ellipsoidState hm R Og t).1 (ellipsoidState hm R Og t).2
        lam := fun t ↦ (ellipsoidState hm R Og t).1 } := by rfl

private lemma ellipsoidState_det_pos_and_le {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ∀ t : ℕ, 0 < (ellipsoidState hm R Og t).2.det ∧
      (ellipsoidState hm R Og t).2.det ≤
        Real.exp (-(1 / (2 * ((m : ℝ) + 1))) * (t : ℝ)) * (ellipsoidState hm R Og 0).2.det
  | 0 => by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hd0 : (ellipsoidState hm R Og 0).2.det = (Real.sqrt m * R / 2) ^ m := by
      simp [ellipsoidState]
    exact ⟨by rw [hd0]; positivity, by simp⟩
  | t + 1 => by
    rcases ellipsoidState_det_pos_and_le hm hR Og t with ⟨hpos_t, hle_t⟩
    obtain ⟨hpos_0, _⟩ := ellipsoidState_det_pos_and_le hm hR Og 0
    set cBt := ellipsoidState hm R Og t
    set wt := cuttingPlaneCutVec (dualBox m R) Og (boxSepOracle R) cBt.1
    set p := ellipsoidUnitDir hm (Matrix.toEuclideanLin cBt.2ᵀ wt)
    obtain ⟨hm_pos, hm_le⟩ := det_ellipsoidFactorMat_pos_and_le hm (norm_ellipsoidUnitDir hm _)
    change 0 < (cBt.2 * ellipsoidFactorMat m p).det ∧ (cBt.2 * ellipsoidFactorMat m p).det ≤
      Real.exp (-(1 / (2 * ((m : ℝ) + 1))) * ((t + 1 : ℕ) : ℝ)) * (ellipsoidState hm R Og 0).2.det
    rw [Matrix.det_mul]
    refine ⟨mul_pos hpos_t hm_pos,
      (mul_le_mul hle_t hm_le hm_pos.le (mul_nonneg (Real.exp_nonneg _) hpos_0.le)).trans_eq ?_⟩
    rw [mul_right_comm, ← Real.exp_add]; congr 2; rw [Nat.cast_add, Nat.cast_one]; ring

/-- Initial ellipsoid containment and volume bound (`0 < R`, `2 ≤ m`). -/
theorem dualBox_subset_and_volume_ellipsoidSeq_zero {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    dualBox m R ⊆ (ellipsoidSeq hm R Og).M 0 ∧
      MeasureTheory.volume ((ellipsoidSeq hm R Og).M 0) ≤
        ENNReal.ofReal ((Real.sqrt m * R) ^ m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hrad_pos : 0 < Real.sqrt m * R / 2 := by positivity
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [dualBox_eq_linfBall_dualBoxCenter] at hz
    refine ⟨(1 / (Real.sqrt m * R / 2)) • (z - dualBoxCenter m R), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, one_mul, div_le_iff₀ hrad_pos, one_mul]
      have hz_linf : linfNorm (z - dualBoxCenter m R) ≤ R / 2 :=
        (linfNorm_le_iff (by positivity)).2 fun i ↦ hz i
      exact (norm_le_sqrt_mul_linfNorm _).trans
        ((mul_le_mul_of_nonneg_left hz_linf (Real.sqrt_nonneg _)).trans_eq (by ring))
    · simp only [ellipsoidState, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul, one_div_mul_cancel hrad_pos.ne', one_smul, add_sub_cancel]
  · have hsub : (ellipsoidSeq hm R Og).M 0 ⊆
        linfBall (dualBoxCenter m R) (Real.sqrt m * R / 2) := by
      rintro z ⟨u, hu, rfl⟩ i
      rw [mem_closedBall_zero_iff] at hu
      have hui : |u i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u i).trans hu
      change |(dualBoxCenter m R +
          Matrix.toEuclideanLin ((Real.sqrt m * R / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) u) i -
        dualBoxCenter m R i| ≤ Real.sqrt m * R / 2
      simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos hrad_pos]; nlinarith
    exact (MeasureTheory.measure_mono hsub).trans_eq (by
      rw [volume_linfBall _ hrad_pos.le, show 2 * (Real.sqrt m * R / 2) = Real.sqrt m * R by ring])

/-- **Unconditional $\theta = \frac{1}{2(m + 1)}$ Volume Contraction of `ellipsoidSeq`**. -/
theorem hasCuttingPlaneRate_ellipsoidSeq {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    (Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    HasCuttingPlaneRate (1 / (2 * ((m : ℝ) + 1))) (ellipsoidSeq hm R Og).M := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, fun t ↦ ?_⟩
  obtain ⟨hpos_t, hle_t⟩ := ellipsoidState_det_pos_and_le hm hR Og t
  obtain ⟨hpos_0, _⟩ := ellipsoidState_det_pos_and_le hm hR Og 0
  change MeasureTheory.volume (ellipsoidSet _ _) ≤
    ENNReal.ofReal (Real.exp (-(1 / (2 * ((m : ℝ) + 1))) * (t : ℝ))) *
      MeasureTheory.volume (ellipsoidSet _ _)
  rw [volume_ellipsoidSet, volume_ellipsoidSet, abs_of_pos hpos_t, abs_of_pos hpos_0, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]; gcongr

/-- **Valid Cutting-Plane Execution of `ellipsoidSeq`** whenever `Og ≠ 0` at in-box iterates. -/
theorem isCuttingPlaneExec_ellipsoidSeq {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    {Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {T : ℕ}
    (hOg_ne : ∀ t < T, (ellipsoidSeq hm R Og).lam t ∈ dualBox m R →
      Og ((ellipsoidSeq hm R Og).lam t) ≠ 0) :
    IsCuttingPlaneExec (dualBox m R) Og (boxSepOracle R) T (ellipsoidSeq hm R Og) := by
  refine ⟨dualBoxCenter_mem_dualBox hR.le, (dualBox_subset_and_volume_ellipsoidSeq_zero hm hR Og).1,
    fun t htT ↦ ⟨center_mem_ellipsoidSet _ _, ?_⟩⟩
  rintro z ⟨⟨u, hu_ball, rfl⟩, hcut⟩
  set cBt := ellipsoidState hm R Og t
  set wt := cuttingPlaneCutVec (dualBox m R) Og (boxSepOracle R) cBt.1
  have hwt_ne : wt ≠ 0 := by
    dsimp only [wt]; by_cases hmem : cBt.1 ∈ dualBox m R
    · rw [cuttingPlaneCutVec_of_mem hmem, neg_ne_zero]; exact hOg_ne t htT hmem
    · rw [cuttingPlaneCutVec_of_notMem hmem]; intro hzero
      have hlt := inner_boxSepOracle_sub_lt_zero hmem (dualBoxCenter_mem_dualBox hR.le)
      rw [hzero, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
  have hdet_pos : 0 < cBt.2.det := (ellipsoidState_det_pos_and_le hm hR Og t).1
  set q := Matrix.toEuclideanLin cBt.2ᵀ wt
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have hmul0 : cBt.2ᵀ *ᵥ wt.ofLp = 0 := congr_arg WithLp.ofLp hq0
    have hunit : IsUnit cBt.2ᵀ.det :=
      isUnit_iff_ne_zero.2 (by rw [Matrix.det_transpose]; exact hdet_pos.ne')
    have hwt0 : wt.ofLp = 0 := by
      rw [← Matrix.one_mulVec wt.ofLp, ← Matrix.nonsing_inv_mul _ hunit, ← Matrix.mulVec_mulVec,
        hmul0, Matrix.mulVec_zero]
    exact hwt_ne (WithLp.ofLp_injective 2 hwt0)
  set p := ellipsoidUnitDir hm q
  have hpu_nonpos : ⟪p, u⟫_ℝ ≤ 0 := by
    have hqu : ⟪q, u⟫_ℝ ≤ 0 := by
      rw [← toEuclideanLin_transpose_inner]
      have hcut' : ⟪wt, (cBt.1 + Matrix.toEuclideanLin cBt.2 u) - cBt.1⟫_ℝ ≤ 0 := hcut
      rwa [add_sub_cancel_left] at hcut'
    dsimp only [p]
    rw [ellipsoidUnitDir_of_ne_zero hm hq_ne, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hqu
  obtain ⟨v, hv_ball, hv_eq⟩ := halfBall_mem_ellipsoidFactor hm (norm_ellipsoidUnitDir hm q)
    (mem_closedBall_zero_iff.1 hu_ball) hpu_nonpos
  refine ⟨v, hv_ball, ?_⟩
  change (cBt.1 - (1 / ((m : ℝ) + 1)) • Matrix.toEuclideanLin cBt.2 p) +
      Matrix.toEuclideanLin (cBt.2 * ellipsoidFactorMat m p) v =
    cBt.1 + Matrix.toEuclideanLin cBt.2 u
  have hmul_v : Matrix.toEuclideanLin (cBt.2 * ellipsoidFactorMat m p) v =
      Matrix.toEuclideanLin cBt.2 (Matrix.toEuclideanLin (ellipsoidFactorMat m p) v) := by
    simp [Matrix.toLpLin_mul_same]
  rw [hmul_v, ← hv_eq, map_add, map_smul, neg_smul]; abel

/-- **Unconditional Ellipsoid Cutting-Plane Convergence** (even without assuming `Og ≠ 0`). -/
theorem ellipsoid_cuttingPlaneOutput_approx_convergence {m T : ℕ} {R r ε εg εv : ℝ}
    {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lamStar c : EuclideanSpace ℝ (Fin m)} (hm : 2 ≤ m) (hR : 0 < R) (hr : 0 < r)
    (hlamStar : lamStar ∈ dualBox m R)
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet (dualBox m R) d lamStar ε)
    (hconc : ∀ x ∈ dualBox m R, ∀ y ∈ dualBox m R, d y ≤ d x + ⟪gradD x, y - x⟫_ℝ)
    (hOg : IsApproxGradOracle (dualBox m R) gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle (dualBox m R) d Ov εv) (hεv : εv ≤ ε)
    (hT : 2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (Real.sqrt m * R / r) < (T : ℝ)) :
    cuttingPlaneOutput (dualBox m R) Ov T (ellipsoidSeq hm R Og) ∈ dualBox m R ∧
      d lamStar - d (cuttingPlaneOutput (dualBox m R) Ov T (ellipsoidSeq hm R Og)) ≤ 4 * ε := by
  have hm_pos : 0 < m := by omega
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm_pos)
  have hR_le_R0 : R ≤ Real.sqrt m * R := le_mul_of_one_le_left hR.le h1_le_sqrt
  have hT_theta :
      ((m : ℝ) / (1 / (2 * ((m : ℝ) + 1)))) * Real.log (Real.sqrt m * R / r) < (T : ℝ) := by
    rwa [show (m : ℝ) / (1 / (2 * ((m : ℝ) + 1))) = 2 * (m : ℝ) * ((m : ℝ) + 1) by field_simp]
  set seq := ellipsoidSeq hm R Og
  by_cases hzero : ∃ t < T, seq.lam t ∈ dualBox m R ∧ Og (seq.lam t) = 0
  · obtain ⟨t, htT, hlamtD, hOg0⟩ := hzero
    obtain ⟨⟨tBar, _, hlamBarD, hBarEq⟩, hBarMax⟩ :=
      isCuttingPlaneOutput_cuttingPlaneOutput (D := dualBox m R) (Ov := Ov) (seq := seq)
        (by omega : 0 < T) (dualBoxCenter_mem_dualBox hR.le)
    rw [hBarEq]; refine ⟨hlamBarD, ?_⟩
    have hD_sub := dualBox_eq_linfBall_dualBoxCenter m R
    have hdist := norm_sub_le_of_mem_linfBall_half hR.le (hD_sub ▸ hlamStar) (hD_sub ▸ hlamtD)
    have hgrad_norm : ‖gradD (seq.lam t)‖ ≤ ε / (R * Real.sqrt m) := by
      simpa [hOg0] using (hOg (seq.lam t) hlamtD).trans hεg
    have hRsqrt_pos : 0 < R * Real.sqrt m := mul_pos hR (Real.sqrt_pos.2 (Nat.cast_pos.2 hm_pos))
    have hinner_le : ⟪gradD (seq.lam t), lamStar - seq.lam t⟫_ℝ ≤ ε :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hgrad_norm hdist (norm_nonneg _)
        ((norm_nonneg _).trans hgrad_norm)).trans_eq (div_mul_cancel₀ ε hRsqrt_pos.ne'))
    have hε_nn : 0 ≤ ε :=
      ((div_nonneg_iff.1 ((norm_nonneg _).trans hgrad_norm)).resolve_right
        fun h ↦ absurd h.2 (not_le.2 hRsqrt_pos)).1
    have hmax_step : Ov (seq.lam t) ≤ Ov (seq.lam tBar) := by
      simpa only [hBarEq] using hBarMax t htT hlamtD
    linarith [hconc (seq.lam t) hlamtD lamStar hlamStar,
      (abs_le.1 ((hOv (seq.lam t) hlamtD).trans hεv)).2,
      (abs_le.1 ((hOv _ hlamBarD).trans hεv)).1]
  · push Not at hzero
    exact cuttingPlaneOutput_approx_convergence_of_vol hm_pos hR hR_le_R0 hr
      (dualBox_eq_linfBall_dualBoxCenter m R).le
      (dualBox_subset_and_volume_ellipsoidSeq_zero hm hR Og).2 hball_opt hconc hOg hεg hOv hεv
      (isSeparationOracle_boxSepOracle R) (isCuttingPlaneExec_ellipsoidSeq hm hR hzero)
      (hasCuttingPlaneRate_ellipsoidSeq hm hR Og) hT_theta

end Papers.arxiv_2109_09835

end
