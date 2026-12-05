module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09340.QuadraticDifferentials
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Repelling Fixed Points Outside the Post-Critical Set

This module formalizes the area-norm contraction proof of Proposition 4.9 and the corresponding
fixed-point eigenvalue corollary for $G_{k,m}$ in Section 4.2.3 of Van Tu Le,
*Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms:

On a sufficiently large disk $U = B(0, R)$ containing $P^{-1}(U)$ compactly,
$\|P_* c\|_U < \|c\|_U$ for every $c \ne 0$, whence every eigenvalue of $P_*$ (and hence of
$L_*$) has modulus $< 1$, and every eigenvalue of $D_{\mathbf{z}} F_{k,m}$ or
$D_{\mathbf{x}} G_{k,m}$ at a fixed point outside the post-critical set has modulus $> 1$.
-/

public section

namespace Papers.arxiv_2110_09340

open MeasureTheory Set Function
open scoped ENNReal Real

/-! ### Area-norm contraction and eigenvalues outside the post-critical set -/

section AreaContraction

/-- Disk radius $R = 2 \sum_{r=0}^{k+m-1} \|z_{r+1}\| + 4$, chosen large enough so that
$U = B(0, R)$ contains $P^{-1}(U)$ compactly. -/
noncomputable def quadDiffDiskRadius (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ) : ℝ :=
  2 * (∑ r : Fin (k + (m : ℕ)), ‖quadPole z r‖) + 4

lemma quadDiffDiskRadius_def (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ) :
    quadDiffDiskRadius k m z = 2 * (∑ r : Fin (k + (m : ℕ)), ‖quadPole z r‖) + 4 := by rfl

/-- Area norm $\|c\|_{B(0, R)} = \iint_{B(0, R)} |q_c(t)| \, dA(t)$ on $U = B(0, R)$. -/
noncomputable def quadDiffNormOn (R : ℝ) (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) : ℝ :=
  ∫ t in Metric.ball (0 : ℂ) R, ‖quadDiffDensity k m z c t‖

lemma quadDiffNormOn_def (R : ℝ) (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) :
    quadDiffNormOn R k m z c =
      ∫ t in Metric.ball (0 : ℂ) R, ‖quadDiffDensity k m z c t‖ := by rfl

theorem quadDiffNormOn_smul (R : ℝ) (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (a : ℂ) (c : Fin (k + (m : ℕ)) → ℂ) :
    quadDiffNormOn R k m z (a • c) = ‖a‖ * quadDiffNormOn R k m z c := by
  simp_rw [quadDiffNormOn_def, quadDiffDensity_smul, norm_mul]
  exact integral_const_mul ‖a‖ _

/-- Area norm $\|c\|_U = \iint_{B(0, R)} |q_c(t)| \, dA(t)$ on $U = B(0, R)$ with default radius
`quadDiffDiskRadius k m z`. -/
noncomputable def quadDiffNorm (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) : ℝ :=
  quadDiffNormOn (quadDiffDiskRadius k m z) k m z c

lemma quadDiffNorm_def (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) :
    quadDiffNorm k m z c =
      ∫ t in Metric.ball (0 : ℂ) (quadDiffDiskRadius k m z), ‖quadDiffDensity k m z c t‖ := by
  rfl

lemma quadDiffNorm_eq_quadDiffNormOn (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) :
    quadDiffNorm k m z c = quadDiffNormOn (quadDiffDiskRadius k m z) k m z c := by rfl

theorem quadDiffNorm_smul (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (a : ℂ) (c : Fin (k + (m : ℕ)) → ℂ) :
    quadDiffNorm k m z (a • c) = ‖a‖ * quadDiffNorm k m z c :=
  quadDiffNormOn_smul _ k m z a c

private lemma quadDiffDiskRadius_ge_four (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ) :
    4 ≤ quadDiffDiskRadius k m z := by
  rw [quadDiffDiskRadius_def]
  have hsum : 0 ≤ ∑ r : Fin (k + (m : ℕ)), ‖quadPole z r‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

private lemma norm_quadPole_lt_radius (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (r : Fin (k + (m : ℕ))) :
    ‖quadPole z r‖ < quadDiffDiskRadius k m z - 1 := by
  rw [quadDiffDiskRadius_def]
  have hle : ‖quadPole z r‖ ≤ ∑ s : Fin (k + (m : ℕ)), ‖quadPole z s‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
  have hsum : 0 ≤ ∑ s : Fin (k + (m : ℕ)), ‖quadPole z s‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

private lemma ball_zero_subset_ball_pole {R : ℝ} (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (hzR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole z r‖ < R - 1) (r : Fin (k + (m : ℕ))) :
    Metric.ball (0 : ℂ) R ⊆ Metric.ball (quadPole z r) (2 * R) := by
  intro t ht
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at ht
  rw [Metric.mem_ball, dist_eq_norm]
  have hp := hzR r
  calc ‖t - quadPole z r‖ ≤ ‖t‖ + ‖quadPole z r‖ := norm_sub_le _ _
    _ < 2 * R := by linarith

private lemma lintegral_inv_norm_ball_lt_top {R : ℝ} (_hR : 0 < R) :
    (∫⁻ u in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖u‖⁻¹) < ⊤ := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hbound :
      ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 *
            (Metric.ball (0 : ℂ) R).indicator (fun u ↦ ENNReal.ofReal ‖u‖⁻¹)
              (Complex.polarCoord.symm q) ≤
          (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
    intro q hq
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hq
    rcases hq with ⟨hq1, hq2⟩
    by_cases hlt : q.1 < R
    · have hmem_ball : Complex.polarCoord.symm q ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq1]
        exact hlt
      have hmem_box : q ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨hq1, hlt⟩, hq2⟩
      rw [Set.indicator_of_mem hmem_ball, Set.indicator_of_mem hmem_box,
        Complex.norm_polarCoord_symm, abs_of_pos hq1, ← ENNReal.ofReal_mul (le_of_lt hq1),
        mul_inv_cancel₀ (ne_of_gt hq1), ENNReal.ofReal_one]
    · have hnmem_ball : Complex.polarCoord.symm q ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq1]
        exact hlt
      rw [Set.indicator_of_notMem hnmem_ball, mul_zero]
      exact zero_le
  calc (∫⁻ q in polarCoord.target,
        ENNReal.ofReal q.1 *
          (Metric.ball (0 : ℂ) R).indicator (fun u ↦ ENNReal.ofReal ‖u‖⁻¹)
            (Complex.polarCoord.symm q))
      ≤ ∫⁻ q in polarCoord.target,
          (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℝ≥0∞)) q :=
        setLIntegral_mono' polarCoord.open_target.measurableSet hbound
    _ ≤ ∫⁻ q,
          (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℝ≥0∞)) q :=
        setLIntegral_le_lintegral _ _
    _ = volume (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo)
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma lintegral_quadDiffDensity_ball_lt_top {R : ℝ} (hR4 : 4 ≤ R)
    (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (hzR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole z r‖ < R - 1)
    (c : Fin (k + (m : ℕ)) → ℂ) :
    (∫⁻ t in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖quadDiffDensity k m z c t‖) < ⊤ := by
  have hR : 0 < R := by linarith
  have hmono :
      ∀ t : ℂ,
        ENNReal.ofReal ‖quadDiffDensity k m z c t‖ ≤
          ∑ r : Fin (k + (m : ℕ)),
            ENNReal.ofReal ‖c r‖ * ENNReal.ofReal ‖t - quadPole z r‖⁻¹ := by
    intro t
    have hnorm : ‖quadDiffDensity k m z c t‖ ≤
        ∑ r : Fin (k + (m : ℕ)), ‖c r‖ * ‖t - quadPole z r‖⁻¹ := by
      rw [quadDiffDensity_def]
      calc ‖∑ r : Fin (k + (m : ℕ)), c r / (t - quadPole z r)‖
          ≤ ∑ r : Fin (k + (m : ℕ)), ‖c r / (t - quadPole z r)‖ := norm_sum_le _ _
        _ = ∑ r : Fin (k + (m : ℕ)), ‖c r‖ * ‖t - quadPole z r‖⁻¹ := by
          simp_rw [norm_div, div_eq_mul_inv]
    calc ENNReal.ofReal ‖quadDiffDensity k m z c t‖
        ≤ ENNReal.ofReal (∑ r : Fin (k + (m : ℕ)), ‖c r‖ * ‖t - quadPole z r‖⁻¹) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∑ r : Fin (k + (m : ℕ)),
            ENNReal.ofReal ‖c r‖ * ENNReal.ofReal ‖t - quadPole z r‖⁻¹ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
  calc (∫⁻ t in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖quadDiffDensity k m z c t‖)
      ≤ ∫⁻ t in Metric.ball (0 : ℂ) R,
          ∑ r : Fin (k + (m : ℕ)),
            ENNReal.ofReal ‖c r‖ * ENNReal.ofReal ‖t - quadPole z r‖⁻¹ :=
        lintegral_mono hmono
    _ = ∑ r : Fin (k + (m : ℕ)),
          ENNReal.ofReal ‖c r‖ *
            ∫⁻ t in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖t - quadPole z r‖⁻¹ := by
        rw [lintegral_finsetSum (f := fun r t ↦
              ENNReal.ofReal ‖c r‖ * ENNReal.ofReal ‖t - quadPole z r‖⁻¹)
            Finset.univ fun r _ ↦
          measurable_const.mul
            ((((measurable_id.sub measurable_const).norm).inv).ennreal_ofReal)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := by
        rw [ENNReal.sum_lt_top]
        intro r _
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hsub := lintegral_mono_set (μ := volume)
          (f := fun t : ℂ ↦ ENNReal.ofReal ‖t - quadPole z r‖⁻¹)
          (ball_zero_subset_ball_pole k m z hzR r)
        have htrans :
            (∫⁻ t in Metric.ball (quadPole z r) (2 * R), ENNReal.ofReal ‖t - quadPole z r‖⁻¹) =
              ∫⁻ u in Metric.ball (0 : ℂ) (2 * R), ENNReal.ofReal ‖u‖⁻¹ := by
          rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
          have hmp := (map_add_left_eq_self volume (quadPole z r)).symm
          have hker_meas : Measurable (fun t : ℂ ↦ ENNReal.ofReal ‖t - quadPole z r‖⁻¹) :=
            (((measurable_id'.sub_const (quadPole z r)).norm).inv).ennreal_ofReal
          conv_lhs =>
            rw [hmp, lintegral_map (hker_meas.indicator measurableSet_ball)
              (measurable_id'.const_add (quadPole z r))]
          congr 1
          ext u
          by_cases hu : u ∈ Metric.ball (0 : ℂ) (2 * R)
          · have hpu : quadPole z r + u ∈ Metric.ball (quadPole z r) (2 * R) := by
              simpa [Metric.mem_ball, dist_eq_norm] using hu
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hpu, add_sub_cancel_left]
          · have hpu : quadPole z r + u ∉ Metric.ball (quadPole z r) (2 * R) := by
              simpa [Metric.mem_ball, dist_eq_norm] using hu
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hpu]
        exact lt_of_le_of_lt (hsub.trans_eq htrans)
          (lintegral_inv_norm_ball_lt_top (by linarith))

private def quadAnnulus (R : ℝ) : Set ℂ :=
  {u : ℂ | R - 1 < ‖u‖ ∧ ‖u‖ < R}

private lemma isOpen_quadAnnulus (R : ℝ) : IsOpen (quadAnnulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma quadAnnulus_subset_ball (R : ℝ) : quadAnnulus R ⊆ Metric.ball (0 : ℂ) R := by
  intro u hu
  rw [Metric.mem_ball, dist_zero_right]
  exact hu.2

private lemma radius_lt_norm_poly_of_ge_sub_one {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR4 : 4 ≤ R) {y1 u : ℂ} (hy1 : ‖y1‖ < R - 1) (hu : R - 1 < ‖u‖) :
    R < ‖u ^ d + y1‖ := by
  have hR1 : 0 ≤ R - 1 := by linarith
  have hpow1 : (R - 1) ^ 2 ≤ (R - 1) ^ d := pow_le_pow_right₀ (by linarith) hd
  have hpow2 : (R - 1) ^ d < ‖u‖ ^ d := pow_lt_pow_left₀ hu hR1 (by omega)
  have htri : ‖u‖ ^ d ≤ ‖u ^ d + y1‖ + ‖y1‖ := by
    rw [← norm_pow]
    calc ‖u ^ d‖ = ‖(u ^ d + y1) - y1‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖u ^ d + y1‖ + ‖y1‖ := norm_sub_le _ _
  nlinarith

private lemma quadAnnulus_disjoint_preimage {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR4 : 4 ≤ R) {y1 : ℂ} (hy1 : ‖y1‖ < R - 1) {u : ℂ} (hu : u ∈ quadAnnulus R) :
    u ^ d + y1 ∉ Metric.ball (0 : ℂ) R := by
  rw [Metric.mem_ball, dist_zero_right, not_lt]
  exact le_of_lt (radius_lt_norm_poly_of_ge_sub_one hd hR4 hy1 hu.1)

private lemma preimage_ball_subset_ball {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR4 : 4 ≤ R) {y1 : ℂ} (hy1 : ‖y1‖ < R - 1)
    {u : ℂ} (hu : u ^ d + y1 ∈ Metric.ball (0 : ℂ) R) :
    u ∈ Metric.ball (0 : ℂ) R := by
  rw [Metric.mem_ball, dist_zero_right] at hu ⊢
  by_contra hnot
  push Not at hnot
  have hlt := radius_lt_norm_poly_of_ge_sub_one hd hR4 hy1 (by linarith)
  linarith

private lemma exists_mem_quadAnnulus_density_ne_zero
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {R : ℝ} (hR4 : 4 ≤ R) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    (hzR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole (z : ℕ+ → ℂ) r‖ < R - 1)
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    ∃ u ∈ quadAnnulus R, quadDiffDensity k m (z : ℕ+ → ℂ) c u ≠ 0 := by
  by_contra hall
  push Not at hall
  let F : Polynomial ℂ :=
    ∑ r : Fin (k + (m : ℕ)),
      Polynomial.C (c r) *
        ∏ s ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (quadPole (z : ℕ+ → ℂ) s))
  have hF_eval : ∀ u ∈ quadAnnulus R, F.eval u = 0 := by
    intro u hu
    have hprod_ne : (∏ s : Fin (k + (m : ℕ)), (u - quadPole (z : ℕ+ → ℂ) s)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s _ hsub
      have heq : u = quadPole (z : ℕ+ → ℂ) s := sub_eq_zero.mp hsub
      have hp := hzR s
      have hu1 := hu.1
      rw [heq] at hu1
      linarith
    have hprod_eq :
        F.eval u =
          quadDiffDensity k m (z : ℕ+ → ℂ) c u *
            ∏ s : Fin (k + (m : ℕ)), (u - quadPole (z : ℕ+ → ℂ) s) := by
      simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, quadDiffDensity_def,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsplit : (∏ s : Fin (k + (m : ℕ)), (u - quadPole (z : ℕ+ → ℂ) s)) =
          (u - quadPole (z : ℕ+ → ℂ) r) *
            ∏ s ∈ Finset.univ.erase r, (u - quadPole (z : ℕ+ → ℂ) s) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
      have hne_r : u - quadPole (z : ℕ+ → ℂ) r ≠ 0 := by
        intro h0
        apply hprod_ne
        rw [hsplit, h0, zero_mul]
      rw [hsplit]
      field_simp
    rw [hprod_eq, hall u hu, zero_mul]
  have hF_zero : F = 0 := by
    by_contra hFnz
    have hfin : (quadAnnulus R).Finite := by
      refine (F.roots.toFinset.finite_toSet).subset fun u hu ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hFnz, Polynomial.IsRoot]
      exact hF_eval u hu
    have hinf : (quadAnnulus R).Infinite := by
      let φ : ℝ → ℂ := fun t ↦ ((R - 1 / 2 + t : ℝ) : ℂ)
      have hinj : InjOn φ (Set.Ioo (0 : ℝ) (1 / 4)) := fun t₁ _ t₂ _ h ↦ by
        have hre := congrArg Complex.re h
        dsimp only [φ] at hre
        rw [Complex.ofReal_re, Complex.ofReal_re] at hre
        linarith
      refine (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 4)).image hinj |>.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.mem_Ioo] at ht
      change R - 1 < ‖((R - 1 / 2 + t : ℝ) : ℂ)‖ ∧ ‖((R - 1 / 2 + t : ℝ) : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    exact hinf hfin
  have hpair := quadPole_pairwise_ne_of_notMem_postCriticalSet d β hd hβd hβ1 k m hnpc
  apply hc
  ext r
  have heval_r := congrArg (Polynomial.eval (quadPole (z : ℕ+ → ℂ) r)) hF_zero
  rw [Polynomial.eval_zero] at heval_r
  simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at heval_r
  rw [Finset.sum_eq_single r] at heval_r
  · have hprod_ne :
        (∏ s ∈ Finset.univ.erase r,
          (quadPole (z : ℕ+ → ℂ) r - quadPole (z : ℕ+ → ℂ) s)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s hs
      exact sub_ne_zero.mpr (hpair (Finset.ne_of_mem_erase hs).symm)
    exact (mul_eq_zero.mp heval_r).resolve_right hprod_ne
  · intro s _ hs
    have hmem : r ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hs.symm, Finset.mem_univ r⟩
    have hprod0 :
        (∏ x ∈ Finset.univ.erase s,
          (quadPole (z : ℕ+ → ℂ) r - quadPole (z : ℕ+ → ℂ) x)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hprod0, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma lintegral_annulus_compl_pos
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {R : ℝ} (hR4 : 4 ≤ R) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    (hzR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole (z : ℕ+ → ℂ) r‖ < R - 1)
    {y1 : ℂ} (hy1 : ‖y1‖ < R - 1)
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    0 < ∫⁻ u in Metric.ball (0 : ℂ) R \ {u : ℂ | u ^ d + y1 ∈ Metric.ball (0 : ℂ) R},
      ENNReal.ofReal ‖quadDiffDensity k m (z : ℕ+ → ℂ) c u‖ := by
  let U := Metric.ball (0 : ℂ) R
  let preU := {u : ℂ | u ^ d + y1 ∈ U}
  obtain ⟨u₀, hu₀A, hu₀_ne⟩ :=
    exists_mem_quadAnnulus_density_ne_zero d β hd hβd hβ1 k m hR4 hnpc hzR hc
  let V : Set ℂ := quadAnnulus R ∩ {u : ℂ | quadDiffDensity k m (z : ℕ+ → ℂ) c u ≠ 0}
  have hcont : ContinuousOn (quadDiffDensity k m (z : ℕ+ → ℂ) c) (quadAnnulus R) := by
    rw [funext (quadDiffDensity_def k m (z : ℕ+ → ℂ) c)]
    refine continuousOn_finsetSum Finset.univ fun r _ ↦ ?_
    refine ContinuousOn.div continuousOn_const
      (continuous_id.sub continuous_const).continuousOn fun u hu hsub ↦ ?_
    have heq : u = quadPole (z : ℕ+ → ℂ) r := sub_eq_zero.mp hsub
    have hp := hzR r
    have hu1 := hu.1
    rw [heq] at hu1
    linarith
  have hV_open : IsOpen V :=
    hcont.isOpen_inter_preimage (isOpen_quadAnnulus R) isOpen_ne
  have hV_sub : V ⊆ U \ preU := by
    rintro u ⟨huA, _⟩
    exact ⟨quadAnnulus_subset_ball R huA, quadAnnulus_disjoint_preimage hd hR4 hy1 huA⟩
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  let h : ℂ → ℝ≥0∞ := V.indicator fun u ↦ ENNReal.ofReal ‖quadDiffDensity k m (z : ℕ+ → ℂ) c u‖
  have hh_meas : Measurable h := by
    refine Measurable.indicator ?_ hV_meas
    simp_rw [quadDiffDensity_def]
    exact (((Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm).ennreal_ofReal)
  have hsupp : Function.support h = V := by
    ext u
    simp only [h, Function.mem_support, ne_eq]
    by_cases hu : u ∈ V
    · simp only [Set.indicator_of_mem hu, ENNReal.ofReal_eq_zero, not_le, norm_pos_iff]
      exact ⟨fun _ ↦ hu, fun _ ↦ hu.2⟩
    · simp [hu]
  have hpos_h : 0 < ∫⁻ u, h u := by
    rw [lintegral_pos_iff_support hh_meas, hsupp]
    exact hV_open.measure_pos volume ⟨u₀, hu₀A, hu₀_ne⟩
  have hset_meas : MeasurableSet (U \ preU) :=
    measurableSet_ball.diff
      (Metric.isOpen_ball.preimage ((continuous_pow d).add continuous_const)).measurableSet
  change 0 < ∫⁻ u in U \ preU, ENNReal.ofReal ‖quadDiffDensity k m (z : ℕ+ → ℂ) c u‖
  rw [← lintegral_indicator hset_meas]
  refine lt_of_lt_of_le hpos_h (lintegral_mono fun u ↦ ?_)
  by_cases hu : u ∈ V
  · dsimp only [h]
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hV_sub hu)]
  · dsimp only [h]
    rw [Set.indicator_of_notMem hu]
    exact zero_le

/-- Positivity of the area norm $\|c\|_{B(0, R)} > 0$ for every nonzero $c \in \mathbb{C}^{k+m}$
when $\mathbf{z} \notin PC(F_{k,m})$ and all poles lie in $B(0, R - 1)$ with $R \ge 4$. -/
theorem quadDiffNormOn_pos_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {R : ℝ} (hR4 : 4 ≤ R) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    (hzR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole (z : ℕ+ → ℂ) r‖ < R - 1)
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    0 < quadDiffNormOn R k m (z : ℕ+ → ℂ) c := by
  let U := Metric.ball (0 : ℂ) R
  have hmeas : Measurable (fun t : ℂ ↦ ‖quadDiffDensity k m (z : ℕ+ → ℂ) c t‖) := by
    simp_rw [quadDiffDensity_def]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm
  rw [quadDiffNormOn_def,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hmeas.aestronglyMeasurable]
  have hlt_top := lintegral_quadDiffDensity_ball_lt_top hR4 k m (z : ℕ+ → ℂ) hzR c
  have hy1 : ‖(z : ℕ+ → ℂ) 1‖ < R - 1 := by
    have h0 := hzR ⟨0, Nat.add_pos_right k m.pos⟩
    rwa [quadPole_apply, show (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1
      from PNat.eq rfl] at h0
  have hpos_sub := lintegral_annulus_compl_pos d β hd hβd hβ1 k m hR4 hnpc hzR hy1 hc
  have hpos : 0 < ∫⁻ t in U, ENNReal.ofReal ‖quadDiffDensity k m (z : ℕ+ → ℂ) c t‖ :=
    lt_of_lt_of_le hpos_sub (lintegral_mono_set Set.sdiff_subset)
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hlt_top)

/-- Positivity of the area norm $\|c\|_U > 0$ for every nonzero $c \in \mathbb{C}^{k+m}$ when
$\mathbf{z} \notin PC(F_{k,m})$. -/
theorem quadDiffNorm_pos_of_ne_zero
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    0 < quadDiffNorm k m (z : ℕ+ → ℂ) c :=
  quadDiffNormOn_pos_of_notMem_postCriticalSet d β hd hβd hβ1 k m
    (quadDiffDiskRadius_ge_four k m _) hnpc (norm_quadPole_lt_radius k m _) hc

private lemma polarCoord_symm_eq_mul_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma lintegral_Ioo_period_shift {d : ℕ} (hd : 2 ≤ d)
    {H : ℝ → ℝ≥0∞} (hH_meas : Measurable H)
    (hH_per : ∀ θ : ℝ, H (θ + 2 * Real.pi) = H θ) :
    (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, H θ) =
      ∫⁻ θ in Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)), H θ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_d_pos : 0 < Real.pi / (d : ℝ) := div_pos hpi_pos hd_pos
  have h1 : -Real.pi < -Real.pi / (d : ℝ) := by
    rw [neg_div, neg_lt_neg_iff]
    exact div_lt_self hpi_pos (by linarith)
  have h2 : -Real.pi / (d : ℝ) < Real.pi := by
    rw [neg_div]
    linarith
  have h3 : Real.pi < 2 * Real.pi - Real.pi / (d : ℝ) := by
    have : Real.pi / (d : ℝ) < Real.pi := div_lt_self hpi_pos (by linarith)
    linarith
  have hae1 : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Set.Ioo (-Real.pi) (-Real.pi / (d : ℝ)) ∪ Set.Ioo (-Real.pi / (d : ℝ)) Real.pi := by
    have hunion : Set.Ioo (-Real.pi) (-Real.pi / (d : ℝ)) ∪
        Set.Ioo (-Real.pi / (d : ℝ)) Real.pi =
        Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / (d : ℝ)} := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
        · exact ⟨⟨hx1, hx2.trans h2⟩, ne_of_lt hx2⟩
        · exact ⟨⟨h1.trans hx1, hx2⟩, ne_of_gt hx1⟩
      · rintro ⟨⟨hx1, hx2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx1, hlt⟩
        · exact Or.inr ⟨hgt, hx2⟩
    rw [hunion]
    have hdiff :
        Set.Ioo (-Real.pi) Real.pi \ (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / (d : ℝ)}) ⊆
          {-Real.pi / (d : ℝ)} :=
      fun _ hy ↦ by_contra fun hne ↦ hy.2 ⟨hy.1, hne⟩
    exact (ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty],
       measure_mono_null hdiff (measure_singleton _)⟩).symm
  have hae2 :
      Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) =ᵐ[volume]
        Set.Ioo (-Real.pi / (d : ℝ)) Real.pi ∪
          Set.Ioo Real.pi (2 * Real.pi - Real.pi / (d : ℝ)) := by
    have hunion : Set.Ioo (-Real.pi / (d : ℝ)) Real.pi ∪
        Set.Ioo Real.pi (2 * Real.pi - Real.pi / (d : ℝ)) =
        Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) \ {Real.pi} := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
        · exact ⟨⟨hx1, hx2.trans h3⟩, ne_of_lt hx2⟩
        · exact ⟨⟨h2.trans hx1, hx2⟩, ne_of_gt hx1⟩
      · rintro ⟨⟨hx1, hx2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx1, hlt⟩
        · exact Or.inr ⟨hgt, hx2⟩
    rw [hunion]
    have hdiff :
        Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) \
            (Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) \ {Real.pi}) ⊆
          {Real.pi} :=
      fun _ hy ↦ by_contra fun hne ↦ hy.2 ⟨hy.1, hne⟩
    exact (ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty],
       measure_mono_null hdiff (measure_singleton _)⟩).symm
  have hshift :
      (∫⁻ θ in Set.Ioo (-Real.pi) (-Real.pi / (d : ℝ)), H θ) =
        ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi - Real.pi / (d : ℝ)), H θ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have hmp := (map_add_right_eq_self volume (2 * Real.pi)).symm
    conv_rhs =>
      rw [hmp, lintegral_map (hH_meas.indicator measurableSet_Ioo)
        (measurable_id'.add_const (2 * Real.pi))]
    congr 1
    ext θ
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) (-Real.pi / (d : ℝ))
    · have hθ' : θ + 2 * Real.pi ∈ Set.Ioo Real.pi (2 * Real.pi - Real.pi / (d : ℝ)) := by
        rw [Set.mem_Ioo] at hθ ⊢
        have hneg : -Real.pi / (d : ℝ) = -(Real.pi / (d : ℝ)) := neg_div _ _
        rw [hneg] at hθ
        exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ', hH_per]
    · have hθ' : θ + 2 * Real.pi ∉ Set.Ioo Real.pi (2 * Real.pi - Real.pi / (d : ℝ)) := by
        rw [Set.mem_Ioo] at hθ ⊢
        have hneg : -Real.pi / (d : ℝ) = -(Real.pi / (d : ℝ)) := neg_div _ _
        rw [hneg] at hθ
        intro h
        exact hθ ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']
  rw [setLIntegral_congr hae1, setLIntegral_congr hae2,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1' h2' ↦ by linarith [h1'.2, h2'.1]),
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1' h2' ↦ by linarith [h1'.2, h2'.1]),
    hshift, add_comm]

private lemma lintegral_Ioo_subdivide_rootOfUnity {d : ℕ} (hd : 2 ≤ d)
    {H : ℝ → ℝ≥0∞} (_hH_meas : Measurable H) :
    (∫⁻ θ in Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)), H θ) =
      ∑ j : Fin d,
        ENNReal.ofReal (d : ℝ)⁻¹ *
          ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
            H (φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hneg : -Real.pi / (d : ℝ) = -(Real.pi / (d : ℝ)) := by ring
  let leftPt : Fin d → ℝ := fun j ↦ -Real.pi / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)
  let rightPt : Fin d → ℝ := fun j ↦
    -Real.pi / (d : ℝ) + 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (d : ℝ)
  let seg : Fin d → Set ℝ := fun j ↦ Set.Ioo (leftPt j) (rightPt j)
  have hseg_meas : ∀ j : Fin d, MeasurableSet (seg j) := fun _ ↦ measurableSet_Ioo
  have hseg_disj : Pairwise (Disjoint on seg) := by
    intro j₁ j₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_Ioo] at hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hj : ((j₁ : ℕ) + 1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have hle : rightPt j₁ ≤ leftPt j₂ := by
        dsimp only [rightPt, leftPt]
        have : 2 * Real.pi * ((j₁ : ℕ) + 1 : ℝ) / (d : ℝ) ≤
            2 * Real.pi * (j₂ : ℝ) / (d : ℝ) := by gcongr
        linarith
      linarith [hx₁.2, hx₂.1]
    · have hj : ((j₂ : ℕ) + 1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have hle : rightPt j₂ ≤ leftPt j₁ := by
        dsimp only [rightPt, leftPt]
        have : 2 * Real.pi * ((j₂ : ℕ) + 1 : ℝ) / (d : ℝ) ≤
            2 * Real.pi * (j₁ : ℝ) / (d : ℝ) := by gcongr
        linarith
      linarith [hx₂.2, hx₁.1]
  have hae_union :
      Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) =ᵐ[volume]
        ⋃ j : Fin d, seg j := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub :
          Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) \
              (⋃ j : Fin d, seg j) ⊆ Set.range leftPt := by
        intro x hx
        rcases hx with ⟨hxI, hxU⟩
        rw [Set.mem_Ioo] at hxI
        rw [Set.mem_iUnion, not_exists] at hxU
        let u : ℝ := (x + Real.pi / (d : ℝ)) * (d : ℝ) / (2 * Real.pi)
        have hx1 : -(Real.pi / (d : ℝ)) < x := hneg ▸ hxI.1
        have hu0 : 0 < u := div_pos (mul_pos (by linarith) hd_pos) (by linarith)
        have hud : u < (d : ℝ) := by
          rw [div_lt_iff₀ (by linarith)]
          have : (x + Real.pi / (d : ℝ)) * (d : ℝ) < (2 * Real.pi) * (d : ℝ) := by
            nlinarith [hxI.2]
          linarith
        let n : ℕ := ⌊u⌋₊
        have hn_lt : n < d := by
          rw [← Nat.cast_lt (α := ℝ)]
          exact lt_of_le_of_lt (Nat.floor_le (le_of_lt hu0)) hud
        let j : Fin d := ⟨n, hn_lt⟩
        have hleft_le : leftPt j ≤ x := by
          have hn_le : (n : ℝ) ≤ u := Nat.floor_le (le_of_lt hu0)
          dsimp only [leftPt, j]
          have : 2 * Real.pi * (n : ℝ) / (d : ℝ) ≤ x + Real.pi / (d : ℝ) := by
            rw [div_le_iff₀ hd_pos]
            have : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * u := by gcongr
            have hu_eq : 2 * Real.pi * u = (x + Real.pi / (d : ℝ)) * (d : ℝ) := by
              dsimp only [u]; field_simp
            linarith
          rw [hneg]
          linarith
        have hx_lt_right : x < rightPt j := by
          have hlt_succ : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
          dsimp only [rightPt, j]
          have : x + Real.pi / (d : ℝ) < 2 * Real.pi * ((n : ℕ) + 1 : ℝ) / (d : ℝ) := by
            rw [lt_div_iff₀ hd_pos]
            have hu_eq : (x + Real.pi / (d : ℝ)) * (d : ℝ) = 2 * Real.pi * u := by
              dsimp only [u]; field_simp
            rw [hu_eq]
            gcongr
          rw [hneg]
          linarith
        have hnot_lt : ¬ leftPt j < x := fun hlt ↦ hxU j ⟨hlt, hx_lt_right⟩
        exact ⟨j, le_antisymm hleft_le (not_lt.mp hnot_lt)⟩
      exact measure_mono_null hsub ((Set.finite_range leftPt).measure_zero volume)
    · have hsub :
          (⋃ j : Fin d, seg j) \
              Set.Ioo (-Real.pi / (d : ℝ)) (2 * Real.pi - Real.pi / (d : ℝ)) = ∅ := by
        rw [Set.sdiff_eq_empty, Set.iUnion_subset_iff]
        intro j x hx
        rw [Set.mem_Ioo] at hx ⊢
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast j.2
        have hL : -Real.pi / (d : ℝ) ≤ leftPt j := by
          dsimp only [leftPt]
          have : 0 ≤ 2 * Real.pi * (j : ℝ) / (d : ℝ) := by positivity
          linarith
        have hR : rightPt j ≤ 2 * Real.pi - Real.pi / (d : ℝ) := by
          dsimp only [rightPt]
          have : 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (d : ℝ) ≤ 2 * Real.pi := by
            rw [div_le_iff₀ hd_pos]
            gcongr
          rw [hneg]
          linarith
        exact ⟨lt_of_le_of_lt hL hx.1, lt_of_lt_of_le hx.2 hR⟩
      rw [hsub, measure_empty]
  rw [setLIntegral_congr hae_union, lintegral_iUnion hseg_meas hseg_disj, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ψ : ℝ → ℝ := fun θ ↦ (d : ℝ) * (θ - 2 * Real.pi * (j : ℝ) / (d : ℝ))
  have hψ_deriv : ∀ θ ∈ seg j, HasDerivWithinAt ψ (d : ℝ) (seg j) θ := by
    intro θ _
    have hd1 : HasDerivAt ψ (d : ℝ) θ := by
      simpa [ψ] using ((hasDerivAt_id θ).sub_const _).const_mul (d : ℝ)
    exact hd1.hasDerivWithinAt
  have hψ_inj : InjOn ψ (seg j) := fun θ₁ _ θ₂ _ h ↦ by
    dsimp only [ψ] at h
    have := mul_left_cancel₀ hd0 h
    linarith
  have hψ_img : ψ '' seg j = Set.Ioo (-Real.pi) Real.pi := by
    ext φ
    simp only [Set.mem_image, seg, Set.mem_Ioo, ψ, leftPt, rightPt]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      constructor
      · have : -Real.pi / (d : ℝ) < θ - 2 * Real.pi * (j : ℝ) / (d : ℝ) := by linarith
        rw [div_lt_iff₀ hd_pos] at this
        linarith
      · have : θ - 2 * Real.pi * (j : ℝ) / (d : ℝ) <
            2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (d : ℝ) -
              Real.pi / (d : ℝ) - 2 * Real.pi * (j : ℝ) / (d : ℝ) := by
          rw [hneg] at h2
          linarith
        have hsimp :
            2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (d : ℝ) -
              Real.pi / (d : ℝ) - 2 * Real.pi * (j : ℝ) / (d : ℝ) = Real.pi / (d : ℝ) := by
          field_simp; ring
        rw [hsimp, lt_div_iff₀ hd_pos] at this
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ), ⟨?_, ?_⟩, ?_⟩
      · have : -Real.pi / (d : ℝ) < φ / (d : ℝ) := div_lt_div_of_pos_right h1 hd_pos
        linarith
      · have hsimp :
            -Real.pi / (d : ℝ) + 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (d : ℝ) =
              Real.pi / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ) := by
          field_simp; ring
        rw [hsimp]
        have : φ / (d : ℝ) < Real.pi / (d : ℝ) := div_lt_div_of_pos_right h2 hd_pos
        linarith
      · field_simp; ring
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (hseg_meas j) hψ_deriv hψ_inj
    (fun φ ↦ H (φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)))
  rw [hψ_img, abs_of_pos hd_pos, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hcov
  have hcomp_eq :
      (∫⁻ θ in seg j, H (ψ θ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ))) =
        ∫⁻ θ in seg j, H θ := by
    refine setLIntegral_congr_fun (hseg_meas j) fun θ _ ↦ ?_
    congr 1
    dsimp only [ψ]
    field_simp
    ring
  rw [hcomp_eq] at hcov
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hd_pos)),
    inv_mul_cancel₀ hd0, ENNReal.ofReal_one, one_mul]

private lemma lintegral_Ioi_pow_change {d : ℕ} (hd : 2 ≤ d)
    {G : ℝ → ℝ≥0∞} (_hG_meas : Measurable G) :
    (∫⁻ ρ in Set.Ioi (0 : ℝ), G ρ) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((d : ℝ) * r ^ (d - 1)) * G (r ^ d) := by
  have hd0 : d ≠ 0 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let powD : ℝ → ℝ := fun r ↦ r ^ d
  have hderiv :
      ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt powD ((d : ℝ) * r ^ (d - 1)) (Set.Ioi 0) r :=
    fun r _ ↦ (hasDerivAt_pow d r).hasDerivWithinAt
  have hinj : InjOn powD (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt hr₁) hd0))
    · rfl
    · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hgt (le_of_lt hr₂) hd0))
  have himg : powD '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext ρ
    simp only [Set.mem_image, Set.mem_Ioi, powD]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact pow_pos hr d
    · intro hρ
      refine ⟨ρ ^ ((1 : ℝ) / (d : ℝ)), Real.rpow_pos_of_pos hρ _, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ),
        one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj G
  rw [himg] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [Set.mem_Ioi] at hr
  have hnonneg : 0 ≤ (d : ℝ) * r ^ (d - 1) :=
    mul_nonneg (le_of_lt hd_pos) (pow_nonneg (le_of_lt hr) _)
  rw [abs_of_nonneg hnonneg]

private lemma lintegral_pushforward_step_le_preimage
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (R : ℝ) {x y : ↥(moduliSubspace β k m)}
    (hy : moduliMap d β hd hβd hβ1 k m x = y)
    (hx_ncrit : x ∉ criticalSet (moduliMap d β hd hβd hβ1 k m))
    (c : Fin (k + (m : ℕ)) → ℂ) :
    (∫⁻ t in Metric.ball (0 : ℂ) R,
      ENNReal.ofReal ‖quadDiffDensity k m (y : ℕ+ → ℂ)
        (quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) c) t‖) ≤
    ∫⁻ u in {u : ℂ | u ^ d + (y : ℕ+ → ℂ) 1 ∈ Metric.ball (0 : ℂ) R},
      ENNReal.ofReal ‖quadDiffDensity k m (x : ℕ+ → ℂ) c u‖ := by
  classical
  let U := Metric.ball (0 : ℂ) R
  let preU := {u : ℂ | u ^ d + (y : ℕ+ → ℂ) 1 ∈ U}
  let Pc := quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) c
  let f : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ‖quadDiffDensity k m (x : ℕ+ → ℂ) c u‖
  let g : ℂ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ‖quadDiffDensity k m (y : ℕ+ → ℂ) Pc t‖
  have hf_meas : Measurable f := by
    dsimp only [f]
    simp_rw [quadDiffDensity_def]
    exact ((Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm).ennreal_ofReal
  have hg_meas : Measurable g := by
    dsimp only [g]
    simp_rw [quadDiffDensity_def]
    exact ((Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm).ennreal_ofReal
  have hpreU_meas : MeasurableSet preU :=
    (Metric.isOpen_ball.preimage ((continuous_pow d).add continuous_const)).measurableSet
  have hpolar_symm_meas : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have hcont : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have hfun : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun q ↦ (q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [hfun]
      fun_prop
    exact hcont.measurable
  have hlhs_polar :
      (∫⁻ t in U, g t) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((d : ℝ) * r ^ (2 * d - 1)) *
              (if (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∈ U then
                g ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ))
              else 0) := by
    have hU_meas : MeasurableSet U := measurableSet_ball
    rw [← lintegral_indicator hU_meas]
    have htrans :
        (∫⁻ t, U.indicator g t) =
          ∫⁻ v, U.indicator g ((y : ℕ+ → ℂ) 1 + v) := by
      have hmp := (map_add_left_eq_self volume ((y : ℕ+ → ℂ) 1)).symm
      conv_lhs =>
        rw [hmp, lintegral_map (hg_meas.indicator hU_meas)
          (measurable_id'.const_add ((y : ℕ+ → ℂ) 1))]
    rw [htrans, ← Complex.lintegral_comp_polarCoord_symm]
    have hprod_meas :
        Measurable fun q : ℝ × ℝ ↦
          ENNReal.ofReal q.1 * U.indicator g ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm q) :=
      (measurable_fst.ennreal_ofReal).mul
        ((hg_meas.indicator hU_meas).comp (hpolar_symm_meas.const_add ((y : ℕ+ → ℂ) 1)))
    simp_rw [smul_eq_mul]
    rw [polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod _ hprod_meas.aemeasurable]
    let innerG : ℝ → ℝ≥0∞ := fun ρ ↦
      ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * U.indicator g ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (ρ, φ))
    have hinnerG_meas : Measurable innerG := by
      dsimp only [innerG]
      exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦
          ENNReal.ofReal q.1 * U.indicator g ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm q))
        ((measurable_fst.ennreal_ofReal).mul
          ((hg_meas.indicator hU_meas).comp (hpolar_symm_meas.const_add ((y : ℕ+ → ℂ) 1))))
    change (∫⁻ ρ in Set.Ioi (0 : ℝ), innerG ρ) = _
    rw [lintegral_Ioi_pow_change hd hinnerG_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Set.mem_Ioi] at hr
    dsimp only [innerG]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    have hmul_pow :
        ENNReal.ofReal ((d : ℝ) * r ^ (d - 1)) * ENNReal.ofReal (r ^ d) =
          ENNReal.ofReal ((d : ℝ) * r ^ (2 * d - 1)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (le_of_lt hr) _))]
      congr 1
      calc (d : ℝ) * r ^ (d - 1) * r ^ d
          = (d : ℝ) * (r ^ (d - 1) * r ^ d) := by ring
        _ = (d : ℝ) * r ^ (d - 1 + d) := by rw [← pow_add]
        _ = (d : ℝ) * r ^ (2 * d - 1) := by congr 2; omega
    by_cases hmem : (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∈ U
    · simp only [Set.indicator_of_mem hmem, hmem, ↓reduceIte, ← mul_assoc, hmul_pow]
    · simp only [Set.indicator_of_notMem hmem, hmem, ↓reduceIte, mul_zero]
  have hrhs_polar :
      (∫⁻ u in preU, f u) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
            ∑ j : Fin d,
              ENNReal.ofReal (r / (d : ℝ)) *
                (if Complex.polarCoord.symm
                    (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) ∈ preU then
                  f (Complex.polarCoord.symm
                    (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)))
                else 0) := by
    rw [← lintegral_indicator hpreU_meas, ← Complex.lintegral_comp_polarCoord_symm]
    have hprod_meas :
        Measurable fun q : ℝ × ℝ ↦
          ENNReal.ofReal q.1 * preU.indicator f (Complex.polarCoord.symm q) :=
      (measurable_fst.ennreal_ofReal).mul
        ((hf_meas.indicator hpreU_meas).comp hpolar_symm_meas)
    simp_rw [smul_eq_mul]
    rw [polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod _ hprod_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Set.mem_Ioi] at hr
    dsimp only
    let H : ℝ → ℝ≥0∞ := fun θ ↦ preU.indicator f (Complex.polarCoord.symm (r, θ))
    have hH_meas : Measurable H :=
      (hf_meas.indicator hpreU_meas).comp
        (hpolar_symm_meas.comp (measurable_const.prodMk measurable_id'))
    have hH_per : ∀ θ : ℝ, H (θ + 2 * Real.pi) = H θ := by
      intro θ
      dsimp only [H]
      have hsymm :
          Complex.polarCoord.symm (r, θ + 2 * Real.pi) = Complex.polarCoord.symm (r, θ) := by
        simp [Complex.polarCoord_symm_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hsymm]
    have harg_meas : ∀ j : Fin d,
        Measurable fun φ : ℝ ↦
          Complex.polarCoord.symm (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) :=
      fun j ↦ hpolar_symm_meas.comp
        (measurable_const.prodMk ((measurable_id'.div_const _).add_const _))
    have hrhs_term_meas : ∀ j : Fin d,
        Measurable fun φ : ℝ ↦
          ENNReal.ofReal (r / (d : ℝ)) *
            (if Complex.polarCoord.symm
                (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) ∈ preU then
              f (Complex.polarCoord.symm
                (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)))
            else 0) := fun j ↦
      measurable_const.mul
        (Measurable.ite (harg_meas j hpreU_meas) (hf_meas.comp (harg_meas j)) measurable_const)
    conv_rhs =>
      rw [lintegral_finsetSum Finset.univ fun j _ ↦ hrhs_term_meas j]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_period_shift hd hH_meas hH_per,
      lintegral_Ioo_subdivide_rootOfUnity hd hH_meas, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hr), ← div_eq_mul_inv,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    dsimp only [H]
    by_cases hmem : Complex.polarCoord.symm
        (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) ∈ preU
    · rw [Set.indicator_of_mem hmem]; simp only [hmem, ↓reduceIte]
    · rw [Set.indicator_of_notMem hmem]; simp only [hmem, ↓reduceIte, mul_zero]
  rw [hlhs_polar, hrhs_polar]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun r hr ↦ ?_)
  rw [Set.mem_Ioi] at hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hξ_norm : ‖ξ‖ = 1 := by
    dsimp only [ξ]
    rw [show 2 * Real.pi * Complex.I / (d : ℂ) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hae_phi :
      ∀ᵐ φ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∉
          Finset.image (quadPole (k := k) (m := m) (y : ℕ+ → ℂ)) Finset.univ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    let bad : Set ℝ :=
      {φ ∈ Set.Ioo (-Real.pi) Real.pi |
        (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∈
          Finset.image (quadPole (k := k) (m := m) (y : ℕ+ → ℂ)) Finset.univ}
    have hbad_fin : bad.Finite := by
      refine Set.Finite.of_finite_image (f := fun φ ↦
        (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ)) ?_ ?_
      · exact (Finset.finite_toSet _).subset fun _ hφ ↦ by
          rcases hφ with ⟨φ, hφ_mem, rfl⟩
          exact hφ_mem.2
      · intro φ₁ hφ₁ φ₂ hφ₂ heq
        have hsymm : Complex.polarCoord.symm (r ^ d, φ₁) = Complex.polarCoord.symm (r ^ d, φ₂) :=
          add_left_cancel heq
        have hrd_pos : 0 < r ^ d := pow_pos hr d
        have ht1 : (r ^ d, φ₁) ∈ Complex.polarCoord.target := by
          rw [Complex.polarCoord_target]
          exact ⟨hrd_pos, hφ₁.1⟩
        have ht2 : (r ^ d, φ₂) ∈ Complex.polarCoord.target := by
          rw [Complex.polarCoord_target]
          exact ⟨hrd_pos, hφ₂.1⟩
        have hp_eq := (Complex.polarCoord.right_inv ht1).symm.trans
          ((congrArg Complex.polarCoord hsymm).trans (Complex.polarCoord.right_inv ht2))
        exact (Prod.mk.inj hp_eq).2
    have hnull : volume bad = 0 := hbad_fin.measure_zero volume
    refine measure_mono_null (fun φ hφ ↦ ?_) hnull
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp, not_not] at hφ
    exact hφ
  refine lintegral_mono_ae (hae_phi.mono fun φ hnot_pole ↦ ?_)
  let w : ℂ := Complex.polarCoord.symm (r, φ / (d : ℝ))
  have hw_norm : ‖w‖ = r := by
    dsimp only [w]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hw_pow : w ^ d = Complex.polarCoord.symm (r ^ d, φ) := by
    dsimp only [w]
    rw [polarCoord_symm_eq_mul_exp, polarCoord_symm_eq_mul_exp, mul_pow, ← Complex.ofReal_pow,
      ← Complex.exp_nat_mul]
    congr 2
    have hd_c0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show d ≠ 0 by omega)
    push_cast
    field_simp
  have hsector_eq : ∀ j : Fin d,
      Complex.polarCoord.symm (r, φ / (d : ℝ) + 2 * Real.pi * (j : ℝ) / (d : ℝ)) =
        ξ ^ (j : ℕ) * w := by
    intro j
    dsimp only [w, ξ]
    rw [polarCoord_symm_eq_mul_exp, polarCoord_symm_eq_mul_exp, ← Complex.exp_nat_mul,
      mul_left_comm _ (r : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hξd : ξ ^ d = 1 := by
    dsimp only [ξ]
    have hd_c0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show d ≠ 0 by omega)
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_c0,
      show (2 * Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I]
    simp
  have hpre_iff : ∀ j : Fin d,
      (ξ ^ (j : ℕ) * w ∈ preU) ↔
        ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∈ U) := by
    intro j
    dsimp only [preU]
    rw [Set.mem_ofPred_eq, mul_pow, ← pow_mul, mul_comm (j : ℕ) d, pow_mul,
      hξd, one_pow, one_mul, hw_pow, add_comm]
  simp_rw [hsector_eq, hpre_iff]
  by_cases htU : (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ∈ U
  · simp only [htU, ↓reduceIte]
    have ht_poles : ∀ s : Fin (k + (m : ℕ)),
        (y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ) ≠ quadPole (y : ℕ+ → ℂ) s := by
      intro s heq
      apply hnot_pole
      rw [Finset.mem_image]
      exact ⟨s, Finset.mem_univ s, heq.symm⟩
    have hw_sub : w ^ d =
        ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ)) - (y : ℕ+ → ℂ) 1 := by
      rw [hw_pow, add_sub_cancel_left]
    have hpush := quadDiffDensity_pushforward_step d β hd hβd hβ1 k m hy hx_ncrit c ht_poles hw_sub
    have hnorm_le :
        (d : ℝ) * r ^ (2 * d - 1) *
            ‖quadDiffDensity k m (y : ℕ+ → ℂ) Pc
              ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ))‖ ≤
          ∑ j : Fin d,
            (r / (d : ℝ)) *
              ‖quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w)‖ := by
      rw [← hpush]
      have htri :
          ‖∑ j : Fin d,
              quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w) /
                ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2‖ ≤
            ∑ j : Fin d,
              ‖quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w) /
                ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2‖ :=
        norm_sum_le _ _
      calc (d : ℝ) * r ^ (2 * d - 1) *
              ‖∑ j : Fin d,
                  quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w) /
                    ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2‖
          ≤ (d : ℝ) * r ^ (2 * d - 1) *
              ∑ j : Fin d,
                ‖quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w) /
                  ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2‖ := by gcongr
        _ = ∑ j : Fin d,
              (r / (d : ℝ)) *
                ‖quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, norm_mul,
              norm_pow, hξ_norm, one_pow, one_mul, hw_norm]
            have hr0 : r ≠ 0 := ne_of_gt hr
            have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
            have hexp : (r ^ (d - 1)) ^ 2 * r = r ^ (2 * d - 1) := by
              rw [← pow_mul, ← pow_succ]
              congr 1; omega
            field_simp
            rw [← hexp]
            ring
    calc ENNReal.ofReal ((d : ℝ) * r ^ (2 * d - 1)) *
            g ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ))
        = ENNReal.ofReal ((d : ℝ) * r ^ (2 * d - 1) *
            ‖quadDiffDensity k m (y : ℕ+ → ℂ) Pc
              ((y : ℕ+ → ℂ) 1 + Complex.polarCoord.symm (r ^ d, φ))‖) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (le_of_lt hr) _))]
      _ ≤ ENNReal.ofReal (∑ j : Fin d,
            (r / (d : ℝ)) * ‖quadDiffDensity k m (x : ℕ+ → ℂ) c (ξ ^ (j : ℕ) * w)‖) :=
          ENNReal.ofReal_le_ofReal hnorm_le
      _ = ∑ j : Fin d, ENNReal.ofReal (r / (d : ℝ)) * f (ξ ^ (j : ℕ) * w) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
            mul_nonneg (div_nonneg (le_of_lt hr) (le_of_lt hd_pos)) (norm_nonneg _))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ENNReal.ofReal_mul (div_nonneg (le_of_lt hr) (le_of_lt hd_pos))]
  · simp only [htU, ↓reduceIte, mul_zero, Finset.sum_const_zero, le_rfl]

/-- Strict area-norm contraction $\|P_{*, \mathbf{x}} c\|_{B(0, R)} < \|c\|_{B(0, R)}$ along
a step $\mathbf{y} = F_{k,m}(\mathbf{x})$ with $\mathbf{x} \notin PC(F_{k,m})$,
$\mathbf{x} \notin C(F_{k,m})$, $R \ge 4$, poles of $\mathbf{x}$ in $B(0, R - 1)$, and
$\|y_1\| < R - 1$. -/
theorem quadDiffNormOn_pushforward_step_lt
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {R : ℝ} (hR4 : 4 ≤ R) {x y : ↥(moduliSubspace β k m)}
    (hy : moduliMap d β hd hβd hβ1 k m x = y)
    (hx_npc : x ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    (hx_ncrit : x ∉ criticalSet (moduliMap d β hd hβd hβ1 k m))
    (hxR : ∀ r : Fin (k + (m : ℕ)), ‖quadPole (x : ℕ+ → ℂ) r‖ < R - 1)
    (hy1 : ‖(y : ℕ+ → ℂ) 1‖ < R - 1)
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    quadDiffNormOn R k m (y : ℕ+ → ℂ) (quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) c) <
      quadDiffNormOn R k m (x : ℕ+ → ℂ) c := by
  let U := Metric.ball (0 : ℂ) R
  let preU := {u : ℂ | u ^ d + (y : ℕ+ → ℂ) 1 ∈ U}
  let Pc := quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) c
  let f : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ‖quadDiffDensity k m (x : ℕ+ → ℂ) c u‖
  let g : ℂ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ‖quadDiffDensity k m (y : ℕ+ → ℂ) Pc t‖
  have hmeas_f : Measurable (fun u : ℂ ↦ ‖quadDiffDensity k m (x : ℕ+ → ℂ) c u‖) := by
    simp_rw [quadDiffDensity_def]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm
  have hmeas_g : Measurable (fun t : ℂ ↦ ‖quadDiffDensity k m (y : ℕ+ → ℂ) Pc t‖) := by
    simp_rw [quadDiffDensity_def]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.div (measurable_id.sub measurable_const)).norm
  rw [quadDiffNormOn_def, quadDiffNormOn_def,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hmeas_g.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hmeas_f.aestronglyMeasurable]
  have hpreU_meas : MeasurableSet preU :=
    (Metric.isOpen_ball.preimage ((continuous_pow d).add continuous_const)).measurableSet
  have hpreU_sub : preU ⊆ U := fun _ hu ↦ preimage_ball_subset_ball hd hR4 hy1 hu
  have hsplit : (∫⁻ u in U, f u) = (∫⁻ u in preU, f u) + ∫⁻ u in U \ preU, f u := by
    have h1 := lintegral_add_compl (μ := volume.restrict U) f hpreU_meas
    rw [Measure.restrict_restrict hpreU_meas, Set.inter_eq_left.mpr hpreU_sub,
      Measure.restrict_restrict hpreU_meas.compl, Set.inter_comm, ← Set.sdiff_eq] at h1
    exact h1.symm
  have hlt_top : (∫⁻ u in U, f u) < ⊤ :=
    lintegral_quadDiffDensity_ball_lt_top hR4 k m (x : ℕ+ → ℂ) hxR c
  have hpos_compl : 0 < ∫⁻ u in U \ preU, f u :=
    lintegral_annulus_compl_pos d β hd hβd hβ1 k m hR4 hx_npc hxR hy1 hc
  have hle_pre : (∫⁻ t in U, g t) ≤ ∫⁻ u in preU, f u :=
    lintegral_pushforward_step_le_preimage d β hd hβd hβ1 k m R hy hx_ncrit c
  have hlt_pre : (∫⁻ u in preU, f u) < ∫⁻ u in U, f u := by
    rw [hsplit]
    have hpre_ne_top : (∫⁻ u in preU, f u) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (lintegral_mono_set hpreU_sub) hlt_top)
    exact ENNReal.lt_add_right hpre_ne_top (ne_of_gt hpos_compl)
  exact ENNReal.toReal_strict_mono (ne_of_lt hlt_top) (lt_of_le_of_lt hle_pre hlt_pre)

/-- Strict area-norm contraction $\|P_* c\|_U < \|c\|_U$ for every nonzero
$c \in \mathbb{C}^{k+m}$ at a fixed point
$\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$. -/
theorem quadDiffNorm_pushforward_lt
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    {c : Fin (k + (m : ℕ)) → ℂ} (hc : c ≠ 0) :
    quadDiffNorm k m (z : ℕ+ → ℂ) (quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ) c) <
      quadDiffNorm k m (z : ℕ+ → ℂ) c := by
  have hz_ncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m) :=
    fun hcrit ↦ hnpc (criticalValueSet_subset_postCriticalSet _
      (mem_criticalValueSet_iff.mpr ⟨z, hcrit, hz.eq⟩))
  have hz1 : ‖(z : ℕ+ → ℂ) 1‖ < quadDiffDiskRadius k m (z : ℕ+ → ℂ) - 1 := by
    have h0 := norm_quadPole_lt_radius k m (z : ℕ+ → ℂ) ⟨0, Nat.add_pos_right k m.pos⟩
    rwa [quadPole_apply, show (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1
      from PNat.eq rfl] at h0
  exact quadDiffNormOn_pushforward_step_lt d β hd hβd hβ1 k m
    (quadDiffDiskRadius_ge_four k m _) hz.eq hnpc hz_ncrit (norm_quadPole_lt_radius k m _) hz1 hc

/-- Every eigenvalue $\nu \in \mathbb{C}$ of $P_*$ at a fixed point
$\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$ satisfies $\|\nu\| < 1$. -/
theorem norm_lt_one_of_hasEigenvalue_quadDiffPushforwardLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {ν : ℂ}
    (hν : Module.End.HasEigenvalue (quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ)) ν) :
    ‖ν‖ < 1 := by
  rcases hν.exists_hasEigenvector with ⟨c, hc_mem, hc0⟩
  rw [Module.End.mem_eigenspace_iff] at hc_mem
  have hpos : 0 < quadDiffNorm k m (z : ℕ+ → ℂ) c :=
    quadDiffNorm_pos_of_ne_zero d β hd hβd hβ1 k m hnpc hc0
  have hlt := quadDiffNorm_pushforward_lt d β hd hβd hβ1 k m hz hnpc hc0
  rw [hc_mem, quadDiffNorm_smul] at hlt
  nlinarith

/-- Every eigenvalue $\nu \in \mathbb{C}$ of $L_*$ at a fixed point
$\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$ satisfies $\|\nu\| < 1$. -/
theorem norm_lt_one_of_hasEigenvalue_moduliDualInvLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {ν : ℂ}
    (hν : Module.End.HasEigenvalue (moduliDualInvLinear d β hd hβd k m z) ν) :
    ‖ν‖ < 1 :=
  norm_lt_one_of_hasEigenvalue_quadDiffPushforwardLinear d β hd hβd hβ1 k m hz hnpc
    (hasEigenvalue_quadDiffPushforwardLinear_of_hasEigenvalue_moduliDualInvLinear
      d β hd hβd k m z hν)

/-- Every eigenvalue $\mu \in \mathbb{C}$ of the linearized derivative $D_{\mathbf{z}} F_{k,m}$
at a fixed point $\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$ satisfies
$1 < \|\mu\|$. -/
theorem one_lt_norm_of_hasEigenvalue_moduliDerivLinear_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k m z) μ) :
    1 < ‖μ‖ := by
  obtain ⟨hμ0, hinv⟩ :=
    (hasEigenvalue_moduliDerivLinear_iff_hasEigenvalue_moduliDualInvLinear
      d β hd hβd hβ1 k m hz hnpc μ).mp hμ
  have hlt := norm_lt_one_of_hasEigenvalue_moduliDualInvLinear d β hd hβd hβ1 k m hz hnpc hinv
  rw [norm_inv] at hlt
  exact (inv_lt_one₀ (norm_pos_iff.mpr hμ0)).mp hlt

/-- Proposition 4.9: if $\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$ is a fixed point
of $F_{k,m}$ and $\mu \in \mathbb{C}$ is an eigenvalue of $D_{\mathbf{z}} F_{k,m}$, then
$1 < \|\mu\|$. -/
theorem one_lt_norm_of_hasFixedPtEigenvalue_moduliMap_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {μ : ℂ}
    (hμ : HasFixedPtEigenvalue (moduliMap d β hd hβd hβ1 k m) z μ) :
    1 < ‖μ‖ := by
  rw [hasFixedPtEigenvalue_iff, ← moduliDerivLinear_def] at hμ
  exact one_lt_norm_of_hasEigenvalue_moduliDerivLinear_of_notMem_postCriticalSet
    d β hd hβd hβ1 k m hμ.1 hnpc hμ.2

/-- Fixed-point case of Theorem 1 for $G_{k,m}$: if
$\mathbf{x} \in \mathbb{C}^{k+m-1} \setminus PC(G_{k,m})$ is a fixed point of $G_{k,m}$ and
$\mu \in \mathbb{C}$ is an eigenvalue of $D_{\mathbf{x}} G_{k,m}$, then $1 < \|\mu\|$. -/
theorem one_lt_norm_of_hasFixedPtEigenvalue_kochMapG_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {x : Fin (k + (m : ℕ) - 1) → ℂ}
    (hx_npc : x ∉ postCriticalSet (kochMapG d β k m)) {μ : ℂ}
    (hμ : HasFixedPtEigenvalue (kochMapG d β k m) x μ) :
    1 < ‖μ‖ := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  have hΦ_npc : Φ x ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m) := by
    rw [← image_kochConjEquiv_postCriticalSet d β hd hβd hβ1 k m]
    rintro ⟨y, hy, hyx⟩
    exact hx_npc ((Φ.injective hyx) ▸ hy)
  have hΦ_μ : HasFixedPtEigenvalue (moduliMap d β hd hβd hβ1 k m) (Φ x) μ :=
    (hasFixedPtEigenvalue_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m x μ).mpr hμ
  exact one_lt_norm_of_hasFixedPtEigenvalue_moduliMap_of_notMem_postCriticalSet
    d β hd hβd hβ1 k m hΦ_npc hΦ_μ

end AreaContraction

end Papers.arxiv_2110_09340

end
