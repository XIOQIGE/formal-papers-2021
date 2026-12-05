module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.Basic
public import Mathlib.Analysis.Convex.Uniform

import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Uniform-Convex Projection, Convex Majorant Sets, and Complex Hölder Equality

Provides nearest-point projection in uniformly convex Banach spaces, Fourier coefficient
continuity on $L^p(\mathrm{AddCircle}\,T)$, existence and uniqueness of minimal Fourier
majorants (`1 < p < \infty`), and strict/uniform-convexity characterizations of equality in
complex Hölder's inequality in $L^p$.

## Main declarations

* `existsUnique_minimal_norm_of_isClosed_of_convex`: nearest-to-origin point in a nonempty closed
  convex subset of a complete uniformly convex Banach space.
* `norm_fourierCoeff_sub_le_norm`, `continuous_fourierCoeff_lp`: $1$-Lipschitz continuity of
  Fourier coefficients on $L^p(\mathrm{AddCircle}\,T)$ ($1 \le p$).
* `isClosed_isFourierMajorant_lp`, `convex_isFourierMajorant_lp`, `existsUnique_minimalMajorant`:
  closedness, convexity, and unique minimal Fourier majorants (`1 < p < \infty`).
* `tendsto_sub_of_norm_le_of_tendsto_midpoint`, `eq_const_smul_LpPowDual_of_integral_eq`:
  strong convergence from midpoint saturation in uniformly convex spaces and equality in
  complex Hölder's inequality in $L^p$.

## Source correspondence

* Section 1 (L392–410)
* Section 2 (L1291–1314)
* Section 5 (L3597–3631)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

/-! ### 1. Nearest-Point Projection and Midpoint Convergence in Uniformly Convex Spaces -/

section UniformConvexProjection

/-- Every nonempty closed convex subset `S` of a complete uniformly convex normed space has a
unique element of minimal norm (L403–410; ,
L1292–1312). -/
theorem existsUnique_minimal_norm_of_isClosed_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    ∃! x ∈ S, ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
  let d : ℝ := sInf ((‖·‖) '' S)
  have hd_bdd : BddBelow ((‖·‖) '' S) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
  have hd_nonneg : 0 ≤ d := le_csInf (hS_ne.image _) (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y)
  have hd_le : ∀ y ∈ S, d ≤ ‖y‖ := fun y hy ↦ csInf_le hd_bdd ⟨y, hy, rfl⟩
  have huniq : ∀ x₁ ∈ S, (∀ y ∈ S, ‖x₁‖ ≤ ‖y‖) → ∀ x₂ ∈ S, (∀ y ∈ S, ‖x₂‖ ≤ ‖y‖) → x₁ = x₂ := by
    intro x₁ hx₁ hmin₁ x₂ hx₂ hmin₂
    by_contra hne
    have hnorm_eq : ‖x₁‖ = ‖x₂‖ := le_antisymm (hmin₁ x₂ hx₂) (hmin₂ x₁ hx₁)
    have hpos_dist : 0 < ‖x₁ - x₂‖ := norm_sub_pos_iff.mpr hne
    obtain ⟨δ, hδ, hconv⟩ :=
      exists_forall_closed_ball_dist_add_le_two_mul_sub E hpos_dist ‖x₁‖
    have hadd_le := hconv le_rfl hnorm_eq.symm.le le_rfl
    have hmid_mem : ((2⁻¹ : ℝ) • (x₁ + x₂)) ∈ S := by
      simpa only [smul_add] using
        hS_conv hx₁ hx₂ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity) (by norm_num)
    have hmid_le : ‖(2⁻¹ : ℝ) • (x₁ + x₂)‖ < ‖x₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    exact not_lt_of_ge (hmin₁ _ hmid_mem) hmid_le
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hzero_mem : (0 : E) ∈ S := by
      rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, ⟨x, hx, rfl⟩, hrx⟩ :=
        exists_lt_of_csInf_lt (hS_ne.image _) (by linarith : d < ε)
      exact ⟨x, hx, by simpa [dist_zero_left] using hrx⟩
    exact ⟨0, ⟨hzero_mem, fun y _ ↦ by rw [norm_zero]; exact norm_nonneg y⟩,
      fun y hy ↦ (huniq y hy.1 hy.2 0 hzero_mem (fun z _ ↦ by simp))⟩
  · have hex_seq : ∀ n : ℕ, ∃ x ∈ S, ‖x‖ < d + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨r, ⟨x, hx, rfl⟩, hrx⟩ :=
        exists_lt_of_csInf_lt (hS_ne.image _)
          (lt_add_of_pos_right d (by positivity) : d < d + 1 / ((n : ℝ) + 1))
      exact ⟨x, hx, hrx⟩
    choose x hxS hxn using hex_seq
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ :=
        exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε (by positivity : 0 < d + 1))
      let t : ℝ := min (1 / 2) (d * δ / 3)
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      by_contra! hdist
      have hdist' : ε ≤ ‖x m - x n‖ := by simpa [dist_eq_norm] using hdist
      have hm_lt : ‖x m‖ < d + t := by
        have h1 : 1 / ((m : ℝ) + 1) < t := by
          have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
          exact hm1.trans_lt hN
        linarith [hxn m]
      have hn_lt : ‖x n‖ < d + t := by
        have h1 : 1 / ((n : ℝ) + 1) < t := by
          have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          exact hn1.trans_lt hN
        linarith [hxn n]
      let R : ℝ := max ‖x m‖ ‖x n‖
      have hR_pos : 0 < R := lt_of_lt_of_le hd_pos ((hd_le (x m) (hxS m)).trans (le_max_left _ _))
      have hR_lt : R < d + t := max_lt hm_lt hn_lt
      have hR_lt1 : R < d + 1 := hR_lt.trans (by linarith [min_le_left (1 / 2 : ℝ) (d * δ / 3)])
      have hxm_ball : ‖R⁻¹ • x m‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos,
          mul_one]
        exact le_max_left _ _
      have hxn_ball : ‖R⁻¹ • x n‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos,
          mul_one]
        exact le_max_right _ _
      have hdiff_ge : ε / (d + 1) ≤ ‖R⁻¹ • x m - R⁻¹ • x n‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div]
        exact le_trans (div_le_div_of_nonneg_left hε.le hR_pos hR_lt1.le)
          (div_le_div_of_nonneg_right hdist' hR_pos.le)
      have hsum_le : ‖R⁻¹ • x m + R⁻¹ • x n‖ ≤ 2 - δ := huc hxm_ball hxn_ball hdiff_ge
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        inv_mul_le_iff₀ hR_pos] at hsum_le
      have hmid_mem : ((2⁻¹ : ℝ) • (x m + x n)) ∈ S := by
        simpa only [smul_add] using
          hS_conv (hxS m) (hxS n) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity) (by norm_num)
      have h2d_le : 2 * d ≤ ‖x m + x n‖ := by
        have h := hd_le _ hmid_mem
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
        linarith
      have hneg_ge : 0 ≤ 2 - δ :=
        (norm_nonneg (R⁻¹ • x m + R⁻¹ • x n)).trans (huc hxm_ball hxn_ball hdiff_ge)
      have hbound : (2 - δ) * R < 2 * d := by
        calc
          (2 - δ) * R ≤ (2 - δ) * (d + t) := mul_le_mul_of_nonneg_left hR_lt.le hneg_ge
          _ = 2 * d + (2 - δ) * t - d * δ := by ring
          _ ≤ 2 * d + 2 * t - d * δ := by
            have : (2 - δ) * t ≤ 2 * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
            linarith
          _ < 2 * d := by
            have ht2 : t ≤ d * δ / 3 := min_le_right _ _
            linarith
      linarith
    obtain ⟨x₀, hx₀_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx₀_mem : x₀ ∈ S := hS_closed.mem_of_tendsto hx₀_lim (Eventually.of_forall hxS)
    have hx₀_norm : ‖x₀‖ = d := by
      have h1 : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) := hx₀_lim.norm
      have h2 : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have h_le : ‖x₀‖ ≤ d := le_of_tendsto_of_tendsto' h1 h2 (fun n ↦ (hxn n).le)
      exact le_antisymm h_le (hd_le x₀ hx₀_mem)
    exact ⟨x₀, ⟨hx₀_mem, fun y hy ↦ by rw [hx₀_norm]; exact hd_le y hy⟩,
      fun y hy ↦ huniq y hy.1 hy.2 x₀ hx₀_mem (fun z hz ↦ by rw [hx₀_norm]; exact hd_le z hz)⟩

/-- In a uniformly convex normed space, if `‖x n‖ ≤ R`, `‖y‖ = R`, and `‖x n + y‖ → 2 * R`,
then `x n → y`. -/
theorem tendsto_of_norm_le_of_tendsto_norm_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) {x : ℕ → E} {y : E}
    (hx : ∀ n, ‖x n‖ ≤ R) (hy : ‖y‖ = R) (hsum : Tendsto (fun n ↦ ‖x n + y‖) atTop (𝓝 (2 * R))) :
    Tendsto x atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε hR)
  have hev : ∀ᶠ n in atTop, (2 - δ) * R < ‖x n + y‖ :=
    hsum.eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  by_contra! hge
  have hx_ball : ‖R⁻¹ • x n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
    exact hx n
  have hy_ball : ‖R⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy, inv_mul_cancel₀ hR.ne']
  have hdiff : ε / R ≤ ‖R⁻¹ • x n - R⁻¹ • y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hge hR.le
  have hle := huc hx_ball hy_ball hdiff
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    inv_mul_le_iff₀ hR] at hle
  linarith [hN n hn]

end UniformConvexProjection

/-! ### 2. Fourier Coefficient Continuity and Minimal Majorant Uniqueness -/

section MajorantConvexity

variable {T : ℝ} [Fact (0 < T)]

/-- Fourier coefficient maps are $1$-Lipschitz on $L^p(\mathrm{AddCircle}\,T)$ for `1 ≤ p`. -/
theorem norm_fourierCoeff_sub_le_norm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    ‖fourierCoeff (⇑f) n - fourierCoeff (⇑g) n‖ ≤ ‖f - g‖ := by
  have heq : fourierCoeff (⇑f) n - fourierCoeff (⇑g) n =
      ∫ x, fourier (-n) x • (f x - g x) ∂AddCircle.haarAddCircle := by
    have hf1 : Integrable (fun x ↦ fourier (-n) x • f x) AddCircle.haarAddCircle :=
      ((Lp.memLp f).integrable hp.out).fourier_smul (-n)
    have hg1 : Integrable (fun x ↦ fourier (-n) x • g x) AddCircle.haarAddCircle :=
      ((Lp.memLp g).integrable hp.out).fourier_smul (-n)
    simp only [fourierCoeff, smul_sub]
    rw [integral_sub hf1 hg1]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm : (fun x ↦ ‖fourier (-n) x • (f x - g x)‖) = fun x ↦ ‖f x - g x‖ := by
    ext x
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  rw [hnorm]
  have hae : (fun x ↦ ‖f x - g x‖) =ᵐ[AddCircle.haarAddCircle] fun x ↦ ‖(f - g) x‖ := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
  rw [integral_congr_ae hae]
  have hle := Lp.integral_norm_le_mul_norm (f - g)
  simpa only [measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using hle

/-- Each Fourier coefficient map `f ↦ fourierCoeff f n` is continuous on `Lp ℂ p haarAddCircle`
for `1 ≤ p`. -/
theorem continuous_fourierCoeff_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℤ) :
    Continuous (fun f : Lp ℂ p (AddCircle.haarAddCircle (T := T)) ↦ fourierCoeff (⇑f) n) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {g} hg ↦ ?_⟩
  rw [dist_eq_norm] at hg ⊢
  exact (norm_fourierCoeff_sub_le_norm g f n).trans_lt hg

/-- Closedness of `{E : Lp ℂ p haarAddCircle | IsFourierMajorant f E}` for `1 ≤ p`. -/
theorem isClosed_isFourierMajorant_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (f : AddCircle T → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) :
    IsClosed {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | AddCircle.IsFourierMajorant f E} := by
  have heq : {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | AddCircle.IsFourierMajorant f E} =
      ⋂ n : ℤ, ({E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) |
          (fourierCoeff (⇑E) n).im = 0} ∩
        {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) |
          ‖fourierCoeff f n‖ ≤ (fourierCoeff (⇑E) n).re}) := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      AddCircle.isFourierMajorant_iff]
    exact ⟨fun h n ↦ h.2.2 n, fun h ↦ ⟨hf, (Lp.memLp E).integrable hp.out, h⟩⟩
  rw [heq]
  refine isClosed_iInter fun n ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (Complex.continuous_im.comp (continuous_fourierCoeff_lp n)) continuous_const
  · exact isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fourierCoeff_lp n))

/-- Convexity of `{E : Lp ℂ p haarAddCircle | IsFourierMajorant f E}` for `1 ≤ p`. -/
theorem convex_isFourierMajorant_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (f : AddCircle T → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) :
    Convex ℝ {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | AddCircle.IsFourierMajorant f E} := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨hf, (Lp.memLp (a • E₁ + b • E₂)).integrable hp.out, fun n ↦ ?_⟩
  have hlin : fourierCoeff (⇑(a • E₁ + b • E₂)) n =
      (a : ℂ) * fourierCoeff (⇑E₁) n + (b : ℂ) * fourierCoeff (⇑E₂) n := by
    have hae : ⇑(a • E₁ + b • E₂) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ (a : ℂ) * E₁ x + (b : ℂ) * E₂ x := by
      filter_upwards [Lp.coeFn_add (a • E₁) (b • E₂), Lp.coeFn_smul a E₁,
        Lp.coeFn_smul b E₂] with x hadd hsa hsb
      rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply,
        Complex.real_smul, Complex.real_smul]
    rw [fourierCoeff_congr_ae hae]
    have h1 := ((Lp.memLp E₁).integrable hp.out).const_mul (a : ℂ)
    have h2 := ((Lp.memLp E₂).integrable hp.out).const_mul (b : ℂ)
    rw [show (fun x ↦ (a : ℂ) * E₁ x + (b : ℂ) * E₂ x) =
        (fun x ↦ (a : ℂ) * E₁ x) + (fun x ↦ (b : ℂ) * E₂ x) from rfl,
      fourierCoeff.add h1 h2, Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
  have him₁ := hE₁.im_fourierCoeff_eq_zero n
  have him₂ := hE₂.im_fourierCoeff_eq_zero n
  have hre₁ := hE₁.norm_fourierCoeff_le_re n
  have hre₂ := hE₂.norm_fourierCoeff_le_re n
  simp only [hlin, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, him₁, him₂, zero_mul, sub_zero, add_zero, mul_zero]
  have hmul₁ := mul_le_mul_of_nonneg_left hre₁ ha
  have hmul₂ := mul_le_mul_of_nonneg_left hre₂ hb
  have hsum : a * ‖fourierCoeff f n‖ + b * ‖fourierCoeff f n‖ = ‖fourierCoeff f n‖ := by
    rw [← add_mul, hab, one_mul]
  exact ⟨trivial, by linarith⟩

/-- Existence and a.e.-uniqueness of the minimal $L^p$ majorant of `f` whenever `1 < p` and at least
one $L^p$ majorant exists (L396–409). -/
theorem existsUnique_minimalMajorant {p : ℝ} (hp : 1 < p) {f E₀ : AddCircle T → ℂ}
    (hE₀ : AddCircle.IsFourierMajorant f E₀)
    (hmE₀ : MemLp E₀ (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    ∃ F : AddCircle T → ℂ, IsMinimalMajorant p f F ∧
      ∀ F' : AddCircle T → ℂ, IsMinimalMajorant p f F' → F' =ᵐ[AddCircle.haarAddCircle] F := by
  have hp1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp
  have hp_le : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1_enn.le⟩
  have : UniformConvexSpace (Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := T))) :=
    MeasureTheory.Lp.uniformConvexSpace hp1_enn ENNReal.ofReal_ne_top
  let S : Set (Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := T))) :=
    {E | AddCircle.IsFourierMajorant f E}
  have hE₀_mem : hmE₀.toLp E₀ ∈ S := by
    refine ⟨hE₀.integrable_left, (Lp.memLp _).integrable hp1_enn.le, fun n ↦ ?_⟩
    rw [fourierCoeff_congr_ae hmE₀.coeFn_toLp]
    exact ⟨hE₀.im_fourierCoeff_eq_zero n, hE₀.norm_fourierCoeff_le_re n⟩
  have hS_closed : IsClosed S := isClosed_isFourierMajorant_lp f hE₀.integrable_left
  have hS_conv : Convex ℝ S := convex_isFourierMajorant_lp f hE₀.integrable_left
  obtain ⟨FLp, ⟨hFLp_mem, hFLp_min⟩, hFLp_uniq⟩ :=
    existsUnique_minimal_norm_of_isClosed_of_convex ⟨hmE₀.toLp E₀, hE₀_mem⟩ hS_closed hS_conv
  refine ⟨⇑FLp, ?_, fun F' hF' ↦ ?_⟩
  · refine ⟨hFLp_mem, Lp.memLp FLp, fun E hE hmE ↦ ?_⟩
    have hELp_mem : hmE.toLp E ∈ S := by
      refine ⟨hE.integrable_left, (Lp.memLp _).integrable hp1_enn.le, fun n ↦ ?_⟩
      rw [fourierCoeff_congr_ae hmE.coeFn_toLp]
      exact ⟨hE.im_fourierCoeff_eq_zero n, hE.norm_fourierCoeff_le_re n⟩
    have hnorm := hFLp_min (hmE.toLp E) hELp_mem
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    have hle := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top FLp)
      (Lp.eLpNorm_ne_top (hmE.toLp E))).mp hnorm
    simpa only [eLpNorm_congr_ae hmE.coeFn_toLp] using hle
  · have hF'Lp_mem : hF'.2.1.toLp F' ∈ S := by
      refine ⟨hF'.1.integrable_left, (Lp.memLp _).integrable hp1_enn.le, fun n ↦ ?_⟩
      rw [fourierCoeff_congr_ae hF'.2.1.coeFn_toLp]
      exact ⟨hF'.1.im_fourierCoeff_eq_zero n, hF'.1.norm_fourierCoeff_le_re n⟩
    have hF'Lp_min : ∀ y ∈ S, ‖hF'.2.1.toLp F'‖ ≤ ‖y‖ := fun y hy ↦ by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF'.2.1.coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
        (hF'.2.2 (⇑y) hy (Lp.memLp y))
    have heq_lp : hF'.2.1.toLp F' = FLp := hFLp_uniq (hF'.2.1.toLp F') ⟨hF'Lp_mem, hF'Lp_min⟩
    exact hF'.2.1.coeFn_toLp.symm.trans (by rw [heq_lp])

end MajorantConvexity

/-! ### 3. Equality in Complex Hölder's Inequality in $L^p$ -/

section HolderEquality

variable {T : ℝ} [Fact (0 < T)]

theorem memLp_conj {p : ℝ≥0∞} {u : AddCircle T → ℂ}
    (hu : MemLp u p AddCircle.haarAddCircle) :
    MemLp (fun x ↦ starRingEnd ℂ (u x)) p AddCircle.haarAddCircle := by
  refine lt_of_eq_of_lt ?_ hu.eLpNorm_lt_top
  exact eLpNorm_star (f := u) (p := p) (μ := AddCircle.haarAddCircle)

/-- **Complex Hölder equality in $L^p(\mathrm{AddCircle}\,T)$** (`1 < p < \infty`, conjugate `q`):
if `‖∫ k * conj f‖ = ‖k‖_q * ‖f‖_p` with `‖k‖_q ≠ 0`, `‖f‖_p ≠ 0`, then `f` equals a nonzero
scalar multiple of `LpPowDual q k` almost everywhere. -/
theorem eq_const_smul_LpPowDual_of_integral_eq {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {k f : AddCircle T → ℂ} (hk : MemLp k (ENNReal.ofReal q) AddCircle.haarAddCircle)
    (hf : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle)
    (hk0 : eLpNorm k (ENNReal.ofReal q) AddCircle.haarAddCircle ≠ 0)
    (hf0 : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle ≠ 0)
    (heq : ‖∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle‖ =
      (eLpNorm k (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal *
        (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal) :
    ∃ C : ℂ, C ≠ 0 ∧ f =ᵐ[AddCircle.haarAddCircle] fun x ↦ C * LpPowDual q k x := by
  have hp1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hpq.pos).mpr hpq.lt
  have hq1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hpq.symm.pos).mpr hpq.symm.lt
  have hp_le : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1_enn.le⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq.symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ennreal_holderConjugate_ofReal hpq
  let u₀ : AddCircle T → ℂ := LpPowDual q k
  have hu₀_mem : MemLp u₀ (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_LpPowDual hpq.symm hk
  let nk : ℝ := (eLpNorm k (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal
  let nf : ℝ := (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal
  let nu : ℝ := (eLpNorm u₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal
  have hnk_pos : 0 < nk := ENNReal.toReal_pos hk0 hk.eLpNorm_ne_top
  have hnf_pos : 0 < nf := ENNReal.toReal_pos hf0 hf.eLpNorm_ne_top
  have hnu_eq : nu = nk ^ (q - 1) := by
    dsimp only [nu, u₀, nk]
    rw [eLpNorm_LpPowDual hpq.symm hk, ← ENNReal.toReal_rpow]
    congr 1
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hpq.pos.ne', hpq.symm.pos.ne'] at hinv ⊢
    linarith
  have hnu_pos : 0 < nu := by rw [hnu_eq]; exact Real.rpow_pos_of_pos hnk_pos _
  let z : ℂ := ∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle
  have hz_norm : ‖z‖ = nk * nf := heq
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; positivity)
  let c : ℂ := (z / ((‖z‖ : ℝ) : ℂ)) * ((nu / nf : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (div_ne_zero hz_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)))
      (Complex.ofReal_ne_zero.mpr (div_pos hnu_pos hnf_pos).ne')
  have hc_norm : ‖c‖ = nu / nf := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz_ne), one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnu_pos.le hnf_pos.le)]
  have hcf_mem : MemLp (fun x ↦ c * f x) (ENNReal.ofReal p) AddCircle.haarAddCircle :=
    hf.const_mul c
  have hu₀_lp_norm : ‖hu₀_mem.toLp u₀‖ = nu := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu₀_mem.coeFn_toLp]
  have hcf_lp_norm : ‖hcf_mem.toLp (fun x ↦ c * f x)‖ = nu := by
    have hsmul : (fun x ↦ c * f x) = c • f := rfl
    rw [Lp.norm_def, eLpNorm_congr_ae hcf_mem.coeFn_toLp, hsmul,
      eLpNorm_const_smul c f (ENNReal.ofReal p) AddCircle.haarAddCircle,
      ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, hc_norm]
    change (nu / nf) * nf = nu
    field_simp [hnf_pos.ne']
  have hint_u₀ : (∫ x, k x * starRingEnd ℂ (u₀ x) ∂AddCircle.haarAddCircle) =
      ((nk ^ q : ℝ) : ℂ) := by
    have hsym : (∫ x, k x * starRingEnd ℂ (u₀ x) ∂AddCircle.haarAddCircle) =
        starRingEnd ℂ (∫ x, u₀ x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle) := by
      rw [← integral_conj]
      congr 1 with x
      simp [mul_comm]
    have hint_k : (∫ x, ‖k x‖ ^ q ∂AddCircle.haarAddCircle) = nk ^ q := by
      have hk_norm := hk.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hpq.symm.pos.le] at hk_norm
      have hpos_int : 0 ≤ ∫ x, ‖k x‖ ^ q ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ by positivity
      have h1 : nk = (∫ x, ‖k x‖ ^ q ∂AddCircle.haarAddCircle) ^ (1 / q) := by
        dsimp only [nk]
        rw [hk_norm, ENNReal.toReal_ofReal (Real.rpow_nonneg hpos_int _), one_div]
      rw [h1, ← Real.rpow_mul hpos_int, one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
    rw [hsym, integral_mul_conj_LpPowDual hpq.symm.lt k, Complex.conj_ofReal, hint_k]
  have hint_cf : (∫ x, k x * starRingEnd ℂ (c * f x) ∂AddCircle.haarAddCircle) =
      ((nk ^ q : ℝ) : ℂ) := by
    have hmul : (fun x ↦ k x * starRingEnd ℂ (c * f x)) =
        fun x ↦ starRingEnd ℂ c * (k x * starRingEnd ℂ (f x)) := by
      ext x; rw [map_mul]; ring
    rw [hmul, integral_const_mul]
    change starRingEnd ℂ c * z = ((nk ^ q : ℝ) : ℂ)
    have hcz : starRingEnd ℂ c * z = ((‖z‖ * (nu / nf) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [map_mul, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal]
      have hnz : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
      calc (starRingEnd ℂ z / ((‖z‖ : ℝ) : ℂ)) * ((nu / nf : ℝ) : ℂ) * z
          = ((starRingEnd ℂ z * z) / ((‖z‖ : ℝ) : ℂ)) * ((nu / nf : ℝ) : ℂ) := by ring
        _ = ((((‖z‖ : ℝ) : ℂ) ^ 2) / ((‖z‖ : ℝ) : ℂ)) * ((nu / nf : ℝ) : ℂ) := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow]
        _ = ((‖z‖ : ℝ) : ℂ) * ((nu / nf : ℝ) : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hnz]
        _ = ((‖z‖ * (nu / nf) : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
    rw [hcz, hz_norm, hnu_eq]
    congr 1
    have hq_exp : 1 + (q - 1) = q := by ring
    calc nk * nf * (nk ^ (q - 1) / nf) = (nk * nk ^ (q - 1)) * (nf / nf) := by ring
      _ = nk ^ (1 + (q - 1)) * 1 := by
          rw [Real.rpow_add hnk_pos, Real.rpow_one, div_self hnf_pos.ne']
      _ = nk ^ q := by rw [hq_exp, mul_one]
  have hint_sum : (∫ x, k x * starRingEnd ℂ ((hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)) x)
        ∂AddCircle.haarAddCircle) = ((2 * nk ^ q : ℝ) : ℂ) := by
    have hae : (fun x ↦ k x * starRingEnd ℂ
          ((hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)) x)) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ k x * starRingEnd ℂ (u₀ x) + k x * starRingEnd ℂ (c * f x) := by
      filter_upwards [Lp.coeFn_add (hu₀_mem.toLp u₀) (hcf_mem.toLp (fun x ↦ c * f x)),
        hu₀_mem.coeFn_toLp, hcf_mem.coeFn_toLp] with x hadd hu hc_f
      rw [hadd, Pi.add_apply, hu, hc_f, map_add, mul_add]
    have hi1 : Integrable (fun x ↦ k x * starRingEnd ℂ (u₀ x)) AddCircle.haarAddCircle := by
      simpa [Pi.mul_def] using hk.integrable_mul (memLp_conj hu₀_mem)
    have hi2 : Integrable (fun x ↦ k x * starRingEnd ℂ (c * f x)) AddCircle.haarAddCircle := by
      simpa [Pi.mul_def] using hk.integrable_mul (memLp_conj hcf_mem)
    rw [integral_congr_ae hae, integral_add hi1 hi2, hint_u₀, hint_cf, Complex.ofReal_mul,
      Complex.ofReal_ofNat, two_mul]
  have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
    (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
    (u := k) (v := fun x ↦ starRingEnd ℂ ((hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)) x))
  have hsum_norm_ge : 2 * nu ≤ ‖hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)‖ := by
    let sumLp := hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)
    have hconj_norm : eLpNorm (fun x ↦ starRingEnd ℂ (sumLp x)) (ENNReal.ofReal p)
          AddCircle.haarAddCircle = eLpNorm (⇑sumLp) (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      eLpNorm_star (f := ⇑sumLp) (p := ENNReal.ofReal p) (μ := AddCircle.haarAddCircle)
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top
      (by rw [hconj_norm]; exact Lp.eLpNorm_ne_top sumLp)) hholder
    rw [hint_sum, hconj_norm, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
      Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg hnk_pos.le q)),
      ENNReal.toReal_mul, ← Lp.norm_def sumLp] at htoReal
    have hnq : nk ^ q = nk * nu := by
      have hexp : 1 + (q - 1) = q := by ring
      calc nk ^ q = nk ^ (1 + (q - 1)) := by rw [hexp]
        _ = nk * nk ^ (q - 1) := by rw [Real.rpow_add hnk_pos, Real.rpow_one]
        _ = nk * nu := by rw [hnu_eq]
    rw [show 2 * nk ^ q = nk * (2 * nu) by rw [hnq]; ring] at htoReal
    exact le_of_mul_le_mul_left htoReal hnk_pos
  have hsum_norm_eq : ‖hu₀_mem.toLp u₀ + hcf_mem.toLp (fun x ↦ c * f x)‖ =
      ‖hu₀_mem.toLp u₀‖ + ‖hcf_mem.toLp (fun x ↦ c * f x)‖ := by
    have htri := norm_add_le (hu₀_mem.toLp u₀) (hcf_mem.toLp (fun x ↦ c * f x))
    rw [hu₀_lp_norm, hcf_lp_norm] at htri ⊢
    linarith
  have : StrictConvexSpace ℝ (Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := T))) :=
    MeasureTheory.Lp.strictConvexSpace hp1_enn ENNReal.ofReal_ne_top
  have hlp_eq : hu₀_mem.toLp u₀ = hcf_mem.toLp (fun x ↦ c * f x) :=
    eq_of_norm_eq_of_norm_add_eq (hu₀_lp_norm.trans hcf_lp_norm.symm) hsum_norm_eq
  refine ⟨c⁻¹, inv_ne_zero hc_ne, ?_⟩
  have hae_lp : u₀ =ᵐ[AddCircle.haarAddCircle] fun x ↦ c * f x :=
    hu₀_mem.coeFn_toLp.symm.trans (by rw [hlp_eq]; exact hcf_mem.coeFn_toLp)
  filter_upwards [hae_lp] with x hx
  calc f x = c⁻¹ * (c * f x) := by field_simp [hc_ne]
    _ = c⁻¹ * u₀ x := by rw [← hx]

end HolderEquality

end Papers.arxiv_2112_13799
