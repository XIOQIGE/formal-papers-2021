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

public import Papers.arxiv_2112_13799.DGLPQAndSphere

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Dual Norm Inequality and Minimal-Majorant / $p$-Conjugate Characterizations

Formalizes Theorem `\ref{th:Dual Norm Inequality}` and its corollaries from Sections 1 and 5 of
John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`,
2021-12-24):

* `memLp_pow_two_of_memLp_two_mul`, `isFourierMajorant_conjPowFactor`: Fourier-majorant closure
  of `conjPowFactor j` on $L^{2j}$.
* `theorem_dualNormInequality` (`\ref{th:Dual Norm Inequality}`, L833–855, L3080–3255):
  for $G \in L^{2j}$ with $\hat G \ge 0$ and $F = (\overline G)^{j-1} G^j$, if $f \in L^p$
  ($p = 2j/(2j-1)$) has $|\hat f| \ge \hat F$ on $\mathrm{supp}\hat G$, then
  $\|F\|_p \le \|f\|_p$.
* `corollary_minimalConjugate` (`\ref{th:minimalconjugate}`, L857–867, L3257–3302): a $p$-conjugate
  $H$ of $f \in L^p$ produces its minimal $L^p$ majorant $(\overline H)^{j-1}H^j$ and is unique a.e.
* `corollary_ownmajorant` (`\ref{th:ownmajorant}`, L869–875, L3303): $(\overline H)^{j-1} H^j$ is
  its own minimal $L^p$ majorant whenever $H \in L^{2j}$ and $\hat H \ge 0$.
* `eLpNorm_conjPowFactor_le_of_norm_fourierCoeff_le` (Remark L1102–1121): dual upper majorant
  property in $L^p$ for factored functions $(\overline H)^{j-1} H^j$.
* `isMinimalMajorant_iff_isPConjugate`,
  `exists_isMinimalMajorant_iff_hasNonnegFourierCoeff_LpPowDual` (L3306–3323): characterization of
  minimal majorants via `LpPowDual` and $p$-conjugates.

## Source correspondence

* Section 1 (,
  , Remark L1102–1121)
* Section 5 (L3080–3323)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section DualNormAndConjugates

variable {T : ℝ} [Fact (0 < T)]

/-- If `u ∈ L^{2j}` (`1 ≤ j`) and `m ≤ j`, then `u ^ m ∈ L^2`. -/
theorem memLp_pow_two_of_memLp_two_mul {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j)
    {u : AddCircle T → ℂ} (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    MemLp (u ^ m) 2 AddCircle.haarAddCircle := by
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
  have h_int_2j : Integrable (fun x ↦ ‖u x‖ ^ (2 * (j : ℝ))) AddCircle.haarAddCircle := by
    simpa [ENNReal.toReal_ofReal h2j_pos.le] using
      hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
  have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  have h_int_2m : Integrable (fun x ↦ ‖u x‖ ^ ((2 * m : ℕ) : ℝ)) AddCircle.haarAddCircle :=
    integrable_norm_rpow_of_le hu.aestronglyMeasurable (by positivity) h2j_pos.le h2m_le h_int_2j
  have hmeas : AEStronglyMeasurable (u ^ m) AddCircle.haarAddCircle :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const m).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero (by norm_num) hmeas,
    ENNReal.toReal_ofNat]
  refine lt_of_le_of_lt (le_of_eq ?_) h_int_2m.lintegral_lt_top
  congr 1 with x
  rw [Pi.pow_apply, ← ofReal_norm, norm_pow,
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (norm_nonneg _) m) zero_le_two,
    Real.rpow_two, ← pow_mul, mul_comm m 2, Real.rpow_natCast]

/-- If `u, v ∈ L^{2j}` (`1 ≤ m ≤ j`) and `IsFourierMajorant u v`, then
`IsFourierMajorant (u ^ m) (v ^ m)`. -/
theorem isFourierMajorant_pow_of_memLp_two_mul {j m : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j)
    {u v : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hv : MemLp v (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (huv : AddCircle.IsFourierMajorant u v) :
    AddCircle.IsFourierMajorant (u ^ m) (v ^ m) := by
  have hj1 : 1 ≤ j := hm1.trans hmj
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (1 : ℝ) ≤ (j : ℝ) from by exact_mod_cast hj1])
  have hu2 : MemLp u 2 AddCircle.haarAddCircle := hu.mono_exponent h2_le
  have hv2 : MemLp v 2 AddCircle.haarAddCircle := hv.mono_exponent h2_le
  induction m, hm1 using Nat.le_induction with
  | base => simpa only [pow_one] using huv
  | succ k hk ih =>
    have hkj : k ≤ j := by omega
    rw [pow_succ, pow_succ]
    exact (ih hkj).mul_of_memLp_two (memLp_pow_two_of_memLp_two_mul hj1 hkj hu)
      (memLp_pow_two_of_memLp_two_mul hj1 hkj hv) hu2 hv2 huv

/-- For `1 < j` and `u, v ∈ L^{2j}`, `IsFourierMajorant u v` implies
`IsFourierMajorant (conjPowFactor j u) (conjPowFactor j v)`. -/
theorem isFourierMajorant_conjPowFactor {j : ℕ} (hj : 1 < j) {u v : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hv : MemLp v (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (huv : AddCircle.IsFourierMajorant u v) :
    AddCircle.IsFourierMajorant (conjPowFactor j u) (conjPowFactor j v) := by
  have huc : MemLp (fun x ↦ starRingEnd ℂ (u x)) (ENNReal.ofReal (2 * (j : ℝ)))
      AddCircle.haarAddCircle := memLp_conj hu
  have hvc : MemLp (fun x ↦ starRingEnd ℂ (v x)) (ENNReal.ofReal (2 * (j : ℝ)))
      AddCircle.haarAddCircle := memLp_conj hv
  have huvc : AddCircle.IsFourierMajorant (fun x ↦ starRingEnd ℂ (u x))
      (fun x ↦ starRingEnd ℂ (v x)) := huv.conj
  have hpow1 := isFourierMajorant_pow_of_memLp_two_mul (by omega : 1 ≤ j - 1) (Nat.sub_le j 1)
    huc hvc huvc
  have hpow2 := isFourierMajorant_pow_of_memLp_two_mul (by omega : 1 ≤ j) le_rfl hu hv huv
  have heq_u : conjPowFactor j u = (fun x ↦ starRingEnd ℂ (u x)) ^ (j - 1) * u ^ j := by
    ext x; simp [conjPowFactor_apply]
  have heq_v : conjPowFactor j v = (fun x ↦ starRingEnd ℂ (v x)) ^ (j - 1) * v ^ j := by
    ext x; simp [conjPowFactor_apply]
  rw [heq_u, heq_v]
  exact hpow1.mul_of_memLp_two (memLp_pow_two_of_memLp_two_mul hj.le (Nat.sub_le j 1) huc)
    (memLp_pow_two_of_memLp_two_mul hj.le (Nat.sub_le j 1) hvc)
    (memLp_pow_two_of_memLp_two_mul hj.le le_rfl hu)
    (memLp_pow_two_of_memLp_two_mul hj.le le_rfl hv) hpow2

/-- **Theorem `\ref{th:Dual Norm Inequality}`** (Section 1 L833–855, Section 5 L3080–3255):
if `G ∈ L^{2j}` (`1 < j`) has nonnegative Fourier coefficients, `F = (star G)^(j-1) * G^j`,
and `f ∈ L^p` (`p = 2j/(2j-1)`) satisfies `(fourierCoeff F n).re ≤ ‖fourierCoeff f n‖` on the
support of `fourierCoeff G`, then `eLpNorm F (ENNReal.ofReal p) ≤ eLpNorm f (ENNReal.ofReal p)`. -/
theorem theorem_dualNormInequality {j : ℕ} (hj : 1 < j) {G f : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G)
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hle : ∀ n : ℤ, fourierCoeff G n ≠ 0 →
      (fourierCoeff (conjPowFactor j G) n).re ≤ ‖fourierCoeff f n‖) :
    eLpNorm (conjPowFactor j G) (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ≤
      eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hG_int : Integrable G AddCircle.haarAddCircle := hG.integrable h2j1
  have htrig_bound : ∀ N : ℕ,
      (eLpNorm (AddCircle.circleCesaroMean (T := T) N G) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal ^ (2 * j - 1) ≤
      (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := fun N ↦ by
    let g := AddCircle.circleCesaroMean (T := T) N G
    have hg_trig : IsTrigPoly g := isTrigPoly_circleCesaroMean N G
    have hg_mem : MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
      hg_trig.memLp _
    have hg_nn : HasNonnegFourierCoeff g := hasNonnegFourierCoeff_circleCesaroMean hG_int hG_nn N
    have hce : g = AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
        (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff G m) := by
      ext x
      dsimp only [g]
      rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; ring
    have hg_maj_G : AddCircle.IsFourierMajorant g G := by
      refine ⟨hg_trig.integrable, hG_int, fun n ↦ ⟨(hG_nn n).1, ?_⟩⟩
      rw [hce, AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hn
      · have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
          rcases Nat.eq_zero_or_pos N with rfl | hNp
          · simp at hn
          · rw [Finset.mem_Ioo] at hn
            exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
              (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
        have hw1 : 1 - |(n : ℝ)| / N ≤ 1 := sub_le_self _ (by positivity)
        have hGn_norm : ‖fourierCoeff G n‖ = (fourierCoeff G n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff G n), (hG_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hG_nn n).2]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, hGn_norm]
        exact mul_le_of_le_one_left (hG_nn n).2 hw1
      · rw [norm_zero]; exact (hG_nn n).2
    have hF'_maj := isFourierMajorant_conjPowFactor hj hg_mem hG hg_maj_G
    let F' := conjPowFactor j g
    have hF'_trig : IsTrigPoly F' := isTrigPoly_conjPowFactor j hg_trig
    have hF'_nn : HasNonnegFourierCoeff F' :=
      hasNonnegFourierCoeff_conjPowFactor_of_trigPoly j hg_trig hg_nn
    have hle_F' : ∀ n : ℤ, fourierCoeff g n ≠ 0 →
        ‖fourierCoeff F' n‖ ≤ ‖fourierCoeff f n‖ := fun n hgn ↦ by
      have hGn : fourierCoeff G n ≠ 0 := fun h0 ↦ hgn (by
        rw [hce, AddCircle.fourierCoeff_trigExpSum, h0, mul_zero, ite_self])
      exact (hF'_maj.norm_fourierCoeff_le_re n).trans (hle n hGn)
    have hkey := (remark_vanishOnSupportOfG hj hf hg_mem hg_nn hle_F').2
    have hpars := tsum_fourierCoeff_mul_conj_eq_integral hj (hF'_trig.memLp _) hg_mem hg_mem
      hg_nn (fun n ↦ by
        have hgn_norm : ‖fourierCoeff g n‖ = (fourierCoeff g n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff g n), (hg_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hg_nn n).2]
        exact hgn_norm.le)
    have hint_g : ∫ x, F' x * starRingEnd ℂ (g x) ∂AddCircle.haarAddCircle =
        (((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
          (2 * j) : ℝ) : ℂ) := by
      have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
      have hint_eq : ∫ x, ‖g x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle =
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
        rw [hg_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne'
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal h2j_pos.le]
        have hi_nn : 0 ≤ ∫ x, ‖g x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
          integral_nonneg fun _ ↦ by positivity
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_natCast _ (2 * j),
          ← Real.rpow_mul hi_nn,
          show (2 * (j : ℝ))⁻¹ * ((2 * j : ℕ) : ℝ) = 1 by push_cast; field_simp,
          Real.rpow_one]
      rw [integral_conjPowFactor_mul_conj_self (by omega : 1 ≤ j) g, hint_eq]
    have hcoeff_eq : (fun n : ℤ ↦ fourierCoeff F' n * starRingEnd ℂ (fourierCoeff g n)) =
        fun n : ℤ ↦ (((fourierCoeff g n).re * ‖fourierCoeff F' n‖ : ℝ) : ℂ) := by
      ext n
      have h1 : fourierCoeff F' n = ((‖fourierCoeff F' n‖ : ℝ) : ℂ) := by
        have hF'_norm_n : ‖fourierCoeff F' n‖ = (fourierCoeff F' n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff F' n), (hF'_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hF'_nn n).2]
        rw [hF'_norm_n]
        exact Complex.ext rfl (hF'_nn n).1
      have h2 : fourierCoeff g n = (((fourierCoeff g n).re : ℝ) : ℂ) :=
        Complex.ext rfl (hg_nn n).1
      conv_lhs => rw [h1, h2, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    have htsum_real : (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
          (2 * j) =
        ∑' n : ℤ, (fourierCoeff g n).re * ‖fourierCoeff F' n‖ := by
      have hc : ((∑' n : ℤ, (fourierCoeff g n).re * ‖fourierCoeff F' n‖ : ℝ) : ℂ) =
          (((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum, ← hcoeff_eq, hpars.2, hint_g]
      exact (Complex.ofReal_injective hc).symm
    have hle_2j : (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
          (2 * j) ≤
        (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
          (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal :=
      htsum_real ▸ hkey
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg :
        0 ≤ (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) with
      hg0 | hg_pos
    · rw [← hg0, zero_pow (by omega : 2 * j - 1 ≠ 0)]
      exact ENNReal.toReal_nonneg
    · have hpow : (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) =
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
            (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
              (2 * j - 1) := by
        rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      rw [hpow] at hle_2j
      exact le_of_mul_le_mul_left hle_2j hg_pos
  have htend_2j : Tendsto (fun N : ℕ ↦
        (eLpNorm (AddCircle.circleCesaroMean (T := T) N G) (ENNReal.ofReal (2 * (j : ℝ)))
          AddCircle.haarAddCircle).toReal) atTop
      (𝓝 (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) := by
    have hbound : ∀ N : ℕ,
        |(eLpNorm (AddCircle.circleCesaroMean (T := T) N G) (ENNReal.ofReal (2 * (j : ℝ)))
            AddCircle.haarAddCircle).toReal -
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal| ≤
        (eLpNorm (AddCircle.circleCesaroMean (T := T) N G - G) (ENNReal.ofReal (2 * (j : ℝ)))
          AddCircle.haarAddCircle).toReal := fun N ↦ by
      have hmN := (isTrigPoly_circleCesaroMean (T := T) N G).memLp (ENNReal.ofReal (2 * (j : ℝ)))
      have h1 : Fact (1 ≤ ENNReal.ofReal (2 * (j : ℝ))) := ⟨h2j1⟩
      have hrev := abs_norm_sub_norm_le (hmN.toLp (AddCircle.circleCesaroMean N G)) (hG.toLp G)
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmN.coeFn_toLp,
        eLpNorm_congr_ae hG.coeFn_toLp] at hrev
      refine hrev.trans_eq ?_
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hmN.toLp (AddCircle.circleCesaroMean N G)) (hG.toLp G),
        hmN.coeFn_toLp, hG.coeFn_toLp] with x hsub h1' h2'
      rw [hsub, Pi.sub_apply, h1', h2']
      rfl
    have h0 : Tendsto (fun N : ℕ ↦
        (eLpNorm (AddCircle.circleCesaroMean (T := T) N G - G) (ENNReal.ofReal (2 * (j : ℝ)))
          AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub h2j1 ENNReal.ofReal_ne_top hG)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) hbound
  have hlim_pow := htend_2j.pow (2 * j - 1)
  have hle_real : (eLpNorm (conjPowFactor j G) (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
    rw [toReal_eLpNorm_conjPowFactor hj hG]
    exact le_of_tendsto hlim_pow (Eventually.of_forall htrig_bound)
  rw [← ENNReal.ofReal_toReal (memLp_conjPowFactor hj hG).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **Corollary `\ref{th:minimalconjugate}`** (Section 1 L857–867, Section 5 L3257–3302):
if `H` is a `p`-conjugate of `f ∈ L^p` (`p = specialExponent j`, `1 < j`), then `conjPowFactor j H`
is the minimal $L^p$ majorant of `f`, and every other `p`-conjugate `H'` of `f` agrees with `H`
almost everywhere. -/
theorem corollary_minimalConjugate {j : ℕ} (hj : 1 < j) {f H : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hH : IsPConjugate j f H) :
    IsMinimalMajorant (specialExponent j) f (conjPowFactor j H) ∧
      ∀ H' : AddCircle T → ℂ, IsPConjugate j f H' → H' =ᵐ[AddCircle.haarAddCircle] H := by
  let J := conjPowFactor j H
  have hJ_mem := memLp_conjPowFactor hj hH.1
  have hJ_min : IsMinimalMajorant (specialExponent j) f J := by
    refine ⟨hH.2.2.1, hJ_mem, fun K hK hmK ↦ ?_⟩
    refine theorem_dualNormInequality hj hH.1 hH.2.1 hmK fun n hHn ↦ ?_
    have hnotlt : ¬ ‖fourierCoeff f n‖ < (fourierCoeff J n).re :=
      fun hlt ↦ hHn (hH.2.2.2.1 n hlt)
    have hJ_eq : (fourierCoeff J n).re = ‖fourierCoeff f n‖ :=
      le_antisymm (not_lt.mp hnotlt) (hH.2.2.1.norm_fourierCoeff_le_re n)
    have hK_norm : ‖fourierCoeff K n‖ = (fourierCoeff K n).re := by
      conv_lhs =>
        rw [← Complex.re_add_im (fourierCoeff K n), hK.im_fourierCoeff_eq_zero n,
          Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
          Real.norm_of_nonneg (hK.re_fourierCoeff_nonneg n)]
    rw [hJ_eq, hK_norm]
    exact hK.norm_fourierCoeff_le_re n
  refine ⟨hJ_min, fun H' hH' ↦ ?_⟩
  have hJ'_min : IsMinimalMajorant (specialExponent j) f (conjPowFactor j H') := by
    refine ⟨hH'.2.2.1, memLp_conjPowFactor hj hH'.1, fun K hK hmK ↦ ?_⟩
    refine theorem_dualNormInequality hj hH'.1 hH'.2.1 hmK fun n hHn ↦ ?_
    have hnotlt : ¬ ‖fourierCoeff f n‖ < (fourierCoeff (conjPowFactor j H') n).re :=
      fun hlt ↦ hHn (hH'.2.2.2.1 n hlt)
    have hJ_eq : (fourierCoeff (conjPowFactor j H') n).re = ‖fourierCoeff f n‖ :=
      le_antisymm (not_lt.mp hnotlt) (hH'.2.2.1.norm_fourierCoeff_le_re n)
    have hK_norm : ‖fourierCoeff K n‖ = (fourierCoeff K n).re := by
      conv_lhs =>
        rw [← Complex.re_add_im (fourierCoeff K n), hK.im_fourierCoeff_eq_zero n,
          Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
          Real.norm_of_nonneg (hK.re_fourierCoeff_nonneg n)]
    rw [hJ_eq, hK_norm]
    exact hK.norm_fourierCoeff_le_re n
  have huniq := ((theorem_trig_th hj hf).2 J hJ_min).2.2.2 (conjPowFactor j H') hJ'_min
  have hdual := LpPowDual_congr_ae (p := specialExponent j) huniq
  rwa [LpPowDual_conjPowFactor hj, LpPowDual_conjPowFactor hj] at hdual

/-- **Corollary `\ref{th:ownmajorant}`** (Section 1 L869–875, Section 5 L3303):
if `H ∈ L^{2j}` (`1 < j`) has nonnegative Fourier coefficients, then `conjPowFactor j H` is its own
minimal $L^p$ majorant (`p = specialExponent j`). -/
theorem corollary_ownmajorant {j : ℕ} (hj : 1 < j) {H : AddCircle T → ℂ}
    (hH : MemLp H (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hH_nn : HasNonnegFourierCoeff H) :
    IsMinimalMajorant (specialExponent j) (conjPowFactor j H) (conjPowFactor j H) := by
  let F := conjPowFactor j H
  have hpq := holderConjugate_specialExponent hj
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (specialExponent j) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have hF_mem : MemLp F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle :=
    memLp_conjPowFactor hj hH
  have hF_nn : HasNonnegFourierCoeff F := hasNonnegFourierCoeff_conjPowFactor hj hH hH_nn
  have hF_self : AddCircle.IsFourierMajorant F F :=
    (isFourierMajorant_self_iff_hasNonnegFourierCoeff F).mpr ⟨hF_mem.integrable hp1, hF_nn⟩
  have hslack : ∀ n : ℤ, ‖fourierCoeff F n‖ < (fourierCoeff F n).re → fourierCoeff H n = 0 :=
    fun n hlt ↦ absurd hlt (not_lt.mpr (Complex.re_le_norm _))
  have hsupp : ∀ n : ℤ, fourierCoeff F n = 0 → fourierCoeff H n = 0 :=
    support_subset_of_slack hj hH hH_nn hslack
  exact (corollary_minimalConjugate hj hF_mem ⟨hH, hH_nn, hF_self, hslack, hsupp⟩).1

/-- Remark (Section 1 L1102–1121): dual upper majorant property in $L^p$ ($p = 2j/(2j-1)$) for
functions factoring as `conjPowFactor j H` with `H ∈ L^{2j}` and `HasNonnegFourierCoeff H`,
assuming only `‖fourierCoeff (conjPowFactor j H) n‖ ≤ ‖fourierCoeff g n‖` for all `n : ℤ`. -/
theorem eLpNorm_conjPowFactor_le_of_norm_fourierCoeff_le {j : ℕ} (hj : 1 < j)
    {H g : AddCircle T → ℂ}
    (hH : MemLp H (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hH_nn : HasNonnegFourierCoeff H)
    (hg : MemLp g (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hmaj : ∀ n : ℤ, ‖fourierCoeff (conjPowFactor j H) n‖ ≤ ‖fourierCoeff g n‖) :
    eLpNorm (conjPowFactor j H) (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ≤
      eLpNorm g (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle :=
  theorem_dualNormInequality hj hH hH_nn hg fun n _ ↦ (Complex.re_le_norm _).trans (hmaj n)

/-- Characterization of minimal $L^p$ majorants in terms of `p`-conjugacy (Section 5 L3306–3318);
both sides entail `MemLp F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle`. -/
theorem isMinimalMajorant_iff_isPConjugate {j : ℕ} (hj : 1 < j) {f F : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle) :
    IsMinimalMajorant (specialExponent j) f F ↔
      IsPConjugate j f (LpPowDual (specialExponent j) F) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hF_factor : conjPowFactor j (LpPowDual p F) = F := by
    rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j), LpPowDual_LpPowDual hpq F]
  constructor
  · intro hmin
    have hth := (theorem_trig_th hj hf).2 F hmin
    exact hth.2.1
  · intro hconj
    have hmin := (corollary_minimalConjugate hj hf hconj).1
    rwa [hF_factor] at hmin

/-- Characterization of functions `F ∈ L^p` that are minimal majorants of some `f ∈ L^p`
(Section 5 L3318–3323). -/
theorem exists_isMinimalMajorant_iff_hasNonnegFourierCoeff_LpPowDual {j : ℕ} (hj : 1 < j)
    {F : AddCircle T → ℂ}
    (hF : MemLp F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle) :
    (∃ f : AddCircle T → ℂ,
      MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
      IsMinimalMajorant (specialExponent j) f F) ↔
      HasNonnegFourierCoeff (LpPowDual (specialExponent j) F) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hF_factor : conjPowFactor j (LpPowDual p F) = F := by
    rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j), LpPowDual_LpPowDual hpq F]
  constructor
  · rintro ⟨f, hf, hmin⟩
    exact ((theorem_trig_th hj hf).2 F hmin).2.1.2.1
  · intro hnn
    refine ⟨F, hF, ?_⟩
    have hown := corollary_ownmajorant hj (memLp_LpPowDual hpq hF) hnn
    rwa [hF_factor] at hown

end DualNormAndConjugates

end Papers.arxiv_2112_13799
