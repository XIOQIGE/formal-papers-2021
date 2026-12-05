module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.InfimalConvolution

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Coercivity, Zero-Fidelity Characterization, Noise Bound, and Strict Convexity

This module establishes the metric coercivity, discrepancy, and strict convexity properties of the
mixed Poisson-Gaussian infimal-convolution data fidelity `infConvFidelity` under standard Lean
axioms:

* Pinsker `L¹` lower bound `‖g - l2ToL1 Ω v‖² / 8 ≤ klDivergence Ω v g`
  (`norm_sub_sq_div_eight_le_klDivergence`) and strong `2`-coercivity in `L¹(Ω)` with explicit
  positive constant `infConvCoercivityConst Ω` (`coercive_infConvFidelity`,
  `coercive_infConvFidelity_symm`, `exists_pos_coercive_infConvFidelity`).
* Zero-fidelity characterization `infConvFidelity Ω g f = 0 ↔ g = l2ToL1 Ω f` for
  `f ∈ l2ProbSimplex Ω` (`infConvFidelity_eq_zero_iff`).
* Sequential Poisson-then-Gaussian mixed-noise discrepancy bound
  `infConvFidelity Ω f_bar f ≤ σ_G² / 2 + γ` (`infConvFidelity_le_mixed_noise`).
* Strict positivity of `infConvMinimizer Ω g f` on `{0 < g}` and strict convexity of
  `g ↦ infConvFidelity Ω g f` on `l1ProbSimplex Ω` (`strictConvex_infConvFidelity_left`).

## Main declarations

* `Papers.arxiv_2108_03642.norm_sub_sq_div_eight_le_klDivergence`,
  `Papers.arxiv_2108_03642.infConvCoercivityConst`,
  `Papers.arxiv_2108_03642.infConvCoercivityConst_pos`,
  `Papers.arxiv_2108_03642.coercive_infConvFidelity`,
  `Papers.arxiv_2108_03642.coercive_infConvFidelity_symm`,
  `Papers.arxiv_2108_03642.exists_pos_coercive_infConvFidelity`: Pinsker `L¹` bound and strong
  `2`-coercivity of `infConvFidelity`.
* `Papers.arxiv_2108_03642.infConvFidelity_eq_zero_iff`: identity of indiscernibles for
  `infConvFidelity`.
* `Papers.arxiv_2108_03642.infConvFidelity_le_mixed_noise`: upper bound under sequential
  Poisson-Gaussian measurement noise.
* `Papers.arxiv_2108_03642.strictConvex_infConvFidelity_left`: strict convexity of
  `g ↦ infConvFidelity Ω g f` on `l1ProbSimplex Ω`.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): Proposition 5 (``;
  in Proposition 5 the paper writes `\Phi(f, g)` for
  `\inf_{v \in L^2_+} \frac{1}{2}\|v - f\|_{L^2}^2 + D_{\mathrm{KL}}(v, g)`, which corresponds to
  `infConvFidelity Ω g f` under ``'s argument order).
* `arXiv:2108.03642v1`, Section 3.2: `` (Eq. (3.8) sequential mixed-noise
  bound) and Section 3.2.1 summary properties (zero-fidelity characterization and strict
  convexity on `l1ProbSimplex Ω`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Strong `2`-Coercivity in `L¹(Ω)` via Pinsker's Inequality -/

/-- The `L¹(Ω)` norm of the difference of two probability densities is bounded by twice the real
total variation distance `tvDist` of their associated `densityMeasure`s. -/
private lemma norm_sub_le_two_mul_tvDist_densityMeasure {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {v : LpSpace Ω 2} {g : LpSpace Ω 1}
    (hv : v ∈ l2ProbSimplex Ω) (hg : g ∈ l1ProbSimplex Ω) :
    ‖g - l2ToL1 Ω v‖ ≤ 2 * tvDist (densityMeasure Ω v) (densityMeasure Ω g) := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have := isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex hv
  have := isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex hg
  obtain ⟨vm, hvm_meas, hvm_ae, hμv_eq⟩ := exists_measurable_ae_eq_lp v
  obtain ⟨gm, hgm_meas, hgm_ae, hμg_eq⟩ := exists_measurable_ae_eq_lp g
  have hv_int : Integrable vm μ := (integrableOn_of_mem_l2ProbSimplex hv).congr hvm_ae
  have hg_int : Integrable gm μ := (L1.integrable_coeFn g).congr hgm_ae
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ vm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv).1, hvm_ae] with x h0 hx
    simpa [hx] using h0
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1, hgm_ae] with x h0 hx
    simpa [hx] using h0
  let S : Set Space3 := {x | gm x ≤ vm x}
  have hS_meas : MeasurableSet S := measurableSet_le hgm_meas hvm_meas
  have hnorm_eq : ‖g - l2ToL1 Ω v‖ = ∫ x, |gm x - vm x| ∂μ := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow one_ne_zero ENNReal.one_ne_top (g - l2ToL1 Ω v)
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g (l2ToL1 Ω v), hgm_ae, l2ToL1_coeFn hfin v, hvm_ae]
      with x hsub hgx hv1 hvx
    rw [hsub, Pi.sub_apply, hgx, hv1, hvx]
  have habs_split : ∫ x, |gm x - vm x| ∂μ =
      (∫ x in S, (vm x - gm x) ∂μ) + ∫ x in Sᶜ, (gm x - vm x) ∂μ := by
    rw [← integral_add_compl hS_meas (f := fun x ↦ |gm x - vm x|) (hg_int.sub hv_int).norm]
    congr 1
    · refine setIntegral_congr_fun hS_meas fun x hx ↦ ?_
      have hle : gm x ≤ vm x := hx
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · refine setIntegral_congr_fun hS_meas.compl fun x hx ↦ ?_
      have hgt : vm x < gm x := not_le.mp hx
      exact abs_of_pos (sub_pos.mpr hgt)
  have hreal_apply : ∀ {w : Space3 → ℝ} (hw_int : Integrable w μ)
      (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (A : Set Space3), MeasurableSet A →
      (densityMeasure Ω w).real A = ∫ x in A, w x ∂μ := by
    intro w hw_int hw_nn A hAm
    rw [measureReal_def, densityMeasure_def, withDensity_apply _ hAm,
      ← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn (ae_restrict_of_ae hw_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hw_nn)]
  have hS_bound :
      ∫ x in S, (vm x - gm x) ∂μ ≤ tvDist (densityMeasure Ω v) (densityMeasure Ω g) := by
    rw [integral_sub hv_int.integrableOn hg_int.integrableOn,
      ← hreal_apply hv_int hv_nn S hS_meas, ← hreal_apply hg_int hg_nn S hS_meas,
      ← hμv_eq, ← hμg_eq]
    exact le_trans (le_abs_self _) (abs_measureReal_sub_le_tvDist hS_meas)
  have hSc_bound :
      ∫ x in Sᶜ, (gm x - vm x) ∂μ ≤ tvDist (densityMeasure Ω v) (densityMeasure Ω g) := by
    rw [integral_sub hg_int.integrableOn hv_int.integrableOn,
      ← hreal_apply hg_int hg_nn Sᶜ hS_meas.compl, ← hreal_apply hv_int hv_nn Sᶜ hS_meas.compl,
      ← hμg_eq, ← hμv_eq, tvDist_comm (densityMeasure Ω v)]
    exact le_trans (le_abs_self _) (abs_measureReal_sub_le_tvDist hS_meas.compl)
  rw [hnorm_eq, habs_split]
  linarith

/-- Pinsker lower bound for `klDivergence`: `‖g - l2ToL1 Ω v‖² / 8 ≤ klDivergence Ω v g`. -/
theorem norm_sub_sq_div_eight_le_klDivergence {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) (v : LpSpace Ω 2) (g : LpSpace Ω 1) :
    ((‖g - l2ToL1 Ω v‖ ^ 2 / 8 : ℝ) : EReal) ≤ klDivergence Ω v g := by
  by_cases hmem : v ∈ l2ProbSimplex Ω ∧ g ∈ l1ProbSimplex Ω
  · rcases hmem with ⟨hv, hg⟩
    have := isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex hv
    have := isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex hg
    by_cases htop : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) = ∞
    · rw [klDivergence_of_mem hv hg, htop, EReal.coe_ennreal_top]; exact le_top
    · have hpinsk := TauCeti.etvDist_sq_le_two_mul_klDiv
        (μ := densityMeasure Ω v) (ν := densityMeasure Ω g)
      rw [← ofReal_tvDist] at hpinsk
      have htv_sq : tvDist (densityMeasure Ω v) (densityMeasure Ω g) ^ 2 ≤
          2 * (InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g)).toReal := by
        have h1 : ENNReal.ofReal (tvDist (densityMeasure Ω v) (densityMeasure Ω g) ^ 2) ≤
            2 * InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) := by
          rwa [sq, ENNReal.ofReal_mul tvDist_nonneg, ← sq]
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top htop) h1
        rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
      have hnorm := norm_sub_le_two_mul_tvDist_densityMeasure hfin hv hg
      have hnorm_sq : ‖g - l2ToL1 Ω v‖ ^ 2 ≤
          4 * tvDist (densityMeasure Ω v) (densityMeasure Ω g) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        linarith
      rw [klDivergence_of_mem hv hg,
        ← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
      linarith
  · rw [klDivergence_eq_top_of_not_mem hmem]; exact le_top

/-- Explicit strong `2`-coercivity constant for `infConvFidelity Ω` on a non-empty finite-volume
open domain `Ω`. -/
noncomputable def infConvCoercivityConst (Ω : Opens Space3) : ℝ :=
  min (1 / (4 * volume.real (Ω : Set Space3))) (1 / 16)

theorem infConvCoercivityConst_def (Ω : Opens Space3) :
    infConvCoercivityConst Ω = min (1 / (4 * volume.real (Ω : Set Space3))) (1 / 16) := by rfl

/-- Positivity of `infConvCoercivityConst Ω` when `0 < volume (Ω : Set Space3) < ∞`. -/
theorem infConvCoercivityConst_pos {Ω : Opens Space3} (hpos : 0 < volume (Ω : Set Space3))
    (hfin : volume (Ω : Set Space3) < ∞) :
    0 < infConvCoercivityConst Ω := by
  have hvpos : 0 < volume.real (Ω : Set Space3) := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [infConvCoercivityConst_def]
  exact lt_min (by positivity) (by positivity)

/-- On any open domain `Ω` with `0 < volume (Ω : Set Space3)` and `volume (Ω : Set Space3) < ∞`,
the data fidelity `infConvFidelity Ω g f` is strongly `2`-coercive in `L¹(Ω)` with explicit
positive constant `infConvCoercivityConst Ω`:
`((infConvCoercivityConst Ω * ‖g - l2ToL1 Ω f‖ ^ 2 : ℝ) : EReal) ≤ infConvFidelity Ω g f`. -/
theorem coercive_infConvFidelity {Ω : Opens Space3} (hpos : 0 < volume (Ω : Set Space3))
    (hfin : volume (Ω : Set Space3) < ∞) (f : LpSpace Ω 2) (g : LpSpace Ω 1) :
    ((infConvCoercivityConst Ω * ‖g - l2ToL1 Ω f‖ ^ 2 : ℝ) : EReal) ≤
      infConvFidelity Ω g f := by
  have hvpos : 0 < volume.real (Ω : Set Space3) := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [infConvFidelity_apply]
  refine le_iInf₂ fun v _ ↦ ?_
  by_cases htop : klDivergence Ω v g = ⊤
  · rw [htop, EReal.coe_add_top]; exact le_top
  lift klDivergence Ω v g to ℝ using ⟨htop, klDivergence_ne_bot Ω v g⟩ with k hk
  have hpinsk := norm_sub_sq_div_eight_le_klDivergence hfin v g
  rw [← hk, EReal.coe_le_coe_iff] at hpinsk
  have hl1_fv : ‖l2ToL1 Ω f - l2ToL1 Ω v‖ ^ 2 ≤
      volume.real (Ω : Set Space3) * ‖f - v‖ ^ 2 := by
    rw [← map_sub]
    have hcs := norm_l2ToL1_le hfin (f - v)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, Real.sq_sqrt hvpos.le] at hsq
    exact hsq
  have htri : ‖g - l2ToL1 Ω f‖ ≤ ‖l2ToL1 Ω f - l2ToL1 Ω v‖ + ‖g - l2ToL1 Ω v‖ := by
    calc ‖g - l2ToL1 Ω f‖ = ‖(g - l2ToL1 Ω v) - (l2ToL1 Ω f - l2ToL1 Ω v)‖ := by abel_nf
      _ ≤ ‖g - l2ToL1 Ω v‖ + ‖l2ToL1 Ω f - l2ToL1 Ω v‖ := norm_sub_le _ _
      _ = ‖l2ToL1 Ω f - l2ToL1 Ω v‖ + ‖g - l2ToL1 Ω v‖ := add_comm _ _
  have htri_sq : ‖g - l2ToL1 Ω f‖ ^ 2 ≤
      2 * ‖l2ToL1 Ω f - l2ToL1 Ω v‖ ^ 2 + 2 * ‖g - l2ToL1 Ω v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖l2ToL1 Ω f - l2ToL1 Ω v‖ - ‖g - l2ToL1 Ω v‖)]
  let C := infConvCoercivityConst Ω
  have hC1 : C ≤ 1 / (4 * volume.real (Ω : Set Space3)) := min_le_left _ _
  have hC2 : C ≤ 1 / 16 := min_le_right _ _
  have hC_pos : 0 < C := infConvCoercivityConst_pos hpos hfin
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hterm1 : 2 * C * ‖l2ToL1 Ω f - l2ToL1 Ω v‖ ^ 2 ≤ ‖f - v‖ ^ 2 / 2 := by
    calc 2 * C * ‖l2ToL1 Ω f - l2ToL1 Ω v‖ ^ 2
        ≤ 2 * (1 / (4 * volume.real (Ω : Set Space3))) *
            (volume.real (Ω : Set Space3) * ‖f - v‖ ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hC1 two_pos.le) hl1_fv (sq_nonneg _)
            (by positivity)
      _ = ‖f - v‖ ^ 2 / 2 := by field_simp [hvpos.ne']; ring
  have hterm2 : 2 * C * ‖g - l2ToL1 Ω v‖ ^ 2 ≤ k := by
    have : 2 * C * ‖g - l2ToL1 Ω v‖ ^ 2 ≤ ‖g - l2ToL1 Ω v‖ ^ 2 / 8 := by
      nlinarith [sq_nonneg ‖g - l2ToL1 Ω v‖]
    linarith
  nlinarith

/-- Symmetric `L²`-specialization of `coercive_infConvFidelity` when `f_bar : LpSpace Ω 2` is
embedded into `LpSpace Ω 1` in the first argument and `g : LpSpace Ω 2` is placed in the second
argument. -/
theorem coercive_infConvFidelity_symm {Ω : Opens Space3} (hpos : 0 < volume (Ω : Set Space3))
    (hfin : volume (Ω : Set Space3) < ∞) (f_bar g : LpSpace Ω 2) :
    ((infConvCoercivityConst Ω * ‖l2ToL1 Ω g - l2ToL1 Ω f_bar‖ ^ 2 : ℝ) : EReal) ≤
      infConvFidelity Ω (l2ToL1 Ω f_bar) g := by
  rw [norm_sub_rev]
  exact coercive_infConvFidelity hpos hfin g (l2ToL1 Ω f_bar)

/-- Existential strong `2`-coercivity of `infConvFidelity Ω` in `L¹(Ω)` on any nonempty
finite-volume open domain `Ω`. -/
theorem exists_pos_coercive_infConvFidelity {Ω : Opens Space3}
    (hpos : 0 < volume (Ω : Set Space3)) (hfin : volume (Ω : Set Space3) < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : LpSpace Ω 2) (g : LpSpace Ω 1),
      ((C * ‖g - l2ToL1 Ω f‖ ^ 2 : ℝ) : EReal) ≤ infConvFidelity Ω g f :=
  ⟨infConvCoercivityConst Ω, infConvCoercivityConst_pos hpos hfin,
    coercive_infConvFidelity hpos hfin⟩

/-! ### Zero-Fidelity Characterization, Noise Bound, and Strict Convexity -/

/-- For `0 < volume (Ω : Set Space3) < ∞` and `f ∈ l2ProbSimplex Ω`, `infConvFidelity Ω g f = 0`
if and only if `g = l2ToL1 Ω f`. -/
theorem infConvFidelity_eq_zero_iff {Ω : Opens Space3} (hpos : 0 < volume (Ω : Set Space3))
    (hfin : volume (Ω : Set Space3) < ∞) {f : LpSpace Ω 2} (hf : f ∈ l2ProbSimplex Ω)
    {g : LpSpace Ω 1} :
    infConvFidelity Ω g f = 0 ↔ g = l2ToL1 Ω f := by
  refine ⟨fun h0 ↦ ?_, fun hg_eq ↦ ?_⟩
  · have hcoerc := coercive_infConvFidelity hpos hfin f g
    rw [h0] at hcoerc
    have hle : infConvCoercivityConst Ω * ‖g - l2ToL1 Ω f‖ ^ 2 ≤ 0 :=
      EReal.coe_nonpos.mp hcoerc
    have hC_pos := infConvCoercivityConst_pos hpos hfin
    have hsq0 : ‖g - l2ToL1 Ω f‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖g - l2ToL1 Ω f‖]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · subst hg_eq
    refine le_antisymm ?_ (infConvFidelity_nonneg Ω (l2ToL1 Ω f) f)
    rw [infConvFidelity_apply]
    have hf_cone : f ∈ lpNonnegCone Ω 2 := (mem_l2ProbSimplex_iff.mp hf).1
    have hg_mem : l2ToL1 Ω f ∈ l1ProbSimplex Ω := (l2ToL1_mem_l1ProbSimplex_iff hfin).mpr hf
    have := isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex hf
    refine le_trans (biInf_le _ hf_cone) ?_
    rw [sub_self, norm_zero, klDivergence_of_mem hf hg_mem, densityMeasure_l2ToL1 hfin f,
      InformationTheory.klDiv_self]
    norm_num

/-- Sequential mixed-noise discrepancy bound: if `f = z_bar + w` with
`z_bar ∈ lpNonnegCone Ω 2`, `‖w‖ ≤ σ_G`, and `klDivergence Ω z_bar f_bar ≤ γ`, then
`infConvFidelity Ω f_bar f ≤ σ_G ^ 2 / 2 + γ`. -/
theorem infConvFidelity_le_mixed_noise {Ω : Opens Space3} {f_bar : LpSpace Ω 1}
    {f z_bar w : LpSpace Ω 2} {σ_G γ : ℝ} (hf_eq : f = z_bar + w)
    (hz : z_bar ∈ lpNonnegCone Ω 2) (hw : ‖w‖ ≤ σ_G)
    (hkl : klDivergence Ω z_bar f_bar ≤ (γ : EReal)) :
    infConvFidelity Ω f_bar f ≤ ((σ_G ^ 2 / 2 + γ : ℝ) : EReal) := by
  rw [infConvFidelity_apply]
  refine le_trans (biInf_le _ hz) ?_
  have hsub : f - z_bar = w := by rw [hf_eq, add_sub_cancel_left]
  have hnorm_sq : ‖f - z_bar‖ ^ 2 / 2 ≤ σ_G ^ 2 / 2 := by
    rw [hsub]
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    linarith
  rw [EReal.coe_add]
  exact add_le_add (EReal.coe_le_coe_iff.mpr hnorm_sq) hkl

/-- Every infimal-convolution minimizer `v = infConvMinimizer Ω g f` is strictly positive a.e. on
`{x ∈ Ω | 0 < g x}`. -/
private lemma ae_pos_infConvMinimizer_of_pos {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω)
    (f : LpSpace Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      0 < (g : Space3 → ℝ) x → 0 < (infConvMinimizer Ω g f : Space3 → ℝ) x := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let v := infConvMinimizer Ω g f
  have hv_mem : v ∈ l2ProbSimplex Ω := infConvMinimizer_mem_l2ProbSimplex hfin hg f
  have hkl_ne_top : klDivergence Ω v g ≠ ⊤ := by
    dsimp [v]; rw [infConvMinimizer_apply]
    exact TauCeti.apply_proximalMap_ne_top (isProper_klDivergence_left hfin hg)
      (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
      zero_lt_one f
  obtain ⟨vm, hvm_meas, hvm_ae, _⟩ := exists_measurable_ae_eq_lp v
  obtain ⟨gm, hgm_meas, hgm_ae, hμg_eq⟩ := exists_measurable_ae_eq_lp g
  obtain ⟨fm, hfm_meas, _, _⟩ := exists_measurable_ae_eq_lp f
  have hg_int : Integrable gm μ := (L1.integrable_coeFn g).congr hgm_ae
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ vm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv_mem).1, hvm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1, hgm_ae]
      with x h0 hx
    simpa [hx] using h0
  by_contra hnot_ae
  have hbad_pos : μ {x | 0 < gm x ∧ vm x ≤ 0} ≠ 0 := by
    intro hnull
    apply hnot_ae
    have hae_m : ∀ᵐ x ∂μ, 0 < gm x → 0 < vm x := by
      rw [ae_iff]; convert hnull using 2; ext x; simp [not_imp]
    filter_upwards [hae_m, hvm_ae, hgm_ae] with x himp hvx hgx
    rw [hvx, hgx]; exact himp
  have hiUnion : {x : Space3 | 0 < gm x ∧ vm x ≤ 0} =
      ⋃ m : ℕ, {x | (1 / (m + 1 : ℝ)) ≤ gm x ∧ gm x ≤ (m + 1 : ℝ) ∧
        |fm x| ≤ (m + 1 : ℝ) ∧ vm x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hgp, hvl⟩ ↦ ?_, fun ⟨m, hge, _, _, hvl⟩ ↦
      ⟨lt_of_lt_of_le (by positivity) hge, hvl⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (max (gm x)⁻¹ (max (gm x) |fm x|))
    have hm1 : (gm x)⁻¹ < (m + 1 : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_trans hm (by linarith))
    have hm2 : gm x ≤ (m + 1 : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_trans hm (by linarith)))
    have hm3 : |fm x| ≤ (m + 1 : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
        (lt_trans hm (by linarith)))
    refine ⟨m, ?_, hm2, hm3, hvl⟩
    rw [one_div]; exact inv_le_of_inv_le₀ hgp hm1.le
  have hex_m : ∃ m : ℕ, μ {x | (1 / (m + 1 : ℝ)) ≤ gm x ∧ gm x ≤ (m + 1 : ℝ) ∧
      |fm x| ≤ (m + 1 : ℝ) ∧ vm x ≤ 0} ≠ 0 := by
    by_contra hno; push Not at hno
    exact hbad_pos (by rw [hiUnion, measure_iUnion_null_iff]; exact hno)
  obtain ⟨m, hm_ne⟩ := hex_m
  let E : Set Space3 := {x | (1 / (m + 1 : ℝ)) ≤ gm x ∧ gm x ≤ (m + 1 : ℝ) ∧
    |fm x| ≤ (m + 1 : ℝ) ∧ vm x ≤ 0}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Ici.preimage hgm_meas).inter <|
      (measurableSet_Iic.preimage hgm_meas).inter <|
        (measurableSet_Iic.preimage (continuous_abs.measurable.comp hfm_meas)).inter
          (measurableSet_Iic.preimage hvm_meas)
  have hE_fin : μ E ≠ ∞ := measure_ne_top μ E
  have hμE_pos : 0 < μ.real E := ENNReal.toReal_pos hm_ne hE_fin
  have h1E_lp : MemLp (E.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 hE_meas.nullMeasurableSet 1 (Or.inr hE_fin)
  let indE : LpSpace Ω 2 := h1E_lp.toLp (E.indicator fun _ ↦ (1 : ℝ))
  have hindE_ae : (indE : Space3 → ℝ) =ᵐ[μ] E.indicator fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp h1E_lp
  rw [klDivergence_of_mem hv_mem hg] at hkl_ne_top
  have hkl_fin : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) ≠ ∞ := by
    rwa [ne_eq, EReal.coe_ennreal_eq_top_iff] at hkl_ne_top
  obtain ⟨hac, _⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl_fin
  obtain ⟨himp_vg, hlin_vg⟩ := klDiv_densityMeasure_eq_lintegral hv_mem hg hac
  let kvg : Space3 → ℝ := fun x ↦ gm x * InformationTheory.klFun (vm x / gm x)
  have hkvg_meas : Measurable kvg :=
    hgm_meas.mul (InformationTheory.measurable_klFun.comp (hvm_meas.div hgm_meas))
  have hkvg_nn : ∀ᵐ x ∂μ, 0 ≤ kvg x := by
    filter_upwards [hv_nn, hg_nn] with x hv0 hg0
    exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
  have hkvg_int : Integrable kvg μ := by
    refine ⟨hkvg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hkvg_nn).mpr ?_⟩
    have hlin' : ∫⁻ x, ENNReal.ofReal (kvg x) ∂μ =
        InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) := by
      rw [hlin_vg]; refine lintegral_congr_ae ?_
      filter_upwards [hvm_ae, hgm_ae] with x hvx hgx; simp [kvg, hvx, hgx]
    rw [hlin']; exact hkl_fin.lt_top
  let K_lin : ℝ := μ.real E + ‖f - v‖ * (μ.real E * ‖v‖ + ‖indE‖) +
    (‖indE‖ + μ.real E * ‖v‖) ^ 2 / 2
  let ε : ℝ := min (1 / (2 * (μ.real E + 1)))
    (min (1 / 2) ((m + 1 : ℝ)⁻¹ * Real.exp (-(K_lin + 1) / μ.real E)))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_half : ε * μ.real E ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (μ.real E + 1)) := min_le_left _ _
    have h2 : (1 / (2 * (μ.real E + 1))) * μ.real E ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 hμE_pos.le) h2
  let δ : ℝ := ε * μ.real E
  have hδ_pos : 0 < δ := mul_pos hε_pos hμE_pos
  have h1δ_pos : 0 < 1 - δ := by dsimp [δ]; linarith
  let v_ε : LpSpace Ω 2 := (1 - δ) • v + ε • indE
  have hvε_ae : (v_ε : Space3 → ℝ) =ᵐ[μ]
      fun x ↦ (1 - δ) * vm x + ε * E.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_add ((1 - δ) • v) (ε • indE), Lp.coeFn_smul (1 - δ) v,
      Lp.coeFn_smul ε indE, hvm_ae, hindE_ae] with x hadd hs1 hs2 hvx hix
    rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hvx, hix]
  have hvε_mem : v_ε ∈ l2ProbSimplex Ω := by
    rw [mem_l2ProbSimplex_iff, mem_lpNonnegCone_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hvε_ae, hv_nn] with x hx hv0
      rw [hx]
      have hi0 : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x := indicator_nonneg (fun _ _ ↦ zero_le_one) x
      positivity
    · have hint1 : Integrable (fun x ↦ (1 - δ) * vm x) μ :=
        ((integrableOn_of_mem_l2ProbSimplex hv_mem).congr hvm_ae).const_mul (1 - δ)
      have hint2 : Integrable (fun x ↦ ε * E.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
        (h1E_lp.integrable one_le_two).const_mul ε
      rw [integral_congr_ae hvε_ae, integral_add hint1 hint2, integral_const_mul,
        integral_const_mul, ← integral_congr_ae hvm_ae, (mem_l2ProbSimplex_iff.mp hv_mem).2,
        integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
      dsimp [δ]; ring
  have hac_ε : densityMeasure Ω v_ε ≪ densityMeasure Ω g := by
    rw [densityMeasure_congr_ae hvε_ae, hμg_eq]
    refine absolutelyContinuous_densityMeasure_of_ae_imp
      ((hvm_meas.const_mul _).add ((measurable_const.indicator hE_meas).const_mul _)) hgm_meas ?_
    filter_upwards [himp_vg, hvm_ae, hgm_ae] with x himp hvx hgx hgm_le
    have hvm_le : vm x ≤ 0 := by rw [← hvx]; exact himp (by rwa [hgx])
    have hxE : x ∉ E := fun hx ↦ by
      have : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      linarith [hx.1]
    simp only [hxE, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos h1δ_pos.le hvm_le
  let kvε : Space3 → ℝ := fun x ↦
    gm x * InformationTheory.klFun
      (((1 - δ) * vm x + ε * E.indicator (fun _ ↦ (1 : ℝ)) x) / gm x)
  have hkvε_meas : Measurable kvε :=
    hgm_meas.mul (InformationTheory.measurable_klFun.comp
      (((hvm_meas.const_mul _).add ((measurable_const.indicator hE_meas).const_mul _)).div
        hgm_meas))
  have hkvε_ae_le : ∀ᵐ x ∂μ, kvε x ≤
      (1 - δ) * kvg x + δ * gm x + E.indicator (fun y ↦ ε * Real.log (ε / gm y) +
        gm y - ε) x - E.indicator (fun y ↦ gm y) x := by
    filter_upwards [hv_nn, hg_nn] with x hv0 hg0
    by_cases hxE : x ∈ E
    · have hvm0 : vm x = 0 := le_antisymm hxE.2.2.2 hv0
      have hgm_pos : 0 < gm x := lt_of_lt_of_le (by positivity) hxE.1
      simp only [kvε, kvg, hxE, indicator_of_mem, hvm0, mul_zero, zero_add, mul_one, zero_div,
        InformationTheory.klFun_zero]
      rw [InformationTheory.klFun_apply]
      have hcalc : gm x * (ε / gm x * Real.log (ε / gm x) + 1 - ε / gm x) =
          ε * Real.log (ε / gm x) + gm x - ε := by field_simp [hgm_pos.ne']
      rw [hcalc]; linarith
    · simp only [kvε, kvg, hxE, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero,
        sub_zero]
      rcases lt_or_eq_of_le hg0 with hgm_pos | hgm0
      · have hconv_kl := InformationTheory.convexOn_klFun.2 (mem_Ici.mpr (div_nonneg hv0 hg0))
          (mem_Ici.mpr le_rfl) h1δ_pos.le hδ_pos.le (by ring : (1 - δ) + δ = 1)
        simp only [smul_eq_mul, mul_zero, add_zero, InformationTheory.klFun_zero, mul_one]
          at hconv_kl
        have hdiv : (1 - δ) * vm x / gm x = (1 - δ) * (vm x / gm x) := by ring
        rw [hdiv]
        have := mul_le_mul_of_nonneg_left hconv_kl hg0
        linarith
      · simp [← hgm0]
  have hkvε_nn : ∀ᵐ x ∂μ, 0 ≤ kvε x := by
    filter_upwards [hv_nn, hg_nn] with x hv0 hg0
    have hnum : 0 ≤ (1 - δ) * vm x + ε * E.indicator (fun _ ↦ (1 : ℝ)) x := by
      have hi0 : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x := indicator_nonneg (fun _ _ ↦ zero_le_one) x
      positivity
    exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hnum hg0))
  have hE_log_bound : ∀ x ∈ E,
      ε * Real.log (ε / gm x) + gm x - ε ≤ gm x - ε * (K_lin + 1) / μ.real E := by
    intro x hxE
    have hgm_ge : 1 / (m + 1 : ℝ) ≤ gm x := hxE.1
    have hgm_pos : 0 < gm x := lt_of_lt_of_le (by positivity) hgm_ge
    have hε_exp : ε ≤ (m + 1 : ℝ)⁻¹ * Real.exp (-(K_lin + 1) / μ.real E) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hrat : ε / gm x ≤ Real.exp (-(K_lin + 1) / μ.real E) := by
      rw [div_le_iff₀ hgm_pos]
      have h1 : (m + 1 : ℝ)⁻¹ ≤ gm x := by rwa [one_div] at hgm_ge
      calc ε ≤ (m + 1 : ℝ)⁻¹ * Real.exp (-(K_lin + 1) / μ.real E) := hε_exp
        _ ≤ Real.exp (-(K_lin + 1) / μ.real E) * gm x := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hlog : Real.log (ε / gm x) ≤ -(K_lin + 1) / μ.real E := by
      have := Real.log_le_log (div_pos hε_pos hgm_pos) hrat
      rwa [Real.log_exp] at this
    have hmul := mul_le_mul_of_nonneg_left hlog hε_pos.le
    have : ε * (-(K_lin + 1) / μ.real E) = -(ε * (K_lin + 1) / μ.real E) := by ring
    linarith
  have hkvε_dom : ∀ᵐ x ∂μ, kvε x ≤ (1 - δ) * kvg x + δ * gm x +
      E.indicator (fun _ ↦ -(ε * (K_lin + 1) / μ.real E)) x := by
    filter_upwards [hkvε_ae_le] with x hx
    by_cases hxE : x ∈ E
    · simp only [hxE, indicator_of_mem] at hx ⊢
      linarith [hE_log_bound x hxE]
    · simp only [hxE, not_false_eq_true, indicator_of_notMem] at hx ⊢
      linarith
  have h12_int : Integrable (fun x ↦ (1 - δ) * kvg x + δ * gm x) μ :=
    (hkvg_int.const_mul (1 - δ)).add (hg_int.const_mul δ)
  have h3_int : Integrable (fun x ↦ E.indicator (fun _ ↦ -(ε * (K_lin + 1) / μ.real E)) x) μ :=
    integrable_indicator_iff hE_meas |>.mpr (integrableOn_const hE_fin)
  have hdom_int : Integrable (fun x ↦ (1 - δ) * kvg x + δ * gm x +
      E.indicator (fun _ ↦ -(ε * (K_lin + 1) / μ.real E)) x) μ :=
    h12_int.add h3_int
  have hkvε_int : Integrable kvε μ := by
    refine hdom_int.abs.mono' hkvε_meas.aestronglyMeasurable ?_
    filter_upwards [hkvε_nn, hkvε_dom] with x h0 hle
    rw [Real.norm_of_nonneg h0]
    exact le_trans hle (le_abs_self _)
  have hkl_ε_eq : klDivergence Ω v_ε g = ((∫ x, kvε x ∂μ : ℝ) : EReal) := by
    obtain ⟨_, hlin_ε⟩ := klDiv_densityMeasure_eq_lintegral hvε_mem hg hac_ε
    have hlin_eq : InformationTheory.klDiv (densityMeasure Ω v_ε) (densityMeasure Ω g) =
        ENNReal.ofReal (∫ x, kvε x ∂μ) := by
      rw [hlin_ε, ofReal_integral_eq_lintegral_ofReal hkvε_int hkvε_nn]
      refine lintegral_congr_ae ?_
      filter_upwards [hvε_ae, hgm_ae] with x hvx hgx; simp [kvε, hvx, hgx]
    rw [klDivergence_of_mem hvε_mem hg, hlin_eq, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg_of_ae hkvε_nn)]
  have hkl_v_eq : klDivergence Ω v g = ((∫ x, kvg x ∂μ : ℝ) : EReal) := by
    have hlin_eq : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) =
        ENNReal.ofReal (∫ x, kvg x ∂μ) := by
      rw [hlin_vg, ofReal_integral_eq_lintegral_ofReal hkvg_int hkvg_nn]
      refine lintegral_congr_ae ?_
      filter_upwards [hvm_ae, hgm_ae] with x hvx hgx; simp [kvg, hvx, hgx]
    rw [klDivergence_of_mem hv_mem hg, hlin_eq, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg_of_ae hkvg_nn)]
  have hint_kvε_le : ∫ x, kvε x ∂μ ≤ ∫ x, kvg x ∂μ + δ - ε * (K_lin + 1) := by
    calc ∫ x, kvε x ∂μ
        ≤ ∫ x, ((1 - δ) * kvg x + δ * gm x +
            E.indicator (fun _ ↦ -(ε * (K_lin + 1) / μ.real E)) x) ∂μ :=
          integral_mono_ae hkvε_int hdom_int hkvε_dom
      _ = (1 - δ) * ∫ x, kvg x ∂μ + δ * ∫ x, gm x ∂μ +
            ∫ x, E.indicator (fun _ ↦ -(ε * (K_lin + 1) / μ.real E)) x ∂μ := by
          rw [integral_add h12_int h3_int,
            integral_add (hkvg_int.const_mul (1 - δ)) (hg_int.const_mul δ),
            integral_const_mul, integral_const_mul]
      _ = (1 - δ) * ∫ x, kvg x ∂μ + δ - ε * (K_lin + 1) := by
          rw [← integral_congr_ae hgm_ae, (mem_l1ProbSimplex_iff.mp hg).2, mul_one,
            integral_indicator_const _ hE_meas, smul_eq_mul]
          have : μ.real E * -(ε * (K_lin + 1) / μ.real E) = -(ε * (K_lin + 1)) := by
            field_simp [hμE_pos.ne']
          linarith
      _ ≤ ∫ x, kvg x ∂μ + δ - ε * (K_lin + 1) := by
          have hkvg_int_nn : 0 ≤ ∫ x, kvg x ∂μ := integral_nonneg_of_ae hkvg_nn
          nlinarith
  have hnorm_diff : ‖f - v_ε‖ ^ 2 / 2 ≤ ‖f - v‖ ^ 2 / 2 + ε * K_lin - δ := by
    let Δ : LpSpace Ω 2 := ε • (indE - μ.real E • v)
    have hsub_eq : f - v_ε = (f - v) - Δ := by
      dsimp [v_ε, Δ, δ]
      rw [smul_sub, sub_smul, one_smul, mul_smul]; abel
    have hΔ_norm : ‖Δ‖ ≤ ε * (‖indE‖ + μ.real E * ‖v‖) := by
      dsimp [Δ]
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      calc ‖indE - μ.real E • v‖ ≤ ‖indE‖ + ‖μ.real E • v‖ := norm_sub_le _ _
        _ = ‖indE‖ + μ.real E * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hμE_pos.le]
    have hexp : ‖f - v_ε‖ ^ 2 / 2 =
        ‖f - v‖ ^ 2 / 2 - ⟪f - v, Δ⟫ + ‖Δ‖ ^ 2 / 2 := by
      rw [hsub_eq, norm_sub_sq_real]; ring
    have hinner : -⟪f - v, Δ⟫ ≤ ‖f - v‖ * ‖Δ‖ := by
      calc -⟪f - v, Δ⟫ ≤ |⟪f - v, Δ⟫| := neg_le_abs _
        _ ≤ ‖f - v‖ * ‖Δ‖ := abs_real_inner_le_norm _ _
    have hε_le1 : ε ≤ 1 := by
      linarith [show ε ≤ 1 / 2 from le_trans (min_le_right _ _) (min_le_left _ _)]
    have hΔ_sq : ‖Δ‖ ^ 2 / 2 ≤ ε * ((‖indE‖ + μ.real E * ‖v‖) ^ 2 / 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg Δ) hΔ_norm 2
      rw [mul_pow] at hsq
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [sq_nonneg (‖indE‖ + μ.real E * ‖v‖)]
    have hfv_Δ : ‖f - v‖ * ‖Δ‖ ≤ ε * (‖f - v‖ * (μ.real E * ‖v‖ + ‖indE‖)) := by
      have := mul_le_mul_of_nonneg_left hΔ_norm (norm_nonneg (f - v))
      linarith
    rw [hexp]; dsimp [K_lin, δ]; linarith
  have hstrict : ((‖f - v_ε‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v_ε g <
      ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g := by
    rw [hkl_ε_eq, hkl_v_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have hmin : ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g ≤
      ((‖f - v_ε‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v_ε g := by
    rw [← infConvFidelity_eq_at_infConvMinimizer hfin hg f, infConvFidelity_apply]
    exact biInf_le _ (mem_l2ProbSimplex_iff.mp hvε_mem).1
  exact not_lt_of_ge hmin hstrict

/-- Strict convexity of `g ↦ infConvFidelity Ω g f` on `l1ProbSimplex Ω`: on a finite-volume
open domain `Ω`, if `g₁ ≠ g₂` in `l1ProbSimplex Ω` and `θ ∈ (0, 1)`, then
`infConvFidelity Ω ((1 - θ) • g₁ + θ • g₂) f` is strictly less than the convex combination of
`infConvFidelity Ω g₁ f` and `infConvFidelity Ω g₂ f`. -/
theorem strictConvex_infConvFidelity_left {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g₁ g₂ : LpSpace Ω 1}
    (hg₁ : g₁ ∈ l1ProbSimplex Ω) (hg₂ : g₂ ∈ l1ProbSimplex Ω) (hne : g₁ ≠ g₂)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (f : LpSpace Ω 2) :
    infConvFidelity Ω ((1 - θ) • g₁ + θ • g₂) f <
      ((1 - θ : ℝ) : EReal) * infConvFidelity Ω g₁ f +
        ((θ : ℝ) : EReal) * infConvFidelity Ω g₂ f := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have ha : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hb : 0 < θ := hθ.1
  have hab : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  let v₁ := infConvMinimizer Ω g₁ f
  let v₂ := infConvMinimizer Ω g₂ f
  have hv₁_mem : v₁ ∈ l2ProbSimplex Ω := infConvMinimizer_mem_l2ProbSimplex hfin hg₁ f
  have hv₂_mem : v₂ ∈ l2ProbSimplex Ω := infConvMinimizer_mem_l2ProbSimplex hfin hg₂ f
  have hkl₁_top : klDivergence Ω v₁ g₁ ≠ ⊤ := by
    dsimp [v₁]; rw [infConvMinimizer_apply]
    exact TauCeti.apply_proximalMap_ne_top (isProper_klDivergence_left hfin hg₁)
      (convex_epigraph_klDivergence_left Ω g₁) (lowerSemicontinuous_klDivergence_left hfin g₁)
      zero_lt_one f
  have hkl₂_top : klDivergence Ω v₂ g₂ ≠ ⊤ := by
    dsimp [v₂]; rw [infConvMinimizer_apply]
    exact TauCeti.apply_proximalMap_ne_top (isProper_klDivergence_left hfin hg₂)
      (convex_epigraph_klDivergence_left Ω g₂) (lowerSemicontinuous_klDivergence_left hfin g₂)
      zero_lt_one f
  by_cases hv_ne : v₁ ≠ v₂
  · let v_θ := (1 - θ) • v₁ + θ • v₂
    have hvθ_cone : v_θ ∈ lpNonnegCone Ω 2 :=
      convex_lpNonnegCone Ω 2 (mem_l2ProbSimplex_iff.mp hv₁_mem).1
        (mem_l2ProbSimplex_iff.mp hv₂_mem).1 ha.le hb.le hab
    have hnorm_strict : ‖f - v_θ‖ ^ 2 / 2 <
        (1 - θ) * (‖f - v₁‖ ^ 2 / 2) + θ * (‖f - v₂‖ ^ 2 / 2) := by
      have hid : ‖f - v_θ‖ ^ 2 = (1 - θ) * ‖f - v₁‖ ^ 2 + θ * ‖f - v₂‖ ^ 2 -
          (1 - θ) * θ * ‖v₁ - v₂‖ ^ 2 := by
        have hsub : f - v_θ = (1 - θ) • (f - v₁) + θ • (f - v₂) := by
          calc f - v_θ = ((1 - θ) • f + θ • f) - ((1 - θ) • v₁ + θ • v₂) := by
                rw [← add_smul, hab, one_smul]
            _ = (1 - θ) • (f - v₁) + θ • (f - v₂) := by
                rw [smul_sub, smul_sub]; abel
        have hsub_sq : ‖f - v_θ‖ ^ 2 =
            (1 - θ) ^ 2 * ‖f - v₁‖ ^ 2 + 2 * (1 - θ) * θ * ⟪f - v₁, f - v₂⟫ +
              θ ^ 2 * ‖f - v₂‖ ^ 2 := by
          rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
            Real.norm_of_nonneg hb.le, mul_pow, mul_pow, real_inner_smul_left,
            real_inner_smul_right]
          ring
        have h12_sq : ‖v₁ - v₂‖ ^ 2 =
            ‖f - v₂‖ ^ 2 - 2 * ⟪f - v₁, f - v₂⟫ + ‖f - v₁‖ ^ 2 := by
          have hv12 : v₁ - v₂ = (f - v₂) - (f - v₁) := by abel
          rw [hv12, norm_sub_sq_real, real_inner_comm (f - v₂) (f - v₁)]
        rw [hsub_sq, h12_sq]; ring
      have hpos_diff : 0 < ‖v₁ - v₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hv_ne)
      have hprod_pos : 0 < (1 - θ) * θ * ‖v₁ - v₂‖ ^ 2 := by positivity
      linarith
    have hkl_le := klDivergence_smul_add_smul_le (v₁ := v₁) (v₂ := v₂) (g₁ := g₁) (g₂ := g₂)
      ha hb hab
    lift klDivergence Ω v₁ g₁ to ℝ using ⟨hkl₁_top, klDivergence_ne_bot Ω v₁ g₁⟩ with k₁ hk₁
    lift klDivergence Ω v₂ g₂ to ℝ using ⟨hkl₂_top, klDivergence_ne_bot Ω v₂ g₂⟩ with k₂ hk₂
    have hkl_θ_top : klDivergence Ω v_θ ((1 - θ) • g₁ + θ • g₂) ≠ ⊤ := by
      intro ht; rw [ht, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hkl_le
      exact EReal.coe_ne_top _ (top_le_iff.mp hkl_le)
    lift klDivergence Ω v_θ ((1 - θ) • g₁ + θ • g₂) to ℝ using
      ⟨hkl_θ_top, klDivergence_ne_bot _ _ _⟩ with kθ hkθ
    have hkl_le' : kθ ≤ (1 - θ) * k₁ + θ * k₂ := by
      rw [← EReal.coe_le_coe_iff, hkθ, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
      exact hkl_le
    rw [infConvFidelity_eq_at_infConvMinimizer hfin hg₁ f,
      infConvFidelity_eq_at_infConvMinimizer hfin hg₂ f]
    change infConvFidelity Ω ((1 - θ) • g₁ + θ • g₂) f <
      ((1 - θ : ℝ) : EReal) * (((‖f - v₁‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v₁ g₁) +
        ((θ : ℝ) : EReal) * (((‖f - v₂‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v₂ g₂)
    rw [← hk₁, ← hk₂, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add]
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr (show
      ‖f - v_θ‖ ^ 2 / 2 + kθ <
        (1 - θ) * (‖f - v₁‖ ^ 2 / 2 + k₁) + θ * (‖f - v₂‖ ^ 2 / 2 + k₂) by linarith))
    rw [infConvFidelity_apply]
    refine le_trans (biInf_le _ hvθ_cone) ?_
    rw [← hkθ, EReal.coe_add]
  · push Not at hv_ne
    let v := v₁
    have hv₂_eq : v₂ = v := hv_ne.symm
    have hae_pos₁ := ae_pos_infConvMinimizer_of_pos hfin hg₁ f
    have hae_pos₂ := ae_pos_infConvMinimizer_of_pos hfin hg₂ f
    change ∀ᵐ x ∂μ, 0 < (g₁ : Space3 → ℝ) x → 0 < (v : Space3 → ℝ) x at hae_pos₁
    change ∀ᵐ x ∂μ, 0 < (g₂ : Space3 → ℝ) x → 0 < (v₂ : Space3 → ℝ) x at hae_pos₂
    rw [hv₂_eq] at hae_pos₂ hkl₂_top
    rw [klDivergence_of_mem hv₁_mem hg₁] at hkl₁_top
    rw [klDivergence_of_mem hv₁_mem hg₂] at hkl₂_top
    have hfin₁ : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g₁) ≠ ∞ := by
      rwa [ne_eq, EReal.coe_ennreal_eq_top_iff] at hkl₁_top
    have hfin₂ : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g₂) ≠ ∞ := by
      rwa [ne_eq, EReal.coe_ennreal_eq_top_iff] at hkl₂_top
    obtain ⟨hac₁, _⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin₁
    obtain ⟨hac₂, _⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin₂
    obtain ⟨himp₁, hlin₁⟩ := klDiv_densityMeasure_eq_lintegral hv₁_mem hg₁ hac₁
    obtain ⟨himp₂, hlin₂⟩ := klDiv_densityMeasure_eq_lintegral hv₁_mem hg₂ hac₂
    let g_θ := (1 - θ) • g₁ + θ • g₂
    have hgθ_mem : g_θ ∈ l1ProbSimplex Ω := convex_l1ProbSimplex Ω hg₁ hg₂ ha.le hb.le hab
    have hgθ_ae : (g_θ : Space3 → ℝ) =ᵐ[μ] fun x ↦ (1 - θ) * g₁ x + θ * g₂ x := by
      filter_upwards [Lp.coeFn_add ((1 - θ) • g₁) (θ • g₂), Lp.coeFn_smul (1 - θ) g₁,
        Lp.coeFn_smul θ g₂] with x hadd hs1 hs2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hv_nn : ∀ᵐ x ∂μ, 0 ≤ (v : Space3 → ℝ) x :=
      mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv₁_mem).1
    have hg₁_nn : ∀ᵐ x ∂μ, 0 ≤ (g₁ : Space3 → ℝ) x :=
      mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg₁).1
    have hg₂_nn : ∀ᵐ x ∂μ, 0 ≤ (g₂ : Space3 → ℝ) x :=
      mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg₂).1
    have hac_θ : densityMeasure Ω v ≪ densityMeasure Ω g_θ := by
      obtain ⟨vm, hvm_meas, hvm_ae, hμv_eq⟩ := exists_measurable_ae_eq_lp v
      obtain ⟨gmθ, hgmθ_meas, hgmθ_ae, hμgθ_eq⟩ := exists_measurable_ae_eq_lp g_θ
      rw [hμv_eq, hμgθ_eq]
      refine absolutelyContinuous_densityMeasure_of_ae_imp hvm_meas hgmθ_meas ?_
      filter_upwards [hvm_ae, hgmθ_ae, hgθ_ae, hg₁_nn, hg₂_nn, himp₁]
        with x hvx hgθx hgθ_sum hg10 hg20 himp hle
      rw [← hvx]
      have hsum_le : (1 - θ) * (g₁ : Space3 → ℝ) x + θ * (g₂ : Space3 → ℝ) x ≤ 0 := by
        rwa [← hgθ_sum, hgθx]
      have hg1_le : (g₁ : Space3 → ℝ) x ≤ 0 := by nlinarith
      exact himp hg1_le
    obtain ⟨_, hlin_θ⟩ := klDiv_densityMeasure_eq_lintegral hv₁_mem hgθ_mem hac_θ
    let k₁ : Space3 → ℝ := fun x ↦
      (g₁ : Space3 → ℝ) x * InformationTheory.klFun ((v : Space3 → ℝ) x / (g₁ : Space3 → ℝ) x)
    let k₂ : Space3 → ℝ := fun x ↦
      (g₂ : Space3 → ℝ) x * InformationTheory.klFun ((v : Space3 → ℝ) x / (g₂ : Space3 → ℝ) x)
    let kθ : Space3 → ℝ := fun x ↦
      (g_θ : Space3 → ℝ) x * InformationTheory.klFun ((v : Space3 → ℝ) x / (g_θ : Space3 → ℝ) x)
    have hk₁_nn : ∀ᵐ x ∂μ, 0 ≤ k₁ x := by
      filter_upwards [hv_nn, hg₁_nn] with x hv0 hg0
      exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
    have hk₂_nn : ∀ᵐ x ∂μ, 0 ≤ k₂ x := by
      filter_upwards [hv_nn, hg₂_nn] with x hv0 hg0
      exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
    have hkθ_nn : ∀ᵐ x ∂μ, 0 ≤ kθ x := by
      filter_upwards [hv_nn, mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hgθ_mem).1]
        with x hv0 hg0
      exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
    have hk₁_int : Integrable k₁ μ := by
      refine ⟨((Lp.aestronglyMeasurable g₁).aemeasurable.mul
        (InformationTheory.measurable_klFun.comp_aemeasurable
          ((Lp.aestronglyMeasurable v).aemeasurable.div
            (Lp.aestronglyMeasurable g₁).aemeasurable))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hk₁_nn]
      exact (hlin₁ ▸ hfin₁).lt_top
    have hk₂_int : Integrable k₂ μ := by
      refine ⟨((Lp.aestronglyMeasurable g₂).aemeasurable.mul
        (InformationTheory.measurable_klFun.comp_aemeasurable
          ((Lp.aestronglyMeasurable v).aemeasurable.div
            (Lp.aestronglyMeasurable g₂).aemeasurable))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hk₂_nn]
      exact (hlin₂ ▸ hfin₂).lt_top
    have hk_pt : ∀ᵐ x ∂μ, kθ x ≤ (1 - θ) * k₁ x + θ * k₂ x ∧
        ((g₁ : Space3 → ℝ) x ≠ (g₂ : Space3 → ℝ) x → kθ x < (1 - θ) * k₁ x + θ * k₂ x) := by
      filter_upwards [hgθ_ae, hv_nn, hg₁_nn, hg₂_nn, hae_pos₁, hae_pos₂, himp₁, himp₂]
        with x hgθx hv0 hg10 hg20 hpos1 hpos2 himp1 himp2
      have hpos_iff : 0 < (g₁ : Space3 → ℝ) x ↔ 0 < (g₂ : Space3 → ℝ) x := by
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · by_contra h2; push Not at h2; linarith [hpos1 h1, himp2 h2]
        · by_contra h1; push Not at h1; linarith [hpos2 h2, himp1 h1]
      by_cases hg1_pos : 0 < (g₁ : Space3 → ℝ) x
      · have hg2_pos : 0 < (g₂ : Space3 → ℝ) x := hpos_iff.mp hg1_pos
        have hv_pos : 0 < (v : Space3 → ℝ) x := hpos1 hg1_pos
        have hy₁ : 0 < (1 - θ) * (g₁ : Space3 → ℝ) x := mul_pos ha hg1_pos
        have hy₂ : 0 < θ * (g₂ : Space3 → ℝ) x := mul_pos hb hg2_pos
        have hpersp_le := InformationTheory.mul_klFun_div_add_le
          (x₁ := (1 - θ) * (v : Space3 → ℝ) x) (x₂ := θ * (v : Space3 → ℝ) x)
          (mul_nonneg ha.le hv0) (mul_nonneg hb.le hv0) hy₁ hy₂
        have hrat1 : (1 - θ) * (v : Space3 → ℝ) x / ((1 - θ) * (g₁ : Space3 → ℝ) x) =
            (v : Space3 → ℝ) x / (g₁ : Space3 → ℝ) x :=
          mul_div_mul_left _ _ ha.ne'
        have hrat2 : θ * (v : Space3 → ℝ) x / (θ * (g₂ : Space3 → ℝ) x) =
            (v : Space3 → ℝ) x / (g₂ : Space3 → ℝ) x :=
          mul_div_mul_left _ _ hb.ne'
        have hsum_v : (1 - θ) * (v : Space3 → ℝ) x + θ * (v : Space3 → ℝ) x =
            (v : Space3 → ℝ) x := by linarith
        simp only [kθ, k₁, k₂, hgθx]
        rw [hsum_v, hrat1, hrat2] at hpersp_le
        refine ⟨by linarith, fun hne_x ↦ ?_⟩
        have hcross_ne : ((1 - θ) * (v : Space3 → ℝ) x) * (θ * (g₂ : Space3 → ℝ) x) ≠
            (θ * (v : Space3 → ℝ) x) * ((1 - θ) * (g₁ : Space3 → ℝ) x) := by
          intro heq
          apply hne_x
          have hsub0 : (1 - θ) * θ * (v : Space3 → ℝ) x *
              ((g₂ : Space3 → ℝ) x - (g₁ : Space3 → ℝ) x) = 0 := by linear_combination heq
          rcases mul_eq_zero.mp hsub0 with h0 | hdiff
          · exfalso
            have : 0 < (1 - θ) * θ * (v : Space3 → ℝ) x := by positivity
            linarith
          · linarith
        have hpersp_lt := InformationTheory.mul_klFun_div_add_lt_of_ne
          (mul_nonneg ha.le hv0) (mul_nonneg hb.le hv0) hy₁ hy₂ hcross_ne
        rw [hsum_v, hrat1, hrat2] at hpersp_lt
        linarith
      · push Not at hg1_pos
        have hg2_le : (g₂ : Space3 → ℝ) x ≤ 0 := by
          by_contra h2; push Not at h2; exact not_lt_of_ge hg1_pos (hpos_iff.mpr h2)
        have hg1_z : (g₁ : Space3 → ℝ) x = 0 := le_antisymm hg1_pos hg10
        have hg2_z : (g₂ : Space3 → ℝ) x = 0 := le_antisymm hg2_le hg20
        refine ⟨?_, fun hne_x ↦ (hne_x (by rw [hg1_z, hg2_z])).elim⟩
        simp [kθ, k₁, k₂, hgθx, hg1_z, hg2_z]
    have hdom_θ : Integrable (fun x ↦ (1 - θ) * k₁ x + θ * k₂ x) μ :=
      (hk₁_int.const_mul (1 - θ)).add (hk₂_int.const_mul θ)
    have hkθ_int : Integrable kθ μ := by
      refine hdom_θ.mono' (((Lp.aestronglyMeasurable g_θ).aemeasurable.mul
        (InformationTheory.measurable_klFun.comp_aemeasurable
          ((Lp.aestronglyMeasurable v).aemeasurable.div
            (Lp.aestronglyMeasurable g_θ).aemeasurable))).aestronglyMeasurable) ?_
      filter_upwards [hkθ_nn, hk_pt] with x h0 hpt
      rw [Real.norm_of_nonneg h0]
      exact hpt.1
    have hdiff_nn : 0 ≤ᵐ[μ] fun x ↦ (1 - θ) * k₁ x + θ * k₂ x - kθ x := by
      filter_upwards [hk_pt] with x hpt
      simp only [Pi.zero_apply]
      exact sub_nonneg.mpr hpt.1
    have hsupp_pos : 0 < μ (Function.support fun x ↦ (1 - θ) * k₁ x + θ * k₂ x - kθ x) := by
      by_contra hle0
      have hnull : μ (Function.support fun x ↦ (1 - θ) * k₁ x + θ * k₂ x - kθ x) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hle0)
      have hae_eq0 : ∀ᵐ x ∂μ, (1 - θ) * k₁ x + θ * k₂ x - kθ x = 0 := by
        rw [ae_iff]; exact hnull
      have hg_ae_eq : (g₁ : Space3 → ℝ) =ᵐ[μ] (g₂ : Space3 → ℝ) := by
        filter_upwards [hae_eq0, hk_pt] with x hx0 hpt
        by_contra hne_x
        have := hpt.2 hne_x
        linarith
      exact hne (Lp.ext_iff.mpr hg_ae_eq)
    have hint_pos : 0 < ∫ x, ((1 - θ) * k₁ x + θ * k₂ x - kθ x) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hdom_θ.sub hkθ_int)).mpr hsupp_pos
    have hint_lt : ∫ x, kθ x ∂μ < (1 - θ) * ∫ x, k₁ x ∂μ + θ * ∫ x, k₂ x ∂μ := by
      rw [integral_sub hdom_θ hkθ_int, integral_add (hk₁_int.const_mul _) (hk₂_int.const_mul _),
        integral_const_mul, integral_const_mul] at hint_pos
      linarith
    have hkl₁_eq : klDivergence Ω v g₁ = ((∫ x, k₁ x ∂μ : ℝ) : EReal) := by
      rw [klDivergence_of_mem hv₁_mem hg₁, hlin₁,
        ← ofReal_integral_eq_lintegral_ofReal hk₁_int hk₁_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg_of_ae hk₁_nn)]
    have hkl₂_eq : klDivergence Ω v g₂ = ((∫ x, k₂ x ∂μ : ℝ) : EReal) := by
      rw [klDivergence_of_mem hv₁_mem hg₂, hlin₂,
        ← ofReal_integral_eq_lintegral_ofReal hk₂_int hk₂_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg_of_ae hk₂_nn)]
    have hklθ_eq : klDivergence Ω v g_θ = ((∫ x, kθ x ∂μ : ℝ) : EReal) := by
      rw [klDivergence_of_mem hv₁_mem hgθ_mem, hlin_θ,
        ← ofReal_integral_eq_lintegral_ofReal hkθ_int hkθ_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg_of_ae hkθ_nn)]
    rw [infConvFidelity_eq_at_infConvMinimizer hfin hg₁ f,
      infConvFidelity_eq_at_infConvMinimizer hfin hg₂ f]
    change infConvFidelity Ω g_θ f <
      ((1 - θ : ℝ) : EReal) * (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g₁) +
        ((θ : ℝ) : EReal) * (((‖f - v₂‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v₂ g₂)
    rw [hv₂_eq, hkl₁_eq, hkl₂_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_add]
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr (show
      ‖f - v‖ ^ 2 / 2 + ∫ x, kθ x ∂μ <
        (1 - θ) * (‖f - v‖ ^ 2 / 2 + ∫ x, k₁ x ∂μ) +
          θ * (‖f - v‖ ^ 2 / 2 + ∫ x, k₂ x ∂μ) by
      have : (1 - θ) * (‖f - v‖ ^ 2 / 2) + θ * (‖f - v‖ ^ 2 / 2) = ‖f - v‖ ^ 2 / 2 := by ring
      linarith))
    rw [infConvFidelity_apply]
    refine le_trans (biInf_le _ (mem_l2ProbSimplex_iff.mp hv₁_mem).1) ?_
    rw [hklθ_eq, EReal.coe_add]

end Papers.arxiv_2108_03642
