module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.IteratedFolnerStep

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamical Reduction to the Kronecker Factor (Theorem 2.2)

Formalization of the iterated Kronecker-factor reduction theorem (Theorem 2.2,
`\label{thm:DynamicalVersion}` and `\label{sec:ProofOfErgodicVersion}`) from Sections 2 and 3.6
of John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 211–235 and 506–557).

## Main declarations

* `exists_kronecker_iteratedFolnerLimit`
* `exists_kronecker_iteratedFolnerLimit_const`

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{thm:DynamicalVersion}` (lines 211–232) and `\label{sec:ProofOfErgodicVersion}`
  (lines 506–557):
  `exists_kronecker_iteratedFolnerLimit`, `exists_kronecker_iteratedFolnerLimit_const`.

## Formalization notes

None.
-/

public section

noncomputable section

universe u v

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_01302

/-! ### Proof of Theorem 2.2 (Kronecker-Factor Reduction) -/

section TheoremDynamicalVersion

private def mixedCorr {G X K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace X] [MeasurableSpace K] (μ : Measure X) (mK : Measure K) [AddAction G X]
    (ρ : G →+ K) (π : X → K) {k r : ℕ} (cL : Fin k → ℤ) (cR : Fin r → ℤ) (c_end : ℤ)
    (fL : Fin k → X → ℝ) (fR : Fin r → K → ℝ) (f_end : K → ℝ)
    (g : Fin k → G) (t : G) : ℝ :=
  ∫ s : Fin r → K, ∫ x : X,
    f_end (π x + ρ (t - ∑ j : Fin k, cL j • g j) - ∑ j : Fin r, cR j • s j) *
      (∏ j : Fin k, fL j ((c_end • g j) +ᵥ x)) *
      (∏ j : Fin r, fR j (π x + c_end • s j)) ∂μ ∂(Measure.pi fun _ : Fin r ↦ mK)

private lemma tendsto_dynamicalCorr_snoc_to_mixedCorr {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} (hρ : DenseRange ρ) {π : X → K} (hmp : MeasurePreserving π μ mK)
    (hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {k : ℕ} (c : Fin (k + 2) → ℤ)
    (hc_fin : ∀ i : Fin (k + 2), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c (Fin.last k).castSucc + c (Fin.last (k + 1))) :
      G →+ G).range.FiniteIndex)
    {f : Fin (k + 2) → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hIcc : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    {f' : Fin (k + 2) → K → ℝ} (hf' : ∀ i, Measurable (f' i))
    (hf'_Icc : ∀ i z, f' i z ∈ Set.Icc (0 : ℝ) 1)
    (hf'_ae : ∀ i, (fun x ↦ (f' i (π x) : ℂ)) =ᵐ[μ]
      (almostPeriodicProjection G X μ (ofRealIccLp μ (hf i) (hIcc i)) : X → ℂ))
    (g : Fin k → G) (t : G) :
    Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n,
        dynamicalCorr μ c f (Fin.snoc (α := fun _ ↦ G) g g_last) t)
      atTop
      (𝓝 (mixedCorr μ mK ρ π
        (fun j : Fin k ↦ c j.castSucc.castSucc)
        (fun _ : Fin 1 ↦ c (Fin.last k).castSucc)
        (c (Fin.last (k + 1)))
        (fun j : Fin k ↦ f j.castSucc.castSucc)
        (fun _ : Fin 1 ↦ f' (Fin.last k).castSucc)
        (f' (Fin.last (k + 1))) g t)) := by
  let c_end : ℤ := c (Fin.last (k + 1))
  let c_pen : ℤ := c (Fin.last k).castSucc
  let t₀ : G := t - ∑ j : Fin k, c j.castSucc.castSucc • g j
  let H : X → ℝ := fun x ↦ ∏ j : Fin k, f j.castSucc.castSucc ((c_end • g j) +ᵥ x)
  have hH_meas : Measurable H :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (hf j.castSucc.castSucc).comp (measurable_const_vadd (c_end • g j))
  have hH_Icc : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ (hIcc _ _).1,
      Finset.prod_le_one₀ (fun _ _ ↦ (hIcc _ _).1) (fun _ _ ↦ (hIcc _ _).2)⟩
  obtain ⟨hw_last, hw_last_wm⟩ := sub_comp_factor_mem_weakMixingSubspace μ hmp.measurable
    (hf (Fin.last (k + 1))) (hIcc _) (hf' (Fin.last (k + 1))) (hf'_Icc _) (hf'_ae _)
  let q₁ : X → ℂ := fun x ↦
    (f (Fin.last (k + 1)) (t₀ +ᵥ x) : ℂ) - (f' (Fin.last (k + 1)) (π (t₀ +ᵥ x)) : ℂ)
  have hq₁_top : MemLp q₁ ⊤ μ := hw_last.comp_measurePreserving (measurePreserving_vadd t₀ μ)
  have hq₁_wm : (hq₁_top.mono_exponent le_top).toLp q₁ ∈ weakMixingSubspace G X μ := by
    have hEq : (hq₁_top.mono_exponent le_top).toLp q₁ =
        koopmanUnitary G X μ (Multiplicative.ofAdd t₀) ((hw_last.mono_exponent le_top).toLp _) :=
      Lp.ext <| by
        filter_upwards [(hq₁_top.mono_exponent le_top).coeFn_toLp,
          koopmanUnitary_apply_coeFn μ t₀ ((hw_last.mono_exponent le_top).toLp _),
          (measurePreserving_vadd t₀ μ).quasiMeasurePreserving.ae_eq_comp
            (hw_last.mono_exponent le_top).coeFn_toLp] with x h1 h2 h3
        dsimp only [Function.comp_apply] at h3; rw [h1, h2, h3]
    rw [hEq]; exact koopmanUnitary_mem_weakMixingSubspace t₀ hw_last_wm
  let p₁ : X → ℂ := fun x ↦ (f (Fin.last k).castSucc x : ℂ)
  have hp₁_top : MemLp p₁ ⊤ μ := memLp_top_ofReal_of_Icc μ (hf _) (hIcc _)
  have hsub_fin : (zsmulAddGroupHom (-c_pen - c_end) : G →+ G).range.FiniteIndex := by
    rw [show -c_pen - c_end = -(c_pen + c_end) by ring]; exact finiteIndex_zsmul_neg hc_pair
  have hdiff₁ := tendsto_folnerAverage_inner_re_zero μ
    (φ := fun g x ↦ p₁ ((c_end • g) +ᵥ x) * q₁ (((-c_pen) • g) +ᵥ x))
    (fun g ↦ ((hp₁_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
      (measurePreserving_vadd (c_end • g) μ)).mul
      (hq₁_top.comp_measurePreserving (measurePreserving_vadd ((-c_pen) • g) μ)))
    (tendsto_folnerAverage_mul_wm_zero_of_ergodic μ hF c_end (-c_pen)
      (finiteIndex_zsmul_neg (hc_fin (Fin.last k).castSucc)) hsub_fin hp₁_top hq₁_top hq₁_wm)
    hH_meas hH_Icc
  have hstep2 := tendsto_folnerAverage_ap_factor_mul_real μ mK hρ hmp hπ_equiv hF (-c_pen) c_end
    (hc_fin (Fin.last (k + 1))) (ρ t₀) (hf' (Fin.last (k + 1))) (hf'_Icc _)
    (hf (Fin.last k).castSucc) (hIcc _) (hf' (Fin.last k).castSucc) (hf'_Icc _) (hf'_ae _)
    hH_meas hH_Icc
  have hsum := hdiff₁.add hstep2
  rw [zero_add] at hsum
  have hlim_eq :
      (∫ s : K, ∫ x : X, H x * (f' (Fin.last (k + 1)) (π x + ρ t₀ + (-c_pen) • s) *
          f' (Fin.last k).castSucc (π x + c_end • s)) ∂μ ∂mK) =
      mixedCorr μ mK ρ π
        (fun j : Fin k ↦ c j.castSucc.castSucc) (fun _ : Fin 1 ↦ c (Fin.last k).castSucc)
        (c (Fin.last (k + 1))) (fun j : Fin k ↦ f j.castSucc.castSucc)
        (fun _ : Fin 1 ↦ f' (Fin.last k).castSucc) (f' (Fin.last (k + 1))) g t := by
    rw [mixedCorr, ← (measurePreserving_funUnique mK (Fin 1)).integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun s ↦ integral_congr_ae (Eventually.of_forall
      fun x ↦ ?_))
    simp only [MeasurableEquiv.funUnique_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.prod_singleton, neg_smul, ← sub_eq_add_neg, t₀, c_pen, c_end, H]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun g_last _ ↦ ?_
  let ϕ₁ : X → ℝ := fun x ↦ H x * (f (Fin.last k).castSucc ((c_end • g_last) +ᵥ x) *
    (f (Fin.last (k + 1)) ((t₀ + (-c_pen) • g_last) +ᵥ x) -
      f' (Fin.last (k + 1)) (π ((t₀ + (-c_pen) • g_last) +ᵥ x))))
  let ϕ₂ : X → ℝ := fun x ↦ H x * (f' (Fin.last (k + 1)) (π ((t₀ + (-c_pen) • g_last) +ᵥ x)) *
    f (Fin.last k).castSucc ((c_end • g_last) +ᵥ x))
  have h1_eq : (∫ x, (H x : ℂ) * (p₁ ((c_end • g_last) +ᵥ x) *
        q₁ (((-c_pen) • g_last) +ᵥ x)) ∂μ).re = ∫ x, ϕ₁ x ∂μ := by
    have hfun : (fun x ↦ (H x : ℂ) * (p₁ ((c_end • g_last) +ᵥ x) *
          q₁ (((-c_pen) • g_last) +ᵥ x))) = fun x ↦ (ϕ₁ x : ℂ) := by
      ext x; simp only [p₁, q₁, ϕ₁, Complex.ofReal_mul, Complex.ofReal_sub, add_vadd]
    have hofR : ∫ x, (ϕ₁ x : ℂ) ∂μ = ((∫ x, ϕ₁ x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hfun, hofR, Complex.ofReal_re]
  have h2_eq : ∫ x : X, H x * (f' (Fin.last (k + 1)) (π x + ρ t₀ + (-c_pen) • ρ g_last) *
        f (Fin.last k).castSucc ((c_end • g_last) +ᵥ x)) ∂μ = ∫ x, ϕ₂ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hπ_equiv (t₀ + (-c_pen) • g_last)] with x hx
    dsimp only [ϕ₂]; rw [hx, map_add, map_zsmul, add_assoc]
  have hint₁ : Integrable ϕ₁ μ := integrable_of_abs_le (C := 1)
    (hH_meas.mul (((hf (Fin.last k).castSucc).comp (measurable_const_vadd _)).mul
      (((hf (Fin.last (k + 1))).comp (measurable_const_vadd _)).sub
        ((hf' (Fin.last (k + 1))).comp (hmp.measurable.comp (measurable_const_vadd _))))))
    fun x ↦ abs_mul_Icc_sub_Icc_le (hH_Icc x) (hIcc _ _) (hIcc _ _) (hf'_Icc _ _)
  have hint₂ : Integrable ϕ₂ μ := integrable_of_abs_le (C := 1)
    (hH_meas.mul
      (((hf' (Fin.last (k + 1))).comp (hmp.measurable.comp (measurable_const_vadd _))).mul
        ((hf (Fin.last k).castSucc).comp (measurable_const_vadd _))))
    fun x ↦ abs_mul_Icc_Icc_le (hH_Icc x) (hf'_Icc _ _) (hIcc _ _)
  rw [h1_eq, h2_eq, ← integral_add hint₁ hint₂, dynamicalCorr_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hshift : t - ∑ j : Fin (k + 1), c j.castSucc • Fin.snoc (α := fun _ ↦ G) g g_last j =
      t₀ + (-c_pen) • g_last := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, t₀, c_pen, neg_smul]
    abel
  have hprod : ∏ j : Fin (k + 1),
      f j.castSucc ((c (Fin.last (k + 1)) • Fin.snoc (α := fun _ ↦ G) g g_last j) +ᵥ x) =
      H x * f (Fin.last k).castSucc ((c_end • g_last) +ᵥ x) := by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, H, c_end]
  dsimp only [ϕ₁, ϕ₂]; rw [hshift, hprod]; ring

private lemma tendsto_mixedCorr_snoc {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} (hρ : DenseRange ρ) {π : X → K} (hmp : MeasurePreserving π μ mK)
    (hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {k r : ℕ} (cL : Fin (k + 1) → ℤ) (cR : Fin r → ℤ) (c_end : ℤ)
    (hc_end : (zsmulAddGroupHom c_end : G →+ G).range.FiniteIndex)
    {fL : Fin (k + 1) → X → ℝ} (hfL : ∀ j, Measurable (fL j))
    (hfL_Icc : ∀ j x, fL j x ∈ Set.Icc (0 : ℝ) 1)
    {fL_last' : K → ℝ} (hfL_last' : Measurable fL_last')
    (hfL_last'_Icc : ∀ z, fL_last' z ∈ Set.Icc (0 : ℝ) 1)
    (hfL_last'_ae : (fun x ↦ (fL_last' (π x) : ℂ)) =ᵐ[μ]
      (almostPeriodicProjection G X μ
        (ofRealIccLp μ (hfL (Fin.last k)) (hfL_Icc (Fin.last k))) : X → ℂ))
    {fR : Fin r → K → ℝ} (hfR : ∀ j, Measurable (fR j))
    (hfR_Icc : ∀ j z, fR j z ∈ Set.Icc (0 : ℝ) 1)
    {f_end : K → ℝ} (hf_end : Measurable f_end) (hf_end_Icc : ∀ z, f_end z ∈ Set.Icc (0 : ℝ) 1)
    (g : Fin k → G) (t : G) :
    Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n,
        mixedCorr μ mK ρ π cL cR c_end fL fR f_end (Fin.snoc (α := fun _ ↦ G) g g_last) t)
      atTop
      (𝓝 (mixedCorr μ mK ρ π
        (fun j : Fin k ↦ cL j.castSucc) (Fin.cons (cL (Fin.last k)) cR) c_end
        (fun j : Fin k ↦ fL j.castSucc) (Fin.cons fL_last' fR) f_end g t)) := by
  let μr : Measure (Fin r → K) := Measure.pi fun _ : Fin r ↦ mK
  let t₀ : G := t - ∑ j : Fin k, cL j.castSucc • g j
  let H_s_fn : (Fin r → K) → X → ℝ := fun s x ↦
    (∏ j : Fin k, fL j.castSucc ((c_end • g j) +ᵥ x)) *
      (∏ j : Fin r, fR j (π x + c_end • s j))
  have hH_s_Icc : ∀ s x, H_s_fn s x ∈ Set.Icc (0 : ℝ) 1 := fun s x ↦
    ⟨mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hfL_Icc _ _).1)
        (Finset.prod_nonneg fun _ _ ↦ (hfR_Icc _ _).1),
      (mul_le_mul (Finset.prod_le_one₀ (fun _ _ ↦ (hfL_Icc _ _).1) (fun _ _ ↦ (hfL_Icc _ _).2))
        (Finset.prod_le_one₀ (fun _ _ ↦ (hfR_Icc _ _).1) (fun _ _ ↦ (hfR_Icc _ _).2))
        (Finset.prod_nonneg fun _ _ ↦ (hfR_Icc _ _).1) zero_le_one).trans_eq (mul_one 1)⟩
  let innerFn : (Fin r → K) → G → ℝ := fun s g_last ↦
    ∫ x : X, H_s_fn s x *
      (f_end (π x + (ρ t₀ - ∑ j : Fin r, cR j • s j) + (-cL (Fin.last k)) • ρ g_last) *
        fL (Fin.last k) ((c_end • g_last) +ᵥ x)) ∂μ
  let Φ : (Fin r → K) → K → ℝ := fun s s_new ↦
    ∫ x : X, H_s_fn s x *
      (f_end (π x + (ρ t₀ - ∑ j : Fin r, cR j • s j) + (-cL (Fin.last k)) • s_new) *
        fL_last' (π x + c_end • s_new)) ∂μ
  have hinner_meas : ∀ g_last : G, Measurable (fun s : Fin r → K ↦ innerFn s g_last) := by
    intro g_last
    have hjoint : Measurable (fun p : (Fin r → K) × X ↦ H_s_fn p.1 p.2 *
        (f_end (π p.2 + (ρ t₀ - ∑ j : Fin r, cR j • p.1 j) + (-cL (Fin.last k)) • ρ g_last) *
          fL (Fin.last k) ((c_end • g_last) +ᵥ p.2))) :=
      ((Finset.measurable_prod Finset.univ fun j _ ↦
          (hfL j.castSucc).comp ((measurable_const_vadd (c_end • g j)).comp measurable_snd)).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hfR j).comp ((hmp.measurable.comp measurable_snd).add
            ((continuous_zsmul c_end).measurable.comp
              ((measurable_pi_apply j).comp measurable_fst))))).mul
      ((hf_end.comp (((hmp.measurable.comp measurable_snd).add (measurable_const.sub
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (continuous_zsmul (cR j)).measurable.comp
              ((measurable_pi_apply j).comp measurable_fst)))).add measurable_const)).mul
        ((hfL (Fin.last k)).comp ((measurable_const_vadd (c_end • g_last)).comp measurable_snd)))
    exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hinner_Icc : ∀ s g_last, innerFn s g_last ∈ Set.Icc (0 : ℝ) 1 := fun s g_last ↦
    ⟨integral_nonneg fun x ↦
        mul_nonneg (hH_s_Icc s x).1 (mul_nonneg (hf_end_Icc _).1 (hfL_Icc _ _).1),
      (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
          mul_nonneg (hH_s_Icc s x).1 (mul_nonneg (hf_end_Icc _).1 (hfL_Icc _ _).1))
        (integrable_const _) (Eventually.of_forall fun x ↦
          (le_abs_self _).trans (abs_mul_Icc_Icc_le (hH_s_Icc s x) (hf_end_Icc _)
            (hfL_Icc _ _)))).trans_eq (by simp)⟩
  have hmixed_eq : ∀ g_last : G,
      mixedCorr μ mK ρ π cL cR c_end fL fR f_end (Fin.snoc (α := fun _ ↦ G) g g_last) t =
        ∫ s : Fin r → K, innerFn s g_last ∂μr := fun g_last ↦ by
    rw [mixedCorr]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ integral_congr_ae (Eventually.of_forall
      fun x ↦ ?_))
    have hshift : π x + ρ (t - ∑ j : Fin (k + 1), cL j • Fin.snoc (α := fun _ ↦ G) g g_last j) -
          ∑ j : Fin r, cR j • s j =
        π x + (ρ t₀ - ∑ j : Fin r, cR j • s j) + (-cL (Fin.last k)) • ρ g_last := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, t₀, ← sub_sub, map_sub, map_zsmul, neg_smul]
      abel
    have hprod : ∏ j : Fin (k + 1), fL j ((c_end • Fin.snoc (α := fun _ ↦ G) g g_last j) +ᵥ x) =
        (∏ j : Fin k, fL j.castSucc ((c_end • g j) +ᵥ x)) *
          fL (Fin.last k) ((c_end • g_last) +ᵥ x) := by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    dsimp only [H_s_fn]; rw [hshift, hprod]; ring
  have havg_eq : ∀ n : ℕ,
      (((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n,
          mixedCorr μ mK ρ π cL cR c_end fL fR f_end (Fin.snoc (α := fun _ ↦ G) g g_last) t =
        ∫ s : Fin r → K, ((((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n, innerFn s g_last) ∂μr := fun n ↦ by
    simp_rw [hmixed_eq]
    rw [← integral_finsetSum (F n) (fun g_last _ ↦ integrable_of_abs_le (C := 1)
      (hinner_meas g_last) fun s ↦ by
        rw [abs_of_nonneg (hinner_Icc s g_last).1]; exact (hinner_Icc s g_last).2),
      ← integral_const_mul]
  have hdct : Tendsto
      (fun n ↦ ∫ s : Fin r → K, ((((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n, innerFn s g_last) ∂μr)
      atTop (𝓝 (∫ s : Fin r → K, ∫ s_new : K, Φ s s_new ∂mK ∂μr)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.mul
        (Finset.measurable_sum (F n) fun g_last _ ↦ hinner_meas g_last)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun s ↦ ?_)
    · have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le)
        (Finset.sum_nonneg fun g_last _ ↦ (hinner_Icc s g_last).1))]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g_last _ ↦ (hinner_Icc s g_last).2)
        (inv_nonneg.mpr hpos.le)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne'])
    · exact tendsto_folnerAverage_ap_factor_mul_real μ mK hρ hmp hπ_equiv hF
        (-cL (Fin.last k)) c_end hc_end (ρ t₀ - ∑ j : Fin r, cR j • s j)
        hf_end hf_end_Icc (hfL (Fin.last k)) (hfL_Icc _) hfL_last' hfL_last'_Icc hfL_last'_ae
        ((Finset.measurable_prod Finset.univ fun j _ ↦
          (hfL j.castSucc).comp (measurable_const_vadd (c_end • g j))).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            (hfR j).comp (hmp.measurable.add measurable_const)))
        (hH_s_Icc s)
  have hlim_eq : (∫ s : Fin r → K, ∫ s_new : K, Φ s s_new ∂mK ∂μr) =
      mixedCorr μ mK ρ π
        (fun j : Fin k ↦ cL j.castSucc) (Fin.cons (cL (Fin.last k)) cR) c_end
        (fun j : Fin k ↦ fL j.castSucc) (Fin.cons fL_last' fR) f_end g t := by
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hjoint : Measurable (fun q : ((Fin r → K) × K) × X ↦ H_s_fn q.1.1 q.2 *
          (f_end (π q.2 + (ρ t₀ - ∑ j : Fin r, cR j • q.1.1 j) + (-cL (Fin.last k)) • q.1.2) *
            fL_last' (π q.2 + c_end • q.1.2))) :=
        ((Finset.measurable_prod Finset.univ fun j _ ↦
            (hfL j.castSucc).comp ((measurable_const_vadd (c_end • g j)).comp measurable_snd)).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            (hfR j).comp ((hmp.measurable.comp measurable_snd).add
              ((continuous_zsmul c_end).measurable.comp
                ((measurable_pi_apply j).comp measurable_fst.fst))))).mul
        ((hf_end.comp (((hmp.measurable.comp measurable_snd).add (measurable_const.sub
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (continuous_zsmul (cR j)).measurable.comp
                ((measurable_pi_apply j).comp measurable_fst.fst)))).add
            ((continuous_zsmul (-cL (Fin.last k))).measurable.comp measurable_fst.snd))).mul
          (hfL_last'.comp ((hmp.measurable.comp measurable_snd).add
            ((continuous_zsmul c_end).measurable.comp measurable_fst.snd))))
      exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    have hΦ_int : Integrable (Function.uncurry Φ) (μr.prod mK) :=
      integrable_of_abs_le (C := 1) hΦ_meas fun p ↦ by
        change |Φ p.1 p.2| ≤ 1
        rw [abs_of_nonneg (integral_nonneg fun x ↦
          mul_nonneg (hH_s_Icc p.1 x).1 (mul_nonneg (hf_end_Icc _).1 (hfL_last'_Icc _).1))]
        exact (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
            mul_nonneg (hH_s_Icc p.1 x).1 (mul_nonneg (hf_end_Icc _).1 (hfL_last'_Icc _).1))
          (integrable_const _) (Eventually.of_forall fun x ↦
            (le_abs_self _).trans (abs_mul_Icc_Icc_le (hH_s_Icc p.1 x) (hf_end_Icc _)
              (hfL_last'_Icc _)))).trans_eq (by simp)
    have hswap : (∫ s : Fin r → K, ∫ s_new : K, Φ s s_new ∂mK ∂μr) =
        ∫ p : K × (Fin r → K), Φ p.2 p.1 ∂(mK.prod μr) := by
      rw [integral_integral_swap hΦ_int]
      exact (integral_prod (Function.uncurry Φ ∘ Prod.swap) hΦ_int.swap).symm
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ K) (0 : Fin (r + 1))
    have hmp0 : MeasurePreserving e0.symm (mK.prod μr) (Measure.pi fun _ : Fin (r + 1) ↦ mK) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ mK) 0).symm
    rw [hswap, mixedCorr, ← hmp0.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun p ↦ integral_congr_ae (Eventually.of_forall
      fun x ↦ ?_))
    have hcons : e0.symm p = Fin.cons p.1 p.2 := by
      ext i; simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only [Function.comp_def, Φ, H_s_fn]
    rw [hcons, Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, t₀, neg_smul]
    have harg : π x + (ρ (t - ∑ j : Fin k, cL j.castSucc • g j) - ∑ j : Fin r, cR j • p.2 j) +
          -(cL (Fin.last k) • p.1) =
        π x + ρ (t - ∑ j : Fin k, cL j.castSucc • g j) -
          (cL (Fin.last k) • p.1 + ∑ j : Fin r, cR j • p.2 j) := by abel
    rw [harg]; ring
  simpa only [havg_eq, hlim_eq] using hdct

private lemma iteratedFolnerLimit_mixedCorr {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} (hρ : DenseRange ρ) {π : X → K} (hmp : MeasurePreserving π μ mK)
    (hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {m : ℕ} (c : Fin (m + 1) → ℤ)
    (hc_end : (zsmulAddGroupHom (c (Fin.last m)) : G →+ G).range.FiniteIndex)
    {f : Fin (m + 1) → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hIcc : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    {f' : Fin (m + 1) → K → ℝ} (hf' : ∀ i, Measurable (f' i))
    (hf'_Icc : ∀ i z, f' i z ∈ Set.Icc (0 : ℝ) 1)
    (hf'_ae : ∀ i, (fun x ↦ (f' i (π x) : ℂ)) =ᵐ[μ]
      (almostPeriodicProjection G X μ (ofRealIccLp μ (hf i) (hIcc i)) : X → ℂ))
    (t : G) :
    ∀ (k r : ℕ) (hkr : k + r = m),
      IteratedFolnerLimit F
        (fun g : Fin k → G ↦ mixedCorr μ mK ρ π
          (fun j : Fin k ↦ c ⟨j.1, by omega⟩)
          (fun j : Fin r ↦ c ⟨k + j.1, by omega⟩)
          (c (Fin.last m))
          (fun j : Fin k ↦ f ⟨j.1, by omega⟩)
          (fun j : Fin r ↦ f' ⟨k + j.1, by omega⟩)
          (f' (Fin.last m)) g t)
        (haarMultilinearConv mK ρ c f' t) := by
  intro k
  induction k with
  | zero =>
    intro r hkr
    have hrm : r = m := by omega
    subst hrm
    rw [iteratedFolnerLimit_zero_iff, mixedCorr, haarMultilinearConv_def]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [Nat.zero_add, Fin.sum_univ_zero, sub_zero, Fin.prod_univ_zero, mul_one]
    have hinner_meas : Measurable (fun z : K ↦
        f' (Fin.last r) (z + ρ t - ∑ j : Fin r, c j.castSucc • s j) *
          ∏ j : Fin r, f' j.castSucc (z + c (Fin.last r) • s j)) :=
      ((hf' (Fin.last r)).comp ((measurable_id.add measurable_const).sub measurable_const)).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf' j.castSucc).comp (measurable_id.add measurable_const))
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hinner_meas.aestronglyMeasurable]
    rfl
  | succ k ih =>
    intro r hkr
    have hstep := tendsto_mixedCorr_snoc μ mK hρ hmp hπ_equiv hF
      (fun j : Fin (k + 1) ↦ c ⟨j.1, by omega⟩) (fun j : Fin r ↦ c ⟨k + 1 + j.1, by omega⟩)
      (c (Fin.last m)) hc_end (fun j : Fin (k + 1) ↦ hf ⟨j.1, by omega⟩)
      (fun j : Fin (k + 1) ↦ hIcc ⟨j.1, by omega⟩)
      (hf' ⟨k, by omega⟩) (hf'_Icc ⟨k, by omega⟩) (hf'_ae ⟨k, by omega⟩)
      (fun j : Fin r ↦ hf' ⟨k + 1 + j.1, by omega⟩)
      (fun j : Fin r ↦ hf'_Icc ⟨k + 1 + j.1, by omega⟩)
      (hf' (Fin.last m)) (hf'_Icc (Fin.last m))
    have hcL_eq : (fun j : Fin k ↦ c ⟨j.castSucc.1, by omega⟩) =
        fun j : Fin k ↦ c ⟨j.1, by omega⟩ := rfl
    have hfL_eq : (fun j : Fin k ↦ f ⟨j.castSucc.1, by omega⟩) =
        fun j : Fin k ↦ f ⟨j.1, by omega⟩ := rfl
    have hcR_eq : Fin.cons (c ⟨(Fin.last k).1, by omega⟩)
          (fun j : Fin r ↦ c ⟨k + 1 + j.1, by omega⟩) =
        fun j : Fin (r + 1) ↦ c ⟨k + j.1, by omega⟩ := by
      ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp only [Fin.cons_succ, Fin.val_succ]; congr 2; omega
    have hfR_eq : Fin.cons (f' ⟨k, by omega⟩) (fun j : Fin r ↦ f' ⟨k + 1 + j.1, by omega⟩) =
        fun j : Fin (r + 1) ↦ f' ⟨k + j.1, by omega⟩ := by
      ext j z; refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp only [Fin.cons_succ, Fin.val_succ]; congr 2; omega
    refine IteratedFolnerLimit.of_tendsto_snoc (fun g ↦ ?_) (ih (r + 1) (by omega))
    simpa only [hcL_eq, hfL_eq, hcR_eq, hfR_eq] using hstep g t

/-- **Theorem 2.2 (`\label{thm:DynamicalVersion}`)**: for an ergodic probability-preserving
`G`-system `(X, μ)`, `m ≥ 1`, integer weights `c : Fin (m + 1) → ℤ` such that every `c i • G`
and `(c (m - 1) + c m) • G` have finite index in `G`, and measurable functions
`f : Fin (m + 1) → X → [0, 1]`, there exists a compact metrizable (second-countable Hausdorff)
abelian group `(K, mK)` with dense rotation `ρ : G →+ K` and measurable
`f' : Fin (m + 1) → K → [0, 1]` preserving integrals and equalities such that along EVERY Følner
sequence `F` in `G` and for every `t : G`, the iterated Følner limit of `dynamicalCorr μ c f · t`
equals `haarMultilinearConv mK ρ c f' t`. -/
theorem exists_kronecker_iteratedFolnerLimit {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → ℤ)
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    (f : Fin (m + 1) → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hIcc : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (mK : Measure K) (_ : mK.IsAddHaarMeasure) (_ : IsProbabilityMeasure mK)
      (ρ : G →+ K) (f' : Fin (m + 1) → K → ℝ),
      DenseRange ρ ∧
      (∀ i, Measurable (f' i)) ∧
      (∀ i z, f' i z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ∫ z, f' i z ∂mK = ∫ x, f i x ∂μ) ∧
      (∀ i j, f i = f j → f' i = f' j) ∧
      ∀ {F : ℕ → Finset G}, IsFolnerSeq F → ∀ t : G,
        IteratedFolnerLimit F (fun g ↦ dynamicalCorr μ c f g t)
          (haarMultilinearConv mK ρ c f' t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, π, f', hρ, hπ_meas, hπ_map, hπ_equiv, hf', hf'_Icc,
    hf'_int, hf'_ae, hf'_eq⟩ := exists_kroneckerFactor_for_finFamily (G := G) μ f hf hIcc
  have hmp : MeasurePreserving π μ mK := ⟨hπ_meas, hπ_map⟩
  refine ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, f', hρ, hf', hf'_Icc, hf'_int, hf'_eq,
    fun {F} hF t ↦ ?_⟩
  have hbase := tendsto_dynamicalCorr_snoc_to_mixedCorr μ mK hρ hmp hπ_equiv hF c hc_fin hc_pair
    hf hIcc hf' hf'_Icc hf'_ae
  have htail := iteratedFolnerLimit_mixedCorr μ mK hρ hmp hπ_equiv hF c
    (hc_fin (Fin.last (k + 1))) hf hIcc hf' hf'_Icc hf'_ae t k 1 rfl
  refine IteratedFolnerLimit.of_tendsto_snoc (fun g ↦ ?_) htail
  have hcL : (fun j : Fin k ↦ c j.castSucc.castSucc) = fun j : Fin k ↦ c ⟨j.1, by omega⟩ := rfl
  have hfL : (fun j : Fin k ↦ f j.castSucc.castSucc) = fun j : Fin k ↦ f ⟨j.1, by omega⟩ := rfl
  have hcR : (fun _ : Fin 1 ↦ c (Fin.last k).castSucc) =
      fun j : Fin 1 ↦ c ⟨k + j.1, by omega⟩ := by ext j; fin_cases j; rfl
  have hfR : (fun _ : Fin 1 ↦ f' (Fin.last k).castSucc) =
      fun j : Fin 1 ↦ f' ⟨k + j.1, by omega⟩ := by ext j z; fin_cases j; rfl
  simpa only [hcL, hfL, hcR, hfR] using hbase g t

/-- Diagonal specialization of Theorem 2.2 (`\label{thm:DynamicalVersion}`) when all `m + 1`
functions equal a single measurable `f₀ : X → [0, 1]`. -/
theorem exists_kronecker_iteratedFolnerLimit_const {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → ℤ)
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    (f₀ : X → ℝ) (hf₀ : Measurable f₀) (hIcc : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (mK : Measure K) (_ : mK.IsAddHaarMeasure) (_ : IsProbabilityMeasure mK)
      (ρ : G →+ K) (f' : K → ℝ),
      DenseRange ρ ∧ Measurable f' ∧ (∀ z, f' z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ z, f' z ∂mK = ∫ x, f₀ x ∂μ) ∧
      ∀ {F : ℕ → Finset G}, IsFolnerSeq F → ∀ t : G,
        IteratedFolnerLimit F (fun g ↦ dynamicalCorr μ c (fun _ ↦ f₀) g t)
          (haarMultilinearConv mK ρ c (fun _ ↦ f') t) := by
  obtain ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, f', hρ, hf', hf'_Icc, hf'_int, hf'_eq, hlim⟩ :=
    exists_kronecker_iteratedFolnerLimit μ hm c hc_fin hc_pair (fun _ ↦ f₀)
      (fun _ ↦ hf₀) (fun _ ↦ hIcc)
  have hconst : f' = fun _ ↦ f' 0 := funext fun i ↦ hf'_eq i 0 rfl
  exact ⟨K, instGrp, instTop, instTopGrp, instComp, instT2, instSC, instMeas, instBorel,
    instMeasAdd, mK, instHaar, instProb, ρ, f' 0, hρ, hf' 0, hf'_Icc 0, hf'_int 0,
    fun hF t ↦ by simpa only [← hconst] using hlim hF t⟩

end TheoremDynamicalVersion

end Papers.arxiv_2108_01302

end
