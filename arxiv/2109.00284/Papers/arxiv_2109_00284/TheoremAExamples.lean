module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.TheoremA
public import Papers.arxiv_2109_00284.AdmissibleExamples
public import Papers.arxiv_2109_00284.LogChartDulacExpansion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Real-Dulac Precision Note and Examples (1)–(2) for Theorem A

Formalizes the real-Dulac counterexample and repair (`main.tex:356`), Theorem A Example (1)
(`main.tex:860–863`), and Theorem A Example (2) with Footnote 1 and non-linearizability
(`main.tex:865–879`) from *Linearization of complex hyperbolic Dulac germs* (`arXiv:2109.00284`),
under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

private lemma real_mem_stdQuadDomain {C x : ℝ} (hC : 0 < C) (hx : C < x) :
    (x : ℂ) ∈ stdQuadDomain C :=
  (mem_stdQuadDomain_iff hC).mpr ⟨by simpa using hx, by
    rw [ofReal_im, abs_zero, ofReal_re, stdQuadHalfWidth_def]
    exact mul_pos (by have := hC.trans hx; positivity) (Real.sqrt_pos.mpr (by nlinarith))⟩

/-! ### 1. Real Dulac Germs vs. Real Dulac Series (`main.tex:356`) -/

/-- Counterexample refuting the literal claim at `main.tex:356`: `f ζ = 2 * ζ - 10` is a
real Dulac germ on `stdQuadDomain 100` (`linCoeff = 2`), yet its unique Dulac series `s` has
`constCoeff = -10`, so `¬ s.IsReal`. -/
theorem erratum_3_real_dulac_counterexample :
    let C : ℝ := 100
    let f : ℂ → ℂ := fun ζ ↦ 2 * ζ - 10
    let s : ComplexDulacSeries :=
      { linCoeff := 2, linCoeff_pos := by norm_num, constCoeff := -10, polyCoeff := fun _ ↦ 0,
        exists_finset_gens := ⟨∅, by simp, fun _ h ↦ absurd rfl h⟩ }
    IsRealDulacGerm f C ∧ HasDulacExpansionOn f s (stdQuadDomain C) ∧ ¬ s.IsReal := by
  intro C f s; have hC : 0 < C := by norm_num [C]
  have hfs : HasDulacExpansionOn f s (stdQuadDomain C) := hasDulacExpansionOn_iff.mpr fun ν _ ↦ by
    simp_rw [show ∀ ζ, f ζ - s.evalTrunc ν ζ = 0 from fun ζ ↦ by
      rw [ComplexDulacSeries.evalTrunc_def, show s.supportLE ν = ∅ by ext; simp [s]]
      simp [f, s, sub_eq_add_neg]]; exact Asymptotics.isLittleO_zero _ _
  have hm : MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0})
      (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) := fun ζ ⟨hζ, him⟩ ↦ by
    have hre : 100 < (f ζ).re := by
      have := ((mem_stdQuadDomain_iff hC).mp hζ).1
      simp only [f, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
    have him' : (f ζ).im = 0 := by simp [f, show ζ.im = 0 from him]
    exact ⟨(Complex.ext rfl (by simpa using him') : f ζ = ((f ζ).re : ℂ)) ▸
      real_mem_stdQuadDomain hC hre, him'⟩
  exact ⟨isRealDulacGerm_iff.mpr ⟨isComplexDulacGerm_iff.mpr ⟨hC,
    (analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const, s, hfs⟩, hm⟩, hfs,
    fun hr ↦ by have := (ComplexDulacSeries.isReal_iff.mp hr).2.1; simp [s] at this; linarith⟩

/-- Literal negation of the real-Dulac-germ implication at `main.tex:356`. -/
theorem not_isReal_of_isRealDulacGerm :
    ¬ (∀ (C : ℝ) (f : ℂ → ℂ) (s : ComplexDulacSeries),
      IsRealDulacGerm f C → HasDulacExpansionOn f s (stdQuadDomain C) → s.IsReal) := fun h ↦
  let ⟨h1, h2, h3⟩ := erratum_3_real_dulac_counterexample; h3 (h 100 _ _ h1 h2)

/-- Sharp repair for `main.tex:356`: adding `s.IsHyperbolicPos` (in fact
`0 ≤ s.constCoeff.re`) yields `s.IsReal`. -/
theorem isReal_of_isRealDulacGerm_of_isHyperbolicPos {C : ℝ} {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hf : IsRealDulacGerm f C) (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) : s.IsReal :=
  let ⟨hc, hm⟩ := isRealDulacGerm_iff.mp hf
  isReal_of_hasDulacExpansionOn_realAxis (isComplexDulacGerm_iff.mp hc).1 hfs
    (fun _ hζ ↦ (hm hζ).2) (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2.le

/-! ### 2. Complex Iterated Logarithms and `stdQuadDomain` Asymptotics -/

private lemma re_complexIteratedLog_ge {k m : ℕ} (hmk : m ≤ k) {ζ : ℂ}
    (hζ : Real.iteratedExp k 0 < ζ.re) :
    Real.iteratedLog m ζ.re ≤ (complexIteratedLog m ζ).re ∧ 0 < Real.iteratedLog m ζ.re ∧
      complexIteratedLog m ζ ∈ Complex.slitPlane ∧ complexIteratedLog m ζ ≠ 0 := by
  induction m with
  | zero =>
    have h0 := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hζ
    have hs := Complex.mem_slitPlane_iff.mpr (.inl h0)
    simpa only [complexIteratedLog_zero, Real.iteratedLog_zero] using
      ⟨le_rfl, h0, hs, Complex.slitPlane_ne_zero hs⟩
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hmk) with ⟨hm, hp, _⟩
    have hps := Real.iteratedLog_pos_of_iteratedExp_lt hmk hζ
    have hrs : Real.iteratedLog (m + 1) ζ.re ≤ (complexIteratedLog (m + 1) ζ).re := by
      rw [complexIteratedLog_succ, Complex.log_re]
      exact Real.log_le_log hp (hm.trans (Complex.re_le_norm _))
    have hs := Complex.mem_slitPlane_iff.mpr (.inl (hps.trans_le hrs))
    exact ⟨hrs, hps, hs, Complex.slitPlane_ne_zero hs⟩

private lemma analyticAt_iteratedLog_of_mem {k m : ℕ} (hmk : m ≤ k) {C R : ℝ}
    (hR : Real.iteratedExp k 0 < R) {ζ : ℂ} (hζ : ζ ∈ stdQuadGerm C R) :
    AnalyticAt ℂ (complexIteratedLog m) ζ ∧ complexIteratedLog m ζ ≠ 0 := by
  have hexp := hR.trans_le (mem_stdQuadGerm_iff.mp hζ).2
  refine ⟨?_, (re_complexIteratedLog_ge hmk hexp).2.2.2⟩
  induction m with
  | zero =>
    rw [show complexIteratedLog 0 = id from funext complexIteratedLog_zero]; exact analyticAt_id
  | succ m ih =>
    rw [show complexIteratedLog (m + 1) = fun w ↦ Complex.log (complexIteratedLog m w) from
      funext (complexIteratedLog_succ m)]
    exact (ih (Nat.le_of_succ_le hmk)).clog
      (re_complexIteratedLog_ge (Nat.le_of_succ_le hmk) hexp).2.2.1

private lemma exists_norm_complexIteratedLog_stdQuad_le {C : ℝ} (hC : 0 < C) {m : ℕ}
    (hm : 1 ≤ m) : ∃ N ≥ (1 : ℝ), ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖complexIteratedLog m ζ‖ ≤ N * Real.iteratedLog m ζ.re := by
  have hlog : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi := fun w hw ↦
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hw)]
      exact add_le_add le_rfl (Complex.abs_arg_le_pi w))
  induction m, hm using Nat.le_induction with
  | base =>
    rcases stdQuadDomain_norm_le hC with ⟨K, hK2, hK⟩
    refine ⟨Real.log K + 2 + Real.pi, by linarith [Real.pi_pos, Real.log_nonneg (by linarith)],
      eventually_domainFilter_iff.mpr ⟨Real.iteratedExp 1 1, fun ζ hζ hζR ↦ ?_⟩⟩
    have hre1 := (Real.one_le_iteratedExp_one 1).trans hζR
    have h1 : Real.log ‖ζ‖ ≤ Real.log K + 2 * Real.log ζ.re :=
      (Real.log_le_log (zero_lt_one.trans_le (hre1.trans (Complex.re_le_norm ζ)))
        (hK ζ hζ hre1)).trans_eq (by
          rw [Real.log_mul (by linarith) (pow_ne_zero 2 (by linarith)), Real.log_pow,
            Nat.cast_ofNat])
    have h1_log : 1 ≤ Real.log ζ.re := by
      simpa only [Real.iteratedLog_one] using Real.one_le_iteratedLog le_rfl hζR
    rw [complexIteratedLog_one, Real.iteratedLog_one]
    nlinarith only [(hlog ζ (hre1.trans (Complex.re_le_norm ζ))).trans (add_le_add h1 le_rfl),
      h1_log, Real.log_nonneg (by linarith : 1 ≤ K), Real.pi_pos]
  | succ m _ ih =>
    rcases ih with ⟨N, hN1, hbd⟩
    refine ⟨1 + Real.log N + Real.pi, by linarith [Real.pi_pos, Real.log_nonneg hN1], ?_⟩
    filter_upwards [hbd, eventually_domainFilter_iff.mpr
      ⟨Real.iteratedExp (m + 1) 1, fun _ _ h ↦ h⟩] with ζ hζ_bd hζR
    have h1_m := Real.one_le_iteratedLog (Nat.le_succ m) hζR
    have h1_w := h1_m.trans (norm_complexIteratedLog_ge le_rfl (((Real.iteratedExp_le_of_le
      (Nat.le_succ m) 0).trans_lt (Real.iteratedExp_zero_lt_one (m + 1))).trans_le hζR)).1
    have hlw : Real.log ‖complexIteratedLog m ζ‖ ≤ Real.log N + Real.iteratedLog (m + 1) ζ.re :=
      (Real.log_le_log (zero_lt_one.trans_le h1_w) hζ_bd).trans_eq
        (Real.log_mul (by linarith) (by linarith))
    rw [complexIteratedLog_succ]
    nlinarith only [(hlog _ h1_w).trans (add_le_add hlw le_rfl),
      Real.one_le_iteratedLog le_rfl hζR, Real.log_nonneg hN1, Real.pi_pos]

private lemma iteratedLog_le_of_le {i j : ℕ} (hij : i ≤ j) {x : ℝ}
    (hx : Real.iteratedExp j 0 < x) : Real.iteratedLog j x ≤ Real.iteratedLog i x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hxj := (Real.iteratedExp_lt_iteratedExp_succ j 0).trans hx
    exact ((Real.log_le_sub_one_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxj)).trans
      (by linarith)).trans (ih hxj)

private lemma tendsto_re_domainFilter (D : Set ℂ) : Tendsto Complex.re (domainFilter D) atTop :=
  domainFilter_def D ▸ Filter.tendsto_inf_left Filter.tendsto_comap

private lemma isLittleO_of_norm_le_mul_tendsto {α E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {l : Filter α} {f : α → E} {g : α → F} {u : α → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hbd : ∀ᶠ x in l, ‖f x‖ ≤ u x * ‖g x‖) : f =o[l] g :=
  Asymptotics.isLittleO_iff.mpr fun _ hc ↦ by
    filter_upwards [hu (Iio_mem_nhds hc), hbd] with _ hux hx
    exact hx.trans (by gcongr; exact hux.le)

private lemma tendsto_inv_iteratedLog_mul_succ_rpow_zero (m : ℕ) (q : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.iteratedLog m x)⁻¹ * (Real.iteratedLog (m + 1) x) ^ q)
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.iteratedLog_succ] using
    ((isLittleO_log_rpow_rpow_atTop q one_pos).tendsto_div_nhds_zero.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
        rw [Real.rpow_one, div_eq_inv_mul])).comp (Real.tendsto_iteratedLog_atTop m)

private lemma stdQuad_tendsto_inv_iteratedLog_zero (C : ℝ) (m : ℕ) :
    Tendsto (fun ζ : ℂ ↦ (complexIteratedLog m ζ)⁻¹) (domainFilter (stdQuadDomain C)) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (Real.tendsto_iteratedLog_atTop m)).comp (tendsto_re_domainFilter _))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_domainFilter_iff.mpr
      ⟨Real.iteratedExp m 0 + 1, fun ζ _ hζR ↦ by
        have h := norm_complexIteratedLog_ge le_rfl (by linarith)
        rw [norm_inv]; exact inv_anti₀ h.2.1 h.1⟩)

private lemma exists_norm_complexIteratedLog_le_log {C : ℝ} (hC : 0 < C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ N ≥ (1 : ℝ), ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖complexIteratedLog m ζ‖ ≤ N * Real.log ζ.re := by
  rcases exists_norm_complexIteratedLog_stdQuad_le hC hm with ⟨N, hN1, hN⟩
  refine ⟨N, hN1, ?_⟩
  filter_upwards [hN, eventually_domainFilter_iff.mpr
    ⟨Real.iteratedExp m 0 + 1, fun _ _ h ↦ h⟩] with ζ hζ hζR
  exact hζ.trans (mul_le_mul_of_nonneg_left (by
    simpa only [Real.iteratedLog_one] using iteratedLog_le_of_le hm (by linarith)) (by linarith))

private lemma norm_complexLogScale_eq (ε : ℝ) (k : ℕ) (ζ : ℂ) :
    ‖complexLogScale ε k ζ‖ = (∏ j ∈ Finset.range k, ‖complexIteratedLog j ζ‖⁻¹) *
      ‖complexIteratedLog k ζ‖ ^ (-(1 + ε)) := by
  rw [complexLogScale_def, norm_mul, norm_prod,
    show (-(1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  simp only [norm_inv]

private lemma stdQuad_inv_log1_sq_rpow_isLittleO_scale {C ε : ℝ} (hC : 0 < C)
    {k : ℕ} (hk : k = 2 ∨ k = 3) {p : ℝ} (hp : 0 ≤ p + 1 + ε) {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖f ζ‖ ≤ M * ‖ζ‖⁻¹ * (‖complexIteratedLog 1 ζ‖⁻¹) ^ 2 *
        (∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖⁻¹) * ‖complexIteratedLog k ζ‖ ^ p) :
    f =o[domainFilter (stdQuadDomain C)] complexLogScale ε k := by
  have hk2 : 2 ≤ k := by rcases hk with rfl | rfl <;> omega
  rcases exists_norm_complexIteratedLog_stdQuad_le hC (m := k) (by omega) with ⟨N, hN1, hNk⟩
  refine isLittleO_of_norm_le_mul_tendsto (by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds.mul
      ((tendsto_inv_iteratedLog_mul_succ_rpow_zero 1 (p + 1 + ε)).comp
        (tendsto_re_domainFilter (stdQuadDomain C))) :
      Tendsto (fun ζ : ℂ ↦ M * N ^ (p + 1 + ε) * _) _ _)) ?_
  filter_upwards [hf, hNk, eventually_domainFilter_iff.mpr
    ⟨Real.iteratedExp k 0 + 1, fun _ _ h ↦ h⟩] with ζ hbd hζk hζR
  have hexp : Real.iteratedExp k 0 < ζ.re := by linarith
  have hpos : ∀ j ≤ k, 0 < ‖complexIteratedLog j ζ‖ := fun j hj ↦
    (norm_complexIteratedLog_ge hj hexp).2.1.trans_le (norm_complexIteratedLog_ge hj hexp).1
  have h1 := norm_complexIteratedLog_ge (k := k) (m := 1) (by omega) hexp
  have hrpow : ‖complexIteratedLog k ζ‖ ^ (p + 1 + ε) ≤
      N ^ (p + 1 + ε) * (Real.iteratedLog 2 ζ.re) ^ (p + 1 + ε) :=
    (Real.rpow_le_rpow (norm_nonneg _) (hζk.trans (mul_le_mul_of_nonneg_left
      (iteratedLog_le_of_le hk2 hexp) (by linarith))) hp).trans_eq (Real.mul_rpow (by linarith)
      (norm_complexIteratedLog_ge (k := k) (m := 2) hk2 hexp).2.1.le)
  have hr : ‖complexIteratedLog k ζ‖ ^ (p + 1 + ε) * (‖complexIteratedLog k ζ‖ ^ (1 + ε))⁻¹ =
      ‖complexIteratedLog k ζ‖ ^ p := by
    rw [show p + 1 + ε = p + (1 + ε) by ring, Real.rpow_add (hpos k le_rfl),
      mul_inv_cancel_right₀ (Real.rpow_pos_of_pos (hpos k le_rfl) _).ne']
  rw [norm_complexLogScale_eq, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 2) hk2,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 2 k), ← Finset.range_eq_Ico,
    Finset.prod_range_succ, Finset.prod_range_one, complexIteratedLog_zero,
    Real.rpow_neg (hpos k le_rfl).le]
  refine (hbd.trans_eq (show _ = M * (‖complexIteratedLog 1 ζ‖⁻¹ *
      ‖complexIteratedLog k ζ‖ ^ (p + 1 + ε)) * ((‖ζ‖⁻¹ * ‖complexIteratedLog 1 ζ‖⁻¹ *
      ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖⁻¹) *
      (‖complexIteratedLog k ζ‖ ^ (1 + ε))⁻¹) by rw [← hr]; ring)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
    (inv_anti₀ h1.2.1 h1.1) hrpow (by positivity) (inv_nonneg.mpr h1.2.1.le)) hM)
    (by positivity)).trans_eq (by ring)

private lemma stdQuad_inv_sq_rpow_isLittleO_scale {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {k : ℕ} (hk : k = 2 ∨ k = 3) {p : ℝ} (hp : 0 ≤ p) {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖f ζ‖ ≤ M * (‖ζ‖⁻¹) ^ 2 * ‖complexIteratedLog k ζ‖ ^ p) :
    f =o[domainFilter (stdQuadDomain C)] complexLogScale ε k := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  rcases exists_norm_complexIteratedLog_le_log hC (m := 1) le_rfl with ⟨N₁, _, h1⟩
  rcases exists_norm_complexIteratedLog_le_log hC (m := 2) (by omega) with ⟨N₂, _, h2⟩
  have ht : Tendsto (fun ζ : ℂ ↦ N₁ ^ 2 * N₂ * (ζ.re⁻¹ * (Real.log ζ.re) ^ ((3 : ℕ) : ℝ)))
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
    simpa [Real.iteratedLog_one] using tendsto_const_nhds.mul
      ((tendsto_inv_iteratedLog_mul_succ_rpow_zero 0 3).comp (tendsto_re_domainFilter _))
  refine stdQuad_inv_log1_sq_rpow_isLittleO_scale hC hk (p := p) (by linarith) hM ?_
  filter_upwards [hf, h1, h2, ht (Iio_mem_nhds one_pos), eventually_domainFilter_iff.mpr
    ⟨Real.iteratedExp k 1, fun _ _ h ↦ h⟩] with ζ hbd hz1 hz2 hlt hζR
  have hexp := (Real.iteratedExp_zero_lt_one k).trans_le hζR
  have hre_pos := (Real.iteratedExp_pos hk1 0).trans hexp
  have hlog1 : 1 ≤ Real.log ζ.re := by
    simpa only [Real.iteratedLog_one] using Real.one_le_iteratedLog hk1 hζR
  have hpos : ∀ j ≤ k, 0 < ‖complexIteratedLog j ζ‖ := fun j hj ↦
    (norm_complexIteratedLog_ge hj hexp).2.1.trans_le (norm_complexIteratedLog_ge hj hexp).1
  have hico2 : ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖ ≤ N₂ * Real.log ζ.re := by
    rcases hk with rfl | rfl
    · simp; nlinarith
    · rw [show Finset.Ico 2 3 = {2} by decide, Finset.prod_singleton]; exact hz2
  have hprod_pos : 0 < ‖complexIteratedLog 1 ζ‖ ^ 2 *
      ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖ := mul_pos (sq_pos_of_pos (hpos 1 hk1))
    (Finset.prod_pos fun j hj ↦ hpos j (Finset.mem_Ico.mp hj).2.le)
  have hmul1 : ‖ζ‖⁻¹ * (‖complexIteratedLog 1 ζ‖ ^ 2 *
      ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖) ≤ 1 := by
    change N₁ ^ 2 * N₂ * (ζ.re⁻¹ * Real.log ζ.re ^ ((3 : ℕ) : ℝ)) < 1 at hlt
    rw [Real.rpow_natCast] at hlt
    exact (mul_le_mul (inv_anti₀ hre_pos (Complex.re_le_norm ζ)) (mul_le_mul (pow_le_pow_left₀
      (norm_nonneg _) hz1 2) hico2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans ((le_of_eq (by ring)).trans hlt.le)
  have hinv_le : ‖ζ‖⁻¹ ≤ (‖complexIteratedLog 1 ζ‖⁻¹) ^ 2 *
      ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖⁻¹ := by
    rw [inv_pow, Finset.prod_inv_distrib, ← mul_inv]
    exact (mul_inv_cancel_right₀ hprod_pos.ne' ‖ζ‖⁻¹).symm.trans_le
      ((mul_le_mul_of_nonneg_right hmul1 (inv_nonneg.mpr hprod_pos.le)).trans_eq (one_mul _))
  exact (hbd.trans (show _ ≤ M * (‖ζ‖⁻¹ * ((‖complexIteratedLog 1 ζ‖⁻¹) ^ 2 *
      ∏ j ∈ Finset.Ico 2 k, ‖complexIteratedLog j ζ‖⁻¹)) * ‖complexIteratedLog k ζ‖ ^ p by
    rw [sq]; gcongr)).trans_eq (by ring)

private lemma stdQuad_rpow_mul_exp_neg_isLittleO_complexLogScale {C ε a : ℝ} (hC : 0 < C)
    (hε : 0 < ε) (ha : 0 < a) {k : ℕ} (hk : k = 2 ∨ k = 3) (n : ℕ) :
    (fun ζ : ℂ ↦ ‖ζ‖ ^ n * Real.exp (-a * ζ.re)) =o[domainFilter (stdQuadDomain C)]
      complexLogScale ε k := by
  rcases stdQuadDomain_norm_le hC with ⟨K, _, hK⟩
  have ht : Tendsto (fun ζ : ℂ ↦ K ^ (n + 2) * (ζ.re ^ ((2 * (n + 2) : ℕ) : ℝ) *
      Real.exp (-a * ζ.re))) (domainFilter (stdQuadDomain C)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * (n + 2) : ℕ) a ha).comp (tendsto_re_domainFilter (stdQuadDomain C))) :
        Tendsto (fun ζ : ℂ ↦ K ^ (n + 2) * _) _ _)
  refine stdQuad_inv_sq_rpow_isLittleO_scale hC hε hk (p := 0) le_rfl zero_le_one ?_
  filter_upwards [ht (Iio_mem_nhds one_pos), eventually_domainFilter_iff.mpr
    ⟨1, fun ζ hζ hζ1 ↦ And.intro hζ hζ1⟩] with ζ hlt ⟨hζ, hζ1⟩
  have hζ_pos : 0 < ‖ζ‖ := (zero_lt_one.trans_le hζ1).trans_le (Complex.re_le_norm ζ)
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) (hK ζ hζ hζ1) (n + 2)).trans_eq
    (by rw [mul_pow, ← pow_mul])
  change K ^ (n + 2) * (ζ.re ^ ((2 * (n + 2) : ℕ) : ℝ) * Real.exp (-a * ζ.re)) < 1 at hlt
  rw [Real.rpow_natCast] at hlt
  have hbd : ‖ζ‖ ^ n * ‖ζ‖ ^ 2 * Real.exp (-a * ζ.re) ≤ 1 :=
    ((show ‖ζ‖ ^ n * ‖ζ‖ ^ 2 * Real.exp (-a * ζ.re) = ‖ζ‖ ^ (n + 2) * Real.exp (-a * ζ.re) by
      rw [pow_add]).symm ▸ (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
      (by ring)).trans hlt.le
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_zero, mul_one]
  exact ((show ‖ζ‖ ^ n * Real.exp (-a * ζ.re) = (‖ζ‖ ^ n * ‖ζ‖ ^ 2 * Real.exp (-a * ζ.re)) *
    (‖ζ‖⁻¹) ^ 2 by field_simp [hζ_pos.ne']).symm ▸ mul_le_mul_of_nonneg_right hbd (by positivity))

private lemma stdQuad_tendsto_complexLogScale_zero {C ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    Tendsto (complexLogScale ε k) (domainFilter (stdQuadDomain C)) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_re_domainFilter _))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_domainFilter_iff.mpr
      ⟨Real.iteratedExp k 1, fun _ _ hζR ↦ (norm_complexLogScale_le (by linarith) k
        ((Real.iteratedExp_zero_lt_one k).trans_le hζR)).trans (decayBound_le_inv hε hζR)⟩)

private lemma real_axis_tendsto_stdQuadDomain {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (domainFilter (stdQuadDomain C)) := by
  rw [domainFilter_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  exact ⟨tendsto_id, (eventually_gt_atTop C).mono fun _ hx ↦ real_mem_stdQuadDomain hC hx⟩

private lemma complexLogScale_three_real_isBigO {ε : ℝ} (hε : 0 ≤ ε) :
    (fun x : ℝ ↦ complexLogScale ε 3 (x : ℂ)) =O[atTop] fun x : ℝ ↦ x⁻¹ :=
  Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop (Real.iteratedExp 3 1)).mono fun x hx ↦ by
    have hx3 := (Real.iteratedExp_zero_lt_one 3).trans_le hx
    rw [one_mul, Real.norm_of_nonneg
      (inv_nonneg.mpr ((Real.iteratedExp_pos (by omega) 0).trans hx3).le)]
    exact (norm_complexLogScale_le (by linarith) 3 (by simpa using hx3)).trans
      (decayBound_le_inv hε hx)⟩

/-! ### 3. Theorem A Example (1) (`main.tex:860–863`) -/

/-- The hyperbolic logarithmic map from Theorem A Example (1) (`main.tex:860`), with shift
$\beta = 2 + 3\pi\mathrm{i}$. -/
def theoremAExample1Fn (ζ : ℂ) : ℂ :=
  ζ + (2 + 3 * Real.pi * Complex.I) + ζ⁻¹ * (complexIteratedLog 1 ζ) ^ (-2 : ℤ) +
    ζ ^ (-2 : ℤ) * (complexIteratedLog 2 ζ) ^ (2 : ℤ) +
    Complex.exp (-ζ) / (1 - Complex.exp (-ζ) * complexIteratedLog 1 ζ)

/-- Definitional formula for `theoremAExample1Fn`. -/
theorem theoremAExample1Fn_def (ζ : ℂ) :
    theoremAExample1Fn ζ =
      ζ + (2 + 3 * Real.pi * Complex.I) + ζ⁻¹ * (complexIteratedLog 1 ζ) ^ (-2 : ℤ) +
        ζ ^ (-2 : ℤ) * (complexIteratedLog 2 ζ) ^ (2 : ℤ) +
        Complex.exp (-ζ) / (1 - Complex.exp (-ζ) * complexIteratedLog 1 ζ) := by
  unfold theoremAExample1Fn; rfl

private lemma eventually_norm_exp_mul_log1_le_half {C : ℝ} (hC : 0 < C) :
    ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖Complex.exp (-ζ) * complexIteratedLog 1 ζ‖ ≤ 1 / 2 := by
  rcases exists_norm_complexIteratedLog_le_log hC (m := 1) le_rfl with ⟨N₁, hN₁_ge, hN₁⟩
  have ht : Tendsto (fun ζ : ℂ ↦ N₁ * (ζ.re ^ (1 : ℝ) * Real.exp (-1 * ζ.re)))
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1
      one_pos).comp (tendsto_re_domainFilter _)) : Tendsto (fun ζ : ℂ ↦ N₁ * _) _ _)
  filter_upwards [hN₁, ht (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_domainFilter_iff.mpr ⟨1, fun _ _ h ↦ h⟩] with ζ hL₁ hd hζ1
  have hlog := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith : ζ.re - 1 ≤ ζ.re)
  rw [norm_mul, Complex.norm_exp, neg_re]
  exact (mul_le_mul_of_nonneg_left (hL₁.trans (mul_le_mul_of_nonneg_left hlog
    (by linarith))) (Real.exp_pos _).le).trans
    (by simpa [Real.rpow_one, mul_comm, mul_assoc, mul_left_comm] using hd.le)

private lemma theoremAExample1Fn_isLittleO {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    (fun ζ ↦ theoremAExample1Fn ζ - (ζ + ((2 : ℂ) + 3 * Real.pi * Complex.I)))
      =o[domainFilter (stdQuadDomain C)] complexLogScale ε 2 := by
  rw [show (fun ζ ↦ theoremAExample1Fn ζ - (ζ + ((2 : ℂ) + 3 * Real.pi * Complex.I))) =
      fun ζ ↦ ζ⁻¹ * (complexIteratedLog 1 ζ) ^ (-2 : ℤ) +
        ζ ^ (-2 : ℤ) * (complexIteratedLog 2 ζ) ^ (2 : ℤ) +
        Complex.exp (-ζ) / (1 - Complex.exp (-ζ) * complexIteratedLog 1 ζ) from
      funext fun ζ ↦ by rw [theoremAExample1Fn_def]; ring]
  refine ((stdQuad_inv_log1_sq_rpow_isLittleO_scale (ε := ε) hC (Or.inl rfl) (p := 0)
      (by linarith) zero_le_one (Eventually.of_forall fun ζ ↦ by simp [zpow_neg])).add
    (stdQuad_inv_sq_rpow_isLittleO_scale hC hε (Or.inl rfl) (p := 2) (by norm_num) zero_le_one
      (Eventually.of_forall fun ζ ↦ by simp [zpow_neg]))).add
    ((Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩).trans_isLittleO
      (stdQuad_rpow_mul_exp_neg_isLittleO_complexLogScale hC hε one_pos (Or.inl rfl) 0))
  filter_upwards [eventually_norm_exp_mul_log1_le_half hC] with ζ hbd
  have hnorm := norm_sub_norm_le (1 : ℂ) (Complex.exp (-ζ) * complexIteratedLog 1 ζ)
  rw [norm_one] at hnorm
  rw [norm_div, Complex.norm_exp, neg_re, pow_zero, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv, mul_comm 2 _,
    show (-1 : ℝ) * ζ.re = -ζ.re by ring]
  exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ (by linarith) (by norm_num)).mpr
    (by linarith)) (Real.exp_pos _).le

/-- **Theorem A Example (1)** (`main.tex:860–863`): for any `C > 0`, `ε > 0`, and
$\beta = 2 + 3\pi\mathrm{i}$, `theoremAExample1Fn` satisfies the Theorem A conditions for $k = 2$
on `stdQuadGerm C R` for all sufficiently large $R > \exp^{\circ 2}(0)$. -/
theorem theoremA_example_1 {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    let β : ℂ := (2 : ℂ) + 3 * Real.pi * Complex.I
    ∃ R₀ > Real.iteratedExp 2 0, ∀ R ≥ R₀,
      AnalyticOnNhd ℂ theoremAExample1Fn (stdQuadGerm C R) ∧
      (fun ζ ↦ theoremAExample1Fn ζ - (ζ + β))
        =o[domainFilter (stdQuadGerm C R)] complexLogScale ε 2 ∧
      MapsTo theoremAExample1Fn (stdQuadGerm C R) (stdQuadGerm C R) ∧
      domainTail (maximalInvariantSub theoremAExample1Fn (stdQuadDomain C)) R =
        stdQuadGerm C R ∧
      TendstoUniformlyOn (fun n : ℕ ↦ fun ζ ↦ theoremAExample1Fn^[n] ζ - (n : ℂ) * β)
        (koenigsLimit theoremAExample1Fn β) atTop (stdQuadGerm C R) ∧
      AnalyticOnNhd ℂ (koenigsLimit theoremAExample1Fn β) (interior (stdQuadGerm C R)) ∧
      IsTangentToIdOn (koenigsLimit theoremAExample1Fn β) (stdQuadGerm C R) ∧
      (∀ ζ ∈ stdQuadGerm C R,
        koenigsLimit theoremAExample1Fn β (theoremAExample1Fn ζ) =
          koenigsLimit theoremAExample1Fn β ζ + β) := by
  intro β; have hβ : 0 < β.re := by simp [β]
  rcases isTypeDomain_stdQuadGerm hC hβ hε 2 with ⟨R_td, _, htd⟩
  rcases eventually_domainFilter_iff.mp (eventually_norm_exp_mul_log1_le_half hC) with ⟨R_h, hRh⟩
  let R_base : ℝ := max (max R_td R_h) (max C (Real.iteratedExp 2 0) + 1)
  have hR_base_exp : Real.iteratedExp 2 0 < R_base := by
    linarith [le_max_right (max R_td R_h) (max C (Real.iteratedExp 2 0) + 1),
      le_max_right C (Real.iteratedExp 2 0)]
  have htype_base := htd R_base ((le_max_left R_td R_h).trans (le_max_left _ _))
  have hana_base : AnalyticOnNhd ℂ theoremAExample1Fn (stdQuadGerm C R_base) := fun ζ hζ ↦ by
    obtain ⟨_, h0⟩ := analyticAt_iteratedLog_of_mem (k := 2) (m := 0) (by omega) hR_base_exp hζ
    obtain ⟨a1, h1⟩ := analyticAt_iteratedLog_of_mem (k := 2) (m := 1) (by omega) hR_base_exp hζ
    obtain ⟨a2, h2⟩ := analyticAt_iteratedLog_of_mem (k := 2) (m := 2) le_rfl hR_base_exp hζ
    rw [complexIteratedLog_zero] at h0
    have hden : 1 - Complex.exp (-ζ) * complexIteratedLog 1 ζ ≠ 0 := fun h0 ↦ by
      have hn : ‖Complex.exp (-ζ) * complexIteratedLog 1 ζ‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      linarith [hRh ζ (mem_stdQuadGerm_iff.mp hζ).1 (((le_max_right R_td R_h).trans
        (le_max_left _ _)).trans (mem_stdQuadGerm_iff.mp hζ).2)]
    exact ((((analyticAt_id.add analyticAt_const).add ((analyticAt_id.inv h0).mul
      (a1.zpow h1))).add ((analyticAt_id.zpow h0).mul (a2.zpow h2))).add
      ((analyticAt_id.neg.cexp).div (analyticAt_const.sub ((analyticAt_id.neg.cexp).mul a1))
        hden)).congr (Eventually.of_forall fun w ↦ (theoremAExample1Fn_def w).symm)
  have hasy_all := theoremAExample1Fn_isLittleO hC hε
  have hmax_eq : maximalTypeDomain β ε 2 (stdQuadGerm C R_base) = stdQuadGerm C R_base :=
    Subset.antisymm (maximalTypeDomain_subset _ _ _ _) fun _ hζ ↦
      mem_maximalTypeDomain_iff.mpr ⟨stdQuadGerm C R_base, Subset.rfl, htype_base, hζ⟩
  rcases prop_3_4_invariance hβ hε 2
      (isAdmissibleDomain_iff.mpr ⟨stdQuadGerm C R_base, Subset.rfl, htype_base⟩)
      (by linarith : Real.iteratedExp 2 0 < R_base + 1)
      (hana_base.mono fun _ hζ ↦ (mem_domainTail_iff.mp hζ).1)
      (hasy_all.mono (domainFilter_mono fun _ hζ ↦
        (mem_stdQuadGerm_iff.mp (mem_domainTail_iff.mp hζ).1).1)) with ⟨R_p, hR_p, hprop⟩
  have hD_adm := isAdmissibleDomain_stdQuadDomain hC hβ hε 2
  have hana_t : AnalyticOnNhd ℂ theoremAExample1Fn (domainTail (stdQuadDomain C) R_base) :=
    stdQuadGerm_def C R_base ▸ hana_base
  have hasy_t : (fun ζ ↦ theoremAExample1Fn ζ - (ζ + β))
      =o[domainFilter (domainTail (stdQuadDomain C) R_base)] complexLogScale ε 2 :=
    stdQuadGerm_def C R_base ▸ hasy_all.mono
      (domainFilter_mono fun _ h ↦ (mem_stdQuadGerm_iff.mp h).1)
  rcases theorem_A_i hβ hε 2 (stdQuadDomain_subset_rightHalfPlane hC) hD_adm hR_base_exp
      hana_t hasy_t with ⟨R_i, _, hi⟩
  rcases theorem_A_iii hβ hε 2 (stdQuadDomain_subset_rightHalfPlane hC) hD_adm hR_base_exp
      hana_t hasy_t with ⟨R_iii, _, hiii⟩
  refine ⟨max R_p (max R_i R_iii),
    hR_base_exp.trans (by linarith [hR_p, le_max_left R_p (max R_i R_iii)]), fun R hR ↦ ?_⟩
  have hR_le : R_base ≤ R := by linarith [le_max_left R_p (max R_i R_iii)]
  have hmaps : MapsTo theoremAExample1Fn (stdQuadGerm C R) (stdQuadGerm C R) := by
    have hp := (hprop R ((le_max_left R_p (max R_i R_iii)).trans hR)).1
    rwa [hmax_eq, stdQuadGerm_def, domainTail_domainTail, max_eq_right hR_le,
      ← stdQuadGerm_def] at hp
  have hmax_inv : domainTail (maximalInvariantSub theoremAExample1Fn (stdQuadDomain C)) R =
      stdQuadGerm C R := Subset.antisymm (fun _ hζ ↦ mem_stdQuadGerm_iff.mpr
      ⟨maximalInvariantSub_subset _ _ (mem_domainTail_iff.mp hζ).1, (mem_domainTail_iff.mp hζ).2⟩)
    (fun _ hζ ↦ mem_domainTail_iff.mpr ⟨subset_maximalInvariantSub
      (fun _ hw ↦ (mem_stdQuadGerm_iff.mp hw).1) hmaps hζ, (mem_stdQuadGerm_iff.mp hζ).2⟩)
  rcases hi R (((le_max_left R_i R_iii).trans (le_max_right _ _)).trans hR) with
    ⟨_, _, _, _, _, hunif, hana_k, _, habel⟩
  rcases hiii R (((le_max_right R_i R_iii).trans (le_max_right _ _)).trans hR) with ⟨htan, _⟩
  rw [hmax_inv] at hunif hana_k habel htan
  exact ⟨hana_base.mono fun _ hζ ↦ mem_stdQuadGerm_iff.mpr
      ⟨(mem_stdQuadGerm_iff.mp hζ).1, hR_le.trans (mem_stdQuadGerm_iff.mp hζ).2⟩,
    hasy_all.mono (domainFilter_mono fun _ hw ↦ (mem_stdQuadGerm_iff.mp hw).1),
    hmaps, hmax_inv, hunif, hana_k, htan, habel⟩

/-! ### 4. Theorem A Example (2) and Footnote 1 (`main.tex:865–879`) -/

/-- The hyperbolic logarithmic map $f$ from Theorem A Example (2) (`main.tex:867–868`), with
shift $\beta = 2 + 3\pi\mathrm{i}$. -/
def theoremAExample2Fn (ζ : ℂ) : ℂ :=
  ζ + (2 + 3 * Real.pi * Complex.I) + (complexIteratedLog 1 ζ)⁻¹ +
    ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ +
    4 * ζ⁻¹ * (complexIteratedLog 1 ζ)⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ +
    ζ ^ (-2 : ℤ) + Complex.exp (-ζ) * (complexIteratedLog 1 ζ) ^ 2 + Complex.exp (-2 * ζ)

/-- Definitional formula for `theoremAExample2Fn`. -/
theorem theoremAExample2Fn_def (ζ : ℂ) :
    theoremAExample2Fn ζ =
      ζ + (2 + 3 * Real.pi * Complex.I) + (complexIteratedLog 1 ζ)⁻¹ +
        ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ +
        4 * ζ⁻¹ * (complexIteratedLog 1 ζ)⁻¹ * (complexIteratedLog 2 ζ)⁻¹ *
          complexIteratedLog 3 ζ +
        ζ ^ (-2 : ℤ) + Complex.exp (-ζ) * (complexIteratedLog 1 ζ) ^ 2 + Complex.exp (-2 * ζ) := by
  unfold theoremAExample2Fn; rfl

/-- The logarithmic normal form $f_0$ from Theorem A Example (2) (`main.tex:877`). -/
def theoremAExample2NormalForm (ζ : ℂ) : ℂ :=
  ζ + (2 + 3 * Real.pi * Complex.I) + (complexIteratedLog 1 ζ)⁻¹ +
    ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ +
    4 * ζ⁻¹ * (complexIteratedLog 1 ζ)⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ

/-- Definitional formula for `theoremAExample2NormalForm`. -/
theorem theoremAExample2NormalForm_def (ζ : ℂ) :
    theoremAExample2NormalForm ζ =
      ζ + (2 + 3 * Real.pi * Complex.I) + (complexIteratedLog 1 ζ)⁻¹ +
        ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ +
        4 * ζ⁻¹ * (complexIteratedLog 1 ζ)⁻¹ * (complexIteratedLog 2 ζ)⁻¹ *
          complexIteratedLog 3 ζ := by
  unfold theoremAExample2NormalForm; rfl

/-- Reciprocal iterated logarithm
$\boldsymbol{\ell}_j(\zeta) = \boldsymbol{L}_{j-1}(\zeta)^{-1}$. -/
def ellLog (j : ℕ) (ζ : ℂ) : ℂ := (complexIteratedLog (j - 1) ζ)⁻¹

/-- Definitional formula for `ellLog`. -/
theorem ellLog_def (j : ℕ) (ζ : ℂ) :
    ellLog j ζ = (complexIteratedLog (j - 1) ζ)⁻¹ := by unfold ellLog; rfl

/-- The $z$-chart reciprocal iterated logarithm $\boldsymbol{\ell}_j(z)$ on
`RiemannLogSurface`. -/
def ellZChart (j : ℕ) (z : RiemannLogSurface) : ℂ := ellLog j (logChart z)

/-- Definitional formula for `ellZChart`. -/
theorem ellZChart_def (j : ℕ) (z : RiemannLogSurface) :
    ellZChart j z = ellLog j (logChart z) := by unfold ellZChart; rfl

/-- Evaluation of `ellZChart` along `expNegChart`. -/
@[simp] theorem ellZChart_expNegChart (j : ℕ) (ζ : ℂ) :
    ellZChart j (expNegChart ζ) = ellLog j ζ := by rw [ellZChart_def, logChart_expNegChart]

private lemma mapsTo_stdQuadGerm_of_norm_sub_le {C : ℝ} (hC : 0 < C) {β : ℂ} (_hβ : 0 < β.re)
    {δ : ℝ} (_hδ : 0 < δ) (hδβ : δ < β.re) :
    ∃ R_mvt > C, ∀ R ≥ R_mvt, ∀ g : ℂ → ℂ,
      (∀ ζ ∈ stdQuadGerm C R, ‖g ζ - (ζ + β)‖ ≤ δ) →
      MapsTo g (stdQuadGerm C R) (stdQuadGerm C R) := by
  let d := β.re - δ; have hd : 0 < d := sub_pos.mpr hδβ; let M := |β.im| + δ
  rcases eventually_atTop.mp ((tendsto_deriv_stdQuadHalfWidth_atTop hC).eventually
    (eventually_ge_atTop ((M + 1) / d))) with ⟨R₁, hR₁⟩
  refine ⟨max R₁ (C + 1), by linarith [le_max_right R₁ (C + 1)], fun R hR g hg ζ hζ ↦ ?_⟩
  rcases mem_stdQuadGerm_iff.mp hζ with ⟨hζD, hζR⟩
  rcases (mem_stdQuadDomain_iff hC).mp hζD with ⟨hζC, him_ζ⟩
  have hre_s := abs_le.mp ((Complex.abs_re_le_norm _).trans (hg ζ hζ))
  have him_s := abs_le.mp ((Complex.abs_im_le_norm _).trans (hg ζ hζ))
  rw [sub_re, add_re] at hre_s; rw [sub_im, add_im] at him_s
  have hre_g : ζ.re + d ≤ (g ζ).re := by dsimp [d]; linarith only [hre_s.1]
  have him_g : |(g ζ).im| < stdQuadHalfWidth C ζ.re + M := by
    have h1 : |(g ζ).im| ≤ |ζ.im + β.im| + δ := abs_le.mpr
      ⟨by linarith [neg_abs_le (ζ.im + β.im)], by linarith [le_abs_self (ζ.im + β.im)]⟩
    dsimp [M]; linarith [abs_add_le ζ.im β.im, him_ζ]
  have hcd := (contDiffOn_stdQuadHalfWidth hC).differentiableOn one_ne_zero
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (stdQuadHalfWidth C)
    (deriv (stdQuadHalfWidth C)) (by linarith : ζ.re < ζ.re + d)
    (hcd.continuousOn.mono fun _ hy ↦ hζC.trans_le hy.1)
    fun _ hy ↦ (hcd.differentiableAt (Ioi_mem_nhds (hζC.trans hy.1))).hasDerivAt
  have hmvt := congrArg (· * d) hslope
  rw [add_sub_cancel_left, div_mul_cancel₀ _ hd.ne'] at hmvt
  have hmul : M + 1 ≤ deriv (stdQuadHalfWidth C) c * d := (div_le_iff₀ hd).mp
    (hR₁ c (((le_max_left R₁ (C + 1)).trans hR).trans (hζR.trans hc.1.le)))
  have hhw_mono := (strictMonoOn_stdQuadHalfWidth hC).monotoneOn
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hre_g
  exact mem_stdQuadGerm_iff.mpr ⟨(mem_stdQuadDomain_iff hC).mpr
    ⟨by linarith, him_g.trans ((by linarith : stdQuadHalfWidth C ζ.re + M <
      stdQuadHalfWidth C (ζ.re + d)).trans_le hhw_mono)⟩, by linarith⟩

private lemma stdQuad_tendsto_A_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ζ ↦ ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ)
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rcases exists_norm_complexIteratedLog_le_log hC (m := 3) (by omega) with ⟨N₃, hN₃_ge, hN₃⟩
  have ht : Tendsto (fun ζ : ℂ ↦ N₃ * (ζ.re⁻¹ * Real.log ζ.re))
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.iteratedLog_zero, Real.iteratedLog_succ,
      Real.iteratedLog_one, Real.rpow_one, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_inv_iteratedLog_mul_succ_rpow_zero 0 1).comp (tendsto_re_domainFilter _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hN₃, eventually_domainFilter_iff.mpr ⟨Real.iteratedExp 3 1, fun _ _ h ↦ h⟩]
    with ζ hL₃ hζR
  have hexp3 := (Real.iteratedExp_zero_lt_one 3).trans_le hζR
  have hζ_pos := (Real.iteratedExp_pos (by omega : 1 ≤ 3) 0).trans hexp3
  have hlog1 := (Real.iteratedLog_pos_of_iteratedExp_lt (by omega : 1 ≤ 3) hexp3).le
  have hN₃_nn : 0 ≤ N₃ := zero_le_one.trans hN₃_ge
  have hinv2 := inv_le_one_of_one_le₀ ((Real.one_le_iteratedLog (by omega : 2 ≤ 3) hζR).trans
    (norm_complexIteratedLog_ge (k := 3) (m := 2) (by omega) hexp3).1)
  rw [norm_mul, norm_mul, norm_inv, norm_inv]
  exact (mul_le_mul (mul_le_mul (inv_anti₀ hζ_pos (Complex.re_le_norm ζ)) hinv2
    (by positivity) (by positivity)) hL₃ (by positivity) (by positivity)).trans_eq (by ring)

private lemma example2NormalForm_tendsto_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ζ ↦ theoremAExample2NormalForm ζ - (ζ + ((2 : ℂ) + 3 * Real.pi * Complex.I)))
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
  rw [show (fun ζ ↦ theoremAExample2NormalForm ζ - (ζ + ((2 : ℂ) + 3 * Real.pi * Complex.I))) =
      fun ζ ↦ (complexIteratedLog 1 ζ)⁻¹ + ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ
        + (4 : ℂ) * (complexIteratedLog 1 ζ)⁻¹ *
          (ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ) from
      funext fun ζ ↦ by rw [theoremAExample2NormalForm_def]; ring]
  have htA := stdQuad_tendsto_A_zero hC; have hl1 := stdQuad_tendsto_inv_iteratedLog_zero C 1
  simpa using (hl1.add htA).add ((tendsto_const_nhds.mul hl1).mul htA)

private lemma example2_diff_isLittleO {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    (fun ζ ↦ theoremAExample2Fn ζ - theoremAExample2NormalForm ζ)
      =o[domainFilter (stdQuadDomain C)] complexLogScale ε 3 := by
  rw [show (fun ζ ↦ theoremAExample2Fn ζ - theoremAExample2NormalForm ζ) =
      fun ζ ↦ ζ ^ (-2 : ℤ) + Complex.exp (-ζ) * (complexIteratedLog 1 ζ) ^ 2 +
        Complex.exp (-2 * ζ) from
      funext fun ζ ↦ by rw [theoremAExample2Fn_def, theoremAExample2NormalForm_def]; ring]
  have h1 := stdQuad_inv_sq_rpow_isLittleO_scale hC hε (Or.inr rfl) (p := 0) le_rfl
    zero_le_one (f := fun ζ ↦ ζ ^ (-2 : ℤ)) (Eventually.of_forall fun ζ ↦ by simp [zpow_neg])
  have h2 : (fun ζ ↦ Complex.exp (-ζ) * (complexIteratedLog 1 ζ) ^ 2)
      =o[domainFilter (stdQuadDomain C)] complexLogScale ε 3 := by
    rcases exists_norm_complexIteratedLog_le_log hC (m := 1) le_rfl with ⟨N₁, _, hN₁⟩
    refine (Asymptotics.isBigO_iff.mpr ⟨N₁ ^ 2, ?_⟩).trans_isLittleO
      (stdQuad_rpow_mul_exp_neg_isLittleO_complexLogScale hC hε one_pos (Or.inr rfl) 2)
    filter_upwards [hN₁, eventually_domainFilter_iff.mpr ⟨1, fun _ _ h ↦ h⟩] with ζ hL₁ hζ1
    have hlog := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith : ζ.re - 1 ≤ ζ.re)
    have hL₁_le := hL₁.trans (mul_le_mul_of_nonneg_left (hlog.trans (Complex.re_le_norm ζ))
      (by linarith))
    rw [norm_mul, Complex.norm_exp, neg_re, norm_pow, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL₁_le 2)
      (Real.exp_pos _).le).trans_eq (by rw [mul_pow, neg_one_mul]; ring)
  refine (h1.add h2).add ((Asymptotics.isBigO_iff.mpr
    ⟨1, Eventually.of_forall fun ζ ↦ ?_⟩).trans_isLittleO
    (stdQuad_rpow_mul_exp_neg_isLittleO_complexLogScale hC hε (by norm_num : (0 : ℝ) < 2)
      (Or.inr rfl) 0))
  rw [Complex.norm_exp, show (-2 * ζ).re = -2 * ζ.re by simp, pow_zero, one_mul, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma example2_normalForm_footnote1 {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    (fun ζ ↦ Complex.exp (-theoremAExample2NormalForm ζ) -
      Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * Complex.exp (-ζ) *
        (1 + (Complex.exp (-ellLog 2 ζ) - 1) -
          ellLog 1 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹ -
          3 * ellLog 1 ζ * ellLog 2 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹))
      =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-ζ) * complexLogScale ε 3 ζ := by
  let A : ℂ → ℂ := fun ζ ↦ ellLog 1 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹
  let v : ℂ → ℂ := fun ζ ↦ A ζ + 4 * ellLog 2 ζ * A ζ
  have hA_eq : ∀ ζ, A ζ = ζ⁻¹ * (complexIteratedLog 2 ζ)⁻¹ * complexIteratedLog 3 ζ := fun ζ ↦ by
    dsimp [A]; simp [ellLog_def, complexIteratedLog_zero]
  have hfact : (fun ζ ↦ Complex.exp (-theoremAExample2NormalForm ζ) -
        Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * Complex.exp (-ζ) *
          (1 + (Complex.exp (-ellLog 2 ζ) - 1) - ellLog 1 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹ -
            3 * ellLog 1 ζ * ellLog 2 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹)) =
      fun ζ ↦ Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * Complex.exp (-ζ) *
        (Complex.exp (-ellLog 2 ζ) * (Complex.exp (-v ζ) - (1 - v ζ)) -
          (Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ)) * A ζ -
          (Complex.exp (-ellLog 2 ζ) - 1) * (4 * ellLog 2 ζ * A ζ)) := funext fun ζ ↦ by
    have hnf : theoremAExample2NormalForm ζ =
        ζ + (2 + 3 * Real.pi * Complex.I) + ellLog 2 ζ + v ζ := by
      rw [theoremAExample2NormalForm_def]; dsimp [v]; rw [hA_eq, ellLog_def]; norm_num; ring
    rw [hnf, show -(ζ + (2 + 3 * Real.pi * Complex.I) + ellLog 2 ζ + v ζ) =
        -(2 + 3 * Real.pi * Complex.I) + (-ζ + (-ellLog 2 ζ + -v ζ)) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add]
    dsimp [v, A]; ring
  have htay2 : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖Complex.exp (-u) - (1 - u)‖ ≤ ‖u‖ ^ 2 * Real.exp 1 :=
    fun u hu ↦ by
      have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) 2
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, div_one, div_one, norm_neg,
        show (1 : ℂ) + -u = 1 - u by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (sq_nonneg _))
  have hl2_t : Tendsto (ellLog 2) (domainFilter (stdQuadDomain C)) (𝓝 0) :=
    (stdQuad_tendsto_inv_iteratedLog_zero C 1).congr fun _ ↦ (ellLog_def 2 _).symm
  have hev_l2 : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖ellLog 2 ζ‖ ≤ 1 / 4 :=
    (hl2_t.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num))).mono
      fun _ h ↦ (mem_ball_zero_iff.mp h).le
  have htA : Tendsto A (domainFilter (stdQuadDomain C)) (𝓝 0) :=
    (stdQuad_tendsto_A_zero hC).congr fun ζ ↦ (hA_eq ζ).symm
  have hev_v : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖v ζ‖ ≤ 1 :=
    ((by simpa [v] using htA.add ((tendsto_const_nhds.mul hl2_t).mul htA) :
      Tendsto v _ (𝓝 0)).eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mono
      fun _ h ↦ (mem_ball_zero_iff.mp h).le
  have hp1 : (fun ζ ↦ Complex.exp (-ellLog 2 ζ) * (Complex.exp (-v ζ) - (1 - v ζ)))
      =o[domainFilter (stdQuadDomain C)] complexLogScale ε 3 := by
    refine stdQuad_inv_sq_rpow_isLittleO_scale hC hε (Or.inr rfl) (p := 2) (by norm_num)
      (by positivity : 0 ≤ 4 * Real.exp 1 * Real.exp (1 / 4)) ?_
    filter_upwards [hev_l2, hev_v, eventually_domainFilter_iff.mpr
      ⟨Real.iteratedExp 3 1, fun _ _ h ↦ h⟩] with ζ hl2 hv hζR
    have hinv2 := inv_le_one_of_one_le₀ ((Real.one_le_iteratedLog (by omega : 2 ≤ 3) hζR).trans
      (norm_complexIteratedLog_ge (k := 3) (m := 2) (by omega)
        ((Real.iteratedExp_zero_lt_one 3).trans_le hζR)).1)
    have h14 : ‖1 + 4 * ellLog 2 ζ‖ ≤ 2 := (norm_add_le _ _).trans
      (by rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith)
    have hnorm_v : ‖v ζ‖ ≤ 2 * (‖ζ‖⁻¹ * ‖complexIteratedLog 3 ζ‖) := by
      rw [show v ζ = (1 + 4 * ellLog 2 ζ) * A ζ from by dsimp [v]; ring, hA_eq, norm_mul,
        norm_mul, norm_mul, norm_inv, norm_inv]
      exact (mul_le_mul h14 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2
        (by positivity)) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
    have hexp_l2 : ‖Complex.exp (-ellLog 2 ζ)‖ ≤ Real.exp (1 / 4) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rwa [norm_neg]))
    rw [norm_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (mul_le_mul hexp_l2 ((htay2 (v ζ) hv).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2) (Real.exp_pos 1).le))
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hp23 : (fun ζ ↦ -(Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ)) * A ζ -
      (Complex.exp (-ellLog 2 ζ) - 1) * (4 * ellLog 2 ζ * A ζ))
      =o[domainFilter (stdQuadDomain C)] complexLogScale ε 3 := by
    refine stdQuad_inv_log1_sq_rpow_isLittleO_scale hC (Or.inr rfl) (p := 1)
      (by linarith) (by positivity : 0 ≤ Real.exp 1 + 8) ?_
    filter_upwards [hev_l2] with ζ hl2
    have h2 : ‖Complex.exp (-ellLog 2 ζ) - 1‖ ≤ 2 * ‖ellLog 2 ζ‖ := by
      simpa [norm_neg] using
        Complex.norm_exp_sub_one_le (x := -ellLog 2 ζ) (by rw [norm_neg]; linarith)
    have hfac : ‖-(Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ)) -
        4 * ellLog 2 ζ * (Complex.exp (-ellLog 2 ζ) - 1)‖ ≤
        (Real.exp 1 + 8) * ‖ellLog 2 ζ‖ ^ 2 := by
      have hm1 : ‖-(Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ))‖ ≤
          ‖ellLog 2 ζ‖ ^ 2 * Real.exp 1 := by rw [norm_neg]; exact htay2 _ (by linarith)
      have hm2 : ‖4 * ellLog 2 ζ * (Complex.exp (-ellLog 2 ζ) - 1)‖ ≤
          4 * ‖ellLog 2 ζ‖ * (2 * ‖ellLog 2 ζ‖) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add hm1 hm2).trans_eq (by ring))
    rw [show Finset.Ico 2 3 = {2} by decide, Finset.prod_singleton, Real.rpow_one,
      show -(Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ)) * A ζ -
        (Complex.exp (-ellLog 2 ζ) - 1) * (4 * ellLog 2 ζ * A ζ) =
        (-(Complex.exp (-ellLog 2 ζ) - (1 - ellLog 2 ζ)) -
          4 * ellLog 2 ζ * (Complex.exp (-ellLog 2 ζ) - 1)) * A ζ by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans_eq (by
      rw [ellLog_def, hA_eq, norm_mul, norm_mul, norm_inv, norm_inv]; norm_num; ring)
  rw [hfact]
  exact ((Asymptotics.isBigO_refl (fun ζ ↦ Complex.exp (-ζ)) _).const_mul_left _).mul_isLittleO
    ((hp1.add hp23).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)

private lemma not_example2_sub_isLittleO_inv :
    ¬ ((fun x : ℝ ↦ theoremAExample2NormalForm (x : ℂ) -
          ((x : ℂ) + (2 + 3 * Real.pi * Complex.I))) =o[atTop] fun x : ℝ ↦ x⁻¹) ∧
    ¬ ((fun x : ℝ ↦ theoremAExample2Fn (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)))
        =o[atTop] fun x : ℝ ↦ x⁻¹) := by
  have hcl : ∀ {m : ℕ} {x : ℝ}, Real.iteratedExp m 0 < x →
      complexIteratedLog m (x : ℂ) = (Real.iteratedLog m x : ℂ) := fun {m x} hx ↦ by
    induction m with
    | zero => simp [complexIteratedLog_zero, Real.iteratedLog_zero]
    | succ m ih =>
      have hxm := (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hx
      rw [complexIteratedLog_succ, ih hxm, Real.iteratedLog_succ,
        ← Complex.ofReal_log (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxm).le]
  have hnf_err : ∀ᶠ x : ℝ in atTop,
      ‖theoremAExample2NormalForm (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I) +
        (Real.log x : ℂ)⁻¹)‖ ≤ (1 / 2 : ℝ) * (Real.log x)⁻¹ := by
    filter_upwards [(tendsto_inv_iteratedLog_mul_succ_rpow_zero 0 2)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      eventually_ge_atTop (Real.iteratedExp 3 1)] with x hx2 hx
    have hx3 := (Real.iteratedExp_zero_lt_one 3).trans_le hx
    have hx0 := (Real.iteratedExp_pos (by omega : 1 ≤ 3) 0).trans hx3
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.iteratedLog_one] using Real.one_le_iteratedLog (by omega : 1 ≤ 3) hx
    have hinv2 := inv_le_one_of_one_le₀ (Real.one_le_iteratedLog (by omega : 2 ≤ 3) hx)
    have hlog3 : Real.iteratedLog 3 x ≤ Real.log x := by
      simpa [Real.iteratedLog_one] using iteratedLog_le_of_le (i := 1) (j := 3) (by omega) hx3
    have hpos3 := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx3
    have heq : theoremAExample2NormalForm (x : ℂ) -
        ((x : ℂ) + (2 + 3 * Real.pi * Complex.I) + (Real.log x : ℂ)⁻¹) =
        ((1 + 4 * (Real.log x)⁻¹) * (x⁻¹ * (Real.iteratedLog 2 x)⁻¹ *
          Real.iteratedLog 3 x) : ℝ) := by
      rw [theoremAExample2NormalForm_def,
        hcl ((Real.iteratedExp_lt_of_lt (by omega : 1 < 3) 0).trans hx3),
        hcl ((Real.iteratedExp_lt_of_lt (by omega : 2 < 3) 0).trans hx3),
        hcl hx3, Real.iteratedLog_one]; push_cast; ring
    have h5 : |1 + 4 * (Real.log x)⁻¹| ≤ 5 := by
      have hi := inv_le_one_of_one_le₀ hlog1; rw [abs_of_nonneg (by positivity)]; linarith
    have hprod : |x⁻¹ * (Real.iteratedLog 2 x)⁻¹ * Real.iteratedLog 3 x| ≤ x⁻¹ * Real.log x := by
      have h2_nn := zero_le_one.trans (Real.one_le_iteratedLog (by omega : 2 ≤ 3) hx)
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 (by positivity))
        hpos3.le).trans (by rw [mul_one]; gcongr)
    have hx2' : x⁻¹ * Real.log x ^ 2 < 1 / 10 := by
      simpa [Real.iteratedLog_one, Real.rpow_two] using hx2
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h5 hprod (abs_nonneg _) (by norm_num)).trans ((le_of_eq
      (show 5 * (x⁻¹ * Real.log x) = (5 * (x⁻¹ * Real.log x) * Real.log x) * (Real.log x)⁻¹ by
        rw [mul_inv_cancel_right₀ (by linarith)])).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr (by linarith))))
  have hnf_not : ¬ ((fun x : ℝ ↦ theoremAExample2NormalForm (x : ℂ) -
      ((x : ℂ) + (2 + 3 * Real.pi * Complex.I))) =o[atTop] fun x : ℝ ↦ x⁻¹) := fun ho ↦ by
    have hlog_o := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos))
      (by norm_num : (0 : ℝ) < 1 / 4)
    rcases eventually_atTop.mp ((((Asymptotics.isLittleO_iff.mp ho) one_pos).and hnf_err).and
        (hlog_o.and (eventually_gt_atTop (Real.exp 1)))) with ⟨R, hR⟩
    let x := max R (Real.exp 1 + 1); rcases hR x (le_max_left _ _) with ⟨⟨h1, h2⟩, h3, _⟩
    have hgt : Real.exp 1 < x := by linarith [le_max_right R (Real.exp 1 + 1)]
    have hpos := (Real.exp_pos 1).trans hgt
    have hlog_pos : 0 < Real.log x := by
      linarith [Real.log_lt_log (Real.exp_pos 1) hgt, Real.log_exp 1]
    have htri := norm_sub_norm_le (Real.log x : ℂ)⁻¹ (-(theoremAExample2NormalForm (x : ℂ) -
      ((x : ℂ) + (2 + 3 * Real.pi * Complex.I) + (Real.log x : ℂ)⁻¹)))
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le,
      show (Real.log x : ℂ)⁻¹ - (-(theoremAExample2NormalForm (x : ℂ) - ((x : ℂ) +
        (2 + 3 * Real.pi * Complex.I) + (Real.log x : ℂ)⁻¹))) =
        theoremAExample2NormalForm (x : ℂ) -
          ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)) by ring] at htri
    rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at h1
    rw [Real.rpow_one, Real.rpow_one, Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg hpos.le] at h3
    have h4 : x ≤ 2 * Real.log x := (inv_le_inv₀ (mul_pos two_pos hlog_pos) hpos).mp
      (by rw [mul_inv]; linarith)
    linarith
  refine ⟨hnf_not, fun hf_o ↦ hnf_not ((hf_o.sub (((example2_diff_isLittleO one_pos
    one_pos).comp_tendsto (real_axis_tendsto_stdQuadDomain one_pos)).trans_isBigO
    (complexLogScale_three_real_isBigO zero_le_one))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp; ring) EventuallyEq.rfl)⟩

/-- **Theorem A Example (2)** (`main.tex:865–879` & Footnote 1): analyticity and invariance of
`theoremAExample2Fn` and `theoremAExample2NormalForm` on `stdQuadGerm C R`, failure of the
Theorem A decay condition, $o(\boldsymbol{M}_{\varepsilon, 3})$ proximity, and the Footnote 1
$z$-chart expansions. -/
theorem theoremA_example_2 {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    (∃ R₀ > Real.iteratedExp 3 0, ∀ R ≥ R₀,
      AnalyticOnNhd ℂ theoremAExample2Fn (stdQuadGerm C R) ∧
      AnalyticOnNhd ℂ theoremAExample2NormalForm (stdQuadGerm C R) ∧
      MapsTo theoremAExample2Fn (stdQuadGerm C R) (stdQuadGerm C R) ∧
      MapsTo theoremAExample2NormalForm (stdQuadGerm C R) (stdQuadGerm C R)) ∧
    (∀ R > Real.iteratedExp 3 0,
      ¬ ((fun ζ ↦ theoremAExample2Fn ζ - (ζ + (2 + 3 * Real.pi * Complex.I)))
          =o[domainFilter (stdQuadGerm C R)] complexLogScale ε 3)) ∧
    ((fun ζ ↦ theoremAExample2Fn ζ - theoremAExample2NormalForm ζ)
        =o[domainFilter (stdQuadDomain C)] complexLogScale ε 3) ∧
    ((fun z ↦ Complex.exp (-theoremAExample2Fn (logChart z)) -
        Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * z.toComplex *
          (1 + (Complex.exp (-ellZChart 2 z) - 1) -
            ellZChart 1 z * ellZChart 3 z * (ellZChart 4 z)⁻¹ -
            3 * ellZChart 1 z * ellZChart 2 z * ellZChart 3 z * (ellZChart 4 z)⁻¹))
        =o[Filter.map expNegChart (domainFilter (stdQuadDomain C))]
        (fun z ↦ z.toComplex * ellZChart 1 z * ellZChart 2 z * ellZChart 3 z *
          (ellZChart 4 z) ^ (1 + ε : ℂ)) ∧
      (fun z ↦ Complex.exp (-theoremAExample2NormalForm (logChart z)) -
        Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * z.toComplex *
          (1 + (Complex.exp (-ellZChart 2 z) - 1) -
            ellZChart 1 z * ellZChart 3 z * (ellZChart 4 z)⁻¹ -
            3 * ellZChart 1 z * ellZChart 2 z * ellZChart 3 z * (ellZChart 4 z)⁻¹))
        =o[Filter.map expNegChart (domainFilter (stdQuadDomain C))]
        (fun z ↦ z.toComplex * ellZChart 1 z * ellZChart 2 z * ellZChart 3 z *
          (ellZChart 4 z) ^ (1 + ε : ℂ))) := by
  let β : ℂ := 2 + 3 * Real.pi * Complex.I; have hdiff := example2_diff_isLittleO hC hε
  have hnf_t := example2NormalForm_tendsto_zero hC
  have hs_t := stdQuad_tendsto_complexLogScale_zero (C := C) hε.le 3
  have hf_t : Tendsto (fun ζ ↦ theoremAExample2Fn ζ - (ζ + β))
      (domainFilter (stdQuadDomain C)) (𝓝 0) := by
    simpa only [add_zero] using ((hdiff.tendsto_zero_of_tendsto hs_t).add hnf_t).congr
      fun _ ↦ by dsimp [β]; ring
  refine ⟨?_, ?_, hdiff, ?_⟩
  · rcases mapsTo_stdQuadGerm_of_norm_sub_le hC (β := β) (by simp [β])
        (by norm_num : (0 : ℝ) < 1 / 2) (by simp [β]; norm_num) with ⟨R_m, _, hm⟩
    rcases eventually_domainFilter_iff.mp
      (hf_t (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨R_f, hRf⟩
    rcases eventually_domainFilter_iff.mp
      (hnf_t (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨R_n, hRn⟩
    let R₀ := max (max R_m (Real.iteratedExp 3 0 + 1)) (max R_f R_n)
    have hR₀ : Real.iteratedExp 3 0 < R₀ :=
      ((le_max_right R_m _).trans_lt' (by linarith)).trans_le (le_max_left _ _)
    refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩; have hRe := hR₀.trans_le hR
    have hnf_a : AnalyticOnNhd ℂ theoremAExample2NormalForm (stdQuadGerm C R) := fun ζ hζ ↦ by
      obtain ⟨_, h0⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 0) (by omega) hRe hζ
      obtain ⟨a1, h1⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 1) (by omega) hRe hζ
      obtain ⟨a2, h2⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 2) (by omega) hRe hζ
      obtain ⟨a3, _⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 3) le_rfl hRe hζ
      rw [complexIteratedLog_zero] at h0
      exact ((((analyticAt_id.add analyticAt_const).add (a1.inv h1)).add
        (((analyticAt_id.inv h0).mul (a2.inv h2)).mul a3)).add (((((analyticAt_const.mul
          (analyticAt_id.inv h0)).mul (a1.inv h1)).mul (a2.inv h2)).mul a3))).congr
        (Eventually.of_forall fun _ ↦ (theoremAExample2NormalForm_def _).symm)
    have hf_a : AnalyticOnNhd ℂ theoremAExample2Fn (stdQuadGerm C R) := fun ζ hζ ↦ by
      obtain ⟨_, h0⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 0) (by omega) hRe hζ
      obtain ⟨a1, _⟩ := analyticAt_iteratedLog_of_mem (k := 3) (m := 1) (by omega) hRe hζ
      rw [complexIteratedLog_zero] at h0
      exact ((((hnf_a ζ hζ).add (analyticAt_id.zpow h0)).add ((analyticAt_id.neg.cexp).mul
        (a1.pow 2))).add ((analyticAt_const.mul analyticAt_id).cexp)).congr (Eventually.of_forall
        fun _ ↦ by dsimp; rw [theoremAExample2Fn_def, theoremAExample2NormalForm_def])
    have hRm : R_m ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hRfR : R_f ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
    have hRnR : R_n ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
    exact ⟨hf_a, hnf_a,
      hm R hRm _ fun _ hζ ↦ (mem_ball_zero_iff.mp (hRf _ (mem_stdQuadGerm_iff.mp hζ).1
        (hRfR.trans (mem_stdQuadGerm_iff.mp hζ).2))).le,
      hm R hRm _ fun _ hζ ↦ (mem_ball_zero_iff.mp (hRn _ (mem_stdQuadGerm_iff.mp hζ).1
        (hRnR.trans (mem_stdQuadGerm_iff.mp hζ).2))).le⟩
  · intro R _ hlo; refine not_example2_sub_isLittleO_inv.2 ((hlo.comp_tendsto ?_).trans_isBigO
      (complexLogScale_three_real_isBigO hε.le))
    rw [domainFilter_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
    exact ⟨tendsto_id, (eventually_gt_atTop (max C R)).mono fun _ hx ↦ mem_stdQuadGerm_iff.mpr
      ⟨real_mem_stdQuadDomain hC ((le_max_left _ _).trans_lt hx),
       ((le_max_right _ _).trans_lt hx).le⟩⟩
  · let Φ : ℂ → ℂ := fun ζ ↦ Complex.exp (-(2 + 3 * Real.pi * Complex.I)) * Complex.exp (-ζ) *
      (1 + (Complex.exp (-ellLog 2 ζ) - 1) - ellLog 1 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹ -
        3 * ellLog 1 ζ * ellLog 2 ζ * ellLog 3 ζ * (ellLog 4 ζ)⁻¹)
    let G : ℂ → ℂ := fun ζ ↦ (expNegChart ζ).toComplex * ellZChart 1 (expNegChart ζ) *
      ellZChart 2 (expNegChart ζ) * ellZChart 3 (expNegChart ζ) *
      (ellZChart 4 (expNegChart ζ)) ^ (1 + ε : ℂ)
    have hg : (fun ζ ↦ Complex.exp (-ζ) * complexLogScale ε 3 ζ)
        =O[domainFilter (stdQuadDomain C)] G := Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun _ ↦ by
        simp only [G, one_mul, toComplex_expNegChart, ellZChart_expNegChart, ellLog_def,
          norm_complexLogScale_eq, Finset.prod_range_succ, norm_mul, norm_inv,
          show (1 + ε : ℂ) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
          Real.rpow_neg (norm_nonneg _), Real.inv_rpow (norm_nonneg _)]
        norm_num; ring_nf; exact le_rfl)
    have hO_nf : (fun ζ ↦ Complex.exp (-theoremAExample2NormalForm ζ))
        =O[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-ζ) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (hnf_t.eventually (Metric.ball_mem_nhds 0 one_pos)).mono
        fun ζ hζ ↦ by
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_ball_zero_iff.mp hζ).le)).1
        rw [Complex.norm_exp, Complex.norm_exp, one_mul, Real.exp_le_exp]
        simp [neg_re, sub_re, add_re] at *; linarith⟩
    have hdiff_exp : (fun ζ ↦ Complex.exp (-theoremAExample2Fn ζ) -
        Complex.exp (-theoremAExample2NormalForm ζ))
        =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-ζ) * complexLogScale ε 3 ζ :=
      (hO_nf.mul_isLittleO ((Asymptotics.isBigO_iff.mpr ⟨2,
        ((hdiff.neg_left.tendsto_zero_of_tendsto hs_t).eventually
          (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hζ ↦
        Complex.norm_exp_sub_one_le (mem_ball_zero_iff.mp hζ).le⟩).trans_isLittleO
        hdiff.neg_left)).congr' (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring) EventuallyEq.rfl
    have hf_z : (fun ζ ↦ Complex.exp (-theoremAExample2Fn ζ) - Φ ζ)
        =o[domainFilter (stdQuadDomain C)] G :=
      ((hdiff_exp.add (example2_normalForm_footnote1 hC hε)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl).trans_isBigO hg
    rw [Asymptotics.isLittleO_map, Asymptotics.isLittleO_map]
    refine ⟨hf_z.congr' (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl),
      ((example2_normalForm_footnote1 hC hε).trans_isBigO hg).congr'
        (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)⟩ <;>
      simp only [Function.comp_apply, Φ, logChart_expNegChart, ellZChart_def,
        toComplex_expNegChart]

private lemma closedBall_subset_interior_stdQuadGerm {C R x : ℝ} (hC : 0 < C)
    (hxR : 2 * R < x) (hxC : max (4 * C) (4 * C ^ 2) ≤ x) :
    Metric.closedBall (x : ℂ) (x / 2) ⊆ interior (stdQuadGerm C R) := by
  refine Subset.trans (fun ζ hζ ↦ ?_) (interior_maximal (fun _ (h : _ ∈ _ ∩ {w : ℂ | R < w.re}) ↦
    mem_stdQuadGerm_iff.mpr ⟨h.1, h.2.le⟩)
    ((isOpen_stdQuadDomain C).inter (isOpen_lt continuous_const continuous_re)))
  have := le_max_left (4 * C) (4 * C ^ 2); have := le_max_right (4 * C) (4 * C ^ 2)
  rw [Metric.mem_closedBall, dist_eq_norm] at hζ
  have hr := (Complex.abs_re_le_norm (ζ - (x : ℂ))).trans hζ; rw [sub_re, ofReal_re] at hr
  have him : |ζ.im| ≤ x / 2 := by
    simpa [sub_im, ofReal_im] using (Complex.abs_im_le_norm (ζ - (x : ℂ))).trans hζ
  have hre : x / 2 ≤ ζ.re := by linarith [(abs_le.mp hr).1]
  have hs := Real.le_sqrt_of_sq_le (by nlinarith : (ζ.re / 2) ^ 2 ≤ ζ.re ^ 2 - C ^ 2)
  have hd : 4 ≤ 2 * ζ.re / C ^ 2 := (le_div_iff₀ (sq_pos_of_pos hC)).mpr (by nlinarith)
  refine ⟨(mem_stdQuadDomain_iff hC).mpr ⟨by linarith, him.trans_lt ?_⟩, show R < ζ.re by linarith⟩
  rw [stdQuadHalfWidth_def]
  linarith [mul_le_mul (by linarith : 5 ≤ 2 * ζ.re / C ^ 2 + 1) hs (by linarith) (by positivity)]

private lemma no_linearization_of_stdQuadGerm_aux {C R : ℝ} (hC : 0 < C) (_hR : 0 < R)
    {φ f : ℂ → ℂ} (hφ_ana : AnalyticOnNhd ℂ φ (interior (stdQuadGerm C R)))
    (hφ_tan : IsTangentToIdOn φ (stdQuadGerm C R))
    (hf_tend : Tendsto (fun x : ℝ ↦ f (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)))
      atTop (𝓝 0))
    (hf_not : ¬ ((fun x : ℝ ↦ f (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)))
        =o[atTop] fun x : ℝ ↦ x⁻¹)) :
    ¬ (∀ ζ ∈ stdQuadGerm C R, φ (f ζ) = φ ζ + (2 + 3 * Real.pi * Complex.I)) := by
  intro habel; let β : ℂ := 2 + 3 * Real.pi * Complex.I; let ψ : ℂ → ℂ := fun ζ ↦ φ ζ - ζ
  rcases eventually_atTop.mp (Eventually.mono (hf_tend (Metric.ball_mem_nhds 0 zero_lt_one))
      fun x hx ↦ show ‖f (x : ℂ) - (x : ℂ)‖ ≤ ‖β‖ + 1 by
        rw [show f (x : ℂ) - (x : ℂ) = β + (f (x : ℂ) - ((x : ℂ) + β)) by ring]
        linarith [norm_add_le β (f (x : ℂ) - ((x : ℂ) + β)), (mem_ball_zero_iff.mp hx).le]) with
    ⟨R_f, hRf⟩
  have hdiff_o : (fun x : ℝ ↦ ψ (f (x : ℂ)) - ψ (x : ℂ)) =o[atTop] fun x : ℝ ↦ x⁻¹ := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    let M : ℝ := ‖β‖ + 1; have hM : 0 < M := by positivity
    let δ : ℝ := c / (4 * M); have hδ : 0 < δ := by positivity
    rcases eventually_domainFilter_iff.mp
      ((Asymptotics.isLittleO_iff.mp (isTangentToIdOn_iff.mp hφ_tan)) hδ) with ⟨R_t, hRt⟩
    refine eventually_atTop.mpr ⟨max (max (2 * R + 1) (max (4 * C) (4 * C ^ 2)))
      (max (2 * R_t) (max R_f (4 * M))), fun x hx ↦ ?_⟩
    simp only [max_le_iff] at hx; rcases hx with ⟨⟨_, hxC⟩, hx_t, hx_f, hx_M⟩
    have hx0 : 0 < x := by linarith
    have hbs := closedBall_subset_interior_stdQuadGerm (C := C) (R := R) (x := x) hC
      (by linarith) (max_le hxC.1 hxC.2)
    have hdb : ∀ w ∈ Metric.closedBall (x : ℂ) (x / 4),
        DifferentiableAt ℂ ψ w ∧ ‖deriv ψ w‖ ≤ 4 * δ / x := fun w hw ↦ by
      have hws : Metric.closedBall w (x / 4) ⊆ Metric.closedBall (x : ℂ) (x / 2) := fun z hz ↦ by
        rw [Metric.mem_closedBall] at hw hz ⊢; linarith [dist_triangle z w (x : ℂ)]
      refine ⟨((hφ_ana.sub analyticOnNhd_id) w
          (hbs (hws (Metric.mem_closedBall_self (by linarith))))).differentiableAt,
        (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := δ) (by linarith : 0 < x / 4)
          ((((hφ_ana.sub analyticOnNhd_id).mono (hws.trans hbs)).differentiableOn).mono
            Metric.closure_ball_subset_closedBall).diffContOnCl fun z hz ↦ ?_).trans_eq
          (show δ / (x / 4) = 4 * δ / x by ring)⟩
      have hzm := hws (Metric.sphere_subset_closedBall hz)
      have hz' := (Complex.abs_re_le_norm (z - (x : ℂ))).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hzm)
      rw [sub_re, ofReal_re] at hz'
      simpa [ψ] using hRt z (interior_subset (hbs hzm)) (by linarith [(abs_le.mp hz').1])
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    exact (Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw ↦ (hdb w hw).1)
      (fun w hw ↦ (hdb w hw).2) (convex_closedBall (x : ℂ) (x / 4))
      (Metric.mem_closedBall_self (by linarith))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hRf x hx_f).trans (by linarith))).trans
      ((mul_le_mul_of_nonneg_left (hRf x hx_f) (by positivity)).trans_eq
        (by dsimp [M, δ]; field_simp [hM.ne', hx0.ne']))
  refine hf_not (hdiff_o.neg_left.congr' (Eventually.mono
    (eventually_gt_atTop (max (2 * R) (max (4 * C) (4 * C ^ 2)))) fun x hx ↦ by
    have hx0 : 0 < x := by
      linarith [le_max_left (4 * C) (4 * C ^ 2), (le_max_right _ _).trans_lt hx]
    dsimp [ψ]
    rw [habel (x : ℂ) (interior_subset (closedBall_subset_interior_stdQuadGerm (C := C) (R := R)
      (x := x) hC ((le_max_left _ _).trans_lt hx) ((le_max_right _ _).trans_lt hx).le
      (Metric.mem_closedBall_self (by linarith))))]; ring) EventuallyEq.rfl)

private lemma example2_tendsto_shift_real (C : ℝ) (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ theoremAExample2NormalForm (x : ℂ) -
        ((x : ℂ) + (2 + 3 * Real.pi * Complex.I))) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ theoremAExample2Fn (x : ℂ) -
        ((x : ℂ) + (2 + 3 * Real.pi * Complex.I))) atTop (𝓝 0) :=
  have hnf := (example2NormalForm_tendsto_zero hC).comp (real_axis_tendsto_stdQuadDomain hC)
  have hd := ((example2_diff_isLittleO hC one_pos).comp_tendsto
    (real_axis_tendsto_stdQuadDomain hC)).tendsto_zero_of_tendsto
    ((stdQuad_tendsto_complexLogScale_zero zero_le_one 3).comp (real_axis_tendsto_stdQuadDomain hC))
  ⟨hnf, by simpa only [zero_add] using (hd.add hnf).congr fun _ ↦ by dsimp; ring⟩

/-- **Impossibility of analytic linearization for Theorem A Example (2)** (`main.tex:865–879`):
no `φ` analytic on `interior (stdQuadGerm C R)` with `IsTangentToIdOn φ (stdQuadGerm C R)` can
satisfy Abel's equation on `stdQuadGerm C R` for either `theoremAExample2Fn` or
`theoremAExample2NormalForm`. -/
theorem theoremA_example_2_no_linearization {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {φ : ℂ → ℂ} (hφ_ana : AnalyticOnNhd ℂ φ (interior (stdQuadGerm C R)))
    (hφ_tan : IsTangentToIdOn φ (stdQuadGerm C R)) :
    ¬ (∀ ζ ∈ stdQuadGerm C R,
        φ (theoremAExample2Fn ζ) = φ ζ + (2 + 3 * Real.pi * Complex.I)) ∧
      ¬ (∀ ζ ∈ stdQuadGerm C R,
        φ (theoremAExample2NormalForm ζ) = φ ζ + (2 + 3 * Real.pi * Complex.I)) :=
  ⟨no_linearization_of_stdQuadGerm_aux hC hR hφ_ana hφ_tan (example2_tendsto_shift_real C hC).2
      not_example2_sub_isLittleO_inv.2,
    no_linearization_of_stdQuadGerm_aux hC hR hφ_ana hφ_tan (example2_tendsto_shift_real C hC).1
      not_example2_sub_isLittleO_inv.1⟩

private lemma eval_mul_exp_neg_isLittleO_inv {α : ℝ} (hα : 0 < α) (P : Polynomial ℂ)
    {g : ℝ → ℂ} (hg : ∀ᶠ x : ℝ in atTop, ‖g x‖ ≤ 2 * x ∧ x / 2 ≤ (g x).re) :
    (fun x : ℝ ↦ P.eval (g x) * Complex.exp (-(α : ℂ) * g x)) =o[atTop] fun x : ℝ ↦ x⁻¹ := by
  let M : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  refine isLittleO_of_norm_le_mul_tendsto (by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((P.natDegree + 1 : ℕ) : ℝ)
      (α / 2) (half_pos hα)).const_mul (M * 2 ^ P.natDegree)) ?_
  filter_upwards [hg, eventually_ge_atTop (1 : ℝ)] with x ⟨hnorm, hre⟩ hx1
  have hx0 : 0 < x := by linarith
  have hP : ‖P.eval (g x)‖ ≤ M * (2 * x) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (Finset.sum_mul ..).symm)
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      hnorm i).trans (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi)))) (norm_nonneg _)
  have hexp : ‖Complex.exp (-(α : ℂ) * g x)‖ ≤ Real.exp (-(α / 2 * x)) := by
    rw [Complex.norm_exp, show (-(α : ℂ) * g x).re = -α * (g x).re by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), norm_mul, Real.rpow_add hx0,
    Real.rpow_natCast, Real.rpow_one]
  exact (mul_le_mul hP hexp (norm_nonneg _) (by positivity)).trans_eq
    (by rw [mul_pow]; field_simp [hx0.ne'])

/-- **Impossibility of parabolic Dulac linearization for Theorem A Example (2)**: no
parabolic `ComplexDulacSeries` `s` can linearize `theoremAExample2Fn` or
`theoremAExample2NormalForm` in any finite truncation `s.evalTrunc T`, nor can any function `φ`
admitting a parabolic Dulac expansion `HasDulacExpansionOn φ s (stdQuadDomain C)`. -/
theorem theoremA_example_2_no_parabolic_dulac_linearization {s : ComplexDulacSeries}
    (hs : s.IsParabolic) :
    (∀ (T R : ℝ),
      ¬ (∀ x : ℝ, R ≤ x →
          s.evalTrunc T (theoremAExample2Fn (x : ℂ)) =
            s.evalTrunc T (x : ℂ) + (2 + 3 * Real.pi * Complex.I)) ∧
        ¬ (∀ x : ℝ, R ≤ x →
          s.evalTrunc T (theoremAExample2NormalForm (x : ℂ)) =
            s.evalTrunc T (x : ℂ) + (2 + 3 * Real.pi * Complex.I))) ∧
    (∀ (C : ℝ), 0 < C → ∀ (R : ℝ) {φ : ℂ → ℂ},
      HasDulacExpansionOn φ s (stdQuadDomain C) →
      ¬ (∀ x : ℝ, R ≤ x →
          φ (theoremAExample2Fn (x : ℂ)) = φ (x : ℂ) + (2 + 3 * Real.pi * Complex.I)) ∧
        ¬ (∀ x : ℝ, R ≤ x →
          φ (theoremAExample2NormalForm (x : ℂ)) =
            φ (x : ℂ) + (2 + 3 * Real.pi * Complex.I))) := by
  classical
  rcases ComplexDulacSeries.isParabolic_iff.mp hs with ⟨hlin, hconst⟩
  have hgf : ∀ {f : ℂ → ℂ},
      Tendsto (fun x : ℝ ↦ f (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)))
        atTop (𝓝 0) →
      ∀ᶠ x : ℝ in atTop, ‖f (x : ℂ)‖ ≤ 2 * x ∧ x / 2 ≤ (f (x : ℂ)).re := fun {f} hf ↦ by
    filter_upwards [hf (Metric.ball_mem_nhds 0 one_pos),
      eventually_ge_atTop (2 * (‖(2 : ℂ) + 3 * Real.pi * Complex.I‖ + 1))] with x hx hx2
    have h1 := (mem_ball_zero_iff.mp hx).le
    have h0 := norm_nonneg ((2 : ℂ) + 3 * Real.pi * Complex.I)
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1
    rw [sub_re, add_re, ofReal_re,
      show ((2 : ℂ) + 3 * Real.pi * Complex.I).re = 2 by simp] at hre
    have hn := (norm_le_norm_add_norm_sub' (f (x : ℂ))
      ((x : ℂ) + (2 + 3 * Real.pi * Complex.I))).trans (add_le_add (norm_add_le _ _) h1)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)] at hn
    exact ⟨by linarith, by linarith⟩
  have hgx : ∀ᶠ x : ℝ in atTop, ‖(x : ℂ)‖ ≤ 2 * x ∧ x / 2 ≤ (x : ℂ).re :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hx]; linarith, by rw [ofReal_re]; linarith⟩
  have heval : ∀ (T : ℝ) {g : ℝ → ℂ}, (∀ᶠ x : ℝ in atTop, ‖g x‖ ≤ 2 * x ∧ x / 2 ≤ (g x).re) →
      (fun x : ℝ ↦ s.evalTrunc T (g x) - g x) =o[atTop] fun x : ℝ ↦ x⁻¹ := fun T {g} hg ↦ by
    rw [show (fun x : ℝ ↦ s.evalTrunc T (g x) - g x) = fun x : ℝ ↦ ∑ α ∈ s.supportLE T,
        (s.polyCoeff α).eval (g x) * Complex.exp (-(α : ℂ) * g x) from funext fun _ ↦ by
      rw [ComplexDulacSeries.evalTrunc_def, hlin, hconst]; simp]
    exact (Asymptotics.IsLittleO.sum (s := s.supportLE T) fun α hα ↦ eval_mul_exp_neg_isLittleO_inv
      (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1) _ hg).congr'
      (Eventually.of_forall fun _ ↦ Finset.sum_apply ..) EventuallyEq.rfl
  have hkill : ∀ {f ψ : ℂ → ℂ} {R : ℝ},
      (fun x : ℝ ↦ ψ (f (x : ℂ)) - f (x : ℂ)) =o[atTop] (fun x : ℝ ↦ x⁻¹) →
      (fun x : ℝ ↦ ψ (x : ℂ) - (x : ℂ)) =o[atTop] (fun x : ℝ ↦ x⁻¹) →
      ¬ ((fun x : ℝ ↦ f (x : ℂ) - ((x : ℂ) + (2 + 3 * Real.pi * Complex.I)))
          =o[atTop] fun x : ℝ ↦ x⁻¹) →
      ¬ (∀ x : ℝ, R ≤ x → ψ (f (x : ℂ)) = ψ (x : ℂ) + (2 + 3 * Real.pi * Complex.I)) :=
    fun {_ _ R} hof hox hnot habel ↦ hnot ((hox.sub hof).congr' ((eventually_ge_atTop R).mono
      fun x hx ↦ by change _ - (x : ℂ) - (_ - _) = _; rw [habel x hx]; ring) EventuallyEq.rfl)
  refine ⟨fun T R ↦ let ht := example2_tendsto_shift_real 1 one_pos;
    ⟨hkill (heval T (hgf ht.2)) (heval T hgx) not_example2_sub_isLittleO_inv.2,
     hkill (heval T (hgf ht.1)) (heval T hgx) not_example2_sub_isLittleO_inv.1⟩,
    fun C hC R φ hφs ↦ ?_⟩
  rcases s.exists_finset_gens with ⟨F, hFpos, hFmem⟩
  let G := insert (1 : ℝ) F; let ν : ℝ := G.min' (Finset.insert_nonempty 1 F) / 2
  have hν : 0 < ν := half_pos ((Finset.mem_insert.mp (G.min'_mem _)).elim
    (fun h ↦ by linarith) (hFpos _))
  have hsupp : s.supportLE ν = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
    have hge := AddSubsemigroup.closure_induction (p := fun a _ ↦ 2 * ν ≤ a) (fun x hx ↦ by
      have := Finset.min'_le G x (Finset.mem_insert_of_mem hx); dsimp [ν]; linarith)
      (fun _ _ _ _ hx hy ↦ by linarith) (hFmem α (ComplexDulacSeries.mem_supportLE_iff.mp hα).1)
    linarith [(ComplexDulacSeries.mem_supportLE_iff.mp hα).2, hν]
  have hφ_c : ∀ {g : ℝ → ℂ}, Tendsto g atTop (domainFilter (stdQuadDomain C)) →
      (∀ᶠ x : ℝ in atTop, x / 2 ≤ (g x).re) →
      (fun x : ℝ ↦ φ (g x) - g x) =o[atTop] fun x : ℝ ↦ x⁻¹ := fun {g} hgt hgre ↦ by
    have hφ_o : (fun ζ ↦ φ ζ - ζ) =o[domainFilter (stdQuadDomain C)]
        fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
      simpa only [ComplexDulacSeries.evalTrunc_def, hlin, hconst, Complex.ofReal_one, one_mul,
        zero_add, add_zero, hsupp, Finset.sum_empty] using hasDulacExpansionOn_iff.mp hφs ν hν
    refine (hφ_o.comp_tendsto hgt).trans (isLittleO_of_norm_le_mul_tendsto (by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ν / 2) (half_pos hν)) ?_)
    filter_upwards [hgre, eventually_ge_atTop (1 : ℝ)] with x hre hx1
    have hx0 : 0 < x := by linarith
    rw [Function.comp_apply, Complex.norm_exp,
      show (-(ν : ℂ) * g x).re = -ν * (g x).re by simp [Complex.mul_re],
      Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    exact (Real.exp_le_exp.mpr (show -ν * (g x).re ≤ -(ν / 2 * x) by nlinarith)).trans_eq
      (by field_simp [hx0.ne'])
  rcases (theoremA_example_2 hC one_pos).1 with ⟨R₀, _, hR₀⟩
  rcases hR₀ R₀ le_rfl with ⟨_, _, hm_f, hm_nf⟩
  have hto : ∀ {f : ℂ → ℂ}, MapsTo f (stdQuadGerm C R₀) (stdQuadGerm C R₀) →
      (∀ᶠ x : ℝ in atTop, x / 2 ≤ (f (x : ℂ)).re) →
      Tendsto (fun x : ℝ ↦ f (x : ℂ)) atTop (domainFilter (stdQuadDomain C)) := fun hm hre ↦ by
    rw [domainFilter_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
    exact ⟨tendsto_atTop_mono' _ hre ((tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ ↦ by dsimp; ring),
      (eventually_gt_atTop (max C R₀)).mono fun _ hx ↦ (mem_stdQuadGerm_iff.mp (hm
        (mem_stdQuadGerm_iff.mpr ⟨real_mem_stdQuadDomain hC ((le_max_left C R₀).trans_lt hx),
          by simpa using ((le_max_right C R₀).trans_lt hx).le⟩))).1⟩
  have ht := example2_tendsto_shift_real C hC
  have h1 := (hgf ht.2).mono fun _ h ↦ h.2; have h2 := (hgf ht.1).mono fun _ h ↦ h.2
  have hox := hφ_c (real_axis_tendsto_stdQuadDomain hC) (hgx.mono fun _ h ↦ h.2)
  exact ⟨hkill (hφ_c (hto hm_f h1) h1) hox not_example2_sub_isLittleO_inv.2,
    hkill (hφ_c (hto hm_nf h2) h2) hox not_example2_sub_isLittleO_inv.1⟩

end Papers.arxiv_2109_00284
