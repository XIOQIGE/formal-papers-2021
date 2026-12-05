module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.HighProbComplexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.arxiv_2102_12016.SmallEpsAsymptotics

/-!
# Expected Complexity and Almost-Sure Convergence of RSDFO

Formalization of Section 2.3.2 (`dfbgn.tex` lines 864–911) of Cartis and Roberts, *Scalable
Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`):
expected minimum-gradient and expected hitting-iteration bounds, almost-sure infimum convergence
(``), and the `liminf` convergence consequence when gradients remain nonzero.

## Main declarations

- **Layer-cake, expectation & `liminf` helpers**: `enat_toENNReal_eq_tsum_indicator`,
  `lintegral_toENNReal_eq_tsum`, `tsum_exp_neg_mul_succ_le`,
  `integral_minGradNorm_le_of_prob_bound`, `liminf_eq_zero_of_pos_of_iInf_eq_zero`.
- **Expected complexity (`dfbgn.tex` lines 870–894)**: `thm_expected_complexity_certified`,
  `thm_expected_complexity_coupled_certified`, `thm_expected_complexity`,
  `thm_expected_complexity_coupled`.
- **Almost-sure convergence (``, lines 898–911)**:
  `thm_almost_sure_certified`, `thm_almost_sure_liminf_certified`, `thm_almost_sure`,
  `thm_almost_sure_liminf`, and non-vacuity witness `exists_rsdfo_complexity_witness`.

## Source correspondence

`dfbgn.tex` (Section 2.3.2, lines 864–911):
unlabelled Expectation Bounds Theorem (lines 870–894), `` (lines 898–908),
and the `liminf` remark (lines 910–911).

## Formalization Notes

Under the repaired sketching margin `δ_S < 1 / (1 + 2 C₄)` (`rsdfoSketchGap P δ_S > 0`) from
`HighProbComplexity`, the geometric tail rate in the expected hitting-time proof (`dfbgn.tex`
line 890) is `c̃₁ := rsdfoSketchGap P δ_S ^ 2 / (16 * (1 - δ_S))`, and splitting the discrete
tail sum at `M := ⌈4 * (ψ(ε) + 1) / gap⌉₊ ≥ 1` yields `𝔼[K_ε] ≤ C̃₁ ε⁻² + 1 / c̃₁` uniformly for all
`flow ≤ f(x₀)` without requiring `flow < f(x₀)`.
-/

namespace Papers.arxiv_2102_12016

open MeasureTheory Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

/-! ### Discrete Tail-Sum, Expectation, and `liminf` Helpers -/

section Helpers
public section

/-- Discrete layer-cake representation `(X ω).toENNReal = ∑' m : ℕ, 1_{m < X}(ω)` for `ℕ∞`-valued
random variables. -/
theorem enat_toENNReal_eq_tsum_indicator {Ω : Type*} (X : Ω → ℕ∞) (ω : Ω) :
    (X ω).toENNReal = ∑' m : ℕ, ({ω' : Ω | (m : ℕ∞) < X ω'}.indicator (1 : Ω → ℝ≥0∞)) ω := by
  cases h : X ω with
  | top =>
    simp_rw [show ∀ m : ℕ, ({ω' : Ω | (m : ℕ∞) < X ω'}.indicator (1 : Ω → ℝ≥0∞)) ω = 1 from
      fun m ↦ Set.indicator_of_mem (by simp [h, ENat.natCast_lt_top]) _]
    rw [ENat.toENNReal_top, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe k =>
    have hind : ∀ m : ℕ, ({ω' : Ω | (m : ℕ∞) < X ω'}.indicator (1 : Ω → ℝ≥0∞)) ω =
        if m < k then 1 else 0 := fun m ↦ by
      by_cases hmk : m < k
      · rw [ite_eq_left hmk]; exact Set.indicator_of_mem (by simp [h, hmk]) _
      · rw [ite_eq_right hmk]; exact Set.indicator_of_notMem (by simp [h, hmk]) _
    simp_rw [hind]; rw [tsum_eq_sum (s := Finset.range k) fun m hm ↦
        ite_eq_right fun hc ↦ hm (Finset.mem_range.mpr hc),
      Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm),
      Finset.sum_const, Finset.card_range, nsmul_one, ENat.toENNReal_coe]

/-- Tail-sum identity `∫⁻ ω, (X ω).toENNReal ∂Pμ = ∑' m : ℕ, Pμ {ω | (m : ℕ∞) < X ω}`. -/
theorem lintegral_toENNReal_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    {X : Ω → ℕ∞} (hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < X ω}) :
    ∫⁻ ω, (X ω).toENNReal ∂Pμ = ∑' m : ℕ, Pμ {ω | (m : ℕ∞) < X ω} := by
  let ind : ℕ → Ω → ℝ≥0∞ := fun m ↦ {ω' : Ω | (m : ℕ∞) < X ω'}.indicator 1
  simp_rw [show ∀ ω, (X ω).toENNReal = ∑' m : ℕ, ind m ω from enat_toENNReal_eq_tsum_indicator X]
  rw [MeasureTheory.lintegral_tsum (f := ind) fun m ↦
    (measurable_const.indicator (hmeas m)).aemeasurable]
  exact tsum_congr fun m ↦ lintegral_indicator_one (hmeas m)

/-- Geometric tail bound `∑' r : ℕ, exp(-c (r + 1)) = exp(-c) / (1 - exp(-c)) ≤ 1 / c` (`c > 0`). -/
theorem tsum_exp_neg_mul_succ_le {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℕ ↦ Real.exp (-c * ((r + 1 : ℕ) : ℝ))) ∧
      ∑' r : ℕ, Real.exp (-c * ((r + 1 : ℕ) : ℝ)) ≤ 1 / c := by
  let q := Real.exp (-c); have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hterm : (fun r : ℕ ↦ Real.exp (-c * ((r + 1 : ℕ) : ℝ))) = fun r : ℕ ↦ q * q ^ r := by
    ext r; dsimp only [q]
    rw [Nat.cast_add, Nat.cast_one, show -c * ((r : ℝ) + 1) = -c + (r : ℝ) * (-c) by ring,
      Real.exp_add, Real.exp_nat_mul]
  rw [hterm]; refine ⟨(summable_geometric_of_lt_one hq0.le hq1).mul_left q, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, ← div_eq_mul_inv,
    div_le_div_iff₀ (sub_pos.mpr hq1) hc, one_mul]
  have hprod : Real.exp c * q = 1 := by
    dsimp only [q]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) hq0.le]

/-- Expectation bound from a high-probability running-minimum bound (`dfbgn.tex` lines 880–884):
constructing `H_k := C / √k` on `{minGradNorm ≤ C / √k}` and `‖∇ f(x₀)‖` on its complement gives
`𝔼[min_{j ≤ k} ‖∇ f(x_j)‖] ≤ C / √k + ‖∇ f(x₀)‖ exp(-c k)`. -/
theorem integral_minGradNorm_le_of_prob_bound {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pμ : Measure Ω} [IsProbabilityMeasure Pμ] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : Continuous (gradient f))
    {traj : Ω → ℕ → RSDFOState n p} (hinit : ∀ ω, (traj ω 0).x = x₀) {k : ℕ}
    (hx_meas : ∀ j ≤ k, Measurable fun ω ↦ (traj ω j).x) {C c : ℝ} (hC : 0 ≤ C)
    (hprob : 1 - Real.exp (-c * (k : ℝ)) ≤
      Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) :
    Integrable (minGradNorm f traj k) Pμ ∧
      ∫ ω, minGradNorm f traj k ω ∂Pμ ≤
        C / √(k : ℝ) + ‖gradient f x₀‖ * Real.exp (-c * (k : ℝ)) := by
  have hg_meas := measurable_minGradNorm hf hx_meas
  have hg_int : Integrable (minGradNorm f traj k) Pμ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable ‖gradient f x₀‖
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (minGradNorm_nonneg f traj k ω)]
        exact (minGradNorm_le_init f traj k ω).trans_eq (by rw [hinit ω]))
  let A := {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}
  have hA : MeasurableSet A := measurableSet_le hg_meas measurable_const
  let H₁ : Ω → ℝ := A.indicator fun _ ↦ C / √(k : ℝ)
  let H₂ : Ω → ℝ := Aᶜ.indicator fun _ ↦ ‖gradient f x₀‖
  have hH₁_int : Integrable H₁ Pμ := (integrable_const _).indicator hA
  have hH₂_int : Integrable H₂ Pμ := (integrable_const _).indicator hA.compl
  have hle_H : ∀ ω, minGradNorm f traj k ω ≤ (H₁ + H₂) ω := fun ω ↦ by
    rw [Pi.add_apply]; by_cases hω : ω ∈ A
    · rw [show H₁ ω = C / √(k : ℝ) from Set.indicator_of_mem hω _,
        show H₂ ω = 0 from Set.indicator_of_notMem (fun hc : ω ∈ Aᶜ ↦ hc hω) _, add_zero]; exact hω
    · rw [show H₁ ω = 0 from Set.indicator_of_notMem hω _,
        show H₂ ω = ‖gradient f x₀‖ from Set.indicator_of_mem hω _, zero_add]
      exact (minGradNorm_le_init f traj k ω).trans_eq (by rw [hinit ω])
  refine ⟨hg_int, (integral_mono hg_int (hH₁_int.add hH₂_int) hle_H).trans ?_⟩
  change ∫ x, H₁ x + H₂ x ∂Pμ ≤ _
  rw [integral_add hH₁_int hH₂_int, integral_indicator hA, integral_indicator hA.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have h1 : Pμ.real A * (C / √(k : ℝ)) ≤ C / √(k : ℝ) :=
    mul_le_of_le_one_left (div_nonneg hC (Real.sqrt_nonneg _))
      ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
  have h2 : Pμ.real Aᶜ ≤ Real.exp (-c * (k : ℝ)) := by
    linarith [probReal_compl_eq_one_sub (μ := Pμ) hA]
  linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (gradient f x₀))]

/-- If `u k > 0` for all `k` and `⨅ k, u k = 0`, then `u` is bounded and cobounded below along
`atTop` and `liminf_{k → ∞} u k = 0` (`dfbgn.tex` lines 910–911). -/
theorem liminf_eq_zero_of_pos_of_iInf_eq_zero {u : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < u k)
    (hinf : (⨅ k : ℕ, u k) = 0) :
    IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u ∧ liminf u atTop = 0 := by
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, u k < ε := fun ε hε ↦ Filter.frequently_atTop.mpr fun N ↦ by
    by_contra hno; push Not at hno
    let δ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one fun j ↦ min ε (u j)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.nonempty_range_add_one).mpr
      fun j _ ↦ lt_min hε (hpos j)
    have hle_u : ∀ k : ℕ, δ ≤ u k := fun k ↦ by
      by_cases hk : k ≤ N
      · exact (Finset.inf'_le (fun j ↦ min ε (u j)) (Finset.mem_range.mpr (by omega))).trans
          (min_le_right _ _)
      · exact (Finset.inf'_le (fun j ↦ min ε (u j)) (Finset.mem_range.mpr (by omega : 0 < N + 1))
          |>.trans (min_le_left _ _)).trans (hno k (by omega))
    linarith [le_ciInf hle_u]
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun k ↦ (hpos k).le⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u := ⟨1, fun a ha ↦ by
    obtain ⟨_, h1, h2⟩ := ((eventually_map.mp ha).and_frequently (hfreq 1 zero_lt_one)).exists
    exact h1.trans h2.le⟩
  exact ⟨hbdd, hcobdd, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hbdd)
    (le_liminf_of_le hcobdd (Eventually.of_forall fun k ↦ (hpos k).le))⟩

end
end Helpers

/-! ### Expectation Bounds and Almost-Sure Convergence -/

section ComplexityAndConvergence
public section

section CertifiedResults
variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
  (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
  (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {cert : Ω → ℕ → Prop} {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsCertifiedRSDFOTrajectory P f (cert ω) x₀ (traj ω))
  (hsound : ∀ ω k, cert ω k →
    IsQFullyLinear f (traj ω k).Q (traj ω k).x (traj ω k).Δ P.κef P.κeg (traj ω k).mHat)
  (hx_meas : ∀ j, Measurable fun ω ↦ (traj ω j).x)
  (hQ_meas : ∀ j, Measurable fun ω ↦ (traj ω j).Q)
  (hcm_meas : ∀ j, MeasurableSet {ω | (traj ω j).checkModel = false})
  (hdrift : ∀ k : ℕ, ∀ c : Fin k → Bool × Bool,
    let atom := resamplePrefixAtom (fun i ω ↦ (traj ω i).checkModel)
      (fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x) k c
    (1 - δ_S) * Pμ.real atom ≤
      Pμ.real (atom ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hdrift

/-- **Expected complexity bounds for certified RSDFO trajectories (`dfbgn.tex` lines 870–894)**:
proves the `O(k⁻¹/²)` expected minimum-gradient bound (sharing `k₀, C, c` with
`cor_high_prob_complexity_certified`) and the `O(ε⁻²)` expected hitting-iteration bound. -/
theorem thm_expected_complexity_certified :
    (∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
      (∀ k ≥ k₀, 1 - Real.exp (-c * (k : ℝ)) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
      (∀ k ≥ k₀, Integrable (minGradNorm f traj k) Pμ ∧
        ∫ ω, minGradNorm f traj k ω ∂Pμ ≤
          C / √(k : ℝ) + ‖gradient f x₀‖ * Real.exp (-c * (k : ℝ)))) ∧
    (∃ (ε₀ Ctilde₁ ctilde₁ : ℝ), 0 < ε₀ ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        (∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≤
          ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
        (∀ᵐ ω ∂Pμ, hittingIter f traj ε ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (hittingIter f traj ε ω).toENNReal.toReal) Pμ ∧
        (∫ ω, (hittingIter f traj ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) := by
  have hcor := cor_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas
    hQ_meas hcm_meas hdrift
  have hmain := thm_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas
    hQ_meas hcm_meas hdrift
  refine ⟨?_, ?_⟩
  · obtain ⟨k₀, C, c, hC, hc, hprob⟩ := hcor.1
    exact ⟨k₀, C, c, hC, hc, hprob, fun k hk ↦ integral_minGradNorm_le_of_prob_bound
      hf.continuous_gradient (fun ω ↦ (htraj ω).1) (fun j _ ↦ hx_meas j) hC.le (hprob k hk)⟩
  · let gap := rsdfoSketchGap P δ_S; have hgap : 0 < gap := rsdfoSketchGap_pos hP hδS₁
    have hδS_lt_one : δ_S < 1 := by
      have := C4Const_pos hP; exact hδS₁.trans ((div_lt_one (by linarith)).mpr (by linarith))
    have hq : 0 < 1 - δ_S := sub_pos.mpr hδS_lt_one
    have hC3 : C3Const P < 1 / 2 := C3Const_lt_half hP hγ
    obtain ⟨ε₁, hε₁, α₁, hα₁, α₂, hα₂, hquad⟩ := psiConst_le_quadratic hP hC3 (hf.flow_le x₀)
    let ε₀ := min ε₁ 1; let Ctilde₁ := 4 * (α₁ + α₂ + 1) / gap + 1
    let ctilde₁ := gap ^ 2 / (16 * (1 - δ_S))
    have hCtilde₁ : 0 < Ctilde₁ := by positivity
    have hctilde₁ : 0 < ctilde₁ := by positivity
    refine ⟨ε₀, Ctilde₁, ctilde₁, lt_min hε₁ zero_lt_one, hCtilde₁, hctilde₁, fun ε hε hε_lt ↦ ?_⟩
    have hε_le₁ : ε ≤ ε₁ := hε_lt.le.trans (min_le_left _ _)
    have hε_lt_one : ε < 1 := hε_lt.trans_le (min_le_right _ _)
    have h1_lt_inv : 1 < 1 / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε)).mpr (by nlinarith)
    let M : ℕ := ⌈4 * (psiConst P (f x₀) flow ε + 1) / gap⌉₊
    have hpsi_pos := psiConst_pos hP hC3 (hf.flow_le x₀) hε
    have hthresh_pos : 0 < 4 * (psiConst P (f x₀) flow ε + 1) / gap := by positivity
    have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr hthresh_pos
    have hM_real : (M : ℝ) ≤ Ctilde₁ / ε ^ 2 := by
      have hceil : (M : ℝ) ≤ 4 * (psiConst P (f x₀) flow ε + 1) / gap + 1 :=
        (Nat.ceil_lt_add_one hthresh_pos.le).le
      have hpsi1 : psiConst P (f x₀) flow ε + 1 ≤ (α₁ + α₂ + 1) / ε ^ 2 := by
        have hq_le := hquad ε hε hε_le₁
        have h2 : α₂ ≤ α₂ * (1 / ε ^ 2) := le_mul_of_one_le_right hα₂.le h1_lt_inv.le
        linarith [show α₁ / ε ^ 2 + α₂ * (1 / ε ^ 2) + 1 / ε ^ 2 = (α₁ + α₂ + 1) / ε ^ 2 by ring]
      have hdiv : 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (4 * (α₁ + α₂ + 1) / gap) / ε ^ 2 :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi1 (by norm_num))
          hgap.le).trans_eq (by ring)
      linarith [show (4 * (α₁ + α₂ + 1) / gap) / ε ^ 2 + 1 / ε ^ 2 = Ctilde₁ / ε ^ 2 by
        dsimp only [Ctilde₁]; ring]
    have hlt_meas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < hittingIter f traj ε ω} := fun m ↦ by
      rw [show {ω | (m : ℕ∞) < hittingIter f traj ε ω} = {ω | ε < minGradNorm f traj m ω} by
        ext ω; exact coe_lt_hittingIter_iff f traj ε ω m]
      exact measurableSet_lt measurable_const
        (measurable_minGradNorm hf.continuous_gradient fun j _ ↦ hx_meas j)
    obtain ⟨hgeom_sum, hgeom_le⟩ := tsum_exp_neg_mul_succ_le hctilde₁
    have hlint : ∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≤
        ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁) := by
      rw [lintegral_toENNReal_eq_tsum Pμ hlt_meas, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ ?_
      let g : ℕ → ℝ≥0∞ := fun m ↦ Pμ {ω | (m : ℕ∞) < hittingIter f traj ε ω}
      have hhead : ∑ m ∈ Finset.range M, g m ≤ ENNReal.ofReal (M : ℝ) :=
        ((Finset.sum_le_sum fun m _ ↦ prob_le_one).trans_eq (by simp)).trans_eq
          (ENNReal.ofReal_natCast M).symm
      have hN_le : ∑ m ∈ Finset.range N, g m ≤
          (∑ m ∈ Finset.range M, g m) + ∑ r ∈ Finset.range N, g (M + r) :=
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N M))).trans_eq
          (Finset.sum_range_add g M N)
      have htail_term : ∀ r : ℕ, g (M + r) ≤
          ENNReal.ofReal (Real.exp (-ctilde₁ * ((r + 1 : ℕ) : ℝ))) := fun r ↦ by
        have hm_ge : 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ ((M + r : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right M r)
        have hsub : {ω | ((M + r : ℕ) : ℕ∞) < hittingIter f traj ε ω} ⊆
            {ω | ∀ j ≤ M + r, ε ≤ ‖gradient f (traj ω j).x‖} := fun ω hω j hj ↦
          ((lt_minGradNorm_iff f traj (M + r) ω ε).mp
            ((coe_lt_hittingIter_iff f traj ε ω (M + r)).mp hω) j hj).le
        have hpr := (measureReal_mono hsub).trans (hmain.1 ε hε (M + r) hm_ge).1
        have hexp_r : Real.exp (-((M + r : ℕ) : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
            Real.exp (-ctilde₁ * ((r + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by
          have hr_le : ((r + 1 : ℕ) : ℝ) ≤ ((M + r : ℕ) : ℝ) := by exact_mod_cast (by omega)
          rw [show -((M + r : ℕ) : ℝ) * gap ^ 2 / (16 * (1 - δ_S)) =
            -ctilde₁ * ((M + r : ℕ) : ℝ) by dsimp only [ctilde₁]; ring]
          nlinarith)
        dsimp only [g]; rw [← ENNReal.ofReal_toReal (measure_ne_top Pμ _)]
        exact ENNReal.ofReal_le_ofReal (hpr.trans hexp_r)
      have htail_sum : ∑ r ∈ Finset.range N, g (M + r) ≤ ENNReal.ofReal (1 / ctilde₁) := by
        calc ∑ r ∈ Finset.range N, g (M + r)
            ≤ ∑ r ∈ Finset.range N, ENNReal.ofReal (Real.exp (-ctilde₁ * ((r + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun r _ ↦ htail_term r
          _ = ENNReal.ofReal (∑ r ∈ Finset.range N, Real.exp (-ctilde₁ * ((r + 1 : ℕ) : ℝ))) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
          _ ≤ ENNReal.ofReal (∑' r : ℕ, Real.exp (-ctilde₁ * ((r + 1 : ℕ) : ℝ))) :=
              ENNReal.ofReal_le_ofReal (hgeom_sum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le)
          _ ≤ ENNReal.ofReal (1 / ctilde₁) := ENNReal.ofReal_le_ofReal hgeom_le
      refine hN_le.trans ((add_le_add hhead htail_sum).trans ?_)
      rw [← ENNReal.ofReal_add (Nat.cast_nonneg M) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmeas_enn : Measurable fun ω ↦ (hittingIter f traj ε ω).toENNReal := by
      rw [show (fun ω ↦ (hittingIter f traj ε ω).toENNReal) = fun ω ↦
          ∑' m : ℕ, ({ω' : Ω | (m : ℕ∞) < hittingIter f traj ε ω'}.indicator (1 : Ω → ℝ≥0∞)) ω from
        funext (enat_toENNReal_eq_tsum_indicator (hittingIter f traj ε))]
      exact Measurable.tsum fun m ↦ measurable_const.indicator (hlt_meas m)
    have hne_top : ∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
    have hae_lt : ∀ᵐ ω ∂Pμ, (hittingIter f traj ε ω).toENNReal < ⊤ := ae_lt_top hmeas_enn hne_top
    exact ⟨hlint, hae_lt.mono fun _ hω htop ↦ by simp [htop] at hω,
      integrable_toReal_of_lintegral_ne_top hmeas_enn.aemeasurable hne_top, by
        rw [integral_toReal hmeas_enn.aemeasurable hae_lt]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
          (ENNReal.toReal_ofReal (by positivity))⟩

/-- Coupled expectation and high-probability hitting-time bound sharing the same threshold `ε₀` as
`` (`dfbgn.tex` line 877). -/
theorem thm_expected_complexity_coupled_certified :
    ∃ (ε₀ Ctilde ctilde Ctilde₁ ctilde₁ : ℝ),
      0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        (1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) ∧
        (∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≤
          ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
        (∀ᵐ ω ∂Pμ, hittingIter f traj ε ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (hittingIter f traj ε ω).toENNReal.toReal) Pμ ∧
        (∫ ω, (hittingIter f traj ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁) := by
  obtain ⟨ε₁, Ctilde, ctilde, hε₁, hCt, hct, hp⟩ := (cor_high_prob_complexity_certified hP hf hβ
    hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hdrift).2
  obtain ⟨ε₂, Ctilde₁, ctilde₁, hε₂, hCt₁, hct₁, he⟩ := (thm_expected_complexity_certified hP hf
    hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hdrift).2
  exact ⟨min ε₁ ε₂, Ctilde, ctilde, Ctilde₁, ctilde₁, lt_min hε₁ hε₂, hCt, hct, hCt₁, hct₁,
    fun ε hε hlt ↦ ⟨hp ε hε (hlt.trans_le (min_le_left _ _)),
      he ε hε (hlt.trans_le (min_le_right _ _))⟩⟩

/-- **Almost-sure infimum convergence for certified RSDFO trajectories (``,
`dfbgn.tex` lines 898–908)**: `inf_{k ≥ 0} ‖∇ f(x_k)‖ = 0` almost surely. -/
theorem thm_almost_sure_certified : ∀ᵐ ω ∂Pμ, (⨅ k : ℕ, ‖gradient f (traj ω k).x‖) = 0 := by
  have hmain := thm_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas
    hQ_meas hcm_meas hdrift
  let gap := rsdfoSketchGap P δ_S; have hgap : 0 < gap := rsdfoSketchGap_pos hP hδS₁
  have hδS_lt_one : δ_S < 1 := by
    have := C4Const_pos hP; exact hδS₁.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hq : 0 < 1 - δ_S := sub_pos.mpr hδS_lt_one
  let c := gap ^ 2 / (16 * (1 - δ_S)); have hc : 0 < c := by positivity
  have hnull_eps : ∀ ε > 0, Pμ {ω | ε < ⨅ k : ℕ, ‖gradient f (traj ω k).x‖} = 0 := fun ε hε ↦ by
    let E := {ω | ε < ⨅ k : ℕ, ‖gradient f (traj ω k).x‖}
    let K₀ := ⌈4 * (psiConst P (f x₀) flow ε + 1) / gap⌉₊
    have hle_exp : ∀ r : ℕ, Pμ.real E ≤ Real.exp (-c) ^ r * Real.exp (-c * (K₀ : ℝ)) := fun r ↦ by
      have hk_ge : 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ ((K₀ + r : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right K₀ r)
      have hsub : E ⊆ {ω | ∀ j ≤ K₀ + r, ε ≤ ‖gradient f (traj ω j).x‖} := fun ω hω j _ ↦
        (lt_of_lt_of_le (show ε < ⨅ i : ℕ, ‖gradient f (traj ω i).x‖ from hω)
          (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ j)).le
      refine (measureReal_mono hsub).trans ((hmain.1 ε hε (K₀ + r) hk_ge).1.trans_eq ?_)
      rw [Nat.cast_add, show -((K₀ : ℝ) + (r : ℝ)) * gap ^ 2 / (16 * (1 - δ_S)) =
        (r : ℝ) * (-c) + (-c * (K₀ : ℝ)) by dsimp only [c]; ring, Real.exp_add, Real.exp_nat_mul]
    have htend : Tendsto (fun r : ℕ ↦ Real.exp (-c) ^ r * Real.exp (-c * (K₀ : ℝ))) atTop (𝓝 0) :=
      by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_const (Real.exp (-c * (K₀ : ℝ)))
    exact (measureReal_eq_zero_iff (μ := Pμ)).mp
      (le_antisymm (ge_of_tendsto' htend hle_exp) measureReal_nonneg)
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ m : ℕ, {ω | 1 / ((m + 1 : ℕ) : ℝ) <
      ⨅ k : ℕ, ‖gradient f (traj ω k).x‖}) (fun ω hω ↦ ?_)
    (measure_iUnion_null_iff.mpr fun m ↦ hnull_eps _ (by positivity))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (lt_of_le_of_ne (Real.iInf_nonneg fun _ ↦ norm_nonneg _) (Ne.symm hω))
  exact Set.mem_iUnion.mpr ⟨m, by simpa [Nat.cast_add, Nat.cast_one] using hm⟩

/-- **Almost-sure `liminf` convergence for certified RSDFO trajectories (`dfbgn.tex` lines
910–911)**: on sample paths with `‖∇ f(x_k)‖ > 0` for all `k`, `liminf_{k → ∞} ‖∇ f(x_k)‖ = 0`. -/
theorem thm_almost_sure_liminf_certified : ∀ᵐ ω ∂Pμ, (∀ k : ℕ, 0 < ‖gradient f (traj ω k).x‖) →
    Filter.liminf (fun k ↦ ‖gradient f (traj ω k).x‖) Filter.atTop = 0 :=
  (thm_almost_sure_certified hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas
    hdrift).mono fun _ hinf hpos ↦ (liminf_eq_zero_of_pos_of_iInf_eq_zero hpos hinf).2.2
end CertifiedResults

private lemma IsRSDFOTrajectory.to_certified {n p : ℕ} {P : RSDFOParams}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℕ → RSDFOState n p}
    (ht : IsRSDFOTrajectory P f x₀ t) : IsCertifiedRSDFOTrajectory P f
      (fun k ↦ IsQFullyLinear f (t k).Q (t k).x (t k).Δ P.κef P.κeg (t k).mHat) x₀ t :=
  ⟨ht.1, ht.2.1, ht.2.2.1, fun k ↦ (isRSDFOStep_iff_isCertifiedRSDFOStep P f _ _).mp (ht.2.2.2 k)⟩

section RSDFOResults
variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
  (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
  (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsRSDFOTrajectory P f x₀ (traj ω))
  (hx_meas : ∀ j, Measurable fun ω ↦ (traj ω j).x) (hQ_meas : ∀ j, Measurable fun ω ↦ (traj ω j).Q)
  (hcm_meas : ∀ j, MeasurableSet {ω | (traj ω j).checkModel = false})
  (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState n p)),
    let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
    H ⊆ {ω | (traj ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤
      Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include hP hf hβ hγ hδS₀ hδS₁ htraj hx_meas hQ_meas hcm_meas hsketch

/-- **Expected complexity bounds (`dfbgn.tex` lines 870–894) for RSDFO**. -/
theorem thm_expected_complexity :
    (∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
      (∀ k ≥ k₀, 1 - Real.exp (-c * (k : ℝ)) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
      (∀ k ≥ k₀, Integrable (minGradNorm f traj k) Pμ ∧
        ∫ ω, minGradNorm f traj k ω ∂Pμ ≤
          C / √(k : ℝ) + ‖gradient f x₀‖ * Real.exp (-c * (k : ℝ)))) ∧
    (∃ (ε₀ Ctilde₁ ctilde₁ : ℝ), 0 < ε₀ ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        (∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≤
          ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
        (∀ᵐ ω ∂Pμ, hittingIter f traj ε ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (hittingIter f traj ε ω).toENNReal.toReal) Pμ ∧
        (∫ ω, (hittingIter f traj ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) :=
  thm_expected_complexity_certified hP hf hβ hγ hδS₀ hδS₁ (fun ω ↦ (htraj ω).to_certified)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)

/-- Coupled high-probability and expected hitting-time bound for RSDFO sharing `ε₀`. -/
theorem thm_expected_complexity_coupled :
    ∃ (ε₀ Ctilde ctilde Ctilde₁ ctilde₁ : ℝ),
      0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        (1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) ∧
        (∫⁻ ω, (hittingIter f traj ε ω).toENNReal ∂Pμ ≤
          ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
        (∀ᵐ ω ∂Pμ, hittingIter f traj ε ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (hittingIter f traj ε ω).toENNReal.toReal) Pμ ∧
        (∫ ω, (hittingIter f traj ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁) :=
  thm_expected_complexity_coupled_certified hP hf hβ hγ hδS₀ hδS₁ (fun ω ↦ (htraj ω).to_certified)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)

/-- **Almost-sure infimum convergence (``, `dfbgn.tex` lines 898–908) for
RSDFO**: `inf_{k ≥ 0} ‖∇ f(x_k)‖ = 0` almost surely. -/
theorem thm_almost_sure : ∀ᵐ ω ∂Pμ, (⨅ k : ℕ, ‖gradient f (traj ω k).x‖) = 0 :=
  thm_almost_sure_certified hP hf hβ hγ hδS₀ hδS₁ (fun ω ↦ (htraj ω).to_certified)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)

/-- **Almost-sure `liminf` convergence (`dfbgn.tex` lines 910–911) for RSDFO**. -/
theorem thm_almost_sure_liminf : ∀ᵐ ω ∂Pμ, (∀ k : ℕ, 0 < ‖gradient f (traj ω k).x‖) →
    Filter.liminf (fun k ↦ ‖gradient f (traj ω k).x‖) Filter.atTop = 0 :=
  thm_almost_sure_liminf_certified hP hf hβ hγ hδS₀ hδS₁ (fun ω ↦ (htraj ω).to_certified)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)
end RSDFOResults

/-- Joint intended-domain non-vacuity witness on `Ω = Bool` (uniform coin measure) and `ℝ²`
(`p = 1 < n = 2`, `0 = flow < f x₀ = 2`, `0 < δ_S < 1 / (1 + 2 C₄)`, `traj false ≠ traj true`,
`hittingIter f traj 1 ω = 1`) satisfying all hypotheses of `thm_high_prob_complexity`,
`cor_high_prob_complexity`, `thm_expected_complexity`, and `thm_almost_sure`. -/
theorem exists_rsdfo_complexity_witness :
    ∃ (Pμ : Measure Bool) (_ : IsProbabilityMeasure Pμ) (P : RSDFOParams)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (flow Lgrad δ_S : ℝ) (traj : Bool → ℕ → RSDFOState 2 1),
      P.IsAdmissible ∧ IsSmoothObjective f x₀ P.Δmax flow Lgrad ∧ P.βF ≤ c2Const P ∧
      (P.γmin ^ 2)⁻¹ < P.γinc ∧ 0 < δ_S ∧ δ_S < 1 / (1 + 2 * C4Const P) ∧ flow < f x₀ ∧
      traj false ≠ traj true ∧ (∀ ω, hittingIter f traj 1 ω = 1) ∧
      (∀ ω, IsRSDFOTrajectory P f x₀ (traj ω)) ∧
      (∀ j, Measurable fun ω ↦ (traj ω j).x) ∧ (∀ j, Measurable fun ω ↦ (traj ω j).Q) ∧
      (∀ j, MeasurableSet {ω | (traj ω j).checkModel = false}) ∧
      (∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState 2 1)),
        let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
        H ⊆ {ω | (traj ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤
          Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x})) := by
  let Pμ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hPμ : IsProbabilityMeasure Pμ := ⟨by
    simp only [Pμ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let P : RSDFOParams := ⟨2, 4, 1 / 2, 32, 64, 1, 1, 1 / 2, 1 / 4, 1 / 2, 1 / 4, 1 / 2, 1, 1, 1,
    1 / 2, 1 / 2⟩
  have hP : P.IsAdmissible := by rw [RSDFOParams.isAdmissible_iff]; norm_num [P]
  have hβ : P.βF ≤ c2Const P := le_trans (by
    have : (5 / 4 : ℝ) ≤ √2 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4) ▸
      Real.sqrt_le_sqrt (by norm_num)
    norm_num [P]; linarith) (sqrt_two_sub_one_le_c2Const hP)
  have hγ : (P.γmin ^ 2)⁻¹ < P.γinc := by rw [RSDFOParams.γmin_def]; norm_num [P]
  have hden2 : 0 < 1 + 2 * C4Const P := by linarith [C4Const_pos hP]
  let δ_S : ℝ := 1 / (2 * (1 + 2 * C4Const P))
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := lsObjective r
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 0
  have hfx₀ : f x₀ = 2 := by
    dsimp [f, r]; rw [lsObjective_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
  have hgrad_id : ∀ z, gradient f z = z := fun z ↦ by
    simpa [f, r, Matrix.toEuclideanLin] using
      gradient_lsObjective (hasFDerivAt_id z) 1 (by ext v i; simp [Matrix.toEuclideanLin])
  have hcd : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hf : IsSmoothObjective f x₀ P.Δmax 0 1 :=
    ⟨lsObjective_nonneg r, hcd.differentiable one_ne_zero, hcd, zero_lt_one, by
      rw [Real.toNNReal_one, show gradient f = id from funext hgrad_id]
      exact LipschitzWith.id.lipschitzOnWith⟩
  let Q : Bool → Matrix (Fin 2) (Fin 1) ℝ := fun ω ↦
    Matrix.of fun i _ ↦ if i = 0 then (if ω then -1 else 1) else 0
  let g₀ : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 fun _ ↦ if ω then -2 else 2
  let traj : Bool → ℕ → RSDFOState 2 1 := fun ω k ↦ match k with
    | 0 => ⟨x₀, 2, false, Q ω, ⟨2, g₀ ω, 1⟩, -g₀ ω⟩
    | m + 1 => ⟨0, 4 * (1 / 2 : ℝ) ^ m, false, Q ω, ⟨0, 0, 1⟩, 0⟩
  have hg₀_norm : ∀ ω, ‖g₀ ω‖ = 2 := fun ω ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    cases ω <;> norm_num [g₀]
  have hH_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ P.κH := by
    rw [Matrix.l2_opNorm_def]; exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [Matrix.toEuclideanLin]).trans (by norm_num [P])
  have hfl : ∀ ω k, IsQFullyLinear f (traj ω k).Q (traj ω k).x (traj ω k).Δ P.κef P.κeg
      (traj ω k).mHat := fun ω k s _ ↦ by
    cases k with
    | zero =>
      have hev : f (x₀ + (Q ω).toEuclideanLin s) = (traj ω 0).mHat.eval s := by
        dsimp only [f]; rw [lsObjective_def, ReducedQuadModel.eval_def, EuclideanSpace.norm_sq_eq,
          PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one]
        cases ω <;> simp [traj, Q, g₀, x₀, r, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] <;>
          ring
      have hgr : (Q ω).transpose.toEuclideanLin (gradient f (x₀ + (Q ω).toEuclideanLin s)) =
          g₀ ω + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin s := by
        rw [hgrad_id]; ext j; fin_cases j
        cases ω <;> simp [Q, g₀, x₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      dsimp only [traj]; rw [hev, sub_self, abs_zero, hgr, sub_self, norm_zero]
      exact ⟨by positivity, by norm_num [P]⟩
    | succ m =>
      have hev : f ((0 : EuclideanSpace ℝ (Fin 2)) + (Q ω).toEuclideanLin s) =
          (traj ω (m + 1)).mHat.eval s := by
        dsimp only [f]; rw [zero_add, lsObjective_def, ReducedQuadModel.eval_def,
          EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        cases ω <;> simp [traj, Q, r, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      have hgr : (Q ω).transpose.toEuclideanLin (gradient f (0 + (Q ω).toEuclideanLin s)) =
          0 + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin s := by
        rw [zero_add, hgrad_id]; ext j; fin_cases j
        cases ω <;> simp [Q, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      dsimp only [traj]; rw [hev, sub_self, abs_zero, hgr, sub_self, norm_zero]
      exact ⟨by positivity, mul_nonneg hP.κeg_nonneg (by positivity)⟩
  have htraj : ∀ ω, IsRSDFOTrajectory P f x₀ (traj ω) := fun ω ↦ ⟨rfl, rfl, rfl, fun k ↦ by
    cases k with
    | zero =>
      have hred : (traj ω 0).mHat.eval 0 - (traj ω 0).mHat.eval (-g₀ ω) = 2 := by
        rw [ReducedQuadModel.eval_zero, ReducedQuadModel.eval_def, PiLp.inner_apply,
          PiLp.inner_apply, Fin.sum_univ_one]
        cases ω <;> norm_num [traj, g₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      have hx1 : x₀ + (Q ω).toEuclideanLin (-g₀ ω) = 0 := by
        ext i; fin_cases i <;>
          (cases ω <;> simp [x₀, Q, g₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct])
      have hρ : rsdfoRatio f (Q ω) x₀ (traj ω 0).mHat (-g₀ ω) = 1 := by
        rw [rsdfoRatio_def, hx1, hred, hfx₀]; dsimp only [f]; rw [lsObjective_def]; simp [r]
      have hnc : ¬ IsCriticalityCondition P (traj ω 0).mHat 2
          (IsQFullyLinear f (Q ω) x₀ 2 P.κef P.κeg (traj ω 0).mHat) := by
        rw [isCriticalityCondition_iff]; dsimp only [traj]; rw [hg₀_norm]; norm_num [P]
      refine ⟨by rw [ReducedQuadModel.eval_zero, hfx₀], Matrix.isSymm_one, hH_norm,
        ⟨by simp [traj, hg₀_norm], by dsimp only [traj]; rw [hred, hg₀_norm]; norm_num [P]⟩,
        fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
        fun h ↦ absurd h hnc,
        fun _ hF ↦ by dsimp only [traj] at hF; rw [norm_neg, hg₀_norm] at hF; norm_num [P] at hF,
        fun _ _ ↦ ⟨fun _ ↦ by dsimp only [traj]; exact hx1.symm,
          fun hna ↦ absurd (Or.inl (by dsimp only [traj]; rw [hρ]; norm_num [P])) hna,
          fun _ ↦ by dsimp only [traj]; rw [norm_neg, hg₀_norm]; norm_num [P],
          fun _ hlt _ ↦ by dsimp only [traj] at hlt; rw [hρ] at hlt; norm_num [P] at hlt,
          fun hna ↦ absurd (Or.inl (by dsimp only [traj]; rw [hρ]; norm_num [P])) hna,
          ⟨fun h ↦ absurd h Bool.false_ne_true, fun ⟨hlt, _⟩ ↦ by
            dsimp only [traj] at hlt; rw [hρ] at hlt; norm_num [P] at hlt⟩⟩⟩
    | succ m =>
      have hcr : IsCriticalityCondition P (traj ω (m + 1)).mHat (traj ω (m + 1)).Δ
          (IsQFullyLinear f (Q ω) 0 (traj ω (m + 1)).Δ P.κef P.κeg (traj ω (m + 1)).mHat) := by
        rw [isCriticalityCondition_iff]; dsimp only [traj]; rw [norm_zero]
        exact ⟨by norm_num [P], Or.inl (by norm_num [P])⟩
      refine ⟨by simp [traj, f, r, lsObjective_def], Matrix.isSymm_one, hH_norm,
        ⟨by dsimp only [traj]; rw [norm_zero]; positivity, by simp [traj]⟩,
        fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
        fun _ ↦ ⟨rfl, by dsimp only [traj]; norm_num [P]; ring,
          ⟨fun h ↦ absurd h Bool.false_ne_true, fun hnl ↦ absurd (hfl ω (m + 1)) hnl⟩⟩,
        fun h ↦ absurd hcr h, fun h ↦ absurd hcr h⟩⟩
  have halign : ∀ ω k, IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x := fun ω k ↦ by
    rw [isWellAligned_iff, hgrad_id]
    cases k with
    | zero =>
      have hx_n : ‖x₀‖ = 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]; norm_num [x₀]
      have hQx_n : ‖(Q ω).transpose.toEuclideanLin x₀‖ = 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        cases ω <;> norm_num [Q, x₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      dsimp only [traj]; rw [hx_n, hQx_n]; norm_num [P]
    | succ _ => simp [traj]
  have hhit : ∀ ω, hittingIter f traj 1 ω = 1 := fun ω ↦ le_antisymm
    ((hittingIter_le_coe_iff f traj 1 ω 1).mpr
      ((minGradNorm_le_iff f traj 1 ω 1).mpr ⟨1, le_rfl, by simp [traj, hgrad_id]⟩))
    (Order.succ_le_of_lt ((coe_lt_hittingIter_iff f traj 1 ω 0).mpr
      ((lt_minGradNorm_iff f traj 0 ω 1).mpr fun j hj ↦ by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        have hx_n : ‖x₀‖ = 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two]; norm_num [x₀]
        dsimp only [traj]; rw [hgrad_id, hx_n]; norm_num)))
  refine ⟨Pμ, hPμ, P, f, x₀, 0, 1, δ_S, traj, hP, hf, hβ, hγ, by positivity,
    div_lt_div_of_pos_left one_pos hden2 (by linarith), by linarith [hfx₀], ?_, hhit, htraj,
    fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ MeasurableSet.of_discrete, fun k S _ ↦ ?_⟩
  · intro heq; have hQ := congrArg (fun t ↦ (t 0).Q 0 0) heq; norm_num [traj, Q] at hQ
  · rw [Set.inter_eq_left.mpr fun ω _ ↦ halign ω k]
    exact mul_le_of_le_one_left measureReal_nonneg (by linarith [show 0 < δ_S by positivity])
end
end ComplexityAndConvergence
end Papers.arxiv_2102_12016
