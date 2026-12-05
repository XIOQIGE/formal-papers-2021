module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.LawInvariance
public import PaperLib.Analysis.OrliczSobolev.Duality

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Orlicz Duality and Large-$x$ $\Delta_2$ Equivalence

This module formalizes the remaining Section 1 (`line 231`) results of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Identification of $M^\Phi$ with `orliczClosure` (`mem_orliczClosure_iff_memSmallOrlicz`)** and
  its dual space $(M^\Phi)^* \cong L^\Psi$ (`orliczClosure_dual_eq_orliczSpace`).
* **Large-$x$ $\Delta_2$ modification (`largeDelta2ModDeriv`,
  `exists_modified_youngDeriv_satisfiesDelta2_of_largeDelta2`)**: any derivative-generated Young
  function satisfying $\Phi(2x) \le C \Phi(x)$ for $x \ge x_0$ can be modified on $[0, x_0)$
  without changing $L^\Phi$ or $M^\Phi$ so that global $\Delta_2$ holds ($x_0 = 0$).
* **Three-way equivalence (`orlicz_duality_delta2_equiv`)**: on an atomless probability space,
  $(L^\Phi)^* = L^\Psi \iff L^\Phi = M^\Phi \iff \Phi \in \Delta_2$.

## Main declarations

* `Papers.«arxiv-2109.10612».mem_orliczClosure_iff_memSmallOrlicz`
* `Papers.«arxiv-2109.10612».orliczClosure_dual_eq_orliczSpace`
* `Papers.«arxiv-2109.10612».HasOrliczDualEq`
* `Papers.«arxiv-2109.10612».SatisfiesLargeDelta2`
* `Papers.«arxiv-2109.10612».exists_modified_youngDeriv_satisfiesDelta2_of_largeDelta2`
* `Papers.«arxiv-2109.10612».orlicz_duality_delta2_equiv`

## Source correspondence

* `main.tex`, Section 1 (`line 231`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section OrliczHeartAndDual

private lemma memSmallOrlicz_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : ℝ → ℝ} {ξ ξ' : Ω → ℝ} (h : MemSmallOrlicz Φ ξ P) (hae : ξ =ᵐ[P] ξ') :
    MemSmallOrlicz Φ ξ' P := by
  rw [memSmallOrlicz_iff] at h ⊢
  exact ⟨h.1.congr hae, fun k hk ↦ (h.2 k hk).congr (hae.mono fun ω hω ↦ by dsimp only; rw [hω])⟩

private lemma integrable_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] (u : OrliczSpace ℝ Φ P) (hu : ‖u‖ ≤ 1) :
    Integrable (fun ω ↦ Φ (u ω)) P := by
  have he_lt : eLuxemburgNorm (toYoungFunction Φ) u P < ∞ :=
    (OrliczSpace.memOrlicz u).eLuxemburgNorm_lt_top
  have he_le : eLuxemburgNorm (toYoungFunction Φ) u P ≤ 1 := by
    rw [OrliczSpace.norm_def, luxemburgNorm_def] at hu
    rw [← ENNReal.ofReal_toReal he_lt.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hu
  have hmod := (eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction
    (OrliczSpace.aestronglyMeasurable u)).mp he_le
  have hmeas : AEStronglyMeasurable (fun ω ↦ Φ (u ω)) P :=
    hΦ.out.continuous.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable u)
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas
    (ae_of_all _ fun _ ↦ hΦ.out.nonneg _)).mp ?_
  have heq : (fun ω ↦ ENNReal.ofReal (Φ (u ω))) = fun ω ↦ toYoungFunction Φ ‖u ω‖₊ := by
    ext ω
    rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, ← hΦ.out.abs (u ω)]
  rw [heq, ← orliczModular_def]
  exact ne_of_lt (lt_of_le_of_lt hmod ENNReal.one_lt_top)

/-- **Identification of $M^\Phi$ with `orliczClosure`** (`main.tex:225, 231`): on any finite measure
space, an element `u : OrliczSpace ℝ Φ P` lies in `orliczClosure ℝ Φ P` if and only if
`MemSmallOrlicz Φ u P`. -/
theorem mem_orliczClosure_iff_memSmallOrlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (u : OrliczSpace ℝ Φ P) :
    u ∈ orliczClosure ℝ Φ P ↔ MemSmallOrlicz Φ u P := by
  constructor
  · intro hu_cl
    rw [memSmallOrlicz_iff]
    refine ⟨OrliczSpace.aestronglyMeasurable u, fun k hk ↦ ?_⟩
    have hu_cl' : u ∈ (Submodule.span ℝ {f : OrliczSpace ℝ Φ P |
        ∃ (s : Set Ω) (hs : MeasurableSet s) (hμs : P s ≠ ∞) (c : ℝ),
          f = OrliczSpace.indicatorConst hs hμs c}).topologicalClosure := hu_cl
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hu_cl'
    obtain ⟨s, hs_span, hdist⟩ := hu_cl' (1 / (2 * k)) (by positivity)
    have hs_bdd : ∃ M : ℝ, ∀ᵐ ω ∂P, ‖s ω‖ ≤ M := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hs_span
      · rintro _ ⟨A, hA, hPA, c, rfl⟩
        refine ⟨|c|, ?_⟩
        filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := Φ) hA hPA c] with ω hω
        rw [hω, Real.norm_eq_abs]
        by_cases hmem : ω ∈ A
        · simp [hmem]
        · simp [hmem, abs_nonneg]
      · refine ⟨0, ?_⟩
        filter_upwards [OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ) (μ := P)] with ω hω
        rw [hω, Pi.zero_apply, norm_zero]
      · rintro x y _ _ ⟨Mx, hx⟩ ⟨My, hy⟩
        refine ⟨Mx + My, ?_⟩
        filter_upwards [OrliczSpace.coeFn_add x y, hx, hy] with ω hadd hxω hyω
        rw [hadd, Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add hxω hyω)
      · rintro r x _ ⟨Mx, hx⟩
        refine ⟨|r| * Mx, ?_⟩
        filter_upwards [OrliczSpace.coeFn_smul r x, hx] with ω hsmul hxω
        rw [hsmul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hxω (abs_nonneg r)
    obtain ⟨M, hM⟩ := hs_bdd
    have hs_lp : MemLp (s : Ω → ℝ) ⊤ P :=
      memLp_top_of_bound (OrliczSpace.aestronglyMeasurable s) M hM
    have hs_small : MemSmallOrlicz Φ s P := memSmallOrlicz_of_memLp_top hΦ.out hs_lp
    rw [memSmallOrlicz_iff] at hs_small
    have hs_int : Integrable (fun ω ↦ Φ (2 * k * s ω)) P := hs_small.2 (2 * k) (by positivity)
    let d : OrliczSpace ℝ Φ P := (2 * k) • (u - s)
    have hd_norm : ‖d‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have hmul := mul_le_mul_of_nonneg_left hdist.le (by positivity : 0 ≤ 2 * k)
      have h1 : 2 * k * (1 / (2 * k)) = 1 := by field_simp [hk.ne']
      linarith
    have hd_int : Integrable (fun ω ↦ Φ (d ω)) P := integrable_of_norm_le_one d hd_norm
    have hd_congr : (fun ω ↦ Φ (d ω)) =ᵐ[P] fun ω ↦ Φ (2 * k * (u ω - s ω)) := by
      filter_upwards [OrliczSpace.coeFn_smul (2 * k) (u - s),
        OrliczSpace.coeFn_sub u s] with ω h1 h2
      dsimp only [d]
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, smul_eq_mul]
    have hdiff_int : Integrable (fun ω ↦ Φ (2 * k * (u ω - s ω))) P := hd_int.congr hd_congr
    have hmeas_ku : AEStronglyMeasurable (fun ω ↦ Φ (k * u ω)) P :=
      (hΦ.out.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        (OrliczSpace.aestronglyMeasurable u)
    refine ((hdiff_int.const_mul (1 / 2 : ℝ)).add (hs_int.const_mul (1 / 2 : ℝ))).mono' hmeas_ku
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.out.nonneg _)]
    have hconv := hΦ.out.convexOn.2 (mem_univ (2 * k * (u ω - s ω))) (mem_univ (2 * k * s ω))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have heq : (1 / 2 : ℝ) * (2 * k * (u ω - s ω)) + (1 / 2 : ℝ) * (2 * k * s ω) = k * u ω := by
      ring
    rwa [heq] at hconv
  · intro hu_small
    rw [memSmallOrlicz_iff] at hu_small
    let uN : ℕ → Ω → ℝ := fun N ω ↦ if |u ω| ≤ (N : ℝ) then u ω else 0
    have hu_meas : Measurable (u : Ω → ℝ) := (OrliczSpace.stronglyMeasurable u).measurable
    have huN_meas : ∀ N : ℕ, Measurable (uN N) := fun N ↦
      Measurable.ite (measurableSet_le hu_meas.norm measurable_const) hu_meas measurable_const
    have huN_bdd : ∀ (N : ℕ) (ω : Ω), ‖uN N ω‖ ≤ (N : ℝ) := fun N ω ↦ by
      dsimp only [uN]
      split_ifs with hle
      · simpa only [Real.norm_eq_abs] using hle
      · simp
    have huN_mem : ∀ N : ℕ, MemOrlicz (toYoungFunction Φ) (uN N) P := fun N ↦
      memOrlicz_of_bdd_support (huN_meas N).aestronglyMeasurable MeasurableSet.univ
        (measure_ne_top P univ) (Nat.cast_nonneg N) (huN_bdd N)
        (fun _ hx ↦ False.elim (hx (mem_univ _)))
    have huN_cl : ∀ N : ℕ, (huN_mem N).toOrliczSpace (uN N) ∈ orliczClosure ℝ Φ P := fun N ↦ by
      refine mem_orliczClosure_of_ae_bound_of_support MeasurableSet.univ (measure_ne_top P univ)
        (Nat.cast_nonneg N) ?_ (Eventually.of_forall fun _ hx ↦ False.elim (hx (mem_univ _)))
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (huN_mem N)] with ω hω
      rw [hω]
      exact huN_bdd N ω
    have huN_tend : Tendsto (fun N : ℕ ↦ (huN_mem N).toOrliczSpace (uN N)) atTop (𝓝 u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let r : ℝ := ε / 2
      have hr : 0 < r := half_pos hε
      let c : ℝ≥0 := ⟨r, hr.le⟩
      have hc : 0 < c := hr
      have hint_dom : Integrable (fun ω ↦ Φ (r⁻¹ * u ω)) P := hu_small.2 r⁻¹ (inv_pos.mpr hr)
      have htend_zero : Tendsto (fun N : ℕ ↦ ∫ ω, Φ ((u ω - uN N ω) / r) ∂P) atTop (𝓝 0) := by
        have h0 : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero Ω ℝ
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun ω ↦ Φ (r⁻¹ * u ω))
          (fun N ↦ (hΦ.out.continuous.comp (continuous_id.div_const r)).comp_aestronglyMeasurable
            (hu_meas.sub (huN_meas N)).aestronglyMeasurable)
          hint_dom (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
        · rw [Real.norm_of_nonneg (hΦ.out.nonneg _), ← hΦ.out.abs ((u ω - uN N ω) / r),
            ← hΦ.out.abs (r⁻¹ * u ω), abs_div, abs_of_pos hr, abs_mul,
            abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
          refine hΦ.out.strictMonoOn_Ici.monotoneOn (mul_nonneg (inv_nonneg.mpr hr.le)
            (abs_nonneg _)) (mul_nonneg (inv_nonneg.mpr hr.le) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le))
          dsimp only [uN]
          split_ifs <;> simp
        · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |u ω|
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
          have hle : |u ω| ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
          simp [uN, hle, hΦ.out.map_zero]
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_zero.eventually (gt_mem_nhds zero_lt_one))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hmod_le : ∫ ω, Φ ((u ω - uN N ω) / r) ∂P ≤ 1 := (hN₀ N hN).le
      have hint_N : Integrable (fun ω ↦ Φ ((u ω - uN N ω) / r)) P := by
        refine hint_dom.mono'
          ((hΦ.out.continuous.comp (continuous_id.div_const r)).comp_aestronglyMeasurable
            (hu_meas.sub (huN_meas N)).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hΦ.out.nonneg _), ← hΦ.out.abs ((u ω - uN N ω) / r),
          ← hΦ.out.abs (r⁻¹ * u ω), abs_div, abs_of_pos hr, abs_mul,
          abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
        refine hΦ.out.strictMonoOn_Ici.monotoneOn (mul_nonneg (inv_nonneg.mpr hr.le)
          (abs_nonneg _)) (mul_nonneg (inv_nonneg.mpr hr.le) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le))
        dsimp only [uN]
        split_ifs <;> simp
      have helux : eLuxemburgNorm (toYoungFunction Φ) (⇑u - uN N) P ≤ (c : ℝ≥0∞) := by
        rw [eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
          (hu_meas.sub (huN_meas N)).aestronglyMeasurable hc]
        have heq : (fun ω ↦ toYoungFunction Φ (‖(⇑u - uN N) ω‖₊ / c)) =
            fun ω ↦ ENNReal.ofReal (Φ ((u ω - uN N ω) / r)) := by
          ext ω
          rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Pi.sub_apply, Real.norm_eq_abs,
            ← hΦ.out.abs ((u ω - uN N ω) / r), abs_div, abs_of_pos hr]
          rfl
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_N
          (ae_of_all _ fun _ ↦ hΦ.out.nonneg _), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hmod_le
      have hdist_le : dist ((huN_mem N).toOrliczSpace (uN N)) u ≤ r := by
        rw [dist_comm, dist_eq_norm, OrliczSpace.norm_def, luxemburgNorm_def,
          eLuxemburgNorm_congr_ae
            ((OrliczSpace.coeFn_sub u ((huN_mem N).toOrliczSpace (uN N))).trans
              (EventuallyEq.rfl.sub (OrliczSpace.coeFn_toOrliczSpace (huN_mem N))))]
        exact (ENNReal.toReal_mono ENNReal.coe_ne_top helux).trans_eq rfl
      exact hdist_le.trans_lt (half_lt_self hε)
    exact isClosed_orliczClosure.mem_of_tendsto huN_tend (Eventually.of_forall huN_cl)

private def castOrliczClosure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Φ₁ Φ₂ : ℝ → ℝ} (hΦ_eq : Φ₁ = Φ₂)
    [h₁ : Fact (IsNFunction Φ₁)] [h₂ : Fact (IsNFunction Φ₂)] :
    orliczClosure ℝ Φ₁ P ≃L[ℝ] orliczClosure ℝ Φ₂ P := by
  subst hΦ_eq
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  exact ContinuousLinearEquiv.refl ℝ _

private lemma castOrliczClosure_coe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Φ₁ Φ₂ : ℝ → ℝ} (hΦ_eq : Φ₁ = Φ₂)
    [h₁ : Fact (IsNFunction Φ₁)] [h₂ : Fact (IsNFunction Φ₂)]
    (w : orliczClosure ℝ Φ₁ P) :
    ((castOrliczClosure P hΦ_eq w).1 : Ω → ℝ) = w.1 := by
  subst hΦ_eq
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

/-- **Delbaen Section 1 (`line 231`, dual of $M^\Phi$)**: Every continuous linear functional on
`orliczClosure ℝ Φ P` ($M^\Phi$) is uniquely represented by an element `v : OrliczSpace ℝ
(nComplement Φ) P` ($L^\Psi$) with `‖v‖ ≤ ‖Λ‖`. -/
theorem orliczClosure_dual_eq_orliczSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (Λ : StrongDual ℝ (orliczClosure ℝ Φ P)) :
    ∃! v : OrliczSpace ℝ (nComplement Φ) P,
      (∀ u : orliczClosure ℝ Φ P, Λ u = ∫ ω, u.1 ω * v ω ∂P) ∧ ‖v‖ ≤ ‖Λ‖ := by
  let Ψ : ℝ → ℝ := nComplement Φ
  have hΨ_fact : Fact (IsNFunction Ψ) := ⟨hΦ.out.nComplement⟩
  have hcc : nComplement Ψ = Φ := MeasureTheory.IsNFunction.nComplement_nComplement hΦ.out
  let e : orliczClosure ℝ (nComplement Ψ) P ≃L[ℝ] orliczClosure ℝ Φ P := castOrliczClosure P hcc
  have he_norm : ‖(e : orliczClosure ℝ (nComplement Ψ) P →L[ℝ] orliczClosure ℝ Φ P)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]
    change ‖(e w).1‖ ≤ ‖w.1‖
    dsimp only [e]
    rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
      castOrliczClosure_coe]
    let g : Ω → ℝ := (w.1 : Ω → ℝ)
    change (eLuxemburgNorm (toYoungFunction Φ) g P).toReal ≤
      (eLuxemburgNorm (toYoungFunction (nComplement Ψ)) g P).toReal
    rw [hcc]
  let Λ' : StrongDual ℝ (orliczClosure ℝ (nComplement Ψ) P) :=
    Λ.comp (e : orliczClosure ℝ (nComplement Ψ) P →L[ℝ] orliczClosure ℝ Φ P)
  obtain ⟨v, hv_eq, hv_norm⟩ := OrliczSpace.exists_orliczClosurePairing_eq (Φ := Ψ) (μ := P) Λ'
  have hv_norm' : ‖v‖ ≤ ‖Λ‖ := by
    have h1 : ‖Λ'‖ ≤ ‖Λ‖ * ‖(e : orliczClosure ℝ (nComplement Ψ) P →L[ℝ] orliczClosure ℝ Φ P)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖Λ‖ * ‖(e : orliczClosure ℝ (nComplement Ψ) P →L[ℝ] orliczClosure ℝ Φ P)‖ ≤
        ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left he_norm (norm_nonneg Λ)
    linarith
  have hv_repr : ∀ u : orliczClosure ℝ Φ P, Λ u = ∫ ω, u.1 ω * v ω ∂P := by
    intro u
    have hu_eq : e (e.symm u) = u := e.apply_symm_apply u
    have hv_w := DFunLike.congr_fun hv_eq (e.symm u)
    rw [OrliczSpace.orliczClosurePairing_apply] at hv_w
    dsimp only [Λ', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hv_w
    rw [hu_eq] at hv_w
    rw [← hv_w]
    have hsymm : ((e.symm u).1 : Ω → ℝ) = u.1 := by
      have h1 := castOrliczClosure_coe P hcc (e.symm u)
      dsimp only [e] at h1
      rw [e.apply_symm_apply u] at h1
      exact h1.symm
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change inner ℝ (v ω) ((e.symm u).1 ω) = u.1 ω * v ω
    rw [hsymm, RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨v, ⟨hv_repr, hv_norm'⟩, ?_⟩
  rintro v' ⟨hv'_repr, _⟩
  refine OrliczSpace.orliczClosurePairing_injective (Φ := Ψ) (μ := P) ?_
  ext w
  rw [OrliczSpace.orliczClosurePairing_apply, OrliczSpace.orliczClosurePairing_apply]
  have heq1 := hv'_repr (e w)
  have heq2 := hv_repr (e w)
  have h1' : ∫ ω, (e w).1 ω * v' ω ∂P = ∫ ω, inner ℝ (v' ω) (w.1 ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [e]
    rw [castOrliczClosure_coe, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2' : ∫ ω, (e w).1 ω * v ω ∂P = ∫ ω, inner ℝ (v ω) (w.1 ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [e]
    rw [castOrliczClosure_coe, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h1', ← h2', ← heq1, ← heq2]

/-- **Delbaen Section 1 (`line 231`)**: The full dual identification $(L^\Phi)^* = L^\Psi$,
asserting that every continuous linear functional on `OrliczSpace ℝ Φ P` is represented by some
element of `OrliczSpace ℝ (nComplement Φ) P`. -/
def HasOrliczDualEq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] : Prop :=
  ∀ Λ : StrongDual ℝ (OrliczSpace ℝ Φ P), ∃ v : OrliczSpace ℝ (nComplement Φ) P,
    ∀ u : OrliczSpace ℝ Φ P, Λ u = ∫ ω, u ω * v ω ∂P

/-- Equivalence `(L^\Phi)^* = L^\Psi \iff L^\Phi = M^\Phi` (`main.tex:231`) on any finite
measure space. -/
theorem orliczDualEq_iff_smallOrlicz_eq_orlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    HasOrliczDualEq P Φ ↔
      (∀ ξ : Ω → ℝ, MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P) := by
  constructor
  · intro hdual
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ, hnot_iff⟩ := hnot
    have hmem : MemOrlicz (toYoungFunction Φ) ξ P ∧ ¬ MemSmallOrlicz Φ ξ P := by
      rcases hnot_iff with ⟨hs, hm⟩ | ⟨hs, hm⟩
      · exact absurd (hs.memOrlicz hΦ.out) hm
      · exact ⟨hm, hs⟩
    let u₀ : OrliczSpace ℝ Φ P := hmem.1.toOrliczSpace ξ
    have hu₀_not_small : ¬ MemSmallOrlicz Φ u₀ P := fun hs ↦
      hmem.2 (memSmallOrlicz_congr_ae hs (OrliczSpace.coeFn_toOrliczSpace hmem.1))
    have hu₀_not_cl : u₀ ∉ (orliczClosure ℝ Φ P : Set (OrliczSpace ℝ Φ P)) := by
      rw [SetLike.mem_coe, mem_orliczClosure_iff_memSmallOrlicz]
      exact hu₀_not_small
    obtain ⟨Λ, t, hΛ_lt, hΛ_gt⟩ := geometric_hahn_banach_point_closed
      (orliczClosure ℝ Φ P).convex isClosed_orliczClosure hu₀_not_cl
    have ht_neg : t < 0 := by
      have h0 := hΛ_gt 0 (orliczClosure ℝ Φ P).zero_mem
      simpa using h0
    have hΛ_zero : ∀ b ∈ orliczClosure ℝ Φ P, Λ b = 0 := by
      intro b hb
      by_contra hne
      have hb_smul := hΛ_gt (((t - 1) / Λ b) • b) ((orliczClosure ℝ Φ P).smul_mem _ hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hb_smul
      linarith
    obtain ⟨v, hv_repr⟩ := hdual Λ
    have hv_zero_int : ∀ s : Set Ω, MeasurableSet s → P s < ∞ → ∫ ω in s, v ω ∂P = 0 := by
      intro s hs hPs
      have hind_cl := indicatorConst_mem_orliczClosure (E := ℝ) (Φ := Φ) hs hPs.ne (1 : ℝ)
      have hΛ_ind := hΛ_zero _ hind_cl
      rw [hv_repr _] at hΛ_ind
      have hae : (fun ω ↦ (OrliczSpace.indicatorConst (Φ := Φ) hs hPs.ne (1 : ℝ) : Ω → ℝ) ω *
          v ω) =ᵐ[P] s.indicator v := by
        filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := Φ) hs hPs.ne (1 : ℝ)] with ω hω
        rw [hω]
        by_cases hmem_s : ω ∈ s <;> simp [hmem_s]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator hs] at hΛ_ind
      exact hΛ_ind
    have hv_int : Integrable (v : Ω → ℝ) P :=
      integrable_of_memOrlicz hΦ.out.nComplement (OrliczSpace.memOrlicz v)
    have hv_ae0 : (v : Ω → ℝ) =ᵐ[P] 0 :=
      ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ ↦ hv_int.integrableOn) hv_zero_int
    have hΛ_u₀_zero : Λ u₀ = 0 := by
      rw [hv_repr u₀]
      exact integral_eq_zero_of_ae (hv_ae0.mono fun ω hω ↦ by simp [hω])
    linarith
  · intro heq Λ
    let Λ_cl : StrongDual ℝ (orliczClosure ℝ Φ P) :=
      Λ.comp (orliczClosure ℝ Φ P).subtypeL
    obtain ⟨v, ⟨hv_repr, _⟩, _⟩ := orliczClosure_dual_eq_orliczSpace Λ_cl
    refine ⟨v, fun u ↦ ?_⟩
    have hu_small : MemSmallOrlicz Φ u P := (heq u).mpr (OrliczSpace.memOrlicz u)
    have hu_cl : u ∈ orliczClosure ℝ Φ P := (mem_orliczClosure_iff_memSmallOrlicz u).mpr hu_small
    exact hv_repr ⟨u, hu_cl⟩

end OrliczHeartAndDual

section LargeDelta2AndEquivalence

/-- **Delbaen Section 1 (`line 231`)**: The large-$x$ $\Delta_2$ condition: there exist `x₀ ≥ 0`
and `C > 0` such that `Φ (2 * x) ≤ C * Φ x` for all `x ≥ x₀`. -/
def SatisfiesLargeDelta2 (Φ : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → Φ (2 * x) ≤ C * Φ x

theorem satisfiesLargeDelta2_def (Φ : ℝ → ℝ) :
    SatisfiesLargeDelta2 Φ ↔
      ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → Φ (2 * x) ≤ C * Φ x :=
  Iff.rfl

theorem satisfiesLargeDelta2_of_satisfiesDelta2 {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) : SatisfiesLargeDelta2 Φ := by
  obtain ⟨K, hK_pos, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).mp hΔ2
  exact ⟨0, le_rfl, K, hK_pos, fun x _ ↦ hK x⟩

/-- Modification of a Young derivative `ϕ` on `[0, x₀)` so that `youngPhi` satisfies global
$\Delta_2$ (`x₀ = 0`) while agreeing up to an additive constant on `[x₀, ∞)`. -/
@[expose]
def largeDelta2ModDeriv (ϕ : ℝ → ℝ) (x₀ δ x : ℝ) : ℝ :=
  if x < δ then (ϕ x₀ / δ) * x else if x < x₀ then ϕ x₀ else ϕ x

theorem largeDelta2ModDeriv_def (ϕ : ℝ → ℝ) (x₀ δ x : ℝ) :
    largeDelta2ModDeriv ϕ x₀ δ x =
      if x < δ then (ϕ x₀ / δ) * x else if x < x₀ then ϕ x₀ else ϕ x :=
  rfl

private lemma youngPhi_lt_mul_self {ϕ : ℝ → ℝ} (hϕ : IsYoungDerivative ϕ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) : youngPhi ϕ x₀ < x₀ * ϕ x₀ := by
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hϕ.continuousWithinAt_zero
    (ϕ x₀ / 2) (half_pos (hϕ.pos hx₀))
  let r : ℝ := min (x₀ / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hx₀) (half_pos hr₀)
  have hr_lt_x₀ : r < x₀ := (min_le_left _ _).trans_lt (half_lt_self hx₀)
  have hr_bound : ∀ u ∈ Icc (0 : ℝ) r, ϕ u ≤ ϕ x₀ / 2 := by
    intro u hu
    have hdist : dist u 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀))
    have hval := hr₀_ball hu.1 hdist
    rw [Real.dist_eq, hϕ.map_zero, sub_zero, abs_of_nonneg (hϕ.nonneg hu.1)] at hval
    exact hval.le
  have hint1 : ∫ u in (0 : ℝ)..r, ϕ u ≤ r * (ϕ x₀ / 2) := by
    have hconst : r * (ϕ x₀ / 2) = ∫ _ in (0 : ℝ)..r, ϕ x₀ / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hr_pos.le (hϕ.intervalIntegrable le_rfl hr_pos.le)
      intervalIntegrable_const hr_bound
  have hint2 : ∫ u in r..x₀, ϕ u ≤ (x₀ - r) * ϕ x₀ := by
    have hconst : (x₀ - r) * ϕ x₀ = ∫ _ in r..x₀, ϕ x₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hr_lt_x₀.le (hϕ.intervalIntegrable hr_pos.le hx₀.le)
      intervalIntegrable_const fun u hu ↦ hϕ.monotoneOn (hr_pos.le.trans hu.1) hx₀.le hu.2
  have hsplit : youngPhi ϕ x₀ = (∫ u in (0 : ℝ)..r, ϕ u) + ∫ u in r..x₀, ϕ u := by
    rw [youngPhi_of_nonneg ϕ hx₀.le]
    exact (intervalIntegral.integral_add_adjacent_intervals (hϕ.intervalIntegrable le_rfl hr_pos.le)
      (hϕ.intervalIntegrable hr_pos.le hx₀.le)).symm
  have hgap : 0 < r * (ϕ x₀ / 2) := mul_pos hr_pos (half_pos (hϕ.pos hx₀))
  linarith

theorem isYoungDerivative_largeDelta2ModDeriv {ϕ : ℝ → ℝ} (hϕ : IsYoungDerivative ϕ)
    {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ_pos : 0 < δ) (hδ_lt : δ < x₀) :
    IsYoungDerivative (largeDelta2ModDeriv ϕ x₀ δ) := by
  have hϕx₀_pos : 0 < ϕ x₀ := hϕ.pos hx₀
  rw [isYoungDerivative_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h_mid : ∀ t : ℝ, δ ≤ t → largeDelta2ModDeriv ϕ x₀ δ t ≥ ϕ x₀ := by
      intro t ht
      rw [largeDelta2ModDeriv_def, ite_eq_right (not_lt.mpr ht)]
      split_ifs with htx
      · exact le_rfl
      · exact hϕ.monotoneOn hx₀.le (hx₀.le.trans (not_lt.mp htx)) (not_lt.mp htx)
    rcases lt_or_ge a δ with haδ | haδ
    · rw [largeDelta2ModDeriv_def, ite_eq_left haδ]
      rcases lt_or_ge b δ with hbδ | hbδ
      · rw [largeDelta2ModDeriv_def, ite_eq_left hbδ]
        exact mul_le_mul_of_nonneg_left hab (div_nonneg hϕx₀_pos.le hδ_pos.le)
      · calc (ϕ x₀ / δ) * a ≤ (ϕ x₀ / δ) * δ :=
              mul_le_mul_of_nonneg_left haδ.le (div_nonneg hϕx₀_pos.le hδ_pos.le)
          _ = ϕ x₀ := div_mul_cancel₀ _ hδ_pos.ne'
          _ ≤ largeDelta2ModDeriv ϕ x₀ δ b := h_mid b hbδ
    · have hbδ : δ ≤ b := haδ.trans hab
      rcases lt_or_ge a x₀ with hax₀ | hax₀
      · rw [largeDelta2ModDeriv_def, ite_eq_right (not_lt.mpr haδ), ite_eq_left hax₀]
        exact h_mid b hbδ
      · have hbx₀ : x₀ ≤ b := hax₀.trans hab
        rw [largeDelta2ModDeriv_def, ite_eq_right (not_lt.mpr haδ),
          ite_eq_right (not_lt.mpr hax₀), largeDelta2ModDeriv_def,
          ite_eq_right (not_lt.mpr hbδ), ite_eq_right (not_lt.mpr hbx₀)]
        exact hϕ.monotoneOn (hx₀.le.trans hax₀) (hx₀.le.trans hbx₀) hab
  · have hnhds : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] 0,
        largeDelta2ModDeriv ϕ x₀ δ x = (ϕ x₀ / δ) * x := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with x hx
      rw [largeDelta2ModDeriv_def, ite_eq_left (Set.mem_Iio.mp hx)]
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ (ϕ x₀ / δ) * x) (Ici 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact hcont.congr_of_eventuallyEq hnhds
      (by rw [largeDelta2ModDeriv_def, ite_eq_left hδ_pos, mul_zero])
  · intro x hx
    rw [largeDelta2ModDeriv_def]
    split_ifs with hxδ hxx₀
    · rw [mul_eq_zero]
      exact ⟨fun h ↦ h.elim (fun hd ↦ absurd hd (div_pos hϕx₀_pos hδ_pos).ne') id,
        fun h ↦ Or.inr h⟩
    · exact ⟨fun h ↦ absurd h hϕx₀_pos.ne',
        fun h ↦ absurd h (hδ_pos.trans_le (not_lt.mp hxδ)).ne'⟩
    · exact hϕ.eq_zero_iff hx
  · refine hϕ.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have h1 : ¬ x < δ := not_lt.mpr (hδ_lt.le.trans hx)
    have h2 : ¬ x < x₀ := not_lt.mpr hx
    simp [largeDelta2ModDeriv_def, h1, h2]

theorem youngPhi_largeDelta2ModDeriv_eq_add_of_ge {ϕ : ℝ → ℝ} (hϕ : IsYoungDerivative ϕ)
    {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ_pos : 0 < δ) (hδ_lt : δ < x₀)
    {x : ℝ} (hx : x₀ ≤ x) :
    youngPhi (largeDelta2ModDeriv ϕ x₀ δ) x =
      youngPhi ϕ x + ((x₀ - δ / 2) * ϕ x₀ - youngPhi ϕ x₀) := by
  let ϕ' := largeDelta2ModDeriv ϕ x₀ δ
  have hϕ' : IsYoungDerivative ϕ' := isYoungDerivative_largeDelta2ModDeriv hϕ hx₀ hδ_pos hδ_lt
  have h1 : ∫ u in (0 : ℝ)..δ, ϕ' u = (δ / 2) * ϕ x₀ := by
    have hcongr : EqOn ϕ' (fun u ↦ (ϕ x₀ / δ) * u) (uIcc 0 δ) := by
      intro u hu
      rw [uIcc_of_le hδ_pos.le] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [ϕ', largeDelta2ModDeriv, hδ_lt, div_mul_cancel₀ _ hδ_pos.ne']
      · simp [ϕ', largeDelta2ModDeriv, hlt]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    field_simp [hδ_pos.ne']
    ring
  have h2 : ∫ u in δ..x₀, ϕ' u = (x₀ - δ) * ϕ x₀ := by
    have hcongr : EqOn ϕ' (fun _ ↦ ϕ x₀) (uIcc δ x₀) := by
      intro u hu
      rw [uIcc_of_le hδ_lt.le] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [ϕ', largeDelta2ModDeriv, not_lt.mpr hδ_lt.le]
      · simp [ϕ', largeDelta2ModDeriv, not_lt.mpr hu.1, hlt]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : ∫ u in x₀..x, ϕ' u = ∫ u in x₀..x, ϕ u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx] at hu
    have hn1 : ¬ u < δ := not_lt.mpr (hδ_lt.le.trans hu.1)
    have hn2 : ¬ u < x₀ := not_lt.mpr hu.1
    simp [ϕ', largeDelta2ModDeriv, hn1, hn2]
  have hsplit : youngPhi ϕ' x =
      (∫ u in (0 : ℝ)..δ, ϕ' u) + (∫ u in δ..x₀, ϕ' u) + ∫ u in x₀..x, ϕ' u := by
    rw [youngPhi_of_nonneg ϕ' (hx₀.le.trans hx)]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hϕ'.intervalIntegrable le_rfl hδ_pos.le) (hϕ'.intervalIntegrable hδ_pos.le hx₀.le)
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hϕ'.intervalIntegrable le_rfl hx₀.le) (hϕ'.intervalIntegrable hx₀.le (hx₀.le.trans hx))
    linarith
  have hsplit_ϕ : youngPhi ϕ x = (youngPhi ϕ x₀) + ∫ u in x₀..x, ϕ u := by
    rw [youngPhi_of_nonneg ϕ (hx₀.le.trans hx), youngPhi_of_nonneg ϕ hx₀.le]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hϕ.intervalIntegrable le_rfl hx₀.le)
      (hϕ.intervalIntegrable hx₀.le (hx₀.le.trans hx))).symm
  linarith

private lemma modDeriv_integrable_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Φ₁ Φ₂ : ℝ → ℝ} (hΦ₁ : IsNFunction Φ₁) (hΦ₂ : IsNFunction Φ₂)
    {C₁ C₂ : ℝ} (hb₁ : ∀ t : ℝ, Φ₁ t ≤ Φ₂ t + C₁) (hb₂ : ∀ t : ℝ, Φ₂ t ≤ Φ₁ t + C₂)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    Integrable (fun ω ↦ Φ₁ (f ω)) P ↔ Integrable (fun ω ↦ Φ₂ (f ω)) P := by
  constructor
  · intro h
    refine (h.add (integrable_const C₂)).mono' (hΦ₂.continuous.comp_aestronglyMeasurable hf)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ₂.nonneg _)]
    exact hb₂ (f ω)
  · intro h
    refine (h.add (integrable_const C₁)).mono' (hΦ₁.continuous.comp_aestronglyMeasurable hf)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ₁.nonneg _)]
    exact hb₁ (f ω)

/-- **Delbaen Section 1 (`line 231`, large-$x$ $\Delta_2$ reduction to $x_0 = 0$)**: If `ϕ` is a
Young derivative and `youngPhi ϕ` satisfies the large-$x$ $\Delta_2$ condition, there exists a
modified Young derivative `ϕ'` such that `youngPhi ϕ'` satisfies global `SatisfiesDelta2` and
defines the exact same $L^\Phi$ and $M^\Phi$ spaces on every finite measure space. -/
theorem exists_modified_youngDeriv_satisfiesDelta2_of_largeDelta2 {ϕ : ℝ → ℝ}
    (hϕ : IsYoungDerivative ϕ) (hΔ2 : SatisfiesLargeDelta2 (youngPhi ϕ)) :
    ∃ ϕ' : ℝ → ℝ, IsYoungDerivative ϕ' ∧ SatisfiesDelta2 (toYoungFunction (youngPhi ϕ')) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ξ : Ω → ℝ),
        MemOrlicz (toYoungFunction (youngPhi ϕ')) ξ P ↔
          MemOrlicz (toYoungFunction (youngPhi ϕ)) ξ P) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ξ : Ω → ℝ),
        MemSmallOrlicz (youngPhi ϕ') ξ P ↔ MemSmallOrlicz (youngPhi ϕ) ξ P) := by
  obtain ⟨x₀, hx₀, C, hC, hC_le⟩ := hΔ2
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · refine ⟨ϕ, hϕ, ?_, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩
    rw [satisfiesDelta2_toYoungFunction_iff hϕ.isNFunction_youngPhi]
    refine ⟨C, hC, fun x ↦ ?_⟩
    rw [← youngPhi_abs ϕ (2 * x), abs_mul, abs_two, ← youngPhi_abs ϕ x]
    exact hC_le |x| (abs_nonneg x)
  · have hlt_self : youngPhi ϕ x₀ < x₀ * ϕ x₀ := youngPhi_lt_mul_self hϕ hx₀_pos
    have hϕx₀_pos : 0 < ϕ x₀ := hϕ.pos hx₀_pos
    let δ : ℝ := min (x₀ / 2) ((x₀ * ϕ x₀ - youngPhi ϕ x₀) / (2 * ϕ x₀))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hx₀_pos) (div_pos (sub_pos.mpr hlt_self) (by positivity))
    have hδ_lt : δ < x₀ := (min_le_left _ _).trans_lt (half_lt_self hx₀_pos)
    let ϕ' : ℝ → ℝ := largeDelta2ModDeriv ϕ x₀ δ
    have hϕ' : IsYoungDerivative ϕ' := isYoungDerivative_largeDelta2ModDeriv hϕ hx₀_pos hδ_pos hδ_lt
    have hΦ' := hϕ'.isNFunction_youngPhi
    let c : ℝ := (x₀ - δ / 2) * ϕ x₀ - youngPhi ϕ x₀
    have hc_nn : 0 ≤ c := by
      have hδ_le : δ ≤ (x₀ * ϕ x₀ - youngPhi ϕ x₀) / (2 * ϕ x₀) := min_le_right _ _
      have h1 : δ * (2 * ϕ x₀) ≤ x₀ * ϕ x₀ - youngPhi ϕ x₀ :=
        (le_div_iff₀ (by positivity)).mp hδ_le
      dsimp only [c]
      linarith
    have hΦ'_eq : ∀ {x : ℝ}, x₀ ≤ x → youngPhi ϕ' x = youngPhi ϕ x + c :=
      fun hx ↦ youngPhi_largeDelta2ModDeriv_eq_add_of_ge hϕ hx₀_pos hδ_pos hδ_lt hx
    have hΦ'_quad : ∀ {x : ℝ}, 0 ≤ x → x ≤ δ →
        youngPhi ϕ' x = (ϕ x₀ / (2 * δ)) * x ^ 2 := by
      intro x hx0 hxδ
      rw [youngPhi_of_nonneg ϕ' hx0]
      have hcongr : EqOn ϕ' (fun u ↦ (ϕ x₀ / δ) * u) (uIcc 0 x) := by
        intro u hu
        rw [uIcc_of_le hx0] at hu
        rcases eq_or_lt_of_le (hu.2.trans hxδ) with rfl | hlt
        · simp [ϕ', largeDelta2ModDeriv, hδ_lt, div_mul_cancel₀ _ hδ_pos.ne']
        · simp [ϕ', largeDelta2ModDeriv, hlt]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
      field_simp [hδ_pos.ne']
      ring
    have hmid_pos : 0 < youngPhi ϕ' (δ / 2) := by
      have hne : δ / 2 ≠ 0 := (half_pos hδ_pos).ne'
      exact lt_of_le_of_ne (hΦ'.nonneg _) (Ne.symm (mt (hΦ'.eq_zero_iff (t := δ / 2)).mp hne))
    let C' : ℝ := max (max C 1) (max 4 (youngPhi ϕ' (2 * x₀) / youngPhi ϕ' (δ / 2)))
    have hC'_pos : 0 < C' := by positivity
    have hΔ2' : SatisfiesDelta2 (toYoungFunction (youngPhi ϕ')) := by
      rw [satisfiesDelta2_toYoungFunction_iff hΦ']
      refine ⟨C', hC'_pos, fun x ↦ ?_⟩
      rw [← hΦ'.abs (2 * x), abs_mul, abs_two, ← hΦ'.abs x]
      set y := |x|
      have hy : 0 ≤ y := abs_nonneg x
      rcases le_or_gt y (δ / 2) with hy1 | hy1
      · have h2y : 2 * y ≤ δ := by linarith
        rw [hΦ'_quad (mul_nonneg zero_le_two hy) h2y,
          hΦ'_quad hy (hy1.trans (half_le_self hδ_pos.le))]
        have h4 : (ϕ x₀ / (2 * δ)) * (2 * y) ^ 2 = 4 * ((ϕ x₀ / (2 * δ)) * y ^ 2) := by ring
        rw [h4]
        have h4_le : (4 : ℝ) ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right h4_le
          (mul_nonneg (div_nonneg hϕx₀_pos.le (by positivity)) (sq_nonneg y))
      · rcases le_or_gt y x₀ with hy2 | hy2
        · have hup : youngPhi ϕ' (2 * y) ≤ youngPhi ϕ' (2 * x₀) :=
            hΦ'.strictMonoOn_Ici.monotoneOn (mul_nonneg zero_le_two hy)
              (mul_nonneg zero_le_two hx₀_pos.le) (by linarith)
          have hlo : youngPhi ϕ' (δ / 2) ≤ youngPhi ϕ' y :=
            hΦ'.strictMonoOn_Ici.monotoneOn (half_pos hδ_pos).le hy hy1.le
          have hdiv : youngPhi ϕ' (2 * x₀) / youngPhi ϕ' (δ / 2) ≤ C' :=
            (le_max_right _ _).trans (le_max_right _ _)
          calc youngPhi ϕ' (2 * y) ≤ youngPhi ϕ' (2 * x₀) := hup
            _ = (youngPhi ϕ' (2 * x₀) / youngPhi ϕ' (δ / 2)) * youngPhi ϕ' (δ / 2) :=
                (div_mul_cancel₀ _ hmid_pos.ne').symm
            _ ≤ C' * youngPhi ϕ' y :=
                mul_le_mul hdiv hlo hmid_pos.le hC'_pos.le
        · rw [hΦ'_eq (by linarith [hy2.le]), hΦ'_eq hy2.le]
          have hC1 : max C 1 ≤ C' := le_max_left _ _
          have hc1 : C ≤ max C 1 := le_max_left C 1
          have h11 : 1 ≤ max C 1 := le_max_right C 1
          calc youngPhi ϕ (2 * y) + c ≤ C * youngPhi ϕ y + c :=
                add_le_add (hC_le y hy2.le) le_rfl
            _ ≤ (max C 1) * youngPhi ϕ y + (max C 1) * c :=
                add_le_add (mul_le_mul_of_nonneg_right hc1 (hϕ.youngPhi_nonneg y))
                  (by nlinarith)
            _ = (max C 1) * (youngPhi ϕ y + c) := by ring
            _ ≤ C' * (youngPhi ϕ y + c) :=
                mul_le_mul_of_nonneg_right hC1 (add_nonneg (hϕ.youngPhi_nonneg y) hc_nn)
    have hupper_1 : ∀ t : ℝ, youngPhi ϕ' t ≤ youngPhi ϕ t + youngPhi ϕ' x₀ := by
      intro t
      rw [← hΦ'.abs t, ← youngPhi_abs ϕ t]
      rcases le_or_gt |t| x₀ with ht | ht
      · have hle := hΦ'.strictMonoOn_Ici.monotoneOn (abs_nonneg t) hx₀_pos.le ht
        linarith [hϕ.youngPhi_nonneg |t|]
      · rw [hΦ'_eq ht.le]
        have hc_le : c ≤ youngPhi ϕ' x₀ := by
          have := hΦ'_eq le_rfl
          linarith [hϕ.youngPhi_nonneg x₀]
        linarith
    have hupper_2 : ∀ t : ℝ, youngPhi ϕ t ≤ youngPhi ϕ' t + youngPhi ϕ x₀ := by
      intro t
      rw [← hΦ'.abs t, ← youngPhi_abs ϕ t]
      rcases le_or_gt |t| x₀ with ht | ht
      · have hle := hϕ.isNFunction_youngPhi.strictMonoOn_Ici.monotoneOn (abs_nonneg t) hx₀_pos.le ht
        linarith [hΦ'.nonneg |t|]
      · rw [hΦ'_eq ht.le]
        linarith [hϕ.youngPhi_nonneg x₀]
    refine ⟨ϕ', hϕ', hΔ2', fun P _ ξ ↦ ?_, fun P _ ξ ↦ ?_⟩
    · constructor
      · intro h
        obtain ⟨k, hk, hint⟩ := exists_integrable_mul_of_memOrlicz hΦ' h
        exact memOrlicz_of_integrable_mul hϕ.isNFunction_youngPhi h.aestronglyMeasurable hk
          ((modDeriv_integrable_iff P hΦ' hϕ.isNFunction_youngPhi hupper_1 hupper_2
            (h.aestronglyMeasurable.const_mul k)).mp hint)
      · intro h
        obtain ⟨k, hk, hint⟩ := exists_integrable_mul_of_memOrlicz hϕ.isNFunction_youngPhi h
        exact memOrlicz_of_integrable_mul hΦ' h.aestronglyMeasurable hk
          ((modDeriv_integrable_iff P hΦ' hϕ.isNFunction_youngPhi hupper_1 hupper_2
            (h.aestronglyMeasurable.const_mul k)).mpr hint)
    · rw [memSmallOrlicz_iff, memSmallOrlicz_iff]
      exact ⟨fun h ↦ ⟨h.1, fun k hk ↦ (modDeriv_integrable_iff P hΦ' hϕ.isNFunction_youngPhi
          hupper_1 hupper_2 (h.1.const_mul k)).mp (h.2 k hk)⟩,
        fun h ↦ ⟨h.1, fun k hk ↦ (modDeriv_integrable_iff P hΦ' hϕ.isNFunction_youngPhi
          hupper_1 hupper_2 (h.1.const_mul k)).mpr (h.2 k hk)⟩⟩

theorem smallOrlicz_eq_orlicz_of_satisfiesLargeDelta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesLargeDelta2 Φ) (ξ : Ω → ℝ) :
    MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P := by
  refine ⟨fun h ↦ h.memOrlicz hΦ, fun h ↦ ?_⟩
  rw [memSmallOrlicz_iff]
  refine ⟨h.aestronglyMeasurable, fun k hk ↦ ?_⟩
  obtain ⟨x₀, hx₀, C, hC, hC_le⟩ := hΔ2
  have hglobal : ∀ x : ℝ, Φ (2 * x) ≤ Φ (2 * x₀) + C * Φ x := by
    intro x
    rw [← hΦ.abs (2 * x), abs_mul, abs_two, ← hΦ.abs x]
    rcases le_or_gt |x| x₀ with hx | hx
    · have hle : Φ (2 * |x|) ≤ Φ (2 * x₀) :=
        hΦ.strictMonoOn_Ici.monotoneOn (mul_nonneg zero_le_two (abs_nonneg x))
          (mul_nonneg zero_le_two hx₀) (mul_le_mul_of_nonneg_left hx zero_le_two)
      linarith [mul_nonneg hC.le (hΦ.nonneg |x|)]
    · have hle := hC_le |x| hx.le
      linarith [hΦ.nonneg (2 * x₀)]
  obtain ⟨k₀, hk₀, hint₀⟩ := exists_integrable_mul_of_memOrlicz hΦ h
  obtain ⟨m, hm⟩ := exists_nat_gt (k / k₀)
  have hpow : ∀ n : ℕ, Integrable (fun ω ↦ Φ ((2 : ℝ) ^ n * (k₀ * ξ ω))) P := by
    intro n
    induction n with
    | zero => simpa using hint₀
    | succ n ih =>
      have hmeas : AEStronglyMeasurable (fun ω ↦ Φ ((2 : ℝ) ^ (n + 1) * (k₀ * ξ ω))) P :=
        (hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (h.aestronglyMeasurable.const_mul k₀)
      refine ((integrable_const (Φ (2 * x₀))).add (ih.const_mul C)).mono' hmeas
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hΦ.nonneg _), pow_succ', mul_assoc]
      exact hglobal ((2 : ℝ) ^ n * (k₀ * ξ ω))
  have hmeas_k : AEStronglyMeasurable (fun ω ↦ Φ (k * ξ ω)) P :=
    (hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      h.aestronglyMeasurable
  refine (hpow m).mono' hmeas_k (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hΦ.nonneg _), ← hΦ.abs (k * ξ ω),
    ← hΦ.abs ((2 : ℝ) ^ m * (k₀ * ξ ω)), abs_mul, abs_mul, abs_mul, abs_of_pos hk,
    abs_of_pos (pow_pos (a := (2 : ℝ)) zero_lt_two m), abs_of_pos hk₀, ← mul_assoc]
  have hk_le : k ≤ (2 : ℝ) ^ m * k₀ := by
    have hm1 : k / k₀ ≤ (m : ℝ) := hm.le
    have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    calc k = (k / k₀) * k₀ := (div_mul_cancel₀ k hk₀.ne').symm
      _ ≤ (m : ℝ) * k₀ := mul_le_mul_of_nonneg_right hm1 hk₀.le
      _ ≤ (2 : ℝ) ^ m * k₀ := mul_le_mul_of_nonneg_right hm2 hk₀.le
  exact hΦ.strictMonoOn_Ici.monotoneOn (mul_nonneg hk.le (abs_nonneg _))
    (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two m) hk₀.le) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hk_le (abs_nonneg _))

theorem satisfiesLargeDelta2_of_smallOrlicz_eq_orlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (heq : ∀ ξ : Ω → ℝ, MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P) :
    SatisfiesLargeDelta2 Φ := by
  by_contra hnot
  rw [satisfiesLargeDelta2_def] at hnot
  push Not at hnot
  have hΦ_inf : Tendsto Φ atTop atTop := by
    have hdiv := (MeasureTheory.isNFunction_iff.mp hΦ).2.2.2.2
    rw [Filter.tendsto_atTop] at hdiv ⊢
    intro B
    obtain ⟨U, hU⟩ := eventually_atTop.mp (hdiv (max B 1))
    refine eventually_atTop.mpr ⟨max U 1, fun t ht ↦ ?_⟩
    have hdiv_t := hU t ((le_max_left _ _).trans ht)
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have hmul := (le_div_iff₀ (by linarith)).mp hdiv_t
    nlinarith [le_max_left B 1, le_max_right B 1]
  have hx_seq : ∀ n : ℕ, ∃ x : ℝ, 1 ≤ x ∧ 1 ≤ Φ x ∧ (2 : ℝ) ^ (n + 1) * Φ x < Φ (2 * x) := by
    intro n
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hΦ_inf.eventually (eventually_ge_atTop (1 : ℝ)))
    let x₀ : ℝ := max M 1
    obtain ⟨x, hx0, hlt⟩ := hnot x₀ (by positivity) ((2 : ℝ) ^ (n + 1)) (by positivity)
    refine ⟨x, (le_max_right M 1).trans hx0, hM x ((le_max_left M 1).trans hx0), hlt⟩
  choose x hx_ge1 hx_Φ hΦ_double using hx_seq
  let p : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) / Φ (x n)
  have hp_pos : ∀ n, 0 < p n := fun n ↦ div_pos (by positivity) (by linarith [hx_Φ n])
  have hp_le : ∀ n, p n ≤ (2 : ℝ)⁻¹ ^ (n + 1) := fun n ↦
    div_le_self (by positivity) (hx_Φ n)
  let a : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, p k
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ by
    simp only [a, Finset.sum_range_succ, lt_add_iff_pos_right]
    exact hp_pos n
  have ha_lt_one : ∀ n : ℕ, a n < 1 := by
    intro n
    have hsum_2 : ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) < 1 := by
      have hgeom : HasSum (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) 2 := by
        convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
        norm_num
      have hgeom1 : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
        have h2 := (hasSum_nat_add_iff' 1).mpr hgeom
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h2
        convert h2 using 1
        · ext k; rw [one_div]
        · norm_num
      calc ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1)
          < ∑ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ (k + 1) := by
            rw [Finset.sum_range_succ, lt_add_iff_pos_right]; positivity
        _ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) :=
            hgeom1.summable.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ by positivity)
        _ = 1 := hgeom1.tsum_eq
    calc a n ≤ ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hp_le k
      _ < 1 := hsum_2
  obtain ⟨U, hU, _, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  let I : ℕ → Set ℝ := fun n ↦ Ico (a n) (a (n + 1))
  let A : ℕ → Set Ω := fun n ↦ U ⁻¹' I n
  have hI_meas : ∀ n, MeasurableSet (I n) := fun _ ↦ measurableSet_Ico
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ hU (hI_meas n)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : a (i + 1) ≤ a j := ha_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith [hi.2, hj.1]
    · have : a (j + 1) ≤ a i := ha_mono.monotone (Nat.succ_le_of_lt hgt)
      linarith [hj.2, hi.1]
  have hI_sub : ∀ n, I n ⊆ Ioo (0 : ℝ) 1 ∪ {0} := fun n t ht ↦ by
    rcases eq_or_lt_of_le ((ha_mono.monotone (Nat.zero_le n)).trans ht.1) with rfl | hpos
    · exact Or.inr rfl
    · exact Or.inl ⟨hpos, ht.2.trans (ha_lt_one (n + 1))⟩
  have hPA : ∀ n : ℕ, P (A n) = ENNReal.ofReal (p n) := by
    intro n
    have hlen : a (n + 1) - a n = p n := by simp [a, Finset.sum_range_succ]
    calc P (A n) = unitProbMeasure (I n) := by
          rw [← hU_map, Measure.map_apply hU (hI_meas n)]
      _ = volume (I n ∩ Ioo (0 : ℝ) 1) := by
          rw [unitProbMeasure_def, Measure.restrict_apply (hI_meas n)]
      _ = volume (I n) := by
          have hsdiff : I n \ {0} ⊆ I n ∩ Ioo (0 : ℝ) 1 := by
            rintro t ⟨ht, ht0⟩
            refine ⟨ht, ?_⟩
            rcases hI_sub n ht with h | rfl
            · exact h
            · exact absurd rfl ht0
          have hsub : I n ∩ Ioo (0 : ℝ) 1 ⊆ I n := inter_subset_left
          have hm1 : volume (I n \ {0}) = volume (I n) := measure_sdiff_null (measure_singleton 0)
          exact le_antisymm (measure_mono hsub) (hm1 ▸ measure_mono hsdiff)
      _ = ENNReal.ofReal (p n) := by rw [Real.volume_Ico, hlen]
  let ξ : Ω → ℝ := fun ω ↦ ∑' n : ℕ, (A n).indicator (fun _ ↦ x n) ω
  have hterm_meas : ∀ n : ℕ, Measurable ((A n).indicator (fun _ ↦ x n)) := fun n ↦
    measurable_const.indicator (hA_meas n)
  have hξ_hasSum : ∀ ω : Ω, HasSum (fun n : ℕ ↦ (A n).indicator (fun _ ↦ x n) ω) (ξ ω) := by
    intro ω
    by_cases hmem : ∃ n : ℕ, ω ∈ A n
    · obtain ⟨n₀, hn₀⟩ := hmem
      have hzero : ∀ n ≠ n₀, (A n).indicator (fun _ ↦ x n) ω = 0 := fun n hn ↦ by
        have hnot_mem : ω ∉ A n := fun hn' ↦ Set.disjoint_left.mp (hA_disj hn) hn' hn₀
        simp [hnot_mem]
      have hξ_val : ξ ω = (A n₀).indicator (fun _ ↦ x n₀) ω := tsum_eq_single n₀ hzero
      rw [hξ_val]
      exact hasSum_single n₀ hzero
    · push Not at hmem
      have hz : (fun n : ℕ ↦ (A n).indicator (fun _ ↦ x n) ω) = fun _ ↦ 0 := by
        ext n; simp [hmem n]
      have hξ0 : ξ ω = 0 := by simp [ξ, hmem]
      rw [hz, hξ0]
      exact hasSum_zero
  have hξ_meas : Measurable ξ := by
    refine measurable_of_tendsto_metrizable (f := fun N ω ↦
        ∑ n ∈ Finset.range N, (A n).indicator (fun _ ↦ x n) ω)
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hterm_meas n) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    exact (hξ_hasSum ω).tendsto_sum_nat
  have hξ_on_A : ∀ (n : ℕ) (ω : Ω), ω ∈ A n → ξ ω = x n := fun n ω hω ↦ by
    exact ((hξ_hasSum ω).unique (hasSum_single n fun m hm ↦ by
      have hnot_mem : ω ∉ A m := fun hm' ↦ Set.disjoint_left.mp (hA_disj hm) hm' hω
      simp [hnot_mem])).trans (by simp [hω])
  have hξ_off_U : ∀ ω : Ω, ω ∉ (⋃ n : ℕ, A n) → ξ ω = 0 := fun ω hω ↦ by
    have hnot_n : ∀ n, ω ∉ A n := fun n hn ↦ hω (mem_iUnion.mpr ⟨n, hn⟩)
    simp [ξ, hnot_n]
  have hmod1 : ∫⁻ ω, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P < ∞ := by
    have hsplit : (∫⁻ ω, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P) =
        (∫⁻ ω in ⋃ n : ℕ, A n, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P) +
        ∫⁻ ω in (⋃ n : ℕ, A n)ᶜ, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P := by
      have hm : MeasurableSet (⋃ n : ℕ, A n) := MeasurableSet.iUnion hA_meas
      rw [← setLIntegral_univ, ← union_compl_self (⋃ n : ℕ, A n),
        lintegral_union hm.compl disjoint_compl_right]
    have hcompl0 : ∫⁻ ω in (⋃ n : ℕ, A n)ᶜ, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P = 0 := by
      have hae : (fun ω ↦ ENNReal.ofReal (Φ (1 * ξ ω))) =ᵐ[P.restrict (⋃ n : ℕ, A n)ᶜ]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [ae_restrict_mem (MeasurableSet.iUnion hA_meas).compl] with ω hω
        simp [hξ_off_U ω hω, hΦ.map_zero]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hsplit, hcompl0, add_zero, lintegral_iUnion hA_meas hA_disj]
    have hterm_val : ∀ n : ℕ, ∫⁻ ω in A n, ENNReal.ofReal (Φ (1 * ξ ω)) ∂P =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
      intro n
      have hae : (fun ω ↦ ENNReal.ofReal (Φ (1 * ξ ω))) =ᵐ[P.restrict (A n)]
          fun _ ↦ ENNReal.ofReal (Φ (x n)) := by
        filter_upwards [ae_restrict_mem (hA_meas n)] with ω hω
        rw [one_mul, hξ_on_A n ω hω]
      rw [lintegral_congr_ae hae, setLIntegral_const, hPA n,
        ← ENNReal.ofReal_mul (hΦ.nonneg _)]
      have hmul : Φ (x n) * p n = (2 : ℝ)⁻¹ ^ (n + 1) := by
        dsimp only [p]
        field_simp [(by linarith [hx_Φ n] : Φ (x n) ≠ 0)]
      rw [hmul]
    simp_rw [hterm_val]
    have hgeom : HasSum (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) 2 := by
      convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
      norm_num
    have hgeom1 : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
      have h2 := (hasSum_nat_add_iff' 1).mpr hgeom
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h2
      convert h2 using 1
      · ext k; rw [one_div]
      · norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom1.summable, hgeom1.tsum_eq]
    exact ENNReal.ofReal_lt_top
  have hξ_int : Integrable (fun ω ↦ Φ (1 * ξ ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hΦ.continuous.measurable.comp (measurable_const.mul hξ_meas)).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ hΦ.nonneg _)).mp hmod1.ne
  have hξ_orlicz : MemOrlicz (toYoungFunction Φ) ξ P :=
    memOrlicz_of_integrable_mul hΦ hξ_meas.aestronglyMeasurable zero_lt_one hξ_int
  have hξ_small : MemSmallOrlicz Φ ξ P := (heq ξ).mpr hξ_orlicz
  rw [memSmallOrlicz_iff] at hξ_small
  have h2_int : Integrable (fun ω ↦ Φ (2 * ξ ω)) P := hξ_small.2 2 zero_lt_two
  have h2_lt_top : ∫⁻ ω, ENNReal.ofReal (Φ (2 * ξ ω)) ∂P < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h2_int (ae_of_all _ fun _ ↦ hΦ.nonneg _)]
    exact ENNReal.ofReal_lt_top
  have h2_ge : ∑' n : ℕ, (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENNReal.ofReal (Φ (2 * ξ ω)) ∂P := by
    calc ∑' n : ℕ, (1 : ℝ≥0∞)
        ≤ ∑' n : ℕ, ∫⁻ ω in A n, ENNReal.ofReal (Φ (2 * ξ ω)) ∂P := by
          refine tsum_le_tsum fun n ↦ ?_
          have hae : (fun ω ↦ ENNReal.ofReal (Φ (2 * ξ ω))) =ᵐ[P.restrict (A n)]
              fun _ ↦ ENNReal.ofReal (Φ (2 * x n)) := by
            filter_upwards [ae_restrict_mem (hA_meas n)] with ω hω
            rw [hξ_on_A n ω hω]
          rw [lintegral_congr_ae hae, setLIntegral_const, hPA n,
            ← ENNReal.ofReal_mul (hΦ.nonneg _), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (n + 1) * Φ (x n) * p n = 1 := by
            dsimp only [p]
            field_simp [(by linarith [hx_Φ n] : Φ (x n) ≠ 0)]
            rw [← mul_pow]
            norm_num
          have h2 := mul_le_mul_of_nonneg_right (hΦ_double n).le (hp_pos n).le
          linarith
      _ = ∫⁻ ω in ⋃ n : ℕ, A n, ENNReal.ofReal (Φ (2 * ξ ω)) ∂P :=
          (lintegral_iUnion hA_meas hA_disj _).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Φ (2 * ξ ω)) ∂P := setLIntegral_le_lintegral _ _
  have htsum_top : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htsum_top, top_le_iff] at h2_ge
  exact h2_lt_top.ne h2_ge

theorem smallOrlicz_eq_orlicz_iff_satisfiesLargeDelta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    (∀ ξ : Ω → ℝ, MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P) ↔
      SatisfiesLargeDelta2 Φ :=
  ⟨satisfiesLargeDelta2_of_smallOrlicz_eq_orlicz hΦ,
   fun hΔ2 ξ ↦ smallOrlicz_eq_orlicz_of_satisfiesLargeDelta2 hΦ hΔ2 ξ⟩

theorem orliczDualEq_iff_satisfiesLargeDelta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] :
    HasOrliczDualEq P Φ ↔ SatisfiesLargeDelta2 Φ :=
  orliczDualEq_iff_smallOrlicz_eq_orlicz.trans
    (smallOrlicz_eq_orlicz_iff_satisfiesLargeDelta2 hΦ.out)

/-- **Delbaen Section 1 (`line 231`, three-way duality and $\Delta_2$ equivalence)**:
On an atomless probability space $(\Omega, P)$, the following are equivalent:
1. $(L^\Phi)^* = L^\Psi$ (`HasOrliczDualEq P Φ`),
2. $M^\Phi = L^\Phi$,
3. $\Phi$ satisfies the large-$x$ $\Delta_2$ condition (`SatisfiesLargeDelta2 Φ`). -/
theorem orlicz_duality_delta2_equiv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] :
    (HasOrliczDualEq P Φ ↔
      (∀ ξ : Ω → ℝ, MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P)) ∧
    ((∀ ξ : Ω → ℝ, MemSmallOrlicz Φ ξ P ↔ MemOrlicz (toYoungFunction Φ) ξ P) ↔
      SatisfiesLargeDelta2 Φ) ∧
    (HasOrliczDualEq P Φ ↔ SatisfiesLargeDelta2 Φ) :=
  ⟨orliczDualEq_iff_smallOrlicz_eq_orlicz,
   smallOrlicz_eq_orlicz_iff_satisfiesLargeDelta2 hΦ.out,
   orliczDualEq_iff_satisfiesLargeDelta2⟩

end LargeDelta2AndEquivalence

end Papers.arxiv_2109_10612
