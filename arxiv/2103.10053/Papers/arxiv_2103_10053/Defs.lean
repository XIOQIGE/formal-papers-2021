module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Sobolev Space, Harry Dym Equation, and Conservation Laws

This module formalizes the foundational definitions, PDE transformations, conservation laws,
space-time cones, and non-vacuous weighted Sobolev initial-value witnesses from Section 1 and
Section 2 of Lin Deng and Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with
weighted Sobolev initial data"* (`arXiv:2103.10053v1`).

## Main declarations

- `Papers.«arxiv-2103.10053».MemWeightedH11`: membership in the weighted Sobolev space
  $H^{1,1}(\mathbb{R}) = \{f \in L^2(\mathbb{R}) : f', x f \in L^2(\mathbb{R})\}$.
- `Papers.«arxiv-2103.10053».weightedH11Submodule`: the $\mathbb{R}$-submodule
  $H^{1,1}(\mathbb{R})$.
- `Papers.«arxiv-2103.10053».integrable_of_memWeightedH11`: the continuous embedding
  $H^{1,1}(\mathbb{R}) \subseteq L^1(\mathbb{R})$.
- `Papers.«arxiv-2103.10053».not_memWeightedH11_of_const_le_norm`: functions bounded below in norm
  by a positive constant on $\mathbb{R}$ cannot belong to $H^{1,1}(\mathbb{R})$.
- `Papers.«arxiv-2103.10053».harryDymResidual`,
  `Papers.«arxiv-2103.10053».transformedHarryDymResidual`, and
  `Papers.«arxiv-2103.10053».transformedHarryDymResidual_transformedAmplitude`: the Harry Dym
  equation (1.1), its $u = \sqrt{1 + q}$ transformation (1.4), and their exact equivalence.
- `Papers.«arxiv-2103.10053».amplitudeConservationFlux` and
  `Papers.«arxiv-2103.10053».transformedHarryDymResidual_eq_conservation`: the differential
  conservation law $u_t - (-\frac{1}{2}((1/u)_x)^2 + \frac{1}{u}(1/u)_{xx})_x = 0$ from Section 2.
- `Papers.«arxiv-2103.10053».initialPotentialExample` and
  `Papers.«arxiv-2103.10053».nonvacuity_standing_initial_conditions`: explicit non-zero smooth
  compactly supported initial potential in $H^{1,1}(\mathbb{R})$ satisfying $1 + q_0 \ge 1/2 > 0$
  and both zero-moment conditions in (1.5).
- `Papers.«arxiv-2103.10053».spaceTimeCone`: the space-time cone $C(y_1, y_2, v_1, v_2)$ from
  (0.1) and (7.10).

## Source correspondence

- Cone (0.1) (`HDE.tex:50`) and (7.10) (`HDE.tex:1218`): `spaceTimeCone`.
- Harry Dym equation `\label{HDe1}` (`HDE.tex:76`): `harryDymResidual`.
- Weighted Sobolev space (1.3) (`HDE.tex:84`): `MemWeightedH11`, `weightedH11Submodule`.
- Transformed equation `\label{HDe2}` (`HDE.tex:90`): `transformedAmplitude`,
  `transformedHarryDymResidual`, `transformedHarryDymResidual_transformedAmplitude`.
- Initial moment assumptions `\label{assum1}` (`HDE.tex:95`): `leftTailIntegral`,
  `rightTailIntegral`, `nonvacuity_standing_initial_conditions`.
- Conservation law (`HDE.tex:245`, `HDE.tex:338`): `amplitudeConservationFlux`,
  `transformedHarryDymResidual_eq_conservation`, `integral_spatial_deriv_eq_zero`.
-/

public section

namespace Papers.arxiv_2103_10053

open MeasureTheory Set

/-! ### Weighted Sobolev space $H^{1,1}(\mathbb{R})$ -/

section WeightedSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Membership in the one-dimensional weighted Sobolev space
$H^{1,1}(\mathbb{R}) = \{f \in L^2(\mathbb{R}) : f', x f \in L^2(\mathbb{R})\}$ (`HDE.tex:84`),
defined on `MeasureTheory.MemLp` and `TauCeti.HasWeakLineDerivOn`. -/
def MemWeightedH11 (f : ℝ → F) : Prop :=
  MemLp f 2 volume ∧
    MemLp (fun x : ℝ ↦ x • f x) 2 volume ∧
    ∃ f' : ℝ → F, MemLp f' 2 volume ∧ TauCeti.HasWeakLineDerivOn volume ⊤ f f' (1 : ℝ)

theorem memWeightedH11_def (f : ℝ → F) :
    MemWeightedH11 f ↔
      MemLp f 2 volume ∧
        MemLp (fun x : ℝ ↦ x • f x) 2 volume ∧
        ∃ f' : ℝ → F, MemLp f' 2 volume ∧ TauCeti.HasWeakLineDerivOn volume ⊤ f f' (1 : ℝ) := by
  rfl

/-- Every function in $H^{1,1}(\mathbb{R})$ belongs to $L^2(\mathbb{R})$. -/
theorem MemWeightedH11.memLp {f : ℝ → F} (hf : MemWeightedH11 f) : MemLp f 2 volume :=
  hf.1

/-- Every function in $H^{1,1}(\mathbb{R})$ has $x \mapsto x \cdot f(x)$ in $L^2(\mathbb{R})$. -/
theorem MemWeightedH11.memLp_mul_id {f : ℝ → F} (hf : MemWeightedH11 f) :
    MemLp (fun x : ℝ ↦ x • f x) 2 volume :=
  hf.2.1

/-- Every function in $H^{1,1}(\mathbb{R})$ admits a weak derivative in $L^2(\mathbb{R})$. -/
theorem MemWeightedH11.exists_weakDeriv {f : ℝ → F} (hf : MemWeightedH11 f) :
    ∃ f' : ℝ → F, MemLp f' 2 volume ∧ TauCeti.HasWeakLineDerivOn volume ⊤ f f' (1 : ℝ) :=
  hf.2.2

@[simp]
theorem memWeightedH11_zero [CompleteSpace F] : MemWeightedH11 (0 : ℝ → F) := by
  refine ⟨MemLp.zero, ?_, 0, MemLp.zero, ?_⟩
  · have hz : (fun x : ℝ ↦ x • (0 : ℝ → F) x) = 0 := by ext x; simp
    rw [hz]
    exact MemLp.zero
  · exact TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens ℝ))
      (0 : F) (v := (1 : ℝ))

/-- Closure of $H^{1,1}(\mathbb{R})$ under addition. -/
theorem MemWeightedH11.add {f g : ℝ → F} (hf : MemWeightedH11 f) (hg : MemWeightedH11 g) :
    MemWeightedH11 (f + g) := by
  rcases hf with ⟨hf0, hfx, f', hf', hwf⟩
  rcases hg with ⟨hg0, hgx, g', hg', hwg⟩
  refine ⟨hf0.add hg0, ?_, f' + g', hf'.add hg', hwf.add hwg⟩
  have hfg : (fun x : ℝ ↦ x • (f + g) x) = (fun x : ℝ ↦ x • f x) + fun x : ℝ ↦ x • g x := by
    ext x
    simp [smul_add]
  rw [hfg]
  exact hfx.add hgx

/-- Closure of $H^{1,1}(\mathbb{R})$ under negation. -/
theorem MemWeightedH11.neg {f : ℝ → F} (hf : MemWeightedH11 f) : MemWeightedH11 (-f) := by
  rcases hf with ⟨hf0, hfx, f', hf', hwf⟩
  refine ⟨hf0.neg, ?_, -f', hf'.neg, hwf.neg⟩
  have hneg : (fun x : ℝ ↦ x • (-f) x) = -fun x : ℝ ↦ x • f x := by
    ext x
    simp
  rw [hneg]
  exact hfx.neg

/-- Closure of $H^{1,1}(\mathbb{R})$ under real scalar multiplication. -/
theorem MemWeightedH11.smul (c : ℝ) {f : ℝ → F} (hf : MemWeightedH11 f) :
    MemWeightedH11 (c • f) := by
  rcases hf with ⟨hf0, hfx, f', hf', hwf⟩
  refine ⟨hf0.const_smul c, ?_, c • f', hf'.const_smul c, hwf.const_smul c⟩
  have hsmul : (fun x : ℝ ↦ x • (c • f) x) = c • fun x : ℝ ↦ x • f x := by
    ext x
    simp [smul_comm x c (f x)]
  rw [hsmul]
  exact hfx.const_smul c

variable (F) in
/-- The weighted Sobolev space $H^{1,1}(\mathbb{R})$ as an $\mathbb{R}$-submodule of
functions $\mathbb{R} \to F$. -/
def weightedH11Submodule [CompleteSpace F] : Submodule ℝ (ℝ → F) where
  carrier := {f | MemWeightedH11 f}
  zero_mem' := memWeightedH11_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_weightedH11Submodule_iff [CompleteSpace F] (f : ℝ → F) :
    f ∈ weightedH11Submodule F ↔ MemWeightedH11 f := by
  rfl

/-- Continuous embedding $H^{1,1}(\mathbb{R}) \subseteq L^1(\mathbb{R})$: every element of
`MemWeightedH11` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_of_memWeightedH11 {f : ℝ → F} (hf : MemWeightedH11 f) :
    Integrable f volume := by
  have hf2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := by
    simpa using hf.1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hxf2 : Integrable (fun x : ℝ ↦ ‖x • f x‖ ^ 2) volume := by
    simpa using hf.2.1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hinv : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hmaj : Integrable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ((1 + x ^ 2)⁻¹ + ‖f x‖ ^ 2 + ‖x • f x‖ ^ 2)) volume :=
    ((hinv.add hf2).add hxf2).const_mul (1 / 2 : ℝ)
  refine hmaj.mono' hf.1.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : 0 ≤ (1 - (1 + x ^ 2) * ‖f x‖) ^ 2 := sq_nonneg _
  have hprod : ‖x • f x‖ ^ 2 = x ^ 2 * ‖f x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hprod]
  have hdiv : 2 * ‖f x‖ ≤ (1 + x ^ 2)⁻¹ + (1 + x ^ 2) * ‖f x‖ ^ 2 := by
    rw [← sub_nonneg]
    have hmul :
        0 ≤ (1 + x ^ 2) * ((1 + x ^ 2)⁻¹ + (1 + x ^ 2) * ‖f x‖ ^ 2 - 2 * ‖f x‖) := by
      have h1 : (1 + x ^ 2) * (1 + x ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      calc
        0 ≤ 1 + (1 + x ^ 2) ^ 2 * ‖f x‖ ^ 2 - 2 * (1 + x ^ 2) * ‖f x‖ := by linarith
        _ = (1 + x ^ 2) * ((1 + x ^ 2)⁻¹ + (1 + x ^ 2) * ‖f x‖ ^ 2 - 2 * ‖f x‖) := by
            linear_combination -h1
    exact nonneg_of_mul_nonneg_right hmul hpos
  linarith

/-- No function bounded below in norm on $\mathbb{R}$ by a strictly positive constant can belong
to $H^{1,1}(\mathbb{R})$. -/
theorem not_memWeightedH11_of_const_le_norm {f : ℝ → F} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : ℝ, c ≤ ‖f x‖) : ¬ MemWeightedH11 f := by
  intro hf
  have hint : Integrable f volume := integrable_of_memWeightedH11 hf
  have hconst : Integrable (fun _ : ℝ ↦ c) volume :=
    hint.norm.mono' aemeasurable_const.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos hc]
        exact hbound x)
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure hc.ne').mp hconst
  have htop : (volume : Measure ℝ) univ < ⊤ := hfin.measure_univ_lt_top
  simp at htop

/-- Every $C^1$ function with compact support belongs to $H^{1,1}(\mathbb{R})$. -/
theorem memWeightedH11_of_contDiff_hasCompactSupport [CompleteSpace F] {f : ℝ → F}
    (hf_diff : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f) :
    MemWeightedH11 f := by
  have hf_cont : Continuous f := hf_diff.continuous
  have hf_lp : MemLp f 2 volume := hf_cont.memLp_of_hasCompactSupport hf_supp
  have hxf_cont : Continuous (fun x : ℝ ↦ x • f x) := continuous_id.smul hf_cont
  have hxf_supp : HasCompactSupport (fun x : ℝ ↦ x • f x) := hf_supp.smul_left
  have hxf_lp : MemLp (fun x : ℝ ↦ x • f x) 2 volume :=
    hxf_cont.memLp_of_hasCompactSupport hxf_supp
  have hderiv_cont : Continuous (deriv f) := hf_diff.continuous_deriv le_rfl
  have hderiv_supp : HasCompactSupport (deriv f) := hf_supp.deriv
  have hderiv_lp : MemLp (deriv f) 2 volume :=
    hderiv_cont.memLp_of_hasCompactSupport hderiv_supp
  refine ⟨hf_lp, hxf_lp, deriv f, hderiv_lp, ?_⟩
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hf_cont.locallyIntegrable.locallyIntegrableOn _)
    (hderiv_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
  have hd : HasDerivAt f (deriv f x) x := (hf_diff.differentiable one_ne_zero x).hasDerivAt
  rw [hasDerivAt_iff_hasFDerivAt] at hd
  simpa using hd.hasLineDerivAt (1 : ℝ)

end WeightedSobolev

/-! ### Compactly supported polynomial cutoff helpers and initial-value non-vacuity -/

/-- Left-tail integral $\int_{-\infty}^x g(x')\,dx'$ appearing in (1.5) and (2.5)
(`HDE.tex:95`, `HDE.tex:195`). -/
noncomputable def leftTailIntegral (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in Iic x, g x'

/-- Right-tail integral $\int_{+\infty}^x g(x')\,dx' = -\int_x^{+\infty} g(x')\,dx'$ appearing
in (1.5) and (2.5) (`HDE.tex:95`, `HDE.tex:195`). -/
noncomputable def rightTailIntegral (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in Ici x, g x'

theorem leftTailIntegral_def (g : ℝ → ℝ) (x : ℝ) :
    leftTailIntegral g x = ∫ x' in Iic x, g x' := by
  rfl

theorem rightTailIntegral_def (g : ℝ → ℝ) (x : ℝ) :
    rightTailIntegral g x = -∫ x' in Ici x, g x' := by
  rfl

/-- Cutoff of a profile `p` to $[-1, 1]$, zero outside $[-1, 1]$. -/
noncomputable def unitIntervalCutoff (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Icc (-1 : ℝ) 1 then p x else 0

@[simp]
theorem unitIntervalCutoff_of_mem {p : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    unitIntervalCutoff p x = p x := by
  simp [unitIntervalCutoff, hx]

@[simp]
theorem unitIntervalCutoff_of_not_mem {p : ℝ → ℝ} {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    unitIntervalCutoff p x = 0 := by
  simp [unitIntervalCutoff, hx]

/-- Every `unitIntervalCutoff p` has compact support contained in $[-1, 1]$. -/
theorem hasCompactSupport_unitIntervalCutoff (p : ℝ → ℝ) :
    HasCompactSupport (unitIntervalCutoff p) := by
  refine HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc fun x hx ↦ ?_
  exact unitIntervalCutoff_of_not_mem hx

/-- Continuity of `unitIntervalCutoff p` when `p` vanishes at $\pm 1$. -/
theorem continuous_unitIntervalCutoff {p : ℝ → ℝ} (hp : Continuous p)
    (hm : p (-1) = 0) (h1 : p 1 = 0) : Continuous (unitIntervalCutoff p) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxlt : x < -1
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
    exact Filter.eventuallyEq_of_mem (Iio_mem_nhds hxlt) fun y hy ↦
      (unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hy h.1).symm
  · by_cases hxgt : 1 < x
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
      exact Filter.eventuallyEq_of_mem (Ioi_mem_nhds hxgt) fun y hy ↦
        (unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hy h.2).symm
    · push Not at hxlt hxgt
      by_cases hx1 : x = -1
      · subst hx1
        have hval : unitIntervalCutoff p (-1) = 0 := by simp [unitIntervalCutoff, hm]
        rw [ContinuousAt, hval, Metric.tendsto_nhds]
        intro ε hε
        have hp_at : Filter.Tendsto p (nhds (-1)) (nhds 0) := hm ▸ hp.continuousAt.tendsto
        refine Filter.mem_of_superset (Metric.tendsto_nhds.mp hp_at ε hε) fun y hy ↦ ?_
        change dist (unitIntervalCutoff p y) 0 < ε
        by_cases hyIcc : y ∈ Icc (-1 : ℝ) 1
        · rwa [unitIntervalCutoff_of_mem hyIcc]
        · rw [unitIntervalCutoff_of_not_mem hyIcc, dist_self]
          exact hε
      · by_cases hx2 : x = 1
        · subst hx2
          have hval : unitIntervalCutoff p 1 = 0 := by simp [unitIntervalCutoff, h1]
          rw [ContinuousAt, hval, Metric.tendsto_nhds]
          intro ε hε
          have hp_at : Filter.Tendsto p (nhds 1) (nhds 0) := h1 ▸ hp.continuousAt.tendsto
          refine Filter.mem_of_superset (Metric.tendsto_nhds.mp hp_at ε hε) fun y hy ↦ ?_
          change dist (unitIntervalCutoff p y) 0 < ε
          by_cases hyIcc : y ∈ Icc (-1 : ℝ) 1
          · rwa [unitIntervalCutoff_of_mem hyIcc]
          · rw [unitIntervalCutoff_of_not_mem hyIcc, dist_self]
            exact hε
        · have hxIoo : x ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hxlt (Ne.symm hx1), lt_of_le_of_ne hxgt hx2⟩
          refine hp.continuousAt.congr ?_
          exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun y hy ↦
            (unitIntervalCutoff_of_mem (Ioo_subset_Icc_self hy)).symm

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hL : HasDerivWithinAt f f' (Iic a) a) (hR : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a :=
  hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hL.union hR)

/-- Differentiability of `unitIntervalCutoff p` when both `p` and `p'` vanish at $\pm 1$. -/
theorem hasDerivAt_unitIntervalCutoff {p p' : ℝ → ℝ}
    (hp : ∀ x : ℝ, HasDerivAt p (p' x) x)
    (hm : p (-1) = 0) (h1 : p 1 = 0) (hm' : p' (-1) = 0) (h1' : p' 1 = 0) (x : ℝ) :
    HasDerivAt (unitIntervalCutoff p) (unitIntervalCutoff p' x) x := by
  by_cases hxlt : x < -1
  · have hx' : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ not_le_of_gt hxlt h.1
    rw [unitIntervalCutoff_of_not_mem hx']
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (Iio_mem_nhds hxlt) fun y hy ↦
      unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hy h.1
  · by_cases hxgt : 1 < x
    · have hx' : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ not_le_of_gt hxgt h.2
      rw [unitIntervalCutoff_of_not_mem hx']
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_of_mem (Ioi_mem_nhds hxgt) fun y hy ↦
        unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hy h.2
    · push Not at hxlt hxgt
      by_cases hx1 : x = -1
      · subst hx1
        have h0 : unitIntervalCutoff p' (-1) = 0 := by simp [unitIntervalCutoff, hm']
        have hp0 : unitIntervalCutoff p (-1) = 0 := by simp [unitIntervalCutoff, hm]
        rw [h0]
        have hL : HasDerivWithinAt (unitIntervalCutoff p) 0 (Iic (-1)) (-1) := by
          refine (hasDerivWithinAt_const (-1 : ℝ) (Iic (-1)) (0 : ℝ)).congr (fun y hy ↦ ?_) hp0
          rcases eq_or_lt_of_le hy with rfl | hylt
          · exact hp0
          · exact unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hylt h.1
        have hR : HasDerivWithinAt (unitIntervalCutoff p) 0 (Ici (-1)) (-1) := by
          have hd : HasDerivWithinAt p 0 (Ici (-1)) (-1) := by
            simpa [hm'] using (hp (-1)).hasDerivWithinAt
          refine hd.congr_of_eventuallyEq ?_ (hp0.trans hm.symm)
          exact Filter.eventuallyEq_of_mem
            (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
              self_mem_nhdsWithin)
            fun y hy ↦ unitIntervalCutoff_of_mem ⟨hy.2, le_of_lt hy.1⟩
        exact hasDerivAt_of_Iic_Ici hL hR
      · by_cases hx2 : x = 1
        · subst hx2
          have h0 : unitIntervalCutoff p' 1 = 0 := by simp [unitIntervalCutoff, h1']
          have hp0 : unitIntervalCutoff p 1 = 0 := by simp [unitIntervalCutoff, h1]
          rw [h0]
          have hL : HasDerivWithinAt (unitIntervalCutoff p) 0 (Iic 1) 1 := by
            have hd : HasDerivWithinAt p 0 (Iic 1) 1 := by
              simpa [h1'] using (hp 1).hasDerivWithinAt
            refine hd.congr_of_eventuallyEq ?_ (hp0.trans h1.symm)
            exact Filter.eventuallyEq_of_mem
              (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
                self_mem_nhdsWithin)
              fun y hy ↦ unitIntervalCutoff_of_mem ⟨le_of_lt hy.1, hy.2⟩
          have hR : HasDerivWithinAt (unitIntervalCutoff p) 0 (Ici 1) 1 := by
            refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun y hy ↦ ?_) hp0
            rcases eq_or_lt_of_le hy with rfl | hylt
            · exact hp0
            · exact unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hylt h.2
          exact hasDerivAt_of_Iic_Ici hL hR
        · have hxIoo : x ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hxlt (Ne.symm hx1), lt_of_le_of_ne hxgt hx2⟩
          rw [unitIntervalCutoff_of_mem (Ioo_subset_Icc_self hxIoo)]
          refine (hp x).congr_of_eventuallyEq ?_
          exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun y hy ↦
            unitIntervalCutoff_of_mem (Ioo_subset_Icc_self hy)

/-- Explicit compactly supported initial potential
$q_0(x) = \frac{1}{100}(1 - x^2)^3 (9 x^2 - 1) \mathbf{1}_{[-1, 1]}(x)$ witnessing joint
satisfiability of all Section 1 standing hypotheses (`HDE.tex:80–96`). -/
noncomputable def initialPotentialExample (x : ℝ) : ℝ :=
  unitIntervalCutoff (fun y ↦ (1 / 100 : ℝ) * (1 - y ^ 2) ^ 3 * (9 * y ^ 2 - 1)) x

private lemma integral_univ_unitIntervalCutoff_deriv {P p : ℝ → ℝ}
    (hP : ∀ x : ℝ, HasDerivAt P (p x) x) (hm : P (-1) = 0) (h1 : P 1 = 0)
    (hm' : p (-1) = 0) (h1' : p 1 = 0) (hp_cont : Continuous p) :
    ∫ x : ℝ, unitIntervalCutoff p x = 0 := by
  have hF_deriv : ∀ x : ℝ, HasDerivAt (unitIntervalCutoff P) (unitIntervalCutoff p x) x :=
    hasDerivAt_unitIntervalCutoff hP hm h1 hm' h1'
  have hf_cont : Continuous (unitIntervalCutoff p) :=
    continuous_unitIntervalCutoff hp_cont hm' h1'
  have heq : ∫ x : ℝ, unitIntervalCutoff p x = ∫ x in (-1 : ℝ)..1, unitIntervalCutoff p x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    exact unitIntervalCutoff_of_not_mem hx
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
    (hf_cont.intervalIntegrable _ _)]
  simp [unitIntervalCutoff, hm, h1]

private lemma leftTailIntegral_unitIntervalCutoff_deriv {P p : ℝ → ℝ}
    (hP : ∀ x : ℝ, HasDerivAt P (p x) x) (hm : P (-1) = 0) (h1 : P 1 = 0)
    (hm' : p (-1) = 0) (h1' : p 1 = 0) (hp_cont : Continuous p) (x : ℝ) :
    leftTailIntegral (unitIntervalCutoff p) x = unitIntervalCutoff P x := by
  rw [leftTailIntegral_def]
  have hF_deriv : ∀ y : ℝ, HasDerivAt (unitIntervalCutoff P) (unitIntervalCutoff p y) y :=
    hasDerivAt_unitIntervalCutoff hP hm h1 hm' h1'
  have hf_cont : Continuous (unitIntervalCutoff p) :=
    continuous_unitIntervalCutoff hp_cont hm' h1'
  by_cases hx : x ≤ -1
  · have hzero : ∀ y ∈ Iic x, unitIntervalCutoff p y = 0 := by
      intro y hy
      rcases eq_or_lt_of_le (hy.trans hx) with rfl | hylt
      · simp [unitIntervalCutoff, hm']
      · exact unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hylt h.1
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    rcases eq_or_lt_of_le hx with rfl | hxlt
    · simp [unitIntervalCutoff, hm]
    · symm
      exact unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hxlt h.1
  · push Not at hx
    have hsplit : ∫ y in Iic x, unitIntervalCutoff p y =
        ∫ y in (-1 : ℝ)..x, unitIntervalCutoff p y := by
      rw [intervalIntegral.integral_of_le hx.le]
      have hunion : Iic x = Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) x := (Iic_union_Ioc_eq_Iic hx.le).symm
      have hdisj : Disjoint (Iic (-1 : ℝ)) (Ioc (-1 : ℝ) x) :=
        disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge hy1 hy2.1
      have hint : Integrable (unitIntervalCutoff p) volume :=
        hf_cont.integrable_of_hasCompactSupport (hasCompactSupport_unitIntervalCutoff p)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
      have hleft : ∫ y in Iic (-1 : ℝ), unitIntervalCutoff p y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rcases eq_or_lt_of_le hy with rfl | hylt
        · simp [unitIntervalCutoff, hm']
        · exact unitIntervalCutoff_of_not_mem fun h ↦ not_le_of_gt hylt h.1
      simp [hleft]
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF_deriv y)
      (hf_cont.intervalIntegrable _ _)]
    simp [unitIntervalCutoff, hm]

/-- Standing Section 1 initial-potential conditions (`HDE.tex:80–96`, (1.2)–(1.5)):
$q_0 \in H^{1,1}(\mathbb{R})$, $q_0(x) \ge -1$ everywhere on $\mathbb{R}$, and vanishing zeroth
and tail-antiderivative integrals. -/
def IsStandingInitialPotential (q₀ : ℝ → ℝ) : Prop :=
  MemWeightedH11 q₀ ∧
    (∀ x : ℝ, -1 ≤ q₀ x) ∧
    (∫ x : ℝ, q₀ x) = 0 ∧
    (∫ x : ℝ, leftTailIntegral q₀ x) = 0 ∧
    (∫ x : ℝ, rightTailIntegral q₀ x) = 0

theorem isStandingInitialPotential_def (q₀ : ℝ → ℝ) :
    IsStandingInitialPotential q₀ ↔
      MemWeightedH11 q₀ ∧
        (∀ x : ℝ, -1 ≤ q₀ x) ∧
        (∫ x : ℝ, q₀ x) = 0 ∧
        (∫ x : ℝ, leftTailIntegral q₀ x) = 0 ∧
        (∫ x : ℝ, rightTailIntegral q₀ x) = 0 := by
  rfl

/-- Public non-vacuity witness for the standing Section 1 initial-data hypotheses
(`HDE.tex:80–96`): `initialPotentialExample` is non-zero, satisfies `IsStandingInitialPotential`,
and satisfies $1 + q_0(x) \ge 1/2 > 0$ everywhere on $\mathbb{R}$. -/
theorem nonvacuity_standing_initial_conditions :
    initialPotentialExample ≠ 0 ∧
      IsStandingInitialPotential initialPotentialExample ∧
      (∀ x : ℝ, (1 / 2 : ℝ) ≤ 1 + initialPotentialExample x) := by
  let P₀ : ℝ → ℝ := fun y ↦ (1 / 1000 : ℝ) * (1 - y ^ 2) ^ 5
  let P₁ : ℝ → ℝ := fun y ↦ -(1 / 100 : ℝ) * y * (1 - y ^ 2) ^ 4
  let P₂ : ℝ → ℝ := fun y ↦ (1 / 100 : ℝ) * (1 - y ^ 2) ^ 3 * (9 * y ^ 2 - 1)
  let P₃ : ℝ → ℝ := fun y ↦ (6 / 25 : ℝ) * y * (1 - y ^ 2) ^ 2 * (1 - 3 * y ^ 2)
  have hsq : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := fun y ↦ by
    exact (hasDerivAt_pow 2 y).congr_deriv (by ring)
  have h1my2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-(2 * y)) y := fun y ↦ by
    simpa using (hsq y).const_sub (1 : ℝ)
  have hP₀ : ∀ y : ℝ, HasDerivAt P₀ (P₁ y) y := fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 1000 : ℝ) * (1 - z ^ 2) ^ 5)
        ((1 / 1000 : ℝ) * (↑5 * (1 - y ^ 2) ^ (5 - 1) * -(2 * y))) y :=
      ((h1my2 y).pow 5).const_mul (1 / 1000 : ℝ)
    exact hd.congr_deriv (by simp only [P₁]; ring)
  have hP₁ : ∀ y : ℝ, HasDerivAt P₁ (P₂ y) y := fun y ↦ by
    have hp4 : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) ^ 4)
        (↑4 * (1 - y ^ 2) ^ (4 - 1) * -(2 * y)) y := (h1my2 y).pow 4
    have hd : HasDerivAt (fun z : ℝ ↦ (-(1 / 100 : ℝ) * z) * (1 - z ^ 2) ^ 4)
        ((-(1 / 100 : ℝ) * 1) * (1 - y ^ 2) ^ 4 +
          (-(1 / 100 : ℝ) * y) * (↑4 * (1 - y ^ 2) ^ (4 - 1) * -(2 * y))) y :=
      ((hasDerivAt_id' y).const_mul (-(1 / 100 : ℝ))).mul hp4
    exact hd.congr_deriv (by simp only [P₂]; ring)
  have hP₂ : ∀ y : ℝ, HasDerivAt P₂ (P₃ y) y := fun y ↦ by
    have h9 : HasDerivAt (fun z : ℝ ↦ 9 * z ^ 2 - 1) (9 * (2 * y)) y :=
      ((hsq y).const_mul 9).sub_const (1 : ℝ)
    have hp3 : HasDerivAt (fun z : ℝ ↦ (1 / 100 : ℝ) * (1 - z ^ 2) ^ 3)
        ((1 / 100 : ℝ) * (↑3 * (1 - y ^ 2) ^ (3 - 1) * -(2 * y))) y :=
      ((h1my2 y).pow 3).const_mul (1 / 100 : ℝ)
    have hd : HasDerivAt (fun z : ℝ ↦ ((1 / 100 : ℝ) * (1 - z ^ 2) ^ 3) * (9 * z ^ 2 - 1))
        (((1 / 100 : ℝ) * (↑3 * (1 - y ^ 2) ^ (3 - 1) * -(2 * y))) * (9 * y ^ 2 - 1) +
          ((1 / 100 : ℝ) * (1 - y ^ 2) ^ 3) * (9 * (2 * y))) y :=
      hp3.mul h9
    exact hd.congr_deriv (by simp only [P₃]; ring)
  have hne : initialPotentialExample ≠ 0 := by
    intro hzero
    have h0 : initialPotentialExample 0 = 0 := congrFun hzero 0
    norm_num [initialPotentialExample, unitIntervalCutoff] at h0
  have hderiv : ∀ x : ℝ, HasDerivAt initialPotentialExample (unitIntervalCutoff P₃ x) x :=
    hasDerivAt_unitIntervalCutoff hP₂ (by norm_num [P₂]) (by norm_num [P₂])
      (by norm_num [P₃]) (by norm_num [P₃])
  have hcont₃ : Continuous (unitIntervalCutoff P₃) :=
    continuous_unitIntervalCutoff (by fun_prop) (by norm_num [P₃]) (by norm_num [P₃])
  have hcd1 : ContDiff ℝ 1 initialPotentialExample :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, by
      have heq : deriv initialPotentialExample = unitIntervalCutoff P₃ :=
        funext fun x ↦ (hderiv x).deriv
      rwa [heq]⟩
  have hH11 : MemWeightedH11 initialPotentialExample :=
    memWeightedH11_of_contDiff_hasCompactSupport hcd1 (hasCompactSupport_unitIntervalCutoff P₂)
  have hhalf : ∀ x : ℝ, (1 / 2 : ℝ) ≤ 1 + initialPotentialExample x := by
    intro x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · simp only [initialPotentialExample, unitIntervalCutoff_of_mem hx]
      have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
      have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have h1mx2_nonneg : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hx2_le
      have h1mx2_le : (1 - x ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h1mx2_nonneg (by linarith)
      have hcub_nonneg : 0 ≤ (1 - x ^ 2) ^ 3 := pow_nonneg h1mx2_nonneg 3
      have hlow : -1 ≤ (1 - x ^ 2) ^ 3 * (9 * x ^ 2 - 1) := by
        by_cases h9 : 0 ≤ 9 * x ^ 2 - 1
        · have hprod_nonneg : 0 ≤ (1 - x ^ 2) ^ 3 * (9 * x ^ 2 - 1) :=
            mul_nonneg hcub_nonneg h9
          linarith
        · push Not at h9
          have hmul : (1 - (1 - x ^ 2) ^ 3) * (-(9 * x ^ 2 - 1)) ≥ 0 :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
      linarith
    · simp only [initialPotentialExample, unitIntervalCutoff_of_not_mem hx]
      norm_num
  have hge_neg_one : ∀ x : ℝ, -1 ≤ initialPotentialExample x := fun x ↦ by linarith [hhalf x]
  have hint_zero : (∫ x : ℝ, initialPotentialExample x) = 0 :=
    integral_univ_unitIntervalCutoff_deriv hP₁ (by norm_num [P₁]) (by norm_num [P₁])
      (by norm_num [P₂]) (by norm_num [P₂]) (by fun_prop)
  have hleft_eq : leftTailIntegral initialPotentialExample = unitIntervalCutoff P₁ :=
    funext (leftTailIntegral_unitIntervalCutoff_deriv hP₁ (by norm_num [P₁]) (by norm_num [P₁])
      (by norm_num [P₂]) (by norm_num [P₂]) (by fun_prop))
  have hleft_zero : (∫ x : ℝ, leftTailIntegral initialPotentialExample x) = 0 := by
    rw [hleft_eq]
    exact integral_univ_unitIntervalCutoff_deriv hP₀ (by norm_num [P₀]) (by norm_num [P₀])
      (by norm_num [P₁]) (by norm_num [P₁]) (by fun_prop)
  have hright_eq :
      rightTailIntegral initialPotentialExample = leftTailIntegral initialPotentialExample := by
    ext x
    rw [rightTailIntegral_def, leftTailIntegral_def]
    have hint_q : Integrable initialPotentialExample volume := integrable_of_memWeightedH11 hH11
    have hsplit : (∫ y : ℝ, initialPotentialExample y) =
        (∫ y in Iic x, initialPotentialExample y) + ∫ y in Ici x, initialPotentialExample y := by
      have hunion : (univ : Set ℝ) = Iic x ∪ Ioi x := Iic_union_Ioi.symm
      have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
      rw [← setIntegral_univ, hunion,
        setIntegral_union hdisj measurableSet_Ioi hint_q.integrableOn hint_q.integrableOn,
        integral_Ici_eq_integral_Ioi]
    linarith [hint_zero, hsplit]
  have hright_zero : (∫ x : ℝ, rightTailIntegral initialPotentialExample x) = 0 := by
    rw [hright_eq]
    exact hleft_zero
  exact ⟨hne, ⟨hH11, hge_neg_one, hint_zero, hleft_zero, hright_zero⟩, hhalf⟩

/-! ### Harry Dym PDEs, transformed equation, conservation laws, and space-time cone -/

/-- Pointwise residual of the Harry Dym equation (1.1) (`HDE.tex:76`):
$q_t - 2 \left(\frac{1}{\sqrt{1 + q}}\right)_{xxx}$. -/
noncomputable def harryDymResidual (q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ q x τ) t - 2 * iteratedDeriv 3 (fun ξ ↦ (Real.sqrt (1 + q ξ t))⁻¹) x

/-- Amplitude transformation $u(x, t) = \sqrt{1 + q(x, t)}$ from Section 1 (`HDE.tex:88, 92`). -/
noncomputable def transformedAmplitude (q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.sqrt (1 + q x t)

/-- Pointwise residual of the transformed Harry Dym equation (1.4) (`HDE.tex:90`):
$(u^2)_t - 2 \left(\frac{1}{u}\right)_{xxx}$. -/
noncomputable def transformedHarryDymResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ (u x τ) ^ 2) t - 2 * iteratedDeriv 3 (fun ξ ↦ (u ξ t)⁻¹) x

theorem transformedAmplitude_apply (q : ℝ → ℝ → ℝ) (x t : ℝ) :
    transformedAmplitude q x t = Real.sqrt (1 + q x t) := by
  rfl

/-- Equivalence of the original Harry Dym residual (1.1) and the transformed residual (1.4) under
the standing positivity condition $1 + q(x, \tau) \ge 0$ near $t$ (`HDE.tex:88–92`). -/
theorem transformedHarryDymResidual_transformedAmplitude {q : ℝ → ℝ → ℝ} {x t : ℝ}
    (hq : ∀ᶠ τ in nhds t, 0 ≤ 1 + q x τ)
    (hd : DifferentiableAt ℝ (fun τ ↦ q x τ) t) :
    transformedHarryDymResidual (transformedAmplitude q) x t = harryDymResidual q x t := by
  unfold transformedHarryDymResidual harryDymResidual transformedAmplitude
  have hsq : (fun τ ↦ (Real.sqrt (1 + q x τ)) ^ 2) =ᶠ[nhds t] fun τ ↦ 1 + q x τ :=
    hq.mono fun τ hτ ↦ Real.sq_sqrt hτ
  have hderiv : deriv (fun τ ↦ (Real.sqrt (1 + q x τ)) ^ 2) t = deriv (fun τ ↦ q x τ) t := by
    rw [hsq.deriv_eq]
    exact ((hasDerivAt_const t (1 : ℝ)).add hd.hasDerivAt).deriv.trans (zero_add _)
  rw [hderiv]

/-- Conservation-law flux $-\frac{1}{2}((1/u)_x)^2 + \frac{1}{u}(1/u)_{xx}$ from Section 2
(`HDE.tex:245`). -/
noncomputable def amplitudeConservationFlux (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (deriv (fun ξ ↦ (w ξ)⁻¹) x) ^ 2 +
    (w x)⁻¹ * iteratedDeriv 2 (fun ξ ↦ (w ξ)⁻¹) x

/-- Differential identity relating the Section 2 conservation flux to $(1/u)_{xxx}$:
$\partial_x \left(-\frac{1}{2}((1/u)_x)^2 + \frac{1}{u}(1/u)_{xx}\right) = \frac{1}{u}(1/u)_{xxx}$
(`HDE.tex:245`). -/
theorem hasDerivAt_amplitudeConservationFlux {v v₁ v₂ v₃ : ℝ → ℝ} {x : ℝ}
    (hv₁ : HasDerivAt v (v₁ x) x)
    (hv₂ : HasDerivAt v₁ (v₂ x) x)
    (hv₃ : HasDerivAt v₂ (v₃ x) x) :
    HasDerivAt (fun ξ ↦ -(1 / 2 : ℝ) * (v₁ ξ) ^ 2 + v ξ * v₂ ξ) (v x * v₃ x) x := by
  have hterm1 : HasDerivAt (fun ξ ↦ -(1 / 2 : ℝ) * (v₁ ξ) ^ 2) (-(v₁ x * v₂ x)) x := by
    convert (hv₂.pow 2).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hterm2 : HasDerivAt (fun ξ ↦ v ξ * v₂ ξ) (v₁ x * v₂ x + v x * v₃ x) x :=
    hv₁.mul hv₃
  convert hterm1.add hterm2 using 1
  ring

/-- Pointwise conservation-law factorization (`HDE.tex:90, 245`):
$(u^2)_t - 2(1/u)_{xxx} = 2 u \left[u_t - \partial_x\left(-\frac{1}{2}((1/u)_x)^2 +
\frac{1}{u}(1/u)_{xx}\right)\right]$. -/
theorem transformedHarryDymResidual_eq_conservation {u : ℝ → ℝ → ℝ} {v₁ v₂ v₃ : ℝ → ℝ}
    {x t ut : ℝ} (hu_ne : u x t ≠ 0)
    (hut : HasDerivAt (fun τ ↦ u x τ) ut t)
    (hv₁ : ∀ ξ : ℝ, HasDerivAt (fun s ↦ (u s t)⁻¹) (v₁ ξ) ξ)
    (hv₂ : ∀ ξ : ℝ, HasDerivAt v₁ (v₂ ξ) ξ)
    (hv₃ : HasDerivAt v₂ (v₃ x) x) :
    deriv (fun τ ↦ (u x τ) ^ 2) t - 2 * v₃ x =
      2 * u x t *
        (ut - deriv (fun ξ ↦ -(1 / 2 : ℝ) * (v₁ ξ) ^ 2 + (u ξ t)⁻¹ * v₂ ξ) x) := by
  have hu2 : deriv (fun τ ↦ (u x τ) ^ 2) t = 2 * u x t * ut := by
    convert (hut.pow 2).deriv using 1
    ring
  have hflux : deriv (fun ξ ↦ -(1 / 2 : ℝ) * (v₁ ξ) ^ 2 + (u ξ t)⁻¹ * v₂ ξ) x =
      (u x t)⁻¹ * v₃ x :=
    (hasDerivAt_amplitudeConservationFlux (hv₁ x) (hv₂ x) hv₃).deriv
  rw [hu2, hflux]
  have hinv : u x t * (u x t)⁻¹ = 1 := mul_inv_cancel₀ hu_ne
  linear_combination 2 * v₃ x * hinv

/-- Total spatial integral of a conservation-law divergence $\partial_x J(x)$ vanishes whenever
$J(x) \to 0$ as $x \to \pm\infty$ (`HDE.tex:99, 338`). -/
theorem integral_spatial_deriv_eq_zero {J J' : ℝ → ℝ}
    (hJ : ∀ x : ℝ, HasDerivAt J (J' x) x) (hJ'_int : Integrable J' volume)
    (h_neg : Filter.Tendsto J Filter.atBot (nhds 0))
    (h_pos : Filter.Tendsto J Filter.atTop (nhds 0)) :
    (∫ x : ℝ, J' x) = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto hJ hJ'_int h_neg h_pos

/-- Space-time cone
$C(y_1, y_2, v_1, v_2) = \{(y, t) \in \mathbb{R}^2 \mid y = y_0 + v t,\; y_0 \in [y_1, y_2],\;
v \in [v_1, v_2]\}$ from (0.1) (`HDE.tex:50`) and (7.10) (`HDE.tex:1218`). -/
def spaceTimeCone (y₁ y₂ v₁ v₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ y₀ ∈ Icc y₁ y₂, ∃ v ∈ Icc v₁ v₂, p.1 = y₀ + v * p.2}

theorem mem_spaceTimeCone_iff (y₁ y₂ v₁ v₂ : ℝ) (p : ℝ × ℝ) :
    p ∈ spaceTimeCone y₁ y₂ v₁ v₂ ↔
      ∃ y₀ ∈ Icc y₁ y₂, ∃ v ∈ Icc v₁ v₂, p.1 = y₀ + v * p.2 := by
  rfl

/-- Every space-time cone with $y_1 \le y_2$ and $v_1 \le v_2$ is non-empty for every time $t$. -/
theorem mem_spaceTimeCone_left_endpoint {y₁ y₂ v₁ v₂ : ℝ} (hy : y₁ ≤ y₂) (hv : v₁ ≤ v₂)
    (t : ℝ) : (y₁ + v₁ * t, t) ∈ spaceTimeCone y₁ y₂ v₁ v₂ :=
  ⟨y₁, ⟨le_rfl, hy⟩, v₁, ⟨le_rfl, hv⟩, rfl⟩

end Papers.arxiv_2103_10053
