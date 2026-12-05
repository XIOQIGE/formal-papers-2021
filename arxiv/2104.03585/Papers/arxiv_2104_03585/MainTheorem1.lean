module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03585.Trees
public import Papers.arxiv_2104_03585.HardyExtremal
public import Papers.arxiv_2104_03585.Rearrangement
public import Papers.arxiv_2104_03585.Symmetrization

import Mathlib.MeasureTheory.Function.EssSup

/-!
# Admissible Classes and Sharp Global $L^1$ Estimate (`Theorem \ref{T1}`)

This module formalizes the admissible function classes $\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$
and $\mathcal{C}_{X,\mathcal{T}}(M_1, f)$ and proves `Theorem \ref{T1}` of Nikolidakis–Tolias
(`arXiv:2104.03585v2`, Section 1 lines 159–167, Section 2 lines 283–294, Section 3 lines 474–491):
for every measurable tree $\mathcal{T}$ on an atomless probability space $(X, \mathcal{A}, \mu)$
and all real numbers $M_1 > f > M_2 \ge 0$,
$$\sup\left\{\int_X \mathcal{M}_{\mathcal{T}}\phi\,d\mu :
  \phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)\right\}
  = f + (f - M_2)\log\!\left(\frac{M_1 - M_2}{f - M_2}\right).$$

## Main declarations

* `Papers.arxiv_2104_03585.AdmissibleClassWithEssInf`: the class
  $\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$ of nonnegative measurable functions with prescribed
  $L^\infty$ norm $M_1$, $L^1$ integral $f$, and essential infimum $M_2$.
* `Papers.arxiv_2104_03585.AdmissibleClass`: the class $\mathcal{C}_{X,\mathcal{T}}(M_1, f)$ of
  nonnegative measurable functions with prescribed $L^\infty$ norm $M_1$ and $L^1$ integral $f$.
* `Papers.arxiv_2104_03585.leftDecreasingRearrangement_one_eq_essInf`:
  $\phi^*(1) = \mathrm{ess\,inf}_X \phi$.
* `Papers.arxiv_2104_03585.leftDecreasingRearrangement_mem_hardyAdmissibleClass`:
  $\phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2) \implies \phi^* \in \mathcal{A}(M_1, f, M_2)$.
* `Papers.arxiv_2104_03585.sSup_integral_dyadicTreeMaximal_withEssInf_eq`: sharp evaluation of
  $\sup_{\phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)}
  \int_X \mathcal{M}_{\mathcal{T}}\phi\,d\mu$
  for $M_1 > f > M_2 \ge 0$ (`Theorem \ref{T1}`).
* `Papers.arxiv_2104_03585.sSup_integral_dyadicTreeMaximal_withEssInf_eq_of_eq`: the degenerate
  boundary case $M_1 = f = M_2 \ge 0$, where every admissible $\phi$ equals $f$ a.e.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section AdmissibleClasses

/-- The admissible class $\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$ of nonnegative measurable
functions $\phi : X \to [0, \infty)$ with $\|\phi\|_\infty = M_1$, $\int_X \phi\,d\mu = f$, and
$\mathrm{ess\,inf}_X \phi = M_2$ (`arXiv:2104.03585v2`, Section 2, lines 283–288). -/
def AdmissibleClassWithEssInf {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (M₁ f M₂ : ℝ) : Set (X → ℝ) :=
  {ϕ : X → ℝ | Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
    eLpNormEssSup ϕ μ = ENNReal.ofReal M₁ ∧
    ∫ x, ϕ x ∂μ = f ∧
    essInf ϕ μ = M₂}

/-- The admissible class $\mathcal{C}_{X,\mathcal{T}}(M_1, f)$ of nonnegative measurable functions
$\phi : X \to [0, \infty)$ with $\|\phi\|_\infty = M_1$ and $\int_X \phi\,d\mu = f$
(`arXiv:2104.03585v2`, Section 2, lines 290–294). -/
def AdmissibleClass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (M₁ f : ℝ) : Set (X → ℝ) :=
  {ϕ : X → ℝ | Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
    eLpNormEssSup ϕ μ = ENNReal.ofReal M₁ ∧
    ∫ x, ϕ x ∂μ = f}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bddAbove_essInf_set [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hbdd : eLpNormEssSup ϕ μ < ⊤) :
    BddAbove {a : ℝ | μ {x | ϕ x < a} = 0} := by
  refine ⟨(eLpNormEssSup ϕ μ).toReal + 1, fun a ha ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have ha_pos : 0 < a := lt_of_le_of_lt ENNReal.toReal_nonneg (by linarith)
  have hlt_ess : eLpNormEssSup ϕ μ < ENNReal.ofReal a :=
    (ENNReal.lt_ofReal_iff_toReal_lt hbdd.ne).mpr (by linarith)
  have hae_lt : ∀ᵐ x ∂μ, ϕ x < a := by
    refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
    have hlt_e : ‖ϕ x‖ₑ < ENNReal.ofReal a := hx.trans_lt hlt_ess
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hlt_e
    exact (le_abs_self _).trans_lt hlt_e
  have hge_zero : μ {x | a ≤ ϕ x} = 0 := by
    rw [ae_iff] at hae_lt
    simpa only [not_lt] using hae_lt
  have huniv_sub : (univ : Set X) ⊆ {x | ϕ x < a} ∪ {x | a ≤ ϕ x} := fun x _ ↦ lt_or_ge (ϕ x) a
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ ({x | ϕ x < a} ∪ {x | a ≤ ϕ x}) := measure_mono huniv_sub
      _ ≤ μ {x | ϕ x < a} + μ {x | a ≤ ϕ x} := measure_union_le _ _
      _ = 0 := by rw [ha, hge_zero, add_zero]
  exact not_le_of_gt zero_lt_one h1

lemma essInf_nonneg_of_nonneg [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hnonneg : ∀ x, 0 ≤ ϕ x) (hbdd : eLpNormEssSup ϕ μ < ⊤) :
    0 ≤ essInf ϕ μ := by
  rw [essInf_eq_sSup]
  refine le_csSup (bddAbove_essInf_set hbdd) ?_
  have hemp : {x : X | ϕ x < 0} = ∅ := by
    ext x; simp [not_lt.mpr (hnonneg x)]
  simp [hemp]

/-- Value at $t = 1$ in terms of the real-valued `essInf`:
$\phi^*(1) = \mathrm{ess\,inf}_X \phi$. -/
theorem leftDecreasingRearrangement_one_eq_essInf [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) (hnonneg : ∀ x, 0 ≤ ϕ x)
    (hbdd : eLpNormEssSup ϕ μ < ⊤) :
    leftDecreasingRearrangement μ ϕ 1 = essInf ϕ μ := by
  have hrew_abs : ∀ y : ℝ, {x | y < |ϕ x|} = {x | y < ϕ x} := fun y ↦ by
    ext x; simp [abs_of_nonneg (hnonneg x)]
  have hinf_nn : 0 ≤ essInf ϕ μ := essInf_nonneg_of_nonneg hnonneg hbdd
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set y := essInf ϕ μ + ε
    have hy0 : 0 < y := by linarith
    refine leftDecreasingRearrangement_le_of_measure_lt hy0 ?_
    rw [ENNReal.ofReal_one, hrew_abs]
    have hlt_inf : essInf ϕ μ < y := by dsimp [y]; linarith
    have hpos_lt : 0 < μ {x | ϕ x < y} := by
      rw [pos_iff_ne_zero]
      intro hzero
      rw [essInf_eq_sSup] at hlt_inf
      exact not_le_of_gt hlt_inf (le_csSup (bddAbove_essInf_set hbdd) hzero)
    have hsum1 : μ {x | ϕ x < y} + μ {x | ϕ x < y}ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_lt hmeas measurable_const), measure_univ]
    have hcompl_lt : μ {x | ϕ x < y}ᶜ < 1 := by
      by_contra hge1
      push Not at hge1
      have hgt1 : 1 < μ {x | ϕ x < y} + μ {x | ϕ x < y}ᶜ := by
        calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
          _ < μ {x | ϕ x < y} + 1 := ENNReal.add_lt_add_right ENNReal.one_ne_top hpos_lt
          _ ≤ μ {x | ϕ x < y} + μ {x | ϕ x < y}ᶜ := add_le_add_right hge1 _
      exact not_lt_of_ge hsum1.le hgt1
    have hsub_compl : {x | y < ϕ x} ⊆ {x | ϕ x < y}ᶜ := fun _ hx ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; exact le_of_lt hx
    exact (measure_mono hsub_compl).trans_lt hcompl_lt
  · refine le_csInf (leftDecreasingRearrangement_set_nonempty hmeas zero_lt_one) fun y hy ↦ ?_
    by_contra hlt_inf
    push Not at hlt_inf
    have hae_gt : ∀ᵐ x ∂μ, y < ϕ x :=
      ae_lt_of_lt_essInf (f := ϕ) (μ := μ) hlt_inf
        (Filter.isBoundedUnder_of ⟨0, fun x ↦ hnonneg x⟩)
    have hle_zero : μ {x | ϕ x ≤ y} = 0 := by
      rw [ae_iff] at hae_gt
      simpa only [not_lt] using hae_gt
    have huniv_sub : (univ : Set X) ⊆ {x | y < ϕ x} ∪ {x | ϕ x ≤ y} := fun x _ ↦ lt_or_ge y (ϕ x)
    have h1 : (1 : ℝ≥0∞) < 1 := by
      calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
        _ ≤ μ ({x | y < ϕ x} ∪ {x | ϕ x ≤ y}) := measure_mono huniv_sub
        _ ≤ μ {x | y < ϕ x} + μ {x | ϕ x ≤ y} := measure_union_le _ _
        _ < ENNReal.ofReal 1 + 0 := by
            rw [← hrew_abs, hle_zero]
            simpa only [add_zero] using hy.2
        _ = 1 := by simp
    exact lt_irrefl 1 h1

/-- If $\phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$, then extending $\phi^*$ to $[0, 1]$ by
setting $g(0) = M_1$ produces an element of the Hardy admissible class $\mathcal{A}(M_1, f, M_2)$
(`arXiv:2104.03585v2`, Section 3, line 475). -/
theorem leftDecreasingRearrangement_mem_hardyAdmissibleClass [IsProbabilityMeasure μ]
    {M₁ f M₂ : ℝ} (hM₁ : 0 ≤ M₁) {ϕ : X → ℝ}
    (hϕ : ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂) :
    (fun t : ℝ ↦ if t = 0 then M₁ else leftDecreasingRearrangement μ ϕ t) ∈
      HardyAdmissibleClass M₁ f M₂ ∧
    EqOn (fun t : ℝ ↦ if t = 0 then M₁ else leftDecreasingRearrangement μ ϕ t)
      (leftDecreasingRearrangement μ ϕ) (Ioc (0 : ℝ) 1) := by
  obtain ⟨hmeas, hnonneg, hessSup, hint, hessInf⟩ := hϕ
  have hbdd : eLpNormEssSup ϕ μ < ⊤ := by rw [hessSup]; exact ENNReal.ofReal_lt_top
  have hϕ_int : Integrable ϕ μ :=
    Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hmeas.aestronglyMeasurable
      ((ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ by
        rw [hessSup] at hx
        simpa only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_le_ofReal_iff hM₁] using hx)
  let g : ℝ → ℝ := fun t ↦ if t = 0 then M₁ else leftDecreasingRearrangement μ ϕ t
  have heqOn : EqOn g (leftDecreasingRearrangement μ ϕ) (Ioc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only [g]
    exact ite_eq_right ht.1.ne'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, heqOn⟩
  · intro t ht
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, hM₁]
    · simp only [ht0, ↓reduceIte, leftDecreasingRearrangement_nonneg]
  · intro s hs t ht hst
    by_cases hs0 : s = 0
    · subst hs0
      by_cases ht0 : t = 0
      · subst ht0; exact le_rfl
      · have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        change g t ≤ g 0
        rw [heqOn ht_mem]
        simp only [g, ↓reduceIte]
        have hle := leftDecreasingRearrangement_le_eLpNormEssSup hbdd ht_mem.1
        rw [hessSup, ENNReal.toReal_ofReal hM₁] at hle
        exact hle
    · have ht0 : t ≠ 0 := fun h ↦ hs0 (le_antisymm (h ▸ hst) hs.1)
      have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
      change g t ≤ g s
      rw [heqOn hs_mem, heqOn ht_mem]
      exact leftDecreasingRearrangement_antitoneOn hmeas hs_mem.1 ht_mem.1 hst
  · intro t ht
    have hcont := leftDecreasingRearrangement_continuousWithinAt_Iic (μ := μ) hmeas ht.1
    refine hcont.congr_of_eventuallyEq ?_ (heqOn ht)
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [Ioo_mem_nhds ht.1 (lt_add_one t)] with s hs
    exact ite_eq_right hs.1.ne'
  · have hlim := tendsto_leftDecreasingRearrangement_nhdsGT_zero hmeas hbdd
    rw [hessSup, ENNReal.toReal_ofReal hM₁] at hlim
    change ContinuousWithinAt g (Ici 0) 0
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    rw [ContinuousWithinAt, show g 0 = M₁ by simp [g]]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (ite_eq_right ht.ne').symm
  · simp only [↓reduceIte]
  · change g 1 = M₂
    rw [heqOn ⟨zero_lt_one, le_rfl⟩, leftDecreasingRearrangement_one_eq_essInf hmeas hnonneg hbdd,
      hessInf]
  · have hcongr : ∫ t in (0 : ℝ)..1, g t =
        ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ ϕ t := by
      rw [integral_of_le zero_le_one, integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ heqOn ht
    rw [hcongr, integral_leftDecreasingRearrangement_eq hmeas hnonneg hϕ_int, hint]

end AdmissibleClasses

section Theorem1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Sharp global $L^1$ estimate for the dyadic maximal operator (`Theorem \ref{T1}`,
Section 1, lines 159–167, and Section 3, lines 474–491 of `arXiv:2104.03585v2`):
for every measurable tree $\mathcal{T}$ on an atomless probability space $(X, \mathcal{A}, \mu)$
and all real numbers $M_1 > f > M_2 \ge 0$,
$$\sup\left\{\int_X \mathcal{M}_{\mathcal{T}}\phi\,d\mu :
  \phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)\right\}
  = f + (f - M_2)\log\!\left(\frac{M_1 - M_2}{f - M_2}\right).$$ -/
theorem sSup_integral_dyadicTreeMaximal_withEssInf_eq
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) :
    sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂,
      val = ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ} =
    f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) := by
  have hM₁_nn : 0 ≤ M₁ := by linarith
  let rhs := f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂))
  have hub : ∀ val ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂,
      val = ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ}, val ≤ rhs := by
    rintro val ⟨ϕ, hϕ, rfl⟩
    have hmeas := hϕ.1
    have hnonneg := hϕ.2.1
    have hessSup := hϕ.2.2.1
    have hbdd : eLpNormEssSup ϕ μ < ⊤ := by rw [hessSup]; exact ENNReal.ofReal_lt_top
    have hϕ_int : Integrable ϕ μ :=
      Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hmeas.aestronglyMeasurable
        ((ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ by
          rw [hessSup] at hx
          simpa only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_le_ofReal_iff hM₁_nn] using hx)
    let g := fun t : ℝ ↦ if t = 0 then M₁ else leftDecreasingRearrangement μ ϕ t
    have hg_pair : g ∈ HardyAdmissibleClass M₁ f M₂ ∧
        EqOn g (leftDecreasingRearrangement μ ϕ) (Ioc (0 : ℝ) 1) :=
      leftDecreasingRearrangement_mem_hardyAdmissibleClass hM₁_nn hϕ
    have hg_mem := hg_pair.1
    have heqOn := hg_pair.2
    have hM_meas : Measurable (dyadicTreeMaximalReal T ϕ) :=
      measurable_dyadicTreeMaximalReal T ϕ
    have hM_nn : ∀ x, 0 ≤ dyadicTreeMaximalReal T ϕ x := fun _ ↦ ENNReal.toReal_nonneg
    have hM_bdd : eLpNormEssSup (dyadicTreeMaximalReal T ϕ) μ < ⊤ := by
      refine (essSup_le_of_ae_le (ENNReal.ofReal M₁) (Eventually.of_forall fun x ↦ ?_)).trans_lt
        ENNReal.ofReal_lt_top
      rw [dyadicTreeMaximalReal_def]
      have h1 : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M₁ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hessSup])
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le.trans h1
    have hM_int : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
      Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hM_meas.aestronglyMeasurable
        ((ae_le_eLpNormEssSup (f := dyadicTreeMaximalReal T ϕ) (μ := μ)).mono fun x hx ↦ by
          have h1 : eLpNormEssSup (dyadicTreeMaximalReal T ϕ) μ ≤ ENNReal.ofReal M₁ :=
            essSup_le_of_ae_le (ENNReal.ofReal M₁) (Eventually.of_forall fun y ↦ by
              dsimp only
              rw [dyadicTreeMaximalReal_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_toReal_le.trans
                ((dyadicTreeMaximal_le_eLpNormEssSup T ϕ y).trans (by rw [hessSup])))
          have h2 := hx.trans h1
          simpa only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_le_ofReal_iff hM₁_nn] using h2)
    have hint_eq : ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ =
        ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ (dyadicTreeMaximalReal T ϕ) t :=
      (integral_leftDecreasingRearrangement_eq hM_meas hM_nn hM_int).symm
    have havg_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
        t⁻¹ * ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u =
          t⁻¹ * ∫ u in (0 : ℝ)..t, g u := by
      intro t ht
      congr 1
      rw [integral_of_le ht.1.le, integral_of_le ht.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        (heqOn ⟨hu.1, hu.2.trans ht.2⟩).symm
    have hint_le_hardy :
        ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ (dyadicTreeMaximalReal T ϕ) t ≤
          hardyIntegral g := by
      rw [hardyIntegral_def, integral_of_le zero_le_one, integral_of_le zero_le_one]
      have hleft_int : IntegrableOn
          (leftDecreasingRearrangement μ (dyadicTreeMaximalReal T ϕ)) (Ioc (0 : ℝ) 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr ?_
        refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
          (measurable_leftDecreasingRearrangement (μ := μ) hM_meas).aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
        rw [Real.norm_of_nonneg (leftDecreasingRearrangement_nonneg _ _ _)]
        have hle := leftDecreasingRearrangement_le_eLpNormEssSup hM_bdd ht.1
        have hM_ess_le : (eLpNormEssSup (dyadicTreeMaximalReal T ϕ) μ).toReal ≤ M₁ := by
          have h1 : eLpNormEssSup (dyadicTreeMaximalReal T ϕ) μ ≤ ENNReal.ofReal M₁ :=
            essSup_le_of_ae_le (ENNReal.ofReal M₁) (Eventually.of_forall fun x ↦ by
              dsimp only
              rw [dyadicTreeMaximalReal_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_toReal_le.trans
                ((dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hessSup])))
          simpa [ENNReal.toReal_ofReal hM₁_nn] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        exact hle.trans hM_ess_le
      have hright_int : IntegrableOn (fun t ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u) (Ioc (0 : ℝ) 1) := by
        refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp)) ?_ ?_
        · have hmeas_rearr := measurable_leftDecreasingRearrangement (μ := μ) hmeas
          have hmeas_int : Measurable (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) := by
            have hae_g : g =ᵐ[volume] leftDecreasingRearrangement μ ϕ := by
              rw [EventuallyEq, ae_iff]
              have hsub : {u : ℝ | ¬ g u = leftDecreasingRearrangement μ ϕ u} ⊆ {0} := by
                intro u hu
                simp only [mem_ofPred_eq, mem_singleton_iff] at hu ⊢
                by_contra hu0
                exact hu (ite_eq_right hu0)
              exact measure_mono_null hsub Real.volume_singleton
            have heq : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) =
                fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u := by
              ext t
              exact intervalIntegral.integral_congr_ae (hae_g.mono fun u hu _ ↦ hu)
            rw [heq]
            exact (intervalIntegral.continuous_primitive (fun a b ↦ by
              have hcell : IntegrableOn (leftDecreasingRearrangement μ ϕ) (uIoc a b) := by
                refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
                  hmeas_rearr.aestronglyMeasurable ?_
                refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
                rw [Real.norm_of_nonneg (leftDecreasingRearrangement_nonneg _ _ _)]
                by_cases hu0 : 0 < u
                · have hle := leftDecreasingRearrangement_le_eLpNormEssSup hbdd hu0
                  rwa [hessSup, ENNReal.toReal_ofReal hM₁_nn] at hle
                · push Not at hu0
                  have hemp : {y : ℝ | 0 < y ∧ μ {x | y < |ϕ x|} < ENNReal.ofReal u} = ∅ := by
                    ext y; simp [ENNReal.ofReal_of_nonpos hu0]
                  simp [leftDecreasingRearrangement_def, hemp, hM₁_nn]
              exact intervalIntegrable_iff.mpr hcell) 0).measurable
          exact measurable_inv.mul hmeas_int |>.aestronglyMeasurable
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
          have hnn_int : 0 ≤ ∫ u in (0 : ℝ)..t, g u :=
            intervalIntegral.integral_nonneg ht.1.le fun u hu ↦ hg_mem.1 u ⟨hu.1, hu.2.trans ht.2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) hnn_int),
            inv_mul_le_iff₀ ht.1]
          calc ∫ u in (0 : ℝ)..t, g u
              ≤ ∫ _ in (0 : ℝ)..t, M₁ :=
                intervalIntegral.integral_mono_on ht.1.le
                  ((hg_mem.2.1.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable.mono_set
                    (uIcc_subset_uIcc_left (show t ∈ uIcc 0 1 by
                      rw [uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)))
                  intervalIntegrable_const fun u hu ↦ by
                    have hle := hg_mem.2.1 ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.trans ht.2⟩ hu.1
                    rwa [hg_mem.2.2.2.2.1] at hle
            _ = t * M₁ := by simp
      refine setIntegral_mono_on hleft_int hright_int measurableSet_Ioc fun t ht ↦ ?_
      rw [← havg_eq t ht]
      exact leftDecreasingRearrangement_dyadicTreeMaximal_le T hmeas hnonneg hϕ_int ht.1 ht.2
    rw [hint_eq]
    exact hint_le_hardy.trans (hardyIntegral_le hM₁ hf hM₂ hg_mem)
  let g₀ := extremalStepFun M₁ f M₂
  have hg₀_mem : g₀ ∈ HardyAdmissibleClass M₁ f M₂ :=
    extremalStepFun_mem_hardyAdmissibleClass hM₁ hf hM₂
  have hg₀_hardy : hardyIntegral g₀ = rhs :=
    hardyIntegral_extremalStepFun hM₁ hf hM₂
  have hg₀_anti : AntitoneOn g₀ (Ioc (0 : ℝ) 1) := hg₀_mem.2.1.mono Ioc_subset_Icc_self
  have hg₀_le : ∀ t ∈ Ioc (0 : ℝ) 1, g₀ t ≤ M₁ := fun t ht ↦ by
    have hle := hg₀_mem.2.1 ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    rwa [hg₀_mem.2.2.2.2.1] at hle
  have hg₀_int : IntegrableOn g₀ (Ioc (0 : ℝ) 1) := by
    have hanti_sub : Antitone (fun t : Ioc (0 : ℝ) 1 ↦ g₀ t) := fun a b hab ↦ hg₀_anti a.2 b.2 hab
    have hmeas_ext : Measurable (Function.extend (Subtype.val : Ioc (0 : ℝ) 1 → ℝ)
        (fun t : Ioc (0 : ℝ) 1 ↦ g₀ t) (fun _ ↦ (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
        hanti_sub.measurable measurable_const
    refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
      (hmeas_ext.aemeasurable.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          Subtype.val_injective.extend_apply
            (fun t : Ioc (0 : ℝ) 1 ↦ g₀ t) (fun _ ↦ (0 : ℝ)) ⟨u, hu⟩)) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    rw [Real.norm_of_nonneg (hg₀_mem.1 u ⟨hu.1.le, hu.2⟩)]
    exact hg₀_le u hu
  have hrhs_int : IntegrableOn
      (fun t ↦ id (t⁻¹ * ∫ u in (0 : ℝ)..t, g₀ u) * (fun _ : ℝ ↦ (1 : ℝ)) (g₀ t))
      (Ioc (0 : ℝ) 1) := by
    have hg₀_meas : Measurable g₀ := by
      change Measurable (fun t : ℝ ↦ if t ≤ (f - M₂) / (M₁ - M₂) then M₁ else M₂)
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hg₀_bound : ∀ t : ℝ, ‖g₀ t‖ ≤ M₁ := fun t ↦ by
      dsimp only [g₀]; rw [extremalStepFun_def]; split_ifs
      · rw [Real.norm_of_nonneg hM₁_nn]
      · rw [Real.norm_of_nonneg hM₂]; linarith
    have hmeas_g : Measurable (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g₀ u) := by
      refine (intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0).measurable
      refine intervalIntegrable_iff.mpr (Integrable.mono' (g := fun _ ↦ M₁) ?_
        hg₀_meas.aestronglyMeasurable (Eventually.of_forall hg₀_bound))
      exact integrableOn_const (measure_Ioc_lt_top.ne)
    refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp)) ?_ ?_
    · simp only [id_eq, mul_one]
      exact (measurable_inv.mul hmeas_g).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      simp only [id_eq, mul_one]
      have hg₀_nn_all : ∀ u : ℝ, 0 ≤ g₀ u := fun u ↦ by
        dsimp only [g₀]; rw [extremalStepFun_def]; split_ifs
        · exact hM₁_nn
        · exact hM₂
      have hg₀_le_all : ∀ u : ℝ, g₀ u ≤ M₁ := fun u ↦ by
        dsimp only [g₀]; rw [extremalStepFun_def]; split_ifs
        · exact le_rfl
        · linarith
      have hnn_int : 0 ≤ ∫ u in (0 : ℝ)..t, g₀ u :=
        intervalIntegral.integral_nonneg ht.1.le fun u _ ↦ hg₀_nn_all u
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) hnn_int),
        inv_mul_le_iff₀ ht.1]
      have hg₀_ii : IntervalIntegrable g₀ volume 0 t :=
        intervalIntegrable_iff.mpr (Integrable.mono' (g := fun _ ↦ M₁)
          (integrableOn_const measure_Ioc_lt_top.ne)
          hg₀_meas.aestronglyMeasurable (Eventually.of_forall hg₀_bound))
      calc ∫ u in (0 : ℝ)..t, g₀ u
          ≤ ∫ _ in (0 : ℝ)..t, M₁ :=
            intervalIntegral.integral_mono_on ht.1.le hg₀_ii intervalIntegrable_const
              fun u _ ↦ hg₀_le_all u
        _ = t * M₁ := by simp
  have hsym := symmetrization_principle_real T
    (fun t ht ↦ hg₀_mem.1 t ⟨ht.1.le, ht.2⟩)
    hg₀_anti
    hg₀_mem.2.2.1
    hg₀_int
    (fun _ hx ↦ hx) (fun _ _ _ _ hle ↦ hle)
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl)
    zero_lt_one le_rfl
    hrhs_int
  have hsym_rhs : ∫ t in (0 : ℝ)..1,
      (t⁻¹ * ∫ u in (0 : ℝ)..t, g₀ u) * 1 = rhs := by
    simpa [hardyIntegral_def, hg₀_hardy]
  have hsym_ne : {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
      Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
      EqOn (leftDecreasingRearrangement μ ϕ) g₀ (Ioc (0 : ℝ) 1) ∧
      MeasurableSet K ∧ μ K = ENNReal.ofReal 1 ∧
      val = ∫ x in K,
        id (dyadicTreeMaximalReal T ϕ x) * (fun _ : ℝ ↦ (1 : ℝ)) (ϕ x) ∂μ}.Nonempty := by
    have hlt_sym : rhs / 2 < sSup {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
        Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
        EqOn (leftDecreasingRearrangement μ ϕ) g₀ (Ioc (0 : ℝ) 1) ∧
        MeasurableSet K ∧ μ K = ENNReal.ofReal 1 ∧
        val = ∫ x in K, id (dyadicTreeMaximalReal T ϕ x) * (fun _ : ℝ ↦ (1 : ℝ)) (ϕ x) ∂μ} := by
      simp only [id_eq]
      rw [hsym, hsym_rhs]
      have hrhs_pos : 0 < rhs := by
        have : 0 < (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) :=
          mul_pos (by linarith) (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
        dsimp [rhs]; linarith
      linarith
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sSup_empty] at hlt_sym
    have hrhs_pos : 0 < rhs := by
      have : 0 < (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) :=
        mul_pos (by linarith) (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
      dsimp [rhs]; linarith
    linarith
  have hne : {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂,
      val = ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ}.Nonempty := by
    have hlt_sym : rhs / 2 < sSup {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
        Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
        EqOn (leftDecreasingRearrangement μ ϕ) g₀ (Ioc (0 : ℝ) 1) ∧
        MeasurableSet K ∧ μ K = ENNReal.ofReal 1 ∧
        val = ∫ x in K, id (dyadicTreeMaximalReal T ϕ x) * (fun _ : ℝ ↦ (1 : ℝ)) (ϕ x) ∂μ} := by
      simp only [id_eq]
      rw [hsym, hsym_rhs]
      have hrhs_pos : 0 < rhs := by
        have : 0 < (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) :=
          mul_pos (by linarith) (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
        dsimp [rhs]; linarith
      linarith
    obtain ⟨_, ⟨ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, _, hK_vol, _⟩, _⟩ :=
      exists_lt_of_lt_csSup hsym_ne hlt_sym
    have hϕ_adm : ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂ := by
      have hess_le : eLpNormEssSup ϕ μ ≤ ENNReal.ofReal M₁ :=
        (eLpNormEssSup_le_of_leftDecreasingRearrangement_le hϕ_meas fun t ht ↦ by
          rw [hϕ_rearr ht]
          exact hg₀_le t ht).trans_eq (by rw [max_eq_left hM₁_nn])
      have hbdd : eLpNormEssSup ϕ μ < ⊤ := hess_le.trans_lt ENNReal.ofReal_lt_top
      have hϕ_int : Integrable ϕ μ :=
        Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hϕ_meas.aestronglyMeasurable
          ((ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ by
            have h1 := hx.trans hess_le
            simpa only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_le_ofReal_iff hM₁_nn] using h1)
      obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
      have hess_ge : ENNReal.ofReal M₁ ≤ eLpNormEssSup ϕ μ := by
        set t₀ := ((f - M₂) / (M₁ - M₂)) / 2
        have ht₀_mem : t₀ ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hc0, by dsimp [t₀]; linarith⟩
        have hle := leftDecreasingRearrangement_le_eLpNormEssSup hbdd ht₀_mem.1
        rw [hϕ_rearr ht₀_mem] at hle
        have hg₀_t₀ : g₀ t₀ = M₁ := by
          dsimp [g₀, t₀]
          rw [extremalStepFun_def]
          exact ite_eq_left (by linarith)
        rw [hg₀_t₀] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal hbdd.ne).mpr hle
      refine ⟨hϕ_meas, hϕ_nn, le_antisymm hess_le hess_ge, ?_, ?_⟩
      · rw [← integral_leftDecreasingRearrangement_eq hϕ_meas hϕ_nn hϕ_int]
        have hcongr : ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ ϕ t =
            ∫ t in (0 : ℝ)..1, g₀ t := by
          rw [integral_of_le zero_le_one, integral_of_le zero_le_one]
          exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hϕ_rearr ht
        rw [hcongr, hg₀_mem.2.2.2.2.2.2]
      · rw [← leftDecreasingRearrangement_one_eq_essInf hϕ_meas hϕ_nn hbdd,
          hϕ_rearr ⟨zero_lt_one, le_rfl⟩, hg₀_mem.2.2.2.2.2.1]
    exact ⟨_, ϕ, hϕ_adm, rfl⟩
  refine le_antisymm (csSup_le hne hub) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_sym : rhs - ε < sSup {val : ℝ | ∃ (ϕ : X → ℝ) (K : Set X),
      Measurable ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧
      EqOn (leftDecreasingRearrangement μ ϕ) g₀ (Ioc (0 : ℝ) 1) ∧
      MeasurableSet K ∧ μ K = ENNReal.ofReal 1 ∧
      val = ∫ x in K, id (dyadicTreeMaximalReal T ϕ x) * (fun _ : ℝ ↦ (1 : ℝ)) (ϕ x) ∂μ} := by
    simp only [id_eq]
    rw [hsym, hsym_rhs]; linarith
  obtain ⟨val, ⟨ϕ, K, hϕ_meas, hϕ_nn, hϕ_rearr, hK_meas, hK_vol, rfl⟩, hval_gt⟩ :=
    exists_lt_of_lt_csSup hsym_ne hlt_sym
  have hϕ_adm : ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂ := by
    have hess_le : eLpNormEssSup ϕ μ ≤ ENNReal.ofReal M₁ :=
      (eLpNormEssSup_le_of_leftDecreasingRearrangement_le hϕ_meas fun t ht ↦ by
        rw [hϕ_rearr ht]
        exact hg₀_le t ht).trans_eq (by rw [max_eq_left hM₁_nn])
    have hbdd : eLpNormEssSup ϕ μ < ⊤ := hess_le.trans_lt ENNReal.ofReal_lt_top
    have hϕ_int : Integrable ϕ μ :=
      Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hϕ_meas.aestronglyMeasurable
        ((ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ by
          have h1 := hx.trans hess_le
          simpa only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_le_ofReal_iff hM₁_nn] using h1)
    obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
    have hess_ge : ENNReal.ofReal M₁ ≤ eLpNormEssSup ϕ μ := by
      set t₀ := ((f - M₂) / (M₁ - M₂)) / 2
      have ht₀_mem : t₀ ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hc0, by dsimp [t₀]; linarith⟩
      have hle := leftDecreasingRearrangement_le_eLpNormEssSup hbdd ht₀_mem.1
      rw [hϕ_rearr ht₀_mem] at hle
      have hg₀_t₀ : g₀ t₀ = M₁ := by
        dsimp [g₀, t₀]
        rw [extremalStepFun_def]
        exact ite_eq_left (by linarith)
      rw [hg₀_t₀] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hbdd.ne).mpr hle
    refine ⟨hϕ_meas, hϕ_nn, le_antisymm hess_le hess_ge, ?_, ?_⟩
    · rw [← integral_leftDecreasingRearrangement_eq hϕ_meas hϕ_nn hϕ_int]
      have hcongr : ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ ϕ t =
          ∫ t in (0 : ℝ)..1, g₀ t := by
        rw [integral_of_le zero_le_one, integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hϕ_rearr ht
      rw [hcongr, hg₀_mem.2.2.2.2.2.2]
    · rw [← leftDecreasingRearrangement_one_eq_essInf hϕ_meas hϕ_nn hbdd,
        hϕ_rearr ⟨zero_lt_one, le_rfl⟩, hg₀_mem.2.2.2.2.2.1]
  have hK_ae : K =ᵐ[μ] univ := by
    rw [ae_eq_univ]
    have hsum1 : μ K + μ Kᶜ = 1 := by rw [measure_add_measure_compl hK_meas, measure_univ]
    rw [hK_vol, ENNReal.ofReal_one] at hsum1
    by_contra hne0
    have hlt1 : (1 : ℝ≥0∞) < 1 + μ Kᶜ := ENNReal.lt_add_right ENNReal.one_ne_top hne0
    rw [hsum1] at hlt1
    exact lt_irrefl 1 hlt1
  have hint_K_eq :
      ∫ x in K, id (dyadicTreeMaximalReal T ϕ x) * (fun _ : ℝ ↦ (1 : ℝ)) (ϕ x) ∂μ =
        ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ := by
    simp only [id_eq, mul_one]
    rw [setIntegral_congr_set hK_ae, setIntegral_univ]
  rw [hint_K_eq] at hval_gt
  have hle_sup := le_csSup ⟨rhs, hub⟩ ⟨ϕ, hϕ_adm, rfl⟩
  linarith

/-- Degenerate boundary case $M_1 = f = M_2 \ge 0$ of `Theorem \ref{T1}`: when $M_1 = f = M_2$, the
constant function $\phi \equiv f$ belongs to $\mathcal{C}_{X,\mathcal{T}}(f, f, f)$ and every
admissible function satisfies $\mathcal{M}_{\mathcal{T}}\phi = f$ $\mu$-a.e., so the supremum
equals $f$. -/
theorem sSup_integral_dyadicTreeMaximal_withEssInf_eq_of_eq
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {f : ℝ} (hf : 0 ≤ f) :
    sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ f f f,
      val = ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ} = f := by
  have hconst_mem : (fun _ : X ↦ f) ∈ AdmissibleClassWithEssInf μ f f f := by
    refine ⟨measurable_const, fun _ ↦ hf, ?_, ?_, ?_⟩
    · rw [eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero μ), Real.eNorm_of_nonneg hf]
    · simp
    · exact essInf_const' f
  have hconst_max : ∀ x : X, dyadicTreeMaximalReal T (fun _ : X ↦ f) x = f := by
    intro x
    have hle : dyadicTreeMaximal T (fun _ : X ↦ f) x ≤ ENNReal.ofReal f := by
      refine (dyadicTreeMaximal_le_eLpNormEssSup T (fun _ : X ↦ f) x).trans ?_
      rw [eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero μ), Real.eNorm_of_nonneg hf]
    have hge : ENNReal.ofReal f ≤ dyadicTreeMaximal T (fun _ : X ↦ f) x := by
      have havg := avg_le_dyadicTreeMaximal (T := T) (ϕ := fun _ : X ↦ f) T.univ_mem (mem_univ x)
      simpa [measure_univ, Real.eNorm_of_nonneg hf] using havg
    have heq : dyadicTreeMaximal T (fun _ : X ↦ f) x = ENNReal.ofReal f := le_antisymm hle hge
    simp [dyadicTreeMaximalReal_def, heq, ENNReal.toReal_ofReal hf]
  have hconst_int : ∫ x, dyadicTreeMaximalReal T (fun _ : X ↦ f) x ∂μ = f := by
    simp [hconst_max]
  refine le_antisymm (csSup_le ⟨f, ⟨fun _ ↦ f, hconst_mem, hconst_int.symm⟩⟩ ?_)
    (le_csSup ?_ ⟨fun _ ↦ f, hconst_mem, hconst_int.symm⟩)
  · rintro val ⟨ϕ, hϕ, rfl⟩
    obtain ⟨hmeas, hnonneg, hessSup, hint, _⟩ := hϕ
    have hle_ae : ∀ᵐ x ∂μ, dyadicTreeMaximalReal T ϕ x ≤ f := by
      refine Eventually.of_forall fun x ↦ ?_
      have h1 : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal f :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hessSup])
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hf] using h2
    have hint_M : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
      Integrable.mono' (g := fun _ ↦ f) (integrable_const f)
        (measurable_dyadicTreeMaximalReal T ϕ).aestronglyMeasurable
        (hle_ae.mono fun x hx ↦ by
          rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hx)
    calc ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ
        ≤ ∫ _ : X, f ∂μ := integral_mono_ae hint_M (integrable_const f) hle_ae
      _ = f := by simp
  · refine ⟨f, ?_⟩
    rintro val ⟨ϕ, hϕ, rfl⟩
    obtain ⟨_, _, hessSup, _, _⟩ := hϕ
    have hle_ae : ∀ᵐ x ∂μ, dyadicTreeMaximalReal T ϕ x ≤ f := by
      refine Eventually.of_forall fun x ↦ ?_
      have h1 : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal f :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hessSup])
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hf] using h2
    have hint_M : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
      Integrable.mono' (g := fun _ ↦ f) (integrable_const f)
        (measurable_dyadicTreeMaximalReal T ϕ).aestronglyMeasurable
        (hle_ae.mono fun x hx ↦ by
          rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hx)
    calc ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ
        ≤ ∫ _ : X, f ∂μ := integral_mono_ae hint_M (integrable_const f) hle_ae
      _ = f := by simp

end Theorem1

end Papers.arxiv_2104_03585
