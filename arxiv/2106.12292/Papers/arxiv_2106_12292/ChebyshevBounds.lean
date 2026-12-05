module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Buono, Camilla Calì, and Maria
   Longobardi, "Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence",
   arXiv:2106.12292 (v2), https://arxiv.org/abs/2106.12292. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_2106_12292.Defs

/-!
# Chebyshev Lower Bounds for Varinaccuracy

Chebyshev-type lower bounds for the varinaccuracy dispersion index
`Papers.arxiv_2106_12292.varInaccuracy`
of continuous probability densities on `ℝ`, specializations to strictly decreasing and strictly
increasing reference densities via the cumulative distribution function `ProbabilityTheory.cdf` and
survival function `ProbabilityTheory.survivalFun`, and closed-form piecewise bounds for the
exponential and uniform–power families, formalizing Section 2 (lines 291–407) of Francesco Buono,
Camilla Calì, and Maria Longobardi, *Dispersion indices based on Kerridge inaccuracy and
Kullback-Leibler divergence* (`arXiv:2106.12292v2`).

## Main declarations

- **Centered Chebyshev concentration bound**:
  `Papers.arxiv_2106_12292.one_sub_variance_div_sq_le_prob_abs_sub_lt`.
- **General Chebyshev lower bounds for varinaccuracy**:
  `Papers.arxiv_2106_12292.mul_prob_abs_log_add_inaccuracy_ge_le_varInaccuracy`,
  `Papers.arxiv_2106_12292.prob_abs_log_add_inaccuracy_ge_eq`,
  `Papers.arxiv_2106_12292.chebyshev_lower_bound_varInaccuracy`, and
  `Papers.arxiv_2106_12292.chebyshev_lower_bound_varInaccuracy_densityMeasure`.
- **Monotone-density specializations via survival and cumulative distribution functions**:
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictAntiOn`,
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictAntiOn_of_bddAbove`,
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictMonoOn`, and
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictMonoOn_of_bddAbove`.
- **Exponential and uniform–power families**:
  `Papers.arxiv_2106_12292.strictAntiOn_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.invFunOn_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.prob_ge_exp_sub_inaccuracy_exponentialPDFReal_eq_zero`,
  `Papers.arxiv_2106_12292.chebyshev_bound_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.strictMonoOn_powerPDFReal`,
  `Papers.arxiv_2106_12292.invFunOn_powerPDFReal`,
  `Papers.arxiv_2106_12292.prob_ge_exp_sub_inaccuracy_uniform_powerPDFReal_eq_zero`, and
  `Papers.arxiv_2106_12292.chebyshev_bound_uniform_powerPDFReal`.

## Source correspondence

In `Variance210915.tex` (`arXiv:2106.12292v2`):
- Section 2, Equation `(2.2)` (line 294):
  `Papers.arxiv_2106_12292.one_sub_variance_div_sq_le_prob_abs_sub_lt`.
- Section 2, Proposition 2.4 and Equations `(2.4)`–`(2.5)` (lines 297–319):
  `Papers.arxiv_2106_12292.mul_prob_abs_log_add_inaccuracy_ge_le_varInaccuracy`,
  `Papers.arxiv_2106_12292.prob_abs_log_add_inaccuracy_ge_eq`,
  `Papers.arxiv_2106_12292.chebyshev_lower_bound_varInaccuracy`, and
  `Papers.arxiv_2106_12292.chebyshev_lower_bound_varInaccuracy_densityMeasure`.
- Section 2, Corollary 2.1 (lines 323–330):
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictAntiOn` (when both thresholds
  `exp (±ε - I(f; g))` lie in the image `g '' S`) and its one-sided upper-tail overflow companion
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictAntiOn_of_bddAbove`.
- Section 2, Corollary 2.2 (lines 332–338):
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictMonoOn` (established for arbitrary common
  support `S`, without requiring boundedness) and its one-sided upper-tail overflow companion
  `Papers.arxiv_2106_12292.varInaccuracy_ge_of_strictMonoOn_of_bddAbove`.
- Section 2, Example 2.3 and Equation `(2.8)` (lines 340–372):
  `Papers.arxiv_2106_12292.strictAntiOn_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.invFunOn_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.prob_ge_exp_sub_inaccuracy_exponentialPDFReal_eq_zero`, and
  `Papers.arxiv_2106_12292.chebyshev_bound_exponentialPDFReal`.
- Section 2, Example 2.4 and Equation `(2.9)` (lines 374–406):
  `Papers.arxiv_2106_12292.strictMonoOn_powerPDFReal`,
  `Papers.arxiv_2106_12292.invFunOn_powerPDFReal`,
  `Papers.arxiv_2106_12292.prob_ge_exp_sub_inaccuracy_uniform_powerPDFReal_eq_zero`, and
  `Papers.arxiv_2106_12292.chebyshev_bound_uniform_powerPDFReal`.

## Formalization notes

Corollaries 2.1 and 2.2 (`varInaccuracy_ge_of_strictAntiOn` and `varInaccuracy_ge_of_strictMonoOn`)
include the explicit range-membership hypotheses `Real.exp (-ε - inaccuracy f g) ∈ g '' S` and
`Real.exp (ε - inaccuracy f g) ∈ g '' S` so that `Function.invFunOn g S` genuinely inverts `g` on
`S`, paired with the one-sided overflow companions `*_of_bddAbove` for the regime where
`Real.exp (ε - inaccuracy f g)` may exceed `sup_S g`. See `README.md` for details.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12292

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

open InformationTheory

/-! ### 1. Centered Chebyshev inequality -/

/-- Centered Chebyshev concentration inequality on a probability space: for any square-integrable
real random variable `W` and any threshold `ε > 0`, the probability that `W` deviates strictly
less than `ε` from its expectation is at least `1 - Var[W; P] / ε ^ 2`. -/
theorem one_sub_variance_div_sq_le_prob_abs_sub_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) {ε : ℝ}
    (hε : 0 < ε) :
    1 - Var[W; P] / ε ^ 2 ≤ P.real {ω | |W ω - ∫ ω', W ω' ∂P| < ε} := by
  set s : Set Ω := {ω | ε ≤ |W ω - ∫ ω', W ω' ∂P|}
  have hm : AEMeasurable (fun ω ↦ |W ω - ∫ ω', W ω' ∂P|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (hW.aestronglyMeasurable.aemeasurable.sub_const _)
  have hs_null : NullMeasurableSet s P := hm.nullMeasurable measurableSet_Ici
  have hcompl : {ω | |W ω - ∫ ω', W ω' ∂P| < ε} = sᶜ := by
    ext ω
    simp [s, not_le]
  have hmeas : P s ≤ ENNReal.ofReal (Var[W; P] / ε ^ 2) :=
    ProbabilityTheory.meas_ge_le_variance_div_sq hW hε
  have hreal : P.real s ≤ Var[W; P] / ε ^ 2 := by
    have hnn : 0 ≤ Var[W; P] / ε ^ 2 := div_nonneg (variance_nonneg W P) (sq_nonneg ε)
    simpa [measureReal_def, ENNReal.toReal_ofReal hnn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
  rw [hcompl, probReal_compl_eq_one_sub₀ hs_null]
  linarith

/-! ### 2. Chebyshev lower bounds for varinaccuracy -/

private lemma aemeasurable_comp_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f g : ℝ → ℝ} (hg : AEMeasurable g volume)
    (hX : HasLaw X (densityMeasure f) P) :
    AEMeasurable (fun ω ↦ g (X ω)) P := by
  have hg_map : AEMeasurable g (P.map X) :=
    hX.map_eq ▸ hg.mono_ac (densityMeasure_absolutelyContinuous f)
  exact hg_map.comp_aemeasurable hX.aemeasurable

/-- Deviation-tail Chebyshev bound for varinaccuracy: if `X` has law `densityMeasure f` for
supported densities `f` and `g` on common support `S`, `log (g (X ·))` belongs to `L²(P)`, and
`ε > 0`, then `ε ^ 2 * P(|log g(X) + I(f; g)| ≥ ε) ≤ varInaccuracy f g`. -/
theorem mul_prob_abs_log_add_inaccuracy_ge_le_varInaccuracy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * P.real {ω | ε ≤ |Real.log (g (X ω)) + inaccuracy f g|} ≤ varInaccuracy f g := by
  let W : Ω → ℝ := fun ω ↦ -Real.log (g (X ω))
  have hW : MemLp W 2 P := hLp.neg
  have hceb := one_sub_variance_div_sq_le_prob_abs_sub_lt hW hε
  have hmean : ∫ ω', W ω' ∂P = inaccuracy f g :=
    integral_neg_log_comp_eq_inaccuracy hf.isProbabilityDensity hg.aemeasurable hX
  have hvar : Var[W; P] = varInaccuracy f g :=
    variance_neg_log_comp_eq_varInaccuracy hg.aemeasurable hX
  set E : Set Ω := {ω | ε ≤ |Real.log (g (X ω)) + inaccuracy f g|}
  have hmE : AEMeasurable (fun ω ↦ |Real.log (g (X ω)) + inaccuracy f g|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (hLp.aestronglyMeasurable.aemeasurable.add_const _)
  have hE_null : NullMeasurableSet E P := hmE.nullMeasurable measurableSet_Ici
  have hset : {ω | |W ω - ∫ ω', W ω' ∂P| < ε} = Eᶜ := by
    ext ω
    rw [hmean]
    have habs : |W ω - inaccuracy f g| = |Real.log (g (X ω)) + inaccuracy f g| := by
      dsimp only [W]
      rw [← abs_neg]
      congr 1
      ring
    simp [E, habs, not_le]
  rw [hvar, hset, probReal_compl_eq_one_sub₀ hE_null] at hceb
  have hdiv : P.real E ≤ varInaccuracy f g / ε ^ 2 := by linarith
  rwa [le_div_iff₀' (sq_pos_of_pos hε)] at hdiv

/-- Decomposition of the two-sided logarithmic inaccuracy tail event into disjoint lower and upper
tail probabilities of `g(X)` when `f` and `g` share common support `S`. -/
theorem prob_abs_log_add_inaccuracy_ge_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |Real.log (g (X ω)) + inaccuracy f g|} =
      P.real {ω | g (X ω) ≤ Real.exp (-ε - inaccuracy f g)} +
        P.real {ω | Real.exp (ε - inaccuracy f g) ≤ g (X ω)} := by
  set A : Set Ω := {ω | g (X ω) ≤ Real.exp (-ε - inaccuracy f g)}
  set B : Set Ω := {ω | Real.exp (ε - inaccuracy f g) ≤ g (X ω)}
  have hgX : AEMeasurable (fun ω ↦ g (X ω)) P :=
    aemeasurable_comp_of_hasLaw_densityMeasure hg.aemeasurable hX
  have hB_null : NullMeasurableSet B P := hgX.nullMeasurable measurableSet_Ici
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr fun ω hωA hωB ↦ ?_
    have hlt : Real.exp (-ε - inaccuracy f g) < Real.exp (ε - inaccuracy f g) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact (lt_of_le_of_lt hωA hlt).not_ge hωB
  have hae : ({ω | ε ≤ |Real.log (g (X ω)) + inaccuracy f g|} : Set Ω) =ᵐ[P] (A ∪ B) := by
    filter_upwards [hf.ae_pos_comp_of_hasLaw hg hX] with ω hpos
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    rw [le_abs', ← Real.log_le_iff_le_exp hpos, ← Real.le_log_iff_exp_le hpos]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h1 | h2)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  rw [measureReal_congr hae, measureReal_union₀ hB_null hdisj.aedisjoint]

/-- Chebyshev lower bound for varinaccuracy in random-variable form: if `f` and `g` are probability
densities supported on `S`, `X` has law `densityMeasure f`, `log (g (X ·))` belongs to `L²(P)`,
and `ε > 0`, then `varInaccuracy f g` is bounded below by `ε ^ 2` times the sum of the lower and
upper exponential-threshold tail probabilities of `g(X)`. -/
theorem chebyshev_lower_bound_varInaccuracy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (P.real {ω | g (X ω) ≤ Real.exp (-ε - inaccuracy f g)} +
        P.real {ω | Real.exp (ε - inaccuracy f g) ≤ g (X ω)}) ≤
      varInaccuracy f g := by
  rw [← prob_abs_log_add_inaccuracy_ge_eq hf hg hX hε]
  exact mul_prob_abs_log_add_inaccuracy_ge_le_varInaccuracy hf hg hX hLp hε

/-- Chebyshev lower bound for varinaccuracy directly under `(densityMeasure f).real`: for supported
probability densities `f` and `g` on `S` with `log ∘ g ∈ L²(densityMeasure f)` and `ε > 0`,
`varInaccuracy f g` dominates `ε ^ 2` times the sum of the two exponential-threshold tail masses. -/
theorem chebyshev_lower_bound_varInaccuracy_densityMeasure {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f)) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * ((densityMeasure f).real {x | g x ≤ Real.exp (-ε - inaccuracy f g)} +
        (densityMeasure f).real {x | Real.exp (ε - inaccuracy f g) ≤ g x}) ≤
      varInaccuracy f g := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  exact chebyshev_lower_bound_varInaccuracy hf hg
    (MeasurePreserving.id (densityMeasure f)).hasLaw hLp hε

/-! ### 3. Monotone-density specializations via survival and cumulative distribution functions -/

private lemma strictAntiOn_le_iff {g : ℝ → ℝ} {S : Set ℝ} (h : StrictAntiOn g S) {x t : ℝ}
    (hx : x ∈ S) (ht : t ∈ S) : g x ≤ g t ↔ t ≤ x := by
  constructor
  · intro hle
    by_contra hlt
    exact (h hx ht (not_le.mp hlt)).not_ge hle
  · intro htx
    rcases htx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h ht hx hlt).le

private lemma strictMonoOn_le_iff {g : ℝ → ℝ} {S : Set ℝ} (h : StrictMonoOn g S) {x t : ℝ}
    (hx : x ∈ S) (ht : t ∈ S) : g x ≤ g t ↔ x ≤ t := by
  constructor
  · intro hle
    by_contra hlt
    exact (h ht hx (not_le.mp hlt)).not_ge hle
  · intro hxt
    rcases hxt.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h hx ht hlt).le

private lemma prob_ge_eq_survivalFun_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P) (t : ℝ) :
    P.real {ω | t ≤ X ω} = ProbabilityTheory.survivalFun (P.map X) t := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  rw [hX.measureReal_eq (p := fun x ↦ t ≤ x) measurableSet_Ici, hX.map_eq]
  change (densityMeasure f).real (Set.Ici t) = ProbabilityTheory.survivalFun (densityMeasure f) t
  have hsing := ProbabilityTheory.measureReal_singleton_eq_sub_survivalFun (densityMeasure f) t
  have hzero : (densityMeasure f).real {t} = 0 := by simp [measureReal_def]
  linarith

private lemma prob_le_eq_cdf_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P) (t : ℝ) :
    P.real {ω | X ω ≤ t} = ProbabilityTheory.cdf (P.map X) t := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  rw [hX.measureReal_eq (p := fun x ↦ x ≤ t) measurableSet_Iic, hX.map_eq, cdf_eq_real]
  rfl

private lemma prob_le_eq_survivalFun_of_strictAntiOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P)
    (hanti : StrictAntiOn g S) {c : ℝ} (hc : c ∈ g '' S) :
    P.real {ω | g (X ω) ≤ c} =
      ProbabilityTheory.survivalFun (P.map X) (Function.invFunOn g S c) := by
  obtain ⟨ht_mem, hgt⟩ := Function.invFunOn_pos hc
  have hae : ({ω | g (X ω) ≤ c} : Set Ω) =ᵐ[P] {ω | Function.invFunOn g S c ≤ X ω} := by
    filter_upwards [hf.ae_mem_of_hasLaw hX] with ω hω
    have hiff := strictAntiOn_le_iff hanti hω ht_mem
    rwa [hgt] at hiff
  rw [measureReal_congr hae, prob_ge_eq_survivalFun_of_hasLaw_densityMeasure hf hX]

private lemma prob_ge_eq_cdf_of_strictAntiOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P)
    (hanti : StrictAntiOn g S) {c : ℝ} (hc : c ∈ g '' S) :
    P.real {ω | c ≤ g (X ω)} =
      ProbabilityTheory.cdf (P.map X) (Function.invFunOn g S c) := by
  obtain ⟨ht_mem, hgt⟩ := Function.invFunOn_pos hc
  have hae : ({ω | c ≤ g (X ω)} : Set Ω) =ᵐ[P] {ω | X ω ≤ Function.invFunOn g S c} := by
    filter_upwards [hf.ae_mem_of_hasLaw hX] with ω hω
    have hiff := strictAntiOn_le_iff hanti ht_mem hω
    rwa [hgt] at hiff
  rw [measureReal_congr hae, prob_le_eq_cdf_of_hasLaw_densityMeasure hf hX]

private lemma prob_le_eq_cdf_of_strictMonoOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P)
    (hmono : StrictMonoOn g S) {c : ℝ} (hc : c ∈ g '' S) :
    P.real {ω | g (X ω) ≤ c} =
      ProbabilityTheory.cdf (P.map X) (Function.invFunOn g S c) := by
  obtain ⟨ht_mem, hgt⟩ := Function.invFunOn_pos hc
  have hae : ({ω | g (X ω) ≤ c} : Set Ω) =ᵐ[P] {ω | X ω ≤ Function.invFunOn g S c} := by
    filter_upwards [hf.ae_mem_of_hasLaw hX] with ω hω
    have hiff := strictMonoOn_le_iff hmono hω ht_mem
    rwa [hgt] at hiff
  rw [measureReal_congr hae, prob_le_eq_cdf_of_hasLaw_densityMeasure hf hX]

private lemma prob_ge_eq_survivalFun_of_strictMonoOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P)
    (hmono : StrictMonoOn g S) {c : ℝ} (hc : c ∈ g '' S) :
    P.real {ω | c ≤ g (X ω)} =
      ProbabilityTheory.survivalFun (P.map X) (Function.invFunOn g S c) := by
  obtain ⟨ht_mem, hgt⟩ := Function.invFunOn_pos hc
  have hae : ({ω | c ≤ g (X ω)} : Set Ω) =ᵐ[P] {ω | Function.invFunOn g S c ≤ X ω} := by
    filter_upwards [hf.ae_mem_of_hasLaw hX] with ω hω
    have hiff := strictMonoOn_le_iff hmono ht_mem hω
    rwa [hgt] at hiff
  rw [measureReal_congr hae, prob_ge_eq_survivalFun_of_hasLaw_densityMeasure hf hX]

/-- Chebyshev lower bound for varinaccuracy when `g` is strictly decreasing on the common support
`S` and both thresholds `exp (-ε - inaccuracy f g)` and `exp (ε - inaccuracy f g)` lie in `g '' S`,
expressed via the survival function and cumulative distribution function of `P.map X` evaluated at
`Function.invFunOn g S`. -/
theorem varInaccuracy_ge_of_strictAntiOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P)
    (hanti : StrictAntiOn g S) {ε : ℝ} (hε : 0 < ε)
    (h_neg : Real.exp (-ε - inaccuracy f g) ∈ g '' S)
    (h_pos : Real.exp (ε - inaccuracy f g) ∈ g '' S) :
    ε ^ 2 * (ProbabilityTheory.survivalFun (P.map X)
          (Function.invFunOn g S (Real.exp (-ε - inaccuracy f g))) +
        ProbabilityTheory.cdf (P.map X)
          (Function.invFunOn g S (Real.exp (ε - inaccuracy f g)))) ≤
      varInaccuracy f g := by
  rw [← prob_le_eq_survivalFun_of_strictAntiOn hf hX hanti h_neg,
    ← prob_ge_eq_cdf_of_strictAntiOn hf hX hanti h_pos]
  exact chebyshev_lower_bound_varInaccuracy hf hg hX hLp hε

/-- One-sided Chebyshev lower bound for varinaccuracy when `g` is strictly decreasing on `S` and
`exp (-ε - inaccuracy f g) ∈ g '' S` (covering the upper-tail overflow regime where
`exp (ε - inaccuracy f g)` may exceed the supremum of `g` on `S`). -/
theorem varInaccuracy_ge_of_strictAntiOn_of_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P)
    (hanti : StrictAntiOn g S) {ε : ℝ} (hε : 0 < ε)
    (h_neg : Real.exp (-ε - inaccuracy f g) ∈ g '' S) :
    ε ^ 2 * ProbabilityTheory.survivalFun (P.map X)
        (Function.invFunOn g S (Real.exp (-ε - inaccuracy f g))) ≤
      varInaccuracy f g := by
  rw [← prob_le_eq_survivalFun_of_strictAntiOn hf hX hanti h_neg]
  have hmain := chebyshev_lower_bound_varInaccuracy hf hg hX hLp hε
  have hnn : 0 ≤ P.real {ω | Real.exp (ε - inaccuracy f g) ≤ g (X ω)} := measureReal_nonneg
  nlinarith [sq_nonneg ε]

/-- Chebyshev lower bound for varinaccuracy when `g` is strictly increasing on the common support
`S` (applicable to all bounded supports `S` as well as general measurable supports) and both
thresholds `exp (-ε - inaccuracy f g)` and `exp (ε - inaccuracy f g)` lie in `g '' S`, expressed
via the cumulative distribution function and survival function of `P.map X`. -/
theorem varInaccuracy_ge_of_strictMonoOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P)
    (hmono : StrictMonoOn g S) {ε : ℝ} (hε : 0 < ε)
    (h_neg : Real.exp (-ε - inaccuracy f g) ∈ g '' S)
    (h_pos : Real.exp (ε - inaccuracy f g) ∈ g '' S) :
    ε ^ 2 * (ProbabilityTheory.cdf (P.map X)
          (Function.invFunOn g S (Real.exp (-ε - inaccuracy f g))) +
        ProbabilityTheory.survivalFun (P.map X)
          (Function.invFunOn g S (Real.exp (ε - inaccuracy f g)))) ≤
      varInaccuracy f g := by
  rw [← prob_le_eq_cdf_of_strictMonoOn hf hX hmono h_neg,
    ← prob_ge_eq_survivalFun_of_strictMonoOn hf hX hmono h_pos]
  exact chebyshev_lower_bound_varInaccuracy hf hg hX hLp hε

/-- One-sided Chebyshev lower bound for varinaccuracy when `g` is strictly increasing on `S` and
`exp (-ε - inaccuracy f g) ∈ g '' S` (covering the upper-tail overflow regime where
`exp (ε - inaccuracy f g)` may exceed the supremum of `g` on `S`). -/
theorem varInaccuracy_ge_of_strictMonoOn_of_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P)
    (hmono : StrictMonoOn g S) {ε : ℝ} (hε : 0 < ε)
    (h_neg : Real.exp (-ε - inaccuracy f g) ∈ g '' S) :
    ε ^ 2 * ProbabilityTheory.cdf (P.map X)
        (Function.invFunOn g S (Real.exp (-ε - inaccuracy f g))) ≤
      varInaccuracy f g := by
  rw [← prob_le_eq_cdf_of_strictMonoOn hf hX hmono h_neg]
  have hmain := chebyshev_lower_bound_varInaccuracy hf hg hX hLp hε
  have hnn : 0 ≤ P.real {ω | Real.exp (ε - inaccuracy f g) ≤ g (X ω)} := measureReal_nonneg
  nlinarith [sq_nonneg ε]

/-! ### 4. Exponential family Chebyshev lower bound -/

private lemma exponentialPDFReal_eq_of_nonneg {eta x : ℝ} (heta : 0 < eta) (hx : 0 ≤ x) :
    exponentialPDFReal eta x = eta * Real.exp (-(eta * x)) := by
  have hof : ENNReal.ofReal (exponentialPDFReal eta x) =
      ENNReal.ofReal (eta * Real.exp (-(eta * x))) := exponentialPDF_of_nonneg hx
  have h1 : 0 ≤ exponentialPDFReal eta x := exponentialPDFReal_nonneg heta x
  have h2 : 0 ≤ eta * Real.exp (-(eta * x)) := mul_nonneg heta.le (Real.exp_nonneg _)
  simpa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using congrArg ENNReal.toReal hof

/-- For positive rate `eta > 0`, the exponential probability density `exponentialPDFReal eta` is
strictly decreasing on `(0, +∞)`. -/
theorem strictAntiOn_exponentialPDFReal {eta : ℝ} (heta : 0 < eta) :
    StrictAntiOn (exponentialPDFReal eta) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [exponentialPDFReal_eq_of_nonneg heta hy.le, exponentialPDFReal_eq_of_nonneg heta hx.le]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) heta
  nlinarith

private lemma exponentialPDFReal_inv_eval {eta z : ℝ} (heta : 0 < eta) (hz : z ∈ Set.Ioo 0 eta) :
    -(1 / eta) * Real.log (z / eta) ∈ Set.Ioi (0 : ℝ) ∧
      exponentialPDFReal eta (-(1 / eta) * Real.log (z / eta)) = z := by
  set x₀ : ℝ := -(1 / eta) * Real.log (z / eta)
  have hdiv_pos : 0 < z / eta := div_pos hz.1 heta
  have hdiv_lt : z / eta < 1 := (div_lt_one heta).mpr hz.2
  have hlog_neg : Real.log (z / eta) < 0 := Real.log_neg hdiv_pos hdiv_lt
  have hx₀_pos : 0 < x₀ := mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.mpr heta)) hlog_neg
  refine ⟨hx₀_pos, ?_⟩
  rw [exponentialPDFReal_eq_of_nonneg heta hx₀_pos.le]
  have hexp_arg : -(eta * x₀) = Real.log (z / eta) := by
    dsimp only [x₀]
    field_simp [heta.ne']
  rw [hexp_arg, Real.exp_log hdiv_pos, mul_div_cancel₀ z heta.ne']

/-- Explicit inverse of `exponentialPDFReal eta` on `(0, +∞)`: for `eta > 0` and `z ∈ (0, eta)`,
`Function.invFunOn (exponentialPDFReal eta) (Set.Ioi 0) z = -(1 / eta) * log (z / eta)`. -/
theorem invFunOn_exponentialPDFReal {eta z : ℝ} (heta : 0 < eta) (hz : z ∈ Set.Ioo 0 eta) :
    Function.invFunOn (exponentialPDFReal eta) (Set.Ioi 0) z =
      -(1 / eta) * Real.log (z / eta) := by
  obtain ⟨hx₀, heval⟩ := exponentialPDFReal_inv_eval heta hz
  have hleft := (strictAntiOn_exponentialPDFReal heta).injOn.leftInvOn_invFunOn hx₀
  rwa [heval] at hleft

private lemma mem_image_exponentialPDFReal_of_mem_Ioo {eta z : ℝ} (heta : 0 < eta)
    (hz : z ∈ Set.Ioo 0 eta) :
    z ∈ exponentialPDFReal eta '' Set.Ioi 0 := by
  obtain ⟨hx₀, heval⟩ := exponentialPDFReal_inv_eval heta hz
  exact ⟨_, hx₀, heval⟩

private lemma memLp_log_exponentialPDFReal_private {lam eta : ℝ} (hlam : 0 < lam)
    (heta : 0 < eta) :
    MemLp (fun x ↦ Real.log (exponentialPDFReal eta x)) 2
      (densityMeasure (exponentialPDFReal lam)) := by
  rw [densityMeasure_exponentialPDFReal]
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hlin : MemLp (fun x : ℝ ↦ Real.log eta - eta * x) 2 (expMeasure lam) :=
    (memLp_const (Real.log eta)).sub ((TauCeti.Probability.memLp_id_expMeasure hlam).const_mul eta)
  refine hlin.ae_eq ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with x hx
  rw [exponentialPDFReal_eq_of_nonneg heta hx.le,
    Real.log_mul heta.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma inaccuracy_exp_private {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) =
      -Real.log eta + eta / lam := by
  have hf := isSupportedPDF_exponentialPDFReal hlam
  rw [inaccuracy_eq_integral_densityMeasure _ hf.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg),
    densityMeasure_exponentialPDFReal]
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hae : (fun x : ℝ ↦ -Real.log (exponentialPDFReal eta x)) =ᵐ[expMeasure lam]
      fun x : ℝ ↦ -Real.log eta + eta * x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with x hx
    rw [exponentialPDFReal_eq_of_nonneg heta hx.le,
      Real.log_mul heta.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hint_id.const_mul eta),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    TauCeti.Probability.integral_id_expMeasure hlam, div_eq_mul_inv]

/-- Upper-tail threshold overflow in the exponential family: when `lam > 0`, `eta > 0`, `ε > 0`,
and `eta < ε * lam`, the upper threshold `exp (ε - I(Exp(lam); Exp(eta)))` strictly exceeds `eta`,
and the upper-tail event `{x | exp (ε - I(Exp(lam); Exp(eta))) ≤ exponentialPDFReal eta x}` has
`expMeasure lam`-probability zero. -/
theorem prob_ge_exp_sub_inaccuracy_exponentialPDFReal_eq_zero {lam eta ε : ℝ}
    (hlam : 0 < lam) (heta : 0 < eta) (hε : 0 < ε) (hgt : eta < ε * lam) :
    eta < Real.exp (ε - inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta)) ∧
      (expMeasure lam).real
        {x | Real.exp (ε - inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta)) ≤
          exponentialPDFReal eta x} = 0 := by
  have hinacc := inaccuracy_exp_private hlam heta
  set c : ℝ := Real.exp (ε - inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta))
  have hc_eq : c = eta * Real.exp (ε - eta / lam) := by
    dsimp only [c]
    rw [hinacc, show ε - (-Real.log eta + eta / lam) = Real.log eta + (ε - eta / lam) by ring,
      Real.exp_add, Real.exp_log heta]
  have h_ratio : eta / (ε * lam) < 1 := (div_lt_one (mul_pos hε hlam)).mpr hgt
  have hsub_pos : 0 < ε - eta / lam := by
    have hid : ε - eta / lam = ε * (1 - eta / (ε * lam)) := by
      field_simp [hε.ne', hlam.ne']
    rw [hid]
    exact mul_pos hε (sub_pos.mpr h_ratio)
  have h_overflow : eta < c := by
    rw [hc_eq]
    exact lt_mul_of_one_lt_right heta (Real.one_lt_exp_iff.mpr hsub_pos)
  have hle_eta : ∀ x : ℝ, exponentialPDFReal eta x ≤ eta := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · have hx0 : exponentialPDFReal eta x ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp (exponentialPDF_of_neg hx)
      linarith
    · rw [exponentialPDFReal_eq_of_nonneg heta hx]
      have hexp_le : Real.exp (-(eta * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
  have hempty : {x | c ≤ exponentialPDFReal eta x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hle_eta x).trans_lt h_overflow
  refine ⟨h_overflow, ?_⟩
  rw [hempty, measureReal_empty]

/-- Piecewise Chebyshev lower bound for the varinaccuracy of two exponential distributions
`exponentialPDFReal lam` and `exponentialPDFReal eta` with rates `lam > 0` and `eta > 0` at
threshold `ε > 0`. -/
theorem chebyshev_bound_exponentialPDFReal {lam eta ε : ℝ}
    (hlam : 0 < lam) (heta : 0 < eta) (hε : 0 < ε) :
    (if ε * lam ≤ eta then
        ε ^ 2 * (Real.exp (-1 - ε * lam / eta) + 1 - Real.exp (-1 + ε * lam / eta))
      else
        ε ^ 2 * Real.exp (-1 - ε * lam / eta)) ≤
      varInaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) := by
  have hf := isSupportedPDF_exponentialPDFReal hlam
  have hg := isSupportedPDF_exponentialPDFReal heta
  let _ : IsProbabilityMeasure (densityMeasure (exponentialPDFReal lam)) :=
    hf.isProbabilityMeasure_densityMeasure
  have hX : HasLaw (id : ℝ → ℝ) (densityMeasure (exponentialPDFReal lam))
      (densityMeasure (exponentialPDFReal lam)) := (MeasurePreserving.id _).hasLaw
  have hLp : MemLp (fun x ↦ Real.log (exponentialPDFReal eta x)) 2
      (densityMeasure (exponentialPDFReal lam)) :=
    memLp_log_exponentialPDFReal_private hlam heta
  have hinacc := inaccuracy_exp_private hlam heta
  set c_neg : ℝ := Real.exp (-ε - inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta))
  have hc_neg_eq : c_neg = eta * Real.exp (-ε - eta / lam) := by
    dsimp only [c_neg]
    rw [hinacc, show -ε - (-Real.log eta + eta / lam) = Real.log eta + (-ε - eta / lam) by ring,
      Real.exp_add, Real.exp_log heta]
  have hc_neg_Ioo : c_neg ∈ Set.Ioo 0 eta := by
    rw [hc_neg_eq]
    refine ⟨mul_pos heta (Real.exp_pos _), ?_⟩
    have hexp_lt : Real.exp (-ε - eta / lam) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [div_pos heta hlam])
    nlinarith
  have h_neg : c_neg ∈ exponentialPDFReal eta '' Set.Ioi 0 :=
    mem_image_exponentialPDFReal_of_mem_Ioo heta hc_neg_Ioo
  have hsurv_neg : ProbabilityTheory.survivalFun
      ((densityMeasure (exponentialPDFReal lam)).map id)
      (Function.invFunOn (exponentialPDFReal eta) (Set.Ioi 0) c_neg) =
      Real.exp (-1 - ε * lam / eta) := by
    rw [Measure.map_id, densityMeasure_exponentialPDFReal,
      invFunOn_exponentialPDFReal heta hc_neg_Ioo]
    have hdiv : c_neg / eta = Real.exp (-ε - eta / lam) := by
      rw [hc_neg_eq, mul_div_cancel_left₀ _ heta.ne']
    have ht_eq : -(1 / eta) * Real.log (c_neg / eta) = ε / eta + 1 / lam := by
      rw [hdiv, Real.log_exp]
      field_simp [heta.ne', hlam.ne']
      ring
    have ht_nn : 0 ≤ -(1 / eta) * Real.log (c_neg / eta) := by
      rw [ht_eq]
      positivity
    rw [ProbabilityTheory.survivalFun_expMeasure_of_nonneg hlam ht_nn, ht_eq]
    congr 1
    field_simp [heta.ne', hlam.ne']
    ring
  by_cases hle : ε * lam ≤ eta
  · rw [ite_eq_left hle]
    rcases hle.lt_or_eq with hlt | heq
    · set c_pos : ℝ := Real.exp (ε - inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta))
      have hc_pos_eq : c_pos = eta * Real.exp (ε - eta / lam) := by
        dsimp only [c_pos]
        rw [hinacc, show ε - (-Real.log eta + eta / lam) = Real.log eta + (ε - eta / lam) by ring,
          Real.exp_add, Real.exp_log heta]
      have hc_pos_Ioo : c_pos ∈ Set.Ioo 0 eta := by
        rw [hc_pos_eq]
        refine ⟨mul_pos heta (Real.exp_pos _), ?_⟩
        have hexp_lt : Real.exp (ε - eta / lam) < 1 := by
          rw [Real.exp_lt_one_iff, sub_neg, lt_div_iff₀ hlam]
          exact hlt
        nlinarith
      have h_pos : c_pos ∈ exponentialPDFReal eta '' Set.Ioi 0 :=
        mem_image_exponentialPDFReal_of_mem_Ioo heta hc_pos_Ioo
      have hcdf_pos : ProbabilityTheory.cdf
          ((densityMeasure (exponentialPDFReal lam)).map id)
          (Function.invFunOn (exponentialPDFReal eta) (Set.Ioi 0) c_pos) =
          1 - Real.exp (-1 + ε * lam / eta) := by
        rw [Measure.map_id, densityMeasure_exponentialPDFReal,
          invFunOn_exponentialPDFReal heta hc_pos_Ioo]
        have hdiv : c_pos / eta = Real.exp (ε - eta / lam) := by
          rw [hc_pos_eq, mul_div_cancel_left₀ _ heta.ne']
        have ht_eq : -(1 / eta) * Real.log (c_pos / eta) = (eta - ε * lam) / (eta * lam) := by
          rw [hdiv, Real.log_exp]
          field_simp [heta.ne', hlam.ne']
          ring
        have ht_nn : 0 ≤ -(1 / eta) * Real.log (c_pos / eta) := by
          rw [ht_eq]
          exact div_nonneg (sub_nonneg.mpr hlt.le) (mul_pos heta hlam).le
        rw [ProbabilityTheory.cdf_expMeasure_eq hlam, ite_eq_left ht_nn, ht_eq]
        congr 2
        field_simp [heta.ne', hlam.ne']
        ring
      have hcor := varInaccuracy_ge_of_strictAntiOn hf hg hX hLp
        (strictAntiOn_exponentialPDFReal heta) hε h_neg h_pos
      dsimp only [c_neg, c_pos] at hsurv_neg hcdf_pos
      rw [hsurv_neg, hcdf_pos] at hcor
      linarith
    · have hzero : -1 + ε * lam / eta = 0 := by
        rw [heq, div_self heta.ne']
        ring
      rw [hzero, Real.exp_zero]
      have hcor := varInaccuracy_ge_of_strictAntiOn_of_bddAbove hf hg hX hLp
        (strictAntiOn_exponentialPDFReal heta) hε h_neg
      dsimp only [c_neg] at hsurv_neg
      rw [hsurv_neg] at hcor
      linarith
  · rw [ite_eq_right hle]
    have hcor := varInaccuracy_ge_of_strictAntiOn_of_bddAbove hf hg hX hLp
      (strictAntiOn_exponentialPDFReal heta) hε h_neg
    dsimp only [c_neg] at hsurv_neg
    rwa [hsurv_neg] at hcor

/-! ### 5. Uniform-vs-power family Chebyshev lower bound -/

/-- For shape parameter `α > 1`, the power probability density `powerPDFReal α` is strictly
increasing on `(0, 1)`. -/
theorem strictMonoOn_powerPDFReal {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (powerPDFReal α) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [powerPDFReal_of_mem hx, powerPDFReal_of_mem hy]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1.le hxy (sub_pos.mpr hα))
    (zero_lt_one.trans hα)

private lemma powerPDFReal_inv_eval {α z : ℝ} (hα : 1 < α) (hz : z ∈ Set.Ioo 0 α) :
    (z / α) ^ (1 / (α - 1)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      powerPDFReal α ((z / α) ^ (1 / (α - 1))) = z := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hα
  have hdiv_pos : 0 < z / α := div_pos hz.1 hα_pos
  have hdiv_lt : z / α < 1 := (div_lt_one hα_pos).mpr hz.2
  set x₀ : ℝ := (z / α) ^ (1 / (α - 1))
  have hx₀_mem : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hdiv_pos _,
      Real.rpow_lt_one hdiv_pos.le hdiv_lt (one_div_pos.mpr hsub_pos)⟩
  refine ⟨hx₀_mem, ?_⟩
  rw [powerPDFReal_of_mem hx₀_mem]
  dsimp only [x₀]
  rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hsub_pos.ne', Real.rpow_one,
    mul_div_cancel₀ z hα_pos.ne']

/-- Explicit inverse of `powerPDFReal α` on `(0, 1)`: for `α > 1` and `z ∈ (0, α)`,
`Function.invFunOn (powerPDFReal α) (Set.Ioo 0 1) z = (z / α) ^ (1 / (α - 1))`. -/
theorem invFunOn_powerPDFReal {α z : ℝ} (hα : 1 < α) (hz : z ∈ Set.Ioo 0 α) :
    Function.invFunOn (powerPDFReal α) (Set.Ioo 0 1) z = (z / α) ^ (1 / (α - 1)) := by
  obtain ⟨hx₀, heval⟩ := powerPDFReal_inv_eval hα hz
  have hleft := (strictMonoOn_powerPDFReal hα).injOn.leftInvOn_invFunOn hx₀
  rwa [heval] at hleft

private lemma mem_image_powerPDFReal_of_mem_Ioo {α z : ℝ} (hα : 1 < α) (hz : z ∈ Set.Ioo 0 α) :
    z ∈ powerPDFReal α '' Set.Ioo 0 1 := by
  obtain ⟨hx₀, heval⟩ := powerPDFReal_inv_eval hα hz
  exact ⟨_, hx₀, heval⟩

private lemma memLp_log_uniformMeasure_zero_one :
    MemLp Real.log 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  have hdom_int : IntegrableOn (fun x : ℝ ↦ 16 * x ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul 16
  have hsq_ioc : IntegrableOn (fun x : ℝ ↦ Real.log x ^ 2) (Set.Ioc 0 1) volume := by
    refine hdom_int.mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx ↦ ?_
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    have hu_pos : 0 < x ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hx.1 _
    have hlog_u : Real.log (x ^ (-1 / 4 : ℝ)) ≤ x ^ (-1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hu_pos
    rw [Real.log_rpow hx.1] at hlog_u
    have hneg_le : -Real.log x ≤ 4 * x ^ (-1 / 4 : ℝ) := by linarith
    have hsq_le : (-Real.log x) ^ 2 ≤ (4 * x ^ (-1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (neg_nonneg.mpr hlog_nonpos) hneg_le 2
    have hrpow_sq : (x ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num
    rw [neg_sq, mul_pow, hrpow_sq] at hsq_le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  exact (memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_uniformMeasure hsq_ioc)

private lemma memLp_log_powerPDFReal_uniform_private {α : ℝ} (hα : 0 < α) :
    MemLp (fun x ↦ Real.log (powerPDFReal α x)) 2
      (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)) := by
  have hf := isSupportedPDF_uniformPDFReal zero_lt_one
  have hae_ioo : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [densityMeasure_uniformPDFReal] using hf.ae_mem_densityMeasure
  rw [densityMeasure_uniformPDFReal]
  have hlin : MemLp (fun x : ℝ ↦ Real.log α + (α - 1) * Real.log x) 2
      (TauCeti.Probability.uniformMeasure 0 1) :=
    (memLp_const (Real.log α)).add (memLp_log_uniformMeasure_zero_one.const_mul (α - 1))
  refine hlin.ae_eq ?_
  filter_upwards [hae_ioo] with x hx
  rw [powerPDFReal_of_mem hx, Real.log_mul hα.ne' (Real.rpow_pos_of_pos hx.1 _).ne',
    Real.log_rpow hx.1]

private lemma inaccuracy_uniform_power_private {α : ℝ} (hα : 0 < α) :
    inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) =
      -Real.log α + (α - 1) := by
  have hf := isSupportedPDF_uniformPDFReal zero_lt_one
  have hae_ioo : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [densityMeasure_uniformPDFReal] using hf.ae_mem_densityMeasure
  rw [inaccuracy_eq_integral_densityMeasure _ hf.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg),
    densityMeasure_uniformPDFReal]
  have hae : (fun x : ℝ ↦ -Real.log (powerPDFReal α x)) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      fun x : ℝ ↦ -Real.log α - (α - 1) * Real.log x := by
    filter_upwards [hae_ioo] with x hx
    rw [powerPDFReal_of_mem hx, Real.log_mul hα.ne' (Real.rpow_pos_of_pos hx.1 _).ne',
      Real.log_rpow hx.1]
    ring
  have hint_log : Integrable Real.log (TauCeti.Probability.uniformMeasure 0 1) :=
    memLp_log_uniformMeasure_zero_one.integrable one_le_two
  have hint_val : ∫ x, Real.log x ∂TauCeti.Probability.uniformMeasure 0 1 = -1 := by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, integral_log]
    simp
  rw [integral_congr_ae hae, integral_sub (integrable_const _) (hint_log.const_mul (α - 1)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hint_val]
  ring

/-- Upper-tail threshold overflow in the uniform-vs-power family: when `1 < α`, `ε > 0`, and
`α < 1 + ε`, the upper threshold `exp (ε - I(U(0, 1); Power(α)))` strictly exceeds `α`, and the
upper-tail event `{x | exp (ε - I(U(0, 1); Power(α))) ≤ powerPDFReal α x}` has
`uniformMeasure 0 1`-probability zero. -/
theorem prob_ge_exp_sub_inaccuracy_uniform_powerPDFReal_eq_zero {α ε : ℝ}
    (hα : 1 < α) (hε : 0 < ε) (hlt : α < 1 + ε) :
    α < Real.exp (ε - inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α)) ∧
      (TauCeti.Probability.uniformMeasure 0 1).real
        {x | Real.exp (ε - inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α)) ≤
          powerPDFReal α x} = 0 := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hinacc := inaccuracy_uniform_power_private hα_pos
  set c : ℝ :=
    Real.exp (ε - inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α))
  have hc_eq : c = α * Real.exp (1 + ε - α) := by
    dsimp only [c]
    rw [hinacc, show ε - (-Real.log α + (α - 1)) = Real.log α + (1 + ε - α) by ring,
      Real.exp_add, Real.exp_log hα_pos]
  have h_ratio : (α - 1) / ε < 1 := (div_lt_one hε).mpr (by linarith)
  have hsub_pos : 0 < 1 + ε - α := by
    have hid : 1 + ε - α = ε * (1 - (α - 1) / ε) := by
      field_simp [hε.ne']
      ring
    rw [hid]
    exact mul_pos hε (sub_pos.mpr h_ratio)
  have h_overflow : α < c := by
    rw [hc_eq]
    exact lt_mul_of_one_lt_right hα_pos (Real.one_lt_exp_iff.mpr hsub_pos)
  have hle_α : ∀ x : ℝ, powerPDFReal α x ≤ α := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [powerPDFReal_of_mem hx]
      have hrpow : x ^ (α - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hα.le)
      nlinarith
    · rw [powerPDFReal_of_notMem hx]
      exact hα_pos.le
  have hempty : {x | c ≤ powerPDFReal α x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hle_α x).trans_lt h_overflow
  refine ⟨h_overflow, ?_⟩
  rw [hempty, measureReal_empty]

/-- Piecewise Chebyshev lower bound for the varinaccuracy of the standard uniform density
`TauCeti.Probability.uniformPDFReal 0 1` and the power density `powerPDFReal α` with shape `α > 1`
at threshold `ε > 0`. -/
theorem chebyshev_bound_uniform_powerPDFReal {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    (if 1 + ε ≤ α then
        ε ^ 2 * (Real.exp ((1 - ε - α) / (α - 1)) + 1 - Real.exp ((1 + ε - α) / (α - 1)))
      else
        ε ^ 2 * Real.exp ((1 - ε - α) / (α - 1))) ≤
      varInaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hα
  have hf := isSupportedPDF_uniformPDFReal zero_lt_one
  have hg := isSupportedPDF_powerPDFReal hα_pos
  let _ : IsProbabilityMeasure (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)) :=
    hf.isProbabilityMeasure_densityMeasure
  have hX : HasLaw (id : ℝ → ℝ) (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1))
      (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)) := (MeasurePreserving.id _).hasLaw
  have hLp := memLp_log_powerPDFReal_uniform_private hα_pos
  have hinacc := inaccuracy_uniform_power_private hα_pos
  set c_neg : ℝ :=
    Real.exp (-ε - inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α))
  have hc_neg_eq : c_neg = α * Real.exp (1 - ε - α) := by
    dsimp only [c_neg]
    rw [hinacc, show -ε - (-Real.log α + (α - 1)) = Real.log α + (1 - ε - α) by ring,
      Real.exp_add, Real.exp_log hα_pos]
  have hc_neg_Ioo : c_neg ∈ Set.Ioo 0 α := by
    rw [hc_neg_eq]
    refine ⟨mul_pos hα_pos (Real.exp_pos _), ?_⟩
    have hexp_lt : Real.exp (1 - ε - α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have h_neg : c_neg ∈ powerPDFReal α '' Set.Ioo 0 1 :=
    mem_image_powerPDFReal_of_mem_Ioo hα hc_neg_Ioo
  have hcdf_neg : ProbabilityTheory.cdf
      ((densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)).map id)
      (Function.invFunOn (powerPDFReal α) (Set.Ioo 0 1) c_neg) =
      Real.exp ((1 - ε - α) / (α - 1)) := by
    rw [Measure.map_id, densityMeasure_uniformPDFReal, invFunOn_powerPDFReal hα hc_neg_Ioo]
    have hdiv : c_neg / α = Real.exp (1 - ε - α) := by
      rw [hc_neg_eq, mul_div_cancel_left₀ _ hα_pos.ne']
    have ht_eq : (c_neg / α) ^ (1 / (α - 1)) = Real.exp ((1 - ε - α) / (α - 1)) := by
      rw [hdiv, ← Real.exp_mul, mul_one_div]
    have ht_pos : 0 < Real.exp ((1 - ε - α) / (α - 1)) := Real.exp_pos _
    have ht_lt : Real.exp ((1 - ε - α) / (α - 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hsub_pos)
    rw [ht_eq, TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
      ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_le.mpr ht_lt)]
    ring
  by_cases hle : 1 + ε ≤ α
  · rw [ite_eq_left hle]
    rcases hle.lt_or_eq with hlt | heq
    · set c_pos : ℝ :=
        Real.exp (ε - inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α))
      have hc_pos_eq : c_pos = α * Real.exp (1 + ε - α) := by
        dsimp only [c_pos]
        rw [hinacc, show ε - (-Real.log α + (α - 1)) = Real.log α + (1 + ε - α) by ring,
          Real.exp_add, Real.exp_log hα_pos]
      have hc_pos_Ioo : c_pos ∈ Set.Ioo 0 α := by
        rw [hc_pos_eq]
        refine ⟨mul_pos hα_pos (Real.exp_pos _), ?_⟩
        have hexp_lt : Real.exp (1 + ε - α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith
      have h_pos : c_pos ∈ powerPDFReal α '' Set.Ioo 0 1 :=
        mem_image_powerPDFReal_of_mem_Ioo hα hc_pos_Ioo
      have hsurv_pos : ProbabilityTheory.survivalFun
          ((densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)).map id)
          (Function.invFunOn (powerPDFReal α) (Set.Ioo 0 1) c_pos) =
          1 - Real.exp ((1 + ε - α) / (α - 1)) := by
        rw [Measure.map_id, densityMeasure_uniformPDFReal, invFunOn_powerPDFReal hα hc_pos_Ioo]
        have hdiv : c_pos / α = Real.exp (1 + ε - α) := by
          rw [hc_pos_eq, mul_div_cancel_left₀ _ hα_pos.ne']
        have ht_eq : (c_pos / α) ^ (1 / (α - 1)) = Real.exp ((1 + ε - α) / (α - 1)) := by
          rw [hdiv, ← Real.exp_mul, mul_one_div]
        have ht_pos : 0 < Real.exp ((1 + ε - α) / (α - 1)) := Real.exp_pos _
        have ht_lt : Real.exp ((1 + ε - α) / (α - 1)) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hsub_pos)
        rw [ht_eq, ProbabilityTheory.survivalFun_def,
          TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
          ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_le.mpr ht_lt)]
        ring
      have hcor := varInaccuracy_ge_of_strictMonoOn hf hg hX hLp
        (strictMonoOn_powerPDFReal hα) hε h_neg h_pos
      dsimp only [c_neg, c_pos] at hcdf_neg hsurv_pos
      rw [hcdf_neg, hsurv_pos] at hcor
      linarith
    · have hzero : (1 + ε - α) / (α - 1) = 0 := by
        rw [← heq, sub_self, zero_div]
      rw [hzero, Real.exp_zero]
      have hcor := varInaccuracy_ge_of_strictMonoOn_of_bddAbove hf hg hX hLp
        (strictMonoOn_powerPDFReal hα) hε h_neg
      dsimp only [c_neg] at hcdf_neg
      rw [hcdf_neg] at hcor
      linarith
  · rw [ite_eq_right hle]
    have hcor := varInaccuracy_ge_of_strictMonoOn_of_bddAbove hf hg hX hLp
      (strictMonoOn_powerPDFReal hα) hε h_neg
    dsimp only [c_neg] at hcdf_neg
    rwa [hcdf_neg] at hcor

end Papers.arxiv_2106_12292
