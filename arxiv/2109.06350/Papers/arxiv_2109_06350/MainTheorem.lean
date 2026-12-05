module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2109_06350.BoundedA
public import Papers.arxiv_2109_06350.LargeNegativeA
public import Papers.arxiv_2109_06350.LargePositiveA
public import Papers.arxiv_2109_06350.RiccatiAsymptotics

import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Main Multiplicative Regret Theorem (`thm: intro 1`) and `lem: main 2`

Assembly of the main results of `arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles
Fefferman, Clarence W. Rowley, Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded
Multiplicative Regret"*):

1. **Additive and multiplicative regret (`additiveRegret`, `multiplicativeRegret`)**:
   formal definitions of $AR_\sigma(a) = S(\sigma, a) - S_{\mathrm{opt}}(a)$ and
   $MR_\sigma(a) = S(\sigma, a) / S_{\mathrm{opt}}(a)$ from Section 1.
2. **Three-regime upper bound on $S_*(a)$ (`lemmaMain2`)**:
   combines `lemmaMain2_large_pos`, `lemmaMain2_bounded`, and `lemmaMain2_large_neg` into a single
   horizon-only constant `C > 0` bounding $S_*(a)$ by $C a$ ($a \ge 1$), $C$ ($|a| \le 1$), and
   $C / |a|$ ($a \le -1$), and deduces strict finiteness `expectedCostENN_starProcess_lt_top` for
   all $a \in \mathbb{R}$.
3. **Bounded multiplicative regret (`theoremIntro1`)**:
   combines `lemmaMain2`, `lemmaS0`, and the LQR verification bounds (`optCost_le_expectedCost`,
   `expectedCost_optProcess_eq`) to show that for every positive horizon `T > 0`, there exists a
   constant `C > 0` depending only on `T` such that on every continuous filtered Brownian space
   `(ℱ, W, P)` with `W 0 = 0` and every unknown drift `a : ℝ`, the adaptive strategy `sigmaStar`
   is causal, admissible, finite-cost, achieves `multiplicativeRegret ≤ C`, and has expected
   quadratic cost within factor `C` of every competing admissible control pair `(q, u)`.
4. **Canonical Brownian-space instantiation (`theoremIntro1_gluedWiener_witness`)**:
   instantiates `theoremIntro1` jointly on the nontrivial canonical Wiener space
   `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)` with its natural filtration.

## Main declarations

* `Papers.arxiv_2109_06350.additiveRegret`, `Papers.arxiv_2109_06350.multiplicativeRegret`
* `Papers.arxiv_2109_06350.lemmaMain2`
* `Papers.arxiv_2109_06350.expectedCostENN_starProcess_lt_top`
* `Papers.arxiv_2109_06350.theoremIntro1`
* `Papers.arxiv_2109_06350.theoremIntro1_gluedWiener_witness`

## Source correspondence

* `bounded_regret.tex`:
  * Section 1 (lines 69--77): `additiveRegret`, `multiplicativeRegret`.
  * Section 2, `` (lines 236--242): `lemmaMain2`.
  * Section 1.2, `` (lines 132--138) and Section 2 (lines 226--243):
    `theoremIntro1`, `theoremIntro1_gluedWiener_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Additive and Multiplicative Regret Definitions -/

section RegretDefs

/-- Additive regret $AR_\sigma(a) = S(\sigma, a) - S_{\mathrm{opt}}(a)$ of a controlled
state-control pair `(q, u)` on horizon `T` against the optimal LQR cost `optCost T a`. -/
def additiveRegret {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  expectedCost T q u P - optCost T a

/-- Multiplicative regret (competitive ratio) $MR_\sigma(a) = S(\sigma, a) / S_{\mathrm{opt}}(a)$
of a controlled state-control pair `(q, u)` on horizon `T` against the optimal LQR cost
`optCost T a`. -/
def multiplicativeRegret {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  expectedCost T q u P / optCost T a

/-- Definitional unfolding of `additiveRegret`. -/
theorem additiveRegret_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    additiveRegret T a q u P = expectedCost T q u P - optCost T a := by rfl

/-- Definitional unfolding of `multiplicativeRegret`. -/
theorem multiplicativeRegret_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    multiplicativeRegret T a q u P = expectedCost T q u P / optCost T a := by rfl

/-- Nonnegativity of `additiveRegret` for any finite-cost admissible control pair. -/
theorem additiveRegret_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ}
    {q u : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleControlPair ℱ W P a q u)
    (hfin : expectedCostENN T q u P < ⊤) :
    0 ≤ additiveRegret T a q u P := by
  rw [additiveRegret_def]
  linarith [optCost_le_expectedCost h hfin]

/-- Lower bound `1 ≤ multiplicativeRegret` for any finite-cost admissible pair when `0 < T`. -/
theorem one_le_multiplicativeRegret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} (hT : 0 < T) {a : ℝ}
    {q u : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleControlPair ℱ W P a q u)
    (hfin : expectedCostENN T q u P < ⊤) :
    1 ≤ multiplicativeRegret T a q u P := by
  rw [multiplicativeRegret_def, one_le_div (optCost_pos hT a)]
  exact optCost_le_expectedCost h hfin

end RegretDefs

/-! ### 2. Combined Three-Regime Upper Bound (`lemmaMain2`) -/

section MainUpperBound

/-- Uniform three-regime upper bound on the expected quadratic cost of the adaptive strategy
`(starStateProcess a W, starCtrlProcess a W)` across all `a : ℝ` with a single constant `C > 0`
depending solely on the horizon `T`:
1. `S_*(a) ≤ C * a` for `1 ≤ a`,
2. `S_*(a) ≤ C` for `|a| ≤ 1`,
3. `S_*(a) ≤ C / |a|` for `a ≤ -1`. -/
theorem lemmaMain2 (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      (∀ a : ℝ, 1 ≤ a →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal (C * a) ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C * a) ∧
      (∀ a : ℝ, |a| ≤ 1 →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal C ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C) ∧
      (∀ a : ℝ, a ≤ -1 →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal (C / |a|) ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C / |a|) := by
  obtain ⟨C₁, hC₁_pos, h₁⟩ := lemmaMain2_large_pos T
  obtain ⟨C₂, hC₂_pos, h₂⟩ := lemmaMain2_bounded T
  obtain ⟨C₃, hC₃_pos, h₃⟩ := lemmaMain2_large_neg T
  let C : ℝ := max C₁ (max C₂ C₃)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hle₁ : C₁ ≤ C := le_max_left _ _
  have hle₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hle₃ : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, fun hW hcont ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨hE, hR⟩ := h₁ hW hcont a ha
    have hmul : C₁ * a ≤ C * a := mul_le_mul_of_nonneg_right hle₁ (by linarith)
    exact ⟨hE.trans (ENNReal.ofReal_le_ofReal hmul), hR.trans hmul⟩
  · intro a ha
    obtain ⟨hE, hR⟩ := h₂ hW hcont a ha
    exact ⟨hE.trans (ENNReal.ofReal_le_ofReal hle₂), hR.trans hle₂⟩
  · intro a ha
    obtain ⟨hE, hR⟩ := h₃ hW hcont a ha
    have hdiv : C₃ / |a| ≤ C / |a| := div_le_div_of_nonneg_right hle₃ (abs_nonneg a)
    exact ⟨hE.trans (ENNReal.ofReal_le_ofReal hdiv), hR.trans hdiv⟩

/-- The adaptive strategy `(starStateProcess a W, starCtrlProcess a W)` has strictly finite
expected quadratic cost on every horizon `T`, continuous filtered Brownian space `(ℱ, W, P)`,
and drift `a : ℝ`. -/
theorem expectedCostENN_starProcess_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) :
    expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P < ⊤ := by
  obtain ⟨C, _, hmain⟩ := lemmaMain2 T
  obtain ⟨hpos, hbdd, hneg⟩ := hmain hW hcont
  by_cases ha1 : 1 ≤ a
  · exact (hpos a ha1).1.trans_lt ENNReal.ofReal_lt_top
  · by_cases ha2 : a ≤ -1
    · exact (hneg a ha2).1.trans_lt ENNReal.ofReal_lt_top
    · have habs : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (hbdd a habs).1.trans_lt ENNReal.ofReal_lt_top

end MainUpperBound

/-! ### 3. Bounded Multiplicative Regret Theorem (`theoremIntro1`) and Canonical Witness -/

section MainTheorem

/-- **Bounded multiplicative regret of the adaptive strategy $\sigma_*$**: for every positive time
horizon `T > 0`, there exists a positive constant `C > 0` depending only on `T` such that for
every continuous filtered Brownian space `(ℱ, W, P)` starting at `0` and every unknown linear
drift `a : ℝ`, the adaptive closed-loop process `(starStateProcess a W, starCtrlProcess a W)`:
1. implements the causal strategy `sigmaStar`, is an admissible controlled SDE pair for `a`, and
   has strictly finite expected quadratic cost;
2. satisfies `S_*(a) ≤ C * S_opt(a)` both in `ℝ≥0∞` and in `ℝ`, i.e. `multiplicativeRegret ≤ C`;
3. achieves expected quadratic cost within factor `C` of every competing admissible control pair
   `(q, u)` for drift `a` on `(ℱ, W, P)`. -/
theorem theoremIntro1 {T : ℝ≥0} (hT : 0 < T) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P →
      (∀ ω, Continuous (fun t ↦ W t ω)) →
      (∀ ω, W 0 ω = 0) →
      ∀ a : ℝ,
        ImplementsCausalStrategy sigmaStar (starStateProcess a W) (starCtrlProcess a W) ∧
        IsAdmissibleControlPair ℱ W P a (starStateProcess a W) (starCtrlProcess a W) ∧
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P < ⊤ ∧
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal C *
            expectedCostENN T (optStateProcess T a W) (optCtrlProcess T a W) P ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤
          C * expectedCost T (optStateProcess T a W) (optCtrlProcess T a W) P ∧
        multiplicativeRegret T a (starStateProcess a W) (starCtrlProcess a W) P ≤ C ∧
        (∀ q u : ℝ≥0 → Ω → ℝ, IsAdmissibleControlPair ℱ W P a q u →
          expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
            ENNReal.ofReal C * expectedCostENN T q u P ∧
          (expectedCostENN T q u P < ⊤ →
            expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤
              C * expectedCost T q u P)) := by
  obtain ⟨c_low, hc_low_pos, hS0_bdd, hS0_pos, hS0_neg⟩ := lemmaS0 hT
  obtain ⟨C_up, hC_up_pos, hM2⟩ := lemmaMain2 T
  let C : ℝ := C_up / c_low
  have hC_pos : 0 < C := div_pos hC_up_pos hc_low_pos
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont hW0 a
  obtain ⟨hpos, hbdd, hneg⟩ := hM2 hW hcont
  have hopt_pos : 0 < optCost T a := optCost_pos hT a
  have hENN_opt : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
      ENNReal.ofReal (C * optCost T a) := by
    by_cases ha1 : 1 ≤ a
    · refine (hpos a ha1).1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hlb := hS0_pos a ha1
      calc C_up * a = (C_up / c_low) * (c_low * a) := by field_simp [hc_low_pos.ne']
        _ ≤ C * optCost T a := mul_le_mul_of_nonneg_left hlb hC_pos.le
    · by_cases ha2 : a ≤ -1
      · refine (hneg a ha2).1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hlb := hS0_neg a ha2
        calc C_up / |a| = (C_up / c_low) * (c_low / |a|) := by field_simp [hc_low_pos.ne']
          _ ≤ C * optCost T a := mul_le_mul_of_nonneg_left hlb hC_pos.le
      · have habs : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine (hbdd a habs).1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hlb := hS0_bdd a habs
        calc C_up = (C_up / c_low) * c_low := by field_simp [hc_low_pos.ne']
          _ ≤ C * optCost T a := mul_le_mul_of_nonneg_left hlb hC_pos.le
  have hfin : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P < ⊤ :=
    hENN_opt.trans_lt ENNReal.ofReal_lt_top
  have hreal_opt : expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤
      C * optCost T a := by
    rw [expectedCost_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN_opt).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC_pos.le hopt_pos.le))
  have hENN_mul : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
      ENNReal.ofReal C * ENNReal.ofReal (optCost T a) := by
    rwa [← ENNReal.ofReal_mul hC_pos.le]
  have himp : ImplementsCausalStrategy sigmaStar (starStateProcess a W) (starCtrlProcess a W) :=
    starProcess_implementsCausalStrategy a W hcont
  have hadm : IsAdmissibleControlPair ℱ W P a (starStateProcess a W) (starCtrlProcess a W) :=
    isAdmissibleControlPair_starProcess hW hcont (ae_of_all P hW0) a
  have hopt_enn := expectedCostENN_optProcess_eq hW hcont hW0 T a
  have hopt_real := expectedCost_optProcess_eq hW hcont hW0 T a
  have hmr : multiplicativeRegret T a (starStateProcess a W) (starCtrlProcess a W) P ≤ C := by
    rw [multiplicativeRegret_def, div_le_iff₀ hopt_pos]
    exact hreal_opt
  refine ⟨himp, hadm, hfin, ?_, ?_, hmr, ?_⟩
  · rwa [hopt_enn]
  · rwa [hopt_real]
  · intro q u hqu
    refine ⟨hENN_mul.trans (mul_le_mul_of_nonneg_left (ofReal_optCost_le_expectedCostENN hqu)
      bot_le), fun hqu_fin ↦ ?_⟩
    exact hreal_opt.trans
      (mul_le_mul_of_nonneg_left (optCost_le_expectedCost hqu hqu_fin) hC_pos.le)

/-- Intended-domain non-vacuity witness on the nontrivial canonical Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)` with its natural filtration
at horizon `T = 1`, verifying that all hypotheses of `theoremIntro1` hold jointly and yield a
uniform finite multiplicative regret bound across all `a : ℝ`. -/
theorem theoremIntro1_gluedWiener_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    ∃ C > 0,
      let ℱ := Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      ∀ a : ℝ,
        0 < optCost 1 a ∧
        ImplementsCausalStrategy sigmaStar (starStateProcess a gluedWienerProcess)
          (starCtrlProcess a gluedWienerProcess) ∧
        IsAdmissibleControlPair ℱ gluedWienerProcess stdWienerInfinitePi a
          (starStateProcess a gluedWienerProcess) (starCtrlProcess a gluedWienerProcess) ∧
        expectedCostENN 1 (starStateProcess a gluedWienerProcess)
          (starCtrlProcess a gluedWienerProcess) stdWienerInfinitePi < ⊤ ∧
        multiplicativeRegret 1 a (starStateProcess a gluedWienerProcess)
          (starCtrlProcess a gluedWienerProcess) stdWienerInfinitePi ≤ C := by
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) := by
    refine ⟨⟨fun _ ↦ ContinuousMap.const unitInterval 0,
      fun _ ↦ ContinuousMap.const unitInterval 1, ?_⟩⟩
    intro h
    have h01 : (0 : ℝ) = 1 := by
      have h' := congrFun h 0
      simpa using DFunLike.congr_fun h' 0
    norm_num at h01
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW : IsFilteredPreBrownianReal (Filtration.natural gluedWienerProcess hmeas)
      gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  obtain ⟨C, hC_pos, hthm⟩ := theoremIntro1 (T := 1) zero_lt_one
  refine ⟨hnt, C, hC_pos, hW, fun a ↦ ?_⟩
  obtain ⟨himp, hadm, hfin, _, _, hmr, _⟩ :=
    hthm hW continuous_gluedWienerProcess gluedWienerProcess_zero a
  exact ⟨optCost_pos zero_lt_one a, himp, hadm, hfin, hmr⟩

end MainTheorem

end Papers.arxiv_2109_06350

end
