module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Entropy Preliminaries, Grouping Axiom, and Conditional Entropy Identity

Base-2 Shannon entropy and conditional entropy for finite-alphabet random variables and
probability vectors, bridging to `PaperLib.InformationTheory.Entropy.Shannon`,
`Conditional`, and `SourceCoding` and `Real.qaryEntropyBase 2`, together with the multi-variable
chain rules, the grouping axiom, and Theorem `\label{theorem:z;xy}` of Section 3 in
`BruenNewIdentities.tex` (`arXiv:2102.12692v1`).

## Main declarations

- `Papers.«arxiv-2102.12692».shannonEntropyRVBits`,
  `Papers.«arxiv-2102.12692».condEntropyRVBits`,
  `Papers.«arxiv-2102.12692».vecEntropyBits`.
- `Papers.«arxiv-2102.12692».shannonEntropyRVBits_add_condEntropyRVBits_symm`,
  `Papers.«arxiv-2102.12692».shannonEntropyRVBits_triple_chain`,
  `Papers.«arxiv-2102.12692».shannonEntropyRVBits_triple_pair_cond`.
- `Papers.«arxiv-2102.12692».vecEntropyBits_grouping`,
  `Papers.«arxiv-2102.12692».vecEntropyBits_grouping_singleton_left`.
- `Papers.«arxiv-2102.12692».condEntropyRVBits_pair_eq_of_cond_eq_zero`,
  `Papers.«arxiv-2102.12692».condEntropyRVBits_eq_add_of_cond_eq_zero`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`, Section 3):
- Section 3A (lines 304–320): `shannonEntropyRVBits_add_condEntropyRVBits_symm`,
  `shannonEntropyRVBits_triple_chain`, `shannonEntropyRVBits_triple_pair_cond`.
- Section 3B (lines 322–367): `shannonEntropyRVBits_eq_sum`, `condEntropyRVBits_eq_sum`,
  `condEntropyRVBits_eq_weighted_sum`.
- Section 3C (lines 370–399): `vecEntropyBits_grouping`, `vecEntropyBits_grouping_singleton_left`.
- Theorem `\label{theorem:z;xy}` (lines 401–435): `condEntropyRVBits_pair_eq_of_cond_eq_zero` (a),
  `condEntropyRVBits_eq_add_of_cond_eq_zero` (repaired b).

## Formalization notes

- In `\label{theorem:z;xy}` part (b) (`BruenNewIdentities.tex` lines 411–412), the statement
  prints `H(\mathbf{X}|\mathbf{Y}) = H(\mathbf{X}|\mathbf{Y},\mathbf{Z}) +
  H(\mathbf{Y}|\mathbf{Z})`, whereas its proof (line 433) and Section 4
  (`\label{equation:BasicIdentity}`, lines 450–452) derive and apply the valid identity
  with `H(\mathbf{Z}|\mathbf{Y})` as the final summand. `condEntropyRVBits_eq_add_of_cond_eq_zero`
  formalizes this repaired identity; a compiling counterexample to the literal statement appears
  in `Papers/arxiv-2102.12692/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log (2 : ℝ) ≠ 0 := log_two_pos.ne'

section Base2Entropies

variable {Ω X Y Z X' Y' : Type*}

/-- Base-2 Shannon entropy (in bits) of a finite-alphabet random variable `U : Ω → X` under
a measure `P` on `Ω`: $H_2(U) = H_{\mathbb{R}}(U) / \log 2$. -/
@[expose] def shannonEntropyRVBits [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `shannonEntropyRVBits`. -/
lemma shannonEntropyRVBits_def [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyRVBits U P = shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-2 conditional Shannon entropy (in bits) of `U : Ω → X` given `V : Ω → Y` under
a measure `P` on `Ω`: $H_2(U \mid V) = H_{\mathbb{R}}(U \mid V) / \log 2$. -/
@[expose] def condEntropyRVBits [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `condEntropyRVBits`. -/
lemma condEntropyRVBits_def [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVBits U V P = condEntropyRVReal U V P / Real.log 2 := rfl

/-- Base-2 Shannon entropy (in bits) of a finite real probability vector `w : ι → ℝ`:
$H(w) = \sum_{i \in \iota} w_i \log_2(1 / w_i)$. -/
@[expose] def vecEntropyBits {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  (∑ i : ι, Real.negMulLog (w i)) / Real.log 2

/-- Definitional unfolding of `vecEntropyBits`. -/
lemma vecEntropyBits_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    vecEntropyBits w = (∑ i : ι, Real.negMulLog (w i)) / Real.log 2 := rfl

/-- Base-2 logarithmic expansion of `vecEntropyBits w`:
`vecEntropyBits w = ∑ i, -(w i) * Real.logb 2 (w i)`. -/
theorem vecEntropyBits_eq_sum_neg_mul_logb {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    vecEntropyBits w = ∑ i : ι, -(w i) * Real.logb 2 (w i) := by
  rw [vecEntropyBits_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.negMulLog_def, Real.logb]
  ring

/-- `vecEntropyBits` on the real masses of a `PMF X` coincides with `pmfEntropyBase 2 p`. -/
@[simp]
theorem vecEntropyBits_pmf [Fintype X] (p : PMF X) :
    vecEntropyBits (fun x : X ↦ (p x).toReal) = pmfEntropyBase 2 p := by
  rw [vecEntropyBits_def, pmfEntropyBase_def, Nat.cast_ofNat]

/-- Binary entropy specialization: `vecEntropyBits ![p, 1 - p] = Real.qaryEntropyBase 2 p`. -/
@[simp]
theorem vecEntropyBits_pair (p : ℝ) :
    vecEntropyBits ![p, 1 - p] = Real.qaryEntropyBase 2 p := by
  rw [vecEntropyBits_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Binary entropy on `Fin 2` via explicit weights `(p, q)` when `p + q = 1`. -/
theorem vecEntropyBits_pair_of_add_eq_one {p q : ℝ} (hpq : p + q = 1) :
    vecEntropyBits ![p, q] = Real.qaryEntropyBase 2 p := by
  have hq : q = 1 - p := by linarith
  subst hq
  exact vecEntropyBits_pair p

/-- `pmfEntropyBase 2` of any `PMF Bool` equals `Real.qaryEntropyBase 2 (p true).toReal`. -/
@[simp]
theorem pmfEntropyBase_two_bool (p : PMF Bool) :
    pmfEntropyBase 2 p = Real.qaryEntropyBase 2 (p true).toReal := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  have hfalse : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool, hfalse, Real.qaryEntropyBase_def,
    Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Base-2 Shannon entropy of a constant random variable vanishes. -/
@[simp]
theorem shannonEntropyRVBits_const [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (c : X) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVBits (fun _ : Ω ↦ c) P = 0 := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_const, zero_div]

/-- Base-2 Shannon entropy of a random variable under a probability measure is nonnegative. -/
theorem shannonEntropyRVBits_nonneg [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ shannonEntropyRVBits U P := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg _) log_two_pos.le

/-- Base-2 conditional entropy of a random variable given another is nonnegative. -/
theorem condEntropyRVBits_nonneg [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVBits U V P := by
  rw [condEntropyRVBits_def]
  exact div_nonneg (condEntropyRVReal_nonneg U V P) log_two_pos.le

/-- Base-2 Shannon entropy is invariant under measurable equivalences. -/
theorem shannonEntropyRVBits_comp_equiv [MeasurableSpace Ω] [Fintype X] [Fintype X']
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSingletonClass X']
    (e : X ≃ᵐ X') {U : Ω → X} {P : Measure Ω} (hU : AEMeasurable U P) :
    shannonEntropyRVBits (e ∘ U) P = shannonEntropyRVBits U P := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_comp_equiv e hU, shannonEntropyRVBits_def]

/-- Base-2 conditional entropy is invariant under measurable equivalences on the first argument. -/
theorem condEntropyRVBits_comp_equiv_left [MeasurableSpace Ω] [Fintype X] [Fintype X']
    [Fintype Y] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSingletonClass X'] [MeasurableSingletonClass Y] (e : X ≃ᵐ X')
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBits (e ∘ U) V P = condEntropyRVBits U V P := by
  rw [condEntropyRVBits_def, condEntropyRVReal_comp_equiv_left e hU hV, condEntropyRVBits_def]

/-- Base-2 conditional entropy is invariant under measurable equivalences on the second argument. -/
theorem condEntropyRVBits_comp_equiv_right [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype Y'] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y'] (e : Y ≃ᵐ Y')
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBits U (e ∘ V) P = condEntropyRVBits U V P := by
  rw [condEntropyRVBits_def, condEntropyRVReal_comp_equiv_right e hU hV, condEntropyRVBits_def]

/-- Base-2 Shannon entropy of the identity variable on a `PMF` measure equals `pmfEntropyBase 2`. -/
@[simp]
theorem shannonEntropyRVBits_id_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    shannonEntropyRVBits id p.toMeasure = pmfEntropyBase 2 p := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat]

/-- Base-2 Shannon entropy of a measurable function pushed forward from a `PMF` measure equals
`pmfEntropyBase 2 (p.map U)`. -/
theorem shannonEntropyRVBits_toMeasure [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF X) {U : X → Y} (hU : Measurable U) :
    shannonEntropyRVBits U p.toMeasure = pmfEntropyBase 2 (p.map U) := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_def, PMF.toMeasure_map U p hU,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat]

/-- Base-2 Shannon entropy of a constant random variable given `V` vanishes. -/
@[simp]
theorem condEntropyRVBits_const_left [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (c : X) {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyRVBits (fun _ : Ω ↦ c) V P = 0 := by
  rw [condEntropyRVBits_def, condEntropyRVReal_const_left c hV, zero_div]

/-- Conditioning on a constant leaves base-2 Shannon entropy unchanged. -/
@[simp]
theorem condEntropyRVBits_const_right [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} (c : Y) {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVBits U (fun _ : Ω ↦ c) P = shannonEntropyRVBits U P := by
  rw [condEntropyRVBits_def, condEntropyRVReal_const_right c hU, shannonEntropyRVBits_def]

/-- A deterministic function of the conditioning random variable has zero conditional entropy. -/
@[simp]
theorem condEntropyRVBits_comp_self [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {g : Y → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyRVBits (g ∘ V) V P = 0 := by
  rw [condEntropyRVBits_def, condEntropyRVReal_comp_self hg hV, zero_div]

/-- Section 3B: finite-sum formula $H(U) = \sum_x -P(U = x) \log_2 P(U = x)$ for a
finite-valued random variable `U : Ω → X`. -/
theorem shannonEntropyRVBits_eq_sum [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {U : Ω → X} {P : Measure Ω} (hU : AEMeasurable U P) :
    shannonEntropyRVBits U P =
      ∑ x : X, -P.real (U ⁻¹' {x}) * Real.logb 2 (P.real (U ⁻¹' {x})) := by
  rw [shannonEntropyRVBits_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hreal : (P.map U).real {x} = P.real (U ⁻¹' {x}) := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x),
      Measure.real]
  rw [hreal, Real.negMulLog_def, Real.logb]
  ring

/-- Section 3B: joint-probability sum formula for base-2 conditional entropy
$H(U \mid V) = \sum_{y, x} P(U = x, V = y) \log_2 (P(V = y) / P(U = x, V = y))$. -/
theorem condEntropyRVBits_eq_sum [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBits U V P =
      ∑ y : Y, ∑ x : X,
        P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) *
          Real.logb 2 (P.real (V ⁻¹' {y}) / P.real (U ⁻¹' {x} ∩ V ⁻¹' {y})) := by
  rw [condEntropyRVBits_def, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsnd : (P.map fun ω ↦ (U ω, V ω)).snd.real {y} = P.real (V ⁻¹' {y}) := by
    rw [Measure.snd_map_prodMk₀ hU hV, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y), Measure.real]
  have hxy : (P.map fun ω ↦ (U ω, V ω)).real {(x, y)} =
      P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
  rw [hsnd, hxy, Real.logb, mul_div_assoc]

/-- Section 3B: weighted fiber conditional entropy formula
$H(U \mid V) = \sum_y P(V = y) \sum_x -P(U=x \mid V=y) \log_2 P(U=x \mid V=y)$. -/
theorem condEntropyRVBits_eq_weighted_sum [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBits U V P = ∑ y : Y,
      if P.real (V ⁻¹' {y}) = 0 then 0 else P.real (V ⁻¹' {y}) *
        ∑ x : X, -(P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y})) *
          Real.logb 2 (P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y})) := by
  rw [condEntropyRVBits_eq_sum hU hV]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : P.real (V ⁻¹' {y}) = 0
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hle : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) ≤ P.real (V ⁻¹' {y}) :=
      measureReal_mono Set.inter_subset_right
    have h0 : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = 0 :=
      le_antisymm (hle.trans_eq hy) measureReal_nonneg
    simp [h0]
  · simp only [hy, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxy : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = 0
    · simp [hxy]
    · have hinv : Real.logb 2 (P.real (V ⁻¹' {y}) / P.real (U ⁻¹' {x} ∩ V ⁻¹' {y})) =
          -Real.logb 2 (P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y})) := by
        rw [← Real.logb_inv, inv_div]
      rw [hinv]
      field_simp [hy]

end Base2Entropies

section Section3AChainRules

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Base-2 binary chain rule conditioning on the first variable. -/
theorem shannonEntropyRVBits_prod_eq_left {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBits (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBits U P + condEntropyRVBits V U P := by
  simp only [shannonEntropyRVBits_def, condEntropyRVBits_def, ← add_div,
    shannonEntropyRVReal_prod_eq_left hU hV]

/-- Base-2 binary chain rule conditioning on the second variable. -/
theorem shannonEntropyRVBits_prod_eq_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBits (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBits V P + condEntropyRVBits U V P := by
  simp only [shannonEntropyRVBits_def, condEntropyRVBits_def, ← add_div,
    shannonEntropyRVReal_prod_eq_right hU hV]

/-- Section 3A: symmetry $H(X) + H(Y \mid X) = H(Y) + H(X \mid Y)$. -/
theorem shannonEntropyRVBits_add_condEntropyRVBits_symm {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBits U P + condEntropyRVBits V U P =
      shannonEntropyRVBits V P + condEntropyRVBits U V P := by
  rw [← shannonEntropyRVBits_prod_eq_left hU hV, ← shannonEntropyRVBits_prod_eq_right hU hV]

/-- Section 3A: three-variable chain rule
$H(X, Y, Z) = H(X, Y) + H(Z \mid X, Y) = H(X) + H(Y \mid X) + H(Z \mid X, Y)$. -/
theorem shannonEntropyRVBits_triple_chain {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    shannonEntropyRVBits (fun ω ↦ ((U ω, V ω), W ω)) P =
        shannonEntropyRVBits (fun ω ↦ (U ω, V ω)) P +
          condEntropyRVBits W (fun ω ↦ (U ω, V ω)) P ∧
      shannonEntropyRVBits (fun ω ↦ ((U ω, V ω), W ω)) P =
        shannonEntropyRVBits U P + condEntropyRVBits V U P +
          condEntropyRVBits W (fun ω ↦ (U ω, V ω)) P := by
  have h1 := shannonEntropyRVBits_prod_eq_left (hU.prodMk hV) hW
  exact ⟨h1, by rw [h1, shannonEntropyRVBits_prod_eq_left hU hV]⟩

/-- Section 3A: $H(X, Y, Z) = H(X) + H(Y, Z \mid X)$. -/
theorem shannonEntropyRVBits_triple_pair_cond {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    shannonEntropyRVBits (fun ω ↦ ((U ω, V ω), W ω)) P =
      shannonEntropyRVBits U P + condEntropyRVBits (fun ω ↦ (V ω, W ω)) U P := by
  have hassoc : shannonEntropyRVBits (fun ω ↦ ((U ω, V ω), W ω)) P =
      shannonEntropyRVBits (fun ω ↦ (U ω, (V ω, W ω))) P :=
    (shannonEntropyRVBits_comp_equiv MeasurableEquiv.prodAssoc ((hU.prodMk hV).prodMk hW)).symm
  rw [hassoc, shannonEntropyRVBits_prod_eq_left hU (hV.prodMk hW)]

end Section3AChainRules

section Section3CGroupingAxiom

/-- Section 3C: the grouping axiom for base-2 entropy of a partitioned finite probability vector
$(p_1, \ldots, p_m, q_1, \ldots, q_n)$ with $P = \sum p_i > 0$, $Q = \sum q_j > 0$, $P + Q = 1$. -/
theorem vecEntropyBits_grouping {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ b, 0 ≤ q b)
    (hp_sum : 0 < ∑ a, p a) (hq_sum : 0 < ∑ b, q b)
    (hpq : (∑ a, p a) + (∑ b, q b) = 1) :
    vecEntropyBits (Sum.elim p q) =
      Real.qaryEntropyBase 2 (∑ a, p a) +
        (∑ a, p a) * vecEntropyBits (fun a ↦ p a / (∑ x, p x)) +
        (∑ b, q b) * vecEntropyBits (fun b ↦ q b / (∑ y, q y)) := by
  set P := ∑ a, p a
  set Q := ∑ b, q b
  let r : PMF (α ⊕ β) := PMF.ofFintype (fun s ↦ ENNReal.ofReal (Sum.elim p q s)) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp_nn a,
      ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hq_nn b,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun a _ ↦ hp_nn a)
        (Finset.sum_nonneg fun b _ ↦ hq_nn b)]
    change ENNReal.ofReal (P + Q) = 1
    rw [hpq, ENNReal.ofReal_one])
  let f : α ⊕ β → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hgroup := congrArg (· / Real.log 2) (pmfShannonEntropyReal_grouping r f)
  have hr_vec : pmfShannonEntropyReal r / Real.log 2 = vecEntropyBits (Sum.elim p q) := by
    rw [pmfShannonEntropyReal_def, vecEntropyBits_def]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases s with
    | inl a => simp [r, hp_nn a]
    | inr b => simp [r, hq_nn b]
  have hmap_true : r.map f true = ENNReal.ofReal P := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.true_eq_false, Finset.sum_const_zero,
      add_zero, r, PMF.ofFintype_apply, ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp_nn a]
    rfl
  have hmap_false : r.map f false = ENNReal.ofReal Q := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      zero_add, r, PMF.ofFintype_apply, ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hq_nn b]
    rfl
  have hmap_true_ne : r.map f true ≠ 0 := by
    rw [hmap_true]; exact (ENNReal.ofReal_pos.mpr hp_sum).ne'
  have hmap_false_ne : r.map f false ≠ 0 := by
    rw [hmap_false]; exact (ENNReal.ofReal_pos.mpr hq_sum).ne'
  have hmap_ent : pmfShannonEntropyReal (r.map f) / Real.log 2 = Real.qaryEntropyBase 2 P := by
    rw [show pmfShannonEntropyReal (r.map f) / Real.log 2 = pmfEntropyBase 2 (r.map f) by
      rw [pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat],
      pmfEntropyBase_two_bool, hmap_true, ENNReal.toReal_ofReal hp_sum.le]
  have hcond_true : pmfShannonEntropyReal (r.fiberCond f true hmap_true_ne) / Real.log 2 =
      vecEntropyBits (fun a ↦ p a / P) := by
    rw [pmfShannonEntropyReal_def, vecEntropyBits_def, Fintype.sum_sum_type]
    congr 1
    have hinr0 : ∑ b : β, Real.negMulLog (r.fiberCond f true hmap_true_ne (Sum.inr b)).toReal = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [f]
    rw [hinr0, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hval : (r.fiberCond f true hmap_true_ne (Sum.inl a)).toReal = p a / P := by
      rw [PMF.fiberCond_apply, hmap_true]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Sum.elim_inl, Set.indicator_of_mem,
        r, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (hp_nn a), ENNReal.toReal_ofReal hp_sum.le, div_eq_mul_inv]
    rw [hval]
  have hcond_false : pmfShannonEntropyReal (r.fiberCond f false hmap_false_ne) / Real.log 2 =
      vecEntropyBits (fun b ↦ q b / Q) := by
    rw [pmfShannonEntropyReal_def, vecEntropyBits_def, Fintype.sum_sum_type]
    congr 1
    have hinl0 : ∑ a : α, Real.negMulLog (r.fiberCond f false hmap_false_ne (Sum.inl a)).toReal =
        0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [f]
    rw [hinl0, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hval : (r.fiberCond f false hmap_false_ne (Sum.inr b)).toReal = q b / Q := by
      rw [PMF.fiberCond_apply, hmap_false]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Sum.elim_inr, Set.indicator_of_mem,
        r, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (hq_nn b), ENNReal.toReal_ofReal hq_sum.le, div_eq_mul_inv]
    rw [hval]
  rw [hr_vec, add_div, hmap_ent, Finset.sum_div, Fintype.sum_bool,
    dite_eq_left hmap_true_ne, dite_eq_left hmap_false_ne, mul_div_assoc, mul_div_assoc,
    hcond_true, hcond_false, hmap_true, hmap_false, ENNReal.toReal_ofReal hp_sum.le,
    ENNReal.toReal_ofReal hq_sum.le] at hgroup
  linarith [hgroup]

/-- Section 3C special case ($m = 1$, lines 393–399): when the first group has a single
probability $p > 0$, the first conditional entropy term vanishes and
$H(p, q_1, \dots, q_n) = H(p, q) + q H(q_1 / q, \dots, q_n / q)$. -/
theorem vecEntropyBits_grouping_singleton_left {β : Type*} [Fintype β]
    (p : ℝ) (q : β → ℝ) (hp : 0 < p) (hq_nn : ∀ b, 0 ≤ q b)
    (hq_sum : 0 < ∑ b, q b) (hpq : p + ∑ b, q b = 1) :
    vecEntropyBits (Sum.elim (fun _ : Unit ↦ p) q) =
      Real.qaryEntropyBase 2 p +
        (∑ b, q b) * vecEntropyBits (fun b ↦ q b / ∑ y, q y) := by
  have h := vecEntropyBits_grouping (fun _ : Unit ↦ p) q (fun _ ↦ hp.le) hq_nn
    (by simpa using hp) hq_sum (by simpa using hpq)
  simpa [vecEntropyBits_def, div_self hp.ne'] using h

end Section3CGroupingAxiom

section Section3TheoremZXY

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Theorem `\label{theorem:z;xy}` part (a): if $H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$,
then $H(\mathbf{X} \mid \mathbf{Y}) = H(\mathbf{X}, \mathbf{Z} \mid \mathbf{Y})$. -/
theorem condEntropyRVBits_pair_eq_of_cond_eq_zero {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hzero : condEntropyRVBits W (fun ω ↦ (U ω, V ω)) P = 0) :
    condEntropyRVBits U V P = condEntropyRVBits (fun ω ↦ (U ω, W ω)) V P := by
  have h1 := shannonEntropyRVBits_prod_eq_right hU hV
  have h2 := shannonEntropyRVBits_prod_eq_left (hU.prodMk hV) hW
  have hassoc : shannonEntropyRVBits (fun ω ↦ ((U ω, V ω), W ω)) P =
      shannonEntropyRVBits (fun ω ↦ ((U ω, W ω), V ω)) P := by
    let e : ((X × Y) × Z) ≃ᵐ ((X × Z) × Y) :=
      ⟨{ toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
         invFun := fun p ↦ ((p.1.1, p.2), p.1.2)
         left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
         right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }, Measurable.of_discrete, Measurable.of_discrete⟩
    exact (shannonEntropyRVBits_comp_equiv e ((hU.prodMk hV).prodMk hW)).symm
  have h3 := shannonEntropyRVBits_prod_eq_right (hU.prodMk hW) hV
  have h_eq : shannonEntropyRVBits V P + condEntropyRVBits U V P +
      condEntropyRVBits W (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBits V P + condEntropyRVBits (fun ω ↦ (U ω, W ω)) V P := by
    rw [← h1, ← h2, hassoc, h3]
  rw [hzero, add_zero] at h_eq
  exact add_left_cancel h_eq

/-- Theorem `\label{theorem:z;xy}` repaired part (b) (`\label{equation:BasicIdentity}`):
if $H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$, then
$H(\mathbf{X} \mid \mathbf{Y}) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) +
H(\mathbf{Z} \mid \mathbf{Y})$. -/
theorem condEntropyRVBits_eq_add_of_cond_eq_zero {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hzero : condEntropyRVBits W (fun ω ↦ (U ω, V ω)) P = 0) :
    condEntropyRVBits U V P =
      condEntropyRVBits U (fun ω ↦ (V ω, W ω)) P + condEntropyRVBits W V P := by
  have ha := condEntropyRVBits_pair_eq_of_cond_eq_zero hU hV hW hzero
  have hcond : condEntropyRVBits (fun ω ↦ (U ω, W ω)) V P =
      condEntropyRVBits W V P + condEntropyRVBits U (fun ω ↦ (W ω, V ω)) P := by
    simp only [condEntropyRVBits_def, ← add_div]
    rw [condEntropyRVReal_prod_left hU hW hV]
  have hswap : condEntropyRVBits U (fun ω ↦ (W ω, V ω)) P =
      condEntropyRVBits U (fun ω ↦ (V ω, W ω)) P := by
    have heq : (⇑(MeasurableEquiv.prodComm (α := Z) (β := Y)) ∘ fun ω ↦ (W ω, V ω)) =
        fun ω ↦ (V ω, W ω) := rfl
    simpa only [heq] using
      (condEntropyRVBits_comp_equiv_right
        (MeasurableEquiv.prodComm (α := Z) (β := Y)) hU (hW.prodMk hV)).symm
  rw [ha, hcond, hswap, add_comm]

end Section3TheoremZXY

end Papers.arxiv_2102_12692

end
