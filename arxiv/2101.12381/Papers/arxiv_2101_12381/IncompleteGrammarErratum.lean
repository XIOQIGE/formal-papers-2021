module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincaré recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.SmallTimeApprox
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Incomplete-Grammar Counterexample to Unrepaired $\phi$-Mixing Bounds

Formalization in Lean with standard axioms of a finite-alphabet, $(L+1)$-dependent stationary
$\phi$-mixing process with $\phi(g) = 0$ for all $g \ge 101$, threshold $n_0 = 1$, and an
explicit cylinder $A_0 = \{y_0 = 0\}$ of measure $499^{-101}$ and second-order return time
$n_{A_0} = 102 > n + 1 = 2$ violating both literal `Proposition \ref{PR}` ($4\epsilon_\varphi$)
and literal Remark 4 ($n_0 = 1$, $C_4 = 14$) of `Theorem \ref{theo:correct}`(2) in
`arXiv:2101.12381v1`, while satisfying the repaired `repairedPhiError` bounds.

## Formalization notes

In `arXiv:2101.12381v1`, `Proposition \ref{PR}` and `Theorem \ref{theo:correct}` under
$\phi$-mixing assert error bounds proportional to `phiError` (`4 * phiError` and `14 * phiError`)
starting from `hittingApproxThreshold μ 1`, implicitly assuming `n_A ≤ n + 1` (which holds under
complete grammar). Without complete grammar, `secondOrderReturnTime` can grow independently of `n`
and both unrepaired bounds fail at `t = 101` on `incompleteGrammarMeasure`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

open ProbabilityTheory SymbolicDynamics

/-! ### Block-factor $\phi$-mixing process with incomplete grammar -/

private instance instIsProbabilityMeasureUniformFin499 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 499))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma uniformFin499_real_singleton (a : Fin 499) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 499))).real {a} = 1 / 499 := by
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma uniformFin499_real_compl_zero :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 499))).real ({(0 : Fin 499)}ᶜ) =
      498 / 499 := by
  rw [measureReal_compl (measurableSet_singleton 0), probReal_univ, uniformFin499_real_singleton]
  norm_num

/-- Base i.i.d. uniform product measure `ν` on `ℕ → Fin 499`. -/
@[expose] def incompleteGrammarBaseMeasure : Measure (ℕ → Fin 499) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 499)))

/-- Definitional unfolding of `incompleteGrammarBaseMeasure`. -/
lemma incompleteGrammarBaseMeasure_def :
    incompleteGrammarBaseMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 499))) :=
  rfl

/-- `incompleteGrammarBaseMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_incompleteGrammarBaseMeasure :
    IsProbabilityMeasure incompleteGrammarBaseMeasure := by
  rw [incompleteGrammarBaseMeasure_def]; infer_instance

private lemma measureReal_wordCylinder_base {m : ℕ} (w : Fin m → Fin 499) :
    incompleteGrammarBaseMeasure.real (wordCylinder w) = (1 / 499 : ℝ) ^ m := by
  rw [incompleteGrammarBaseMeasure_def, measureReal_wordCylinder_infinitePi,
    Finset.prod_congr rfl fun i _ ↦ uniformFin499_real_singleton (w i)]
  simp

/-- Length-101 block coding map `(ℕ → Fin 499) → Fin 500` emitting `0` on `0^101` and
`u 0 + 1` otherwise. -/
@[expose] def incompleteGrammarBlockMap (u : ℕ → Fin 499) : Fin 500 :=
  @ite (Fin 500) (∀ j : Fin 101, u j = 0) (Classical.propDecidable _)
    0 ⟨(u 0).val + 1, by omega⟩

/-- Definitional unfolding of `incompleteGrammarBlockMap`. -/
lemma incompleteGrammarBlockMap_def (u : ℕ → Fin 499) :
    incompleteGrammarBlockMap u =
      @ite (Fin 500) (∀ j : Fin 101, u j = 0) (Classical.propDecidable _)
        0 ⟨(u 0).val + 1, by omega⟩ := rfl

/-- Sliding block-factor map `(ℕ → Fin 499) → (ℕ → Fin 500)` shifting `u` by `k` at coordinate
`k`. -/
@[expose] def incompleteGrammarBlockShift (u : ℕ → Fin 499) (k : ℕ) : Fin 500 :=
  incompleteGrammarBlockMap ((TauCeti.Probability.shift (Fin 499))^[k] u)

/-- Definitional unfolding of `incompleteGrammarBlockShift`. -/
lemma incompleteGrammarBlockShift_def (u : ℕ → Fin 499) (k : ℕ) :
    incompleteGrammarBlockShift u k =
      incompleteGrammarBlockMap ((TauCeti.Probability.shift (Fin 499))^[k] u) := rfl

private def blockPrefix101 (v : Fin 101 → Fin 499) : Fin 500 :=
  @ite (Fin 500) (∀ j : Fin 101, v j = 0) (Classical.propDecidable _)
    0 ⟨(v 0).val + 1, by omega⟩

private lemma incompleteGrammarBlockShift_eq_blockPrefix (u : ℕ → Fin 499) (k : ℕ) :
    incompleteGrammarBlockShift u k = blockPrefix101 (fun j : Fin 101 ↦ u (k + j.val)) := by
  have h1 : ∀ j : Fin 101,
      ((TauCeti.Probability.shift (Fin 499))^[k] u) j.val = u (k + j.val) :=
    fun j ↦ by rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  rw [incompleteGrammarBlockShift_def, incompleteGrammarBlockMap_def, blockPrefix101]
  simp only [h1, TauCeti.Probability.shift_iterate_apply, Fin.val_zero, Nat.zero_add,
    Nat.add_zero]

private lemma measurable_blockPrefix101 : Measurable blockPrefix101 :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measurable_incompleteGrammarBlockShift_past (k i : ℕ) (hki : k ≤ i) :
    Measurable[processPastSigma (coordProcess (Fin 499)) (i + 100)]
      (fun u : ℕ → Fin 499 ↦ incompleteGrammarBlockShift u k) := by
  have heq : (fun u : ℕ → Fin 499 ↦ incompleteGrammarBlockShift u k) =
      blockPrefix101 ∘ (fun u (j : Fin 101) ↦ u (k + j.val)) :=
    funext fun u ↦ incompleteGrammarBlockShift_eq_blockPrefix u k
  exact heq ▸ measurable_blockPrefix101.comp
    ((@measurable_pi_iff (ℕ → Fin 499) (Fin 101) (fun _ ↦ Fin 499)
      (processPastSigma (coordProcess (Fin 499)) (i + 100)) _ _).mpr
      fun j ↦ measurable_processPastSigma_of_le _ (by omega))

/-- Measurability of `incompleteGrammarBlockShift`. -/
lemma measurable_incompleteGrammarBlockShift : Measurable incompleteGrammarBlockShift := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun u : ℕ → Fin 499 ↦ incompleteGrammarBlockShift u k) =
      blockPrefix101 ∘ (fun u (j : Fin 101) ↦ u (k + j.val)) :=
    funext fun u ↦ incompleteGrammarBlockShift_eq_blockPrefix u k
  exact heq ▸ measurable_blockPrefix101.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j.val))

private lemma shift_comp_blockShift :
    TauCeti.Probability.shift (Fin 500) ∘ incompleteGrammarBlockShift =
      incompleteGrammarBlockShift ∘ TauCeti.Probability.shift (Fin 499) := by
  funext u k
  simp [incompleteGrammarBlockShift_def, TauCeti.Probability.shift_apply,
    Function.iterate_succ_apply]

private lemma shift_iterate_comp_blockShift (m : ℕ) :
    (TauCeti.Probability.shift (Fin 500))^[m] ∘ incompleteGrammarBlockShift =
      incompleteGrammarBlockShift ∘ (TauCeti.Probability.shift (Fin 499))^[m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ, Function.iterate_succ, Function.comp_assoc, shift_comp_blockShift,
      ← Function.comp_assoc, ih, Function.comp_assoc]

private lemma shift_iterate_blockShift_apply (u : ℕ → Fin 499) (m : ℕ) :
    (TauCeti.Probability.shift (Fin 500))^[m] (incompleteGrammarBlockShift u) =
      incompleteGrammarBlockShift ((TauCeti.Probability.shift (Fin 499))^[m] u) :=
  congrFun (shift_iterate_comp_blockShift m) u

/-- Stationary 101-dependent block-factor probability measure `μ` on `ℕ → Fin 500`. -/
@[expose] def incompleteGrammarMeasure : Measure (ℕ → Fin 500) :=
  incompleteGrammarBaseMeasure.map incompleteGrammarBlockShift

/-- Definitional unfolding of `incompleteGrammarMeasure`. -/
lemma incompleteGrammarMeasure_def :
    incompleteGrammarMeasure = incompleteGrammarBaseMeasure.map incompleteGrammarBlockShift := rfl

private lemma incompleteGrammarMeasure_real_eq {S : Set (ℕ → Fin 500)} (hS : MeasurableSet S) :
    incompleteGrammarMeasure.real S =
      incompleteGrammarBaseMeasure.real (incompleteGrammarBlockShift ⁻¹' S) := by
  rw [incompleteGrammarMeasure_def, measureReal_def,
    Measure.map_apply measurable_incompleteGrammarBlockShift hS, ← measureReal_def]

/-- `incompleteGrammarMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_incompleteGrammarMeasure :
    IsProbabilityMeasure incompleteGrammarMeasure :=
  ⟨by rw [incompleteGrammarMeasure_def, Measure.map_apply measurable_incompleteGrammarBlockShift
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- The coordinate process under `incompleteGrammarMeasure` is strictly stationary. -/
theorem isStationaryProcess_incompleteGrammarMeasure :
    IsStationaryProcess (coordProcess (Fin 500)) incompleteGrammarMeasure := by
  refine ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, ?_⟩
  rw [coordProcess_def, TauCeti.Probability.pathLaw_coord, incompleteGrammarMeasure_def]
  have hmp_base : MeasurePreserving (TauCeti.Probability.shift (Fin 499))
      incompleteGrammarBaseMeasure incompleteGrammarBaseMeasure :=
    (Measure.ergodic_shift_infinitePi_const _).toMeasurePreserving
  refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
  rw [Measure.map_map TauCeti.Probability.measurable_shift measurable_incompleteGrammarBlockShift,
    shift_comp_blockShift,
    ← Measure.map_map measurable_incompleteGrammarBlockShift TauCeti.Probability.measurable_shift,
    hmp_base.map_eq]

/-- All $\phi$-mixing coefficients of `incompleteGrammarMeasure` at lag `g ≥ 101` vanish. -/
theorem phiMixingCoeff_incompleteGrammarMeasure_eq_zero {g : ℕ} (hg : 101 ≤ g) :
    phiMixingCoeff (coordProcess (Fin 500)) incompleteGrammarMeasure g = 0 := by
  refine le_antisymm (phiMixingCoeff_le_iff.mpr fun i A B hA hA0 hB ↦ ?_)
    (phiMixingCoeff_nonneg _ _ _)
  have hAm := processPastSigma_le_ambient (fun k _ ↦ measurable_pi_apply k) A hA
  have hBm := processFutureSigma_le_ambient (fun k _ ↦ measurable_pi_apply k) B hB
  have hpreA : MeasurableSet[processPastSigma (coordProcess (Fin 499)) (i + 100)]
      (incompleteGrammarBlockShift ⁻¹' A) := (show Measurable[processPastSigma
        (coordProcess (Fin 499)) (i + 100), processPastSigma (coordProcess (Fin 500)) i]
        incompleteGrammarBlockShift by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, processPastSigma_le_iff]
      intro k hki
      rw [measurable_iff_comap_le, ← MeasurableSpace.comap_le_iff_le_map,
        MeasurableSpace.comap_comp, coordProcess_def]
      exact (measurable_incompleteGrammarBlockShift_past k i hki).comap_le) hA
  have hpreB : MeasurableSet[processFutureSigma (coordProcess (Fin 499)) ((i + 100) + (g - 100))]
      (incompleteGrammarBlockShift ⁻¹' B) := by
    rw [show (i + 100) + (g - 100) = i + g by omega]
    exact (show Measurable[processFutureSigma (coordProcess (Fin 499)) (i + g),
        processFutureSigma (coordProcess (Fin 500)) (i + g)] incompleteGrammarBlockShift by
      rw [measurable_iff_comap_le]
      simp_rw [coordProcess_def, processFutureSigma_coord_eq_comap_shift]
      rw [MeasurableSpace.comap_comp, shift_iterate_comp_blockShift, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_incompleteGrammarBlockShift.comap_le) hB
  have hmix := abs_measureReal_inter_sub_mul_le_phiMixingCoeff hpreA hpreB
    (μ := incompleteGrammarBaseMeasure)
  rw [incompleteGrammarBaseMeasure_def, coordProcess_def,
    phiMixingCoeff_infinitePi_eq_zero _ (by omega : 1 ≤ g - 100), zero_mul] at hmix
  have hind : incompleteGrammarBaseMeasure.real (incompleteGrammarBlockShift ⁻¹' (A ∩ B)) =
      incompleteGrammarBaseMeasure.real (incompleteGrammarBlockShift ⁻¹' A) *
        incompleteGrammarBaseMeasure.real (incompleteGrammarBlockShift ⁻¹' B) := by
    simpa [Set.preimage_inter, incompleteGrammarBaseMeasure_def] using
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmix (abs_nonneg _)))
  have hApos : 0 < incompleteGrammarMeasure.real A := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  rw [incompleteGrammarMeasure_real_eq (hAm.inter hBm), incompleteGrammarMeasure_real_eq hAm,
    incompleteGrammarMeasure_real_eq hBm, hind, ← incompleteGrammarMeasure_real_eq hAm,
    mul_div_cancel_left₀ _ hApos.ne', sub_self, abs_zero]

/-- `incompleteGrammarMeasure` is $\phi$-mixing (so `n' = 1`). -/
theorem isProcessPhiMixing_incompleteGrammarMeasure :
    IsProcessPhiMixing (coordProcess (Fin 500)) incompleteGrammarMeasure := by
  rw [isProcessPhiMixing_iff]
  exact tendsto_atTop_of_eventually_const (i₀ := 100) fun n hn ↦
    phiMixingCoeff_incompleteGrammarMeasure_eq_zero (by omega)

/-! ### Uniform threshold `hittingApproxThreshold incompleteGrammarMeasure 1 = 1` -/

private lemma incompleteGrammarBlockMap_eq_zero_iff (u : ℕ → Fin 499) :
    incompleteGrammarBlockMap u = 0 ↔ ∀ j : Fin 101, u j = 0 := by
  rw [incompleteGrammarBlockMap_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun heq ↦ absurd (congrArg Fin.val heq) (by simp), fun h0 ↦ absurd h0 h⟩

private def forcedCoord0 (a : Fin 500) : Fin 499 :=
  if h : a.val = 0 then 0 else ⟨a.val - 1, by omega⟩

private lemma eq_forcedCoord0_of_incompleteGrammarBlockMap_eq {u : ℕ → Fin 499} {a : Fin 500}
    (ha : incompleteGrammarBlockMap u = a) : u 0 = forcedCoord0 a := by
  rw [incompleteGrammarBlockMap_def] at ha; split_ifs at ha with h
  · subst ha; simp [forcedCoord0, h ⟨0, by decide⟩]
  · have ha_val : a.val = (u 0).val + 1 := congrArg Fin.val ha.symm
    exact Fin.ext (by simp [forcedCoord0, ha_val])

/-- Every length-`n` word cylinder under `incompleteGrammarMeasure` has measure at most `499⁻ⁿ`.
-/
theorem measureReal_wordCylinder_incompleteGrammarMeasure_le {n : ℕ} (w : Fin n → Fin 500) :
    incompleteGrammarMeasure.real (wordCylinder w) ≤ (1 / 499 : ℝ) ^ n := by
  let w' : Fin n → Fin 499 := fun i ↦ forcedCoord0 (w i)
  have hsub : incompleteGrammarBlockShift ⁻¹' wordCylinder w ⊆ wordCylinder w' :=
    fun u hu ↦ mem_wordCylinder_iff.mpr fun i ↦ by
      have hi := mem_wordCylinder_iff.mp hu i
      rw [incompleteGrammarBlockShift_def] at hi
      simpa [w', TauCeti.Probability.shift_iterate_apply] using
        eq_forcedCoord0_of_incompleteGrammarBlockMap_eq hi
  rw [incompleteGrammarMeasure_real_eq (measurableSet_wordCylinder w)]
  exact (measureReal_mono hsub).trans_eq (measureReal_wordCylinder_base w')

/-- Every nonempty length-`n` (`n ≥ 1`) cylinder under `incompleteGrammarMeasure` has
`shortestReturn ≤ n + 100`. -/
theorem shortestReturn_incompleteGrammarMeasure_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 500)
    (hA0 : incompleteGrammarMeasure (wordCylinder w) ≠ 0) :
    shortestReturn incompleteGrammarMeasure (wordCylinder w) ≤ n + 100 := by
  set A := wordCylinder w; set μ := incompleteGrammarMeasure
  have hAm := measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hB_meas : MeasurableSet[processFutureSigma (coordProcess (Fin 500)) (n - 1 + 101)]
      ((TauCeti.Probability.shift (Fin 500))^[n + 100] ⁻¹' A) := by
    rw [show n - 1 + 101 = n + 100 by omega]
    exact ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (n + 100) hAm
  have hmix := abs_cond_sub_le_phiMixingCoeff (measurableSet_processPastSigma_wordCylinder w)
    hAm hA0 hB_meas
  rw [← coordProcess_def, phiMixingCoeff_incompleteGrammarMeasure_eq_zero le_rfl] at hmix
  have hshift : μ.real ((TauCeti.Probability.shift (Fin 500))^[n + 100] ⁻¹' A) = μ.real A :=
    (measurePreserving_shift_iterate_of_isStationaryProcess
      isStationaryProcess_incompleteGrammarMeasure (n + 100)).measureReal_preimage
      hAm.nullMeasurableSet
  have hcond : (μ[|A]).real ((TauCeti.Probability.shift (Fin 500))^[n + 100] ⁻¹' A) =
      μ.real A := by
    have h0 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmix (abs_nonneg _)))
    rwa [hshift] at h0
  rw [shortestReturn_def]
  exact Nat.sInf_le ⟨by omega, hcond ▸ hApos⟩

private lemma two_mul_add_hundred_lt_499_pow {n : ℕ} (hn : 1 ≤ n) :
    2 * (n + 100) < 499 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 1 ≤ 499 ^ m := Nat.one_le_pow m 499 (by decide)
    omega

private lemma measureReal_mul_shortestReturn_incompleteGrammar_lt_half {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin 500) (hA0 : incompleteGrammarMeasure (wordCylinder w) ≠ 0) :
    incompleteGrammarMeasure.real (wordCylinder w) *
      (shortestReturn incompleteGrammarMeasure (wordCylinder w) : ℝ) < 1 / 2 := by
  have h1 := measureReal_wordCylinder_incompleteGrammarMeasure_le w
  have h2 : (shortestReturn incompleteGrammarMeasure (wordCylinder w) : ℝ) ≤ (n : ℝ) + 100 := by
    exact_mod_cast shortestReturn_incompleteGrammarMeasure_le hn w hA0
  have hlt : ((n : ℝ) + 100) * (1 / 499 : ℝ) ^ n < 1 / 2 := by
    have hnat : ((2 * (n + 100) : ℕ) : ℝ) < ((499 ^ n : ℕ) : ℝ) := by
      exact_mod_cast two_mul_add_hundred_lt_499_pow hn
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hnat
    have hpos : (0 : ℝ) < (499 : ℝ) ^ n := by positivity
    rw [div_pow, one_pow, mul_one_div, div_lt_div_iff₀ hpos (by norm_num)]; linarith
  exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_lt
    (hlt.trans_eq' (by ring))

/-- Under `incompleteGrammarMeasure`, `hittingApproxThreshold incompleteGrammarMeasure 1 = 1`. -/
theorem hittingApproxThreshold_incompleteGrammarMeasure :
    hittingApproxThreshold incompleteGrammarMeasure 1 = 1 := by
  have hlt := fun n (hn : 1 ≤ n) (w : Fin n → Fin 500) hA0 ↦
    measureReal_mul_shortestReturn_incompleteGrammar_lt_half hn w hA0
  rw [hittingApproxThreshold_def]
  exact le_antisymm (Nat.sInf_le ⟨le_rfl, hlt⟩) (le_csInf ⟨1, le_rfl, hlt⟩ fun _ hm ↦ hm.1)

/-! ### Explicit `n = 1` witness refuting literal `Proposition \ref{PR}` and Remark 4 -/

/-- Witness 1-word `w₀ = ![0]` over `Fin 500`. -/
@[expose] def incompleteGrammarWord : Fin 1 → Fin 500 := fun _ ↦ 0

/-- Witness 1-cylinder `A₀ = wordCylinder incompleteGrammarWord` in `ℕ → Fin 500`. -/
@[expose] def incompleteGrammarCylinder : Set (ℕ → Fin 500) := wordCylinder incompleteGrammarWord

private lemma measurableSet_incompleteGrammarCylinder :
    MeasurableSet incompleteGrammarCylinder :=
  measurableSet_wordCylinder incompleteGrammarWord

private lemma mem_shift_preimage_incompleteGrammarCylinder_iff (u : ℕ → Fin 499) (k : ℕ) :
    u ∈ incompleteGrammarBlockShift ⁻¹'
        ((TauCeti.Probability.shift (Fin 500))^[k] ⁻¹' incompleteGrammarCylinder) ↔
      ∀ j : Fin 101, u (k + j.val) = 0 := by
  simp only [Set.mem_preimage, shift_iterate_blockShift_apply, incompleteGrammarCylinder,
    mem_wordCylinder_iff, incompleteGrammarWord, incompleteGrammarBlockShift_def]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := (incompleteGrammarBlockMap_eq_zero_iff
      ((TauCeti.Probability.shift (Fin 499))^[k] u)).mp (by simpa using h ⟨0, Nat.zero_lt_one⟩) j
    simpa [TauCeti.Probability.shift_iterate_apply, Nat.add_comm] using h0
  · rw [Fin.eq_zero i]
    refine (incompleteGrammarBlockMap_eq_zero_iff
      ((TauCeti.Probability.shift (Fin 499))^[k] u)).mpr fun j ↦ ?_
    simpa [TauCeti.Probability.shift_iterate_apply, Nat.add_comm] using h j

private lemma mem_preimage_incompleteGrammarCylinder_iff (u : ℕ → Fin 499) :
    u ∈ incompleteGrammarBlockShift ⁻¹' incompleteGrammarCylinder ↔
      ∀ j : Fin 101, u j.val = 0 := by
  simpa using mem_shift_preimage_incompleteGrammarCylinder_iff u 0

private lemma preimage_incompleteGrammarCylinder :
    incompleteGrammarBlockShift ⁻¹' incompleteGrammarCylinder =
      wordCylinder (fun _ : Fin 101 ↦ (0 : Fin 499)) := by
  refine Set.ext fun u ↦ ?_
  rw [mem_preimage_incompleteGrammarCylinder_iff, mem_wordCylinder_iff]

private lemma preimage_incompleteGrammarCylinder_inter_shift_one :
    incompleteGrammarBlockShift ⁻¹' (incompleteGrammarCylinder ∩
        (TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder) =
      wordCylinder (fun _ : Fin 102 ↦ (0 : Fin 499)) := by
  rw [Set.preimage_inter]
  refine Set.ext fun u ↦ ?_
  rw [Set.mem_inter_iff, mem_preimage_incompleteGrammarCylinder_iff,
    mem_shift_preimage_incompleteGrammarCylinder_iff, mem_wordCylinder_iff]
  refine ⟨fun ⟨h0, h1⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ h ⟨j.val, by omega⟩, fun j ↦ ?_⟩⟩
  · by_cases hj : j.val < 101
    · exact h0 ⟨j.val, hj⟩
    · simpa [show 1 + (j.val - 1) = j.val by omega] using h1 ⟨j.val - 1, by omega⟩
  · exact h ⟨1 + j.val, by omega⟩

/-- `incompleteGrammarMeasure.real incompleteGrammarCylinder = (1 / 499) ^ 101`. -/
theorem measureReal_incompleteGrammarCylinder :
    incompleteGrammarMeasure.real incompleteGrammarCylinder = (1 / 499 : ℝ) ^ 101 := by
  rw [incompleteGrammarMeasure_real_eq measurableSet_incompleteGrammarCylinder,
    preimage_incompleteGrammarCylinder, measureReal_wordCylinder_base]

/-- `incompleteGrammarMeasure incompleteGrammarCylinder ≠ 0`. -/
theorem measure_incompleteGrammarCylinder_ne_zero :
    incompleteGrammarMeasure incompleteGrammarCylinder ≠ 0 := by
  intro h0
  have hr : incompleteGrammarMeasure.real incompleteGrammarCylinder = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  exact absurd (measureReal_incompleteGrammarCylinder.symm.trans hr) (by positivity)

/-- `shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder = 1`. -/
theorem shortestReturn_incompleteGrammarCylinder :
    shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder = 1 := by
  have hAm := measurableSet_incompleteGrammarCylinder
  refine le_antisymm ?_ (shortestReturn_pos
    (measurePreserving_shift_of_isStationaryProcess isStationaryProcess_incompleteGrammarMeasure)
    hAm measure_incompleteGrammarCylinder_ne_zero)
  rw [shortestReturn_def]
  refine Nat.sInf_le ⟨le_rfl, ?_⟩
  rw [measureReal_def, cond_apply hAm incompleteGrammarMeasure, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    incompleteGrammarMeasure_real_eq
      (hAm.inter (hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1))),
    preimage_incompleteGrammarCylinder_inter_shift_one, measureReal_wordCylinder_base,
    measureReal_incompleteGrammarCylinder]
  positivity

/-- `potentialWell incompleteGrammarMeasure incompleteGrammarCylinder = 498 / 499`. -/
theorem potentialWell_incompleteGrammarCylinder :
    potentialWell incompleteGrammarMeasure incompleteGrammarCylinder = 498 / 499 := by
  have hAm := measurableSet_incompleteGrammarCylinder
  have hone := one_sub_potentialWell_eq
    (measurePreserving_shift_of_isStationaryProcess isStationaryProcess_incompleteGrammarMeasure)
    hAm measure_incompleteGrammarCylinder_ne_zero
  change 1 - potentialWell incompleteGrammarMeasure incompleteGrammarCylinder =
    incompleteGrammarMeasure.real (incompleteGrammarCylinder ∩
      (TauCeti.Probability.shift (Fin 500))^[shortestReturn incompleteGrammarMeasure
        incompleteGrammarCylinder] ⁻¹' incompleteGrammarCylinder) /
      incompleteGrammarMeasure.real incompleteGrammarCylinder at hone
  rw [shortestReturn_incompleteGrammarCylinder,
    incompleteGrammarMeasure_real_eq
      (hAm.inter (hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1))),
    preimage_incompleteGrammarCylinder_inter_shift_one, measureReal_wordCylinder_base,
    measureReal_incompleteGrammarCylinder, pow_succ,
    mul_div_cancel_left₀ _ (by positivity)] at hone
  linarith

private lemma base_escape_forces_101_ne_zero {u : ℕ → Fin 499}
    (hu : u ∈ incompleteGrammarBlockShift ⁻¹' (incompleteGrammarCylinder ∩
      ((TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder)ᶜ)) :
    (∀ j : Fin 101, u j = 0) ∧ u 101 ≠ 0 := by
  have h0 : ∀ j : Fin 101, u j = 0 :=
    (mem_preimage_incompleteGrammarCylinder_iff u).mp hu.1
  refine ⟨h0, fun h101 ↦ hu.2
    ((mem_shift_preimage_incompleteGrammarCylinder_iff u 1).mpr fun j ↦ ?_)⟩
  rcases Nat.lt_or_ge (1 + j.val) 101 with hj | hj
  · exact h0 ⟨1 + j.val, hj⟩
  · rw [show 1 + j.val = 101 by omega]; exact h101

private lemma base_preimage_escape_inter_shift_eq_empty {j : ℕ} (hj2 : 2 ≤ j) (hj101 : j ≤ 101) :
    incompleteGrammarBlockShift ⁻¹' (incompleteGrammarCylinder ∩
      (((TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder)ᶜ ∩
        (TauCeti.Probability.shift (Fin 500))^[j] ⁻¹' incompleteGrammarCylinder)) = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hu0, hu1, huj⟩
  have h101 := (base_escape_forces_101_ne_zero ⟨hu0, hu1⟩).2
  have hz := (mem_shift_preimage_incompleteGrammarCylinder_iff u j).mp huj ⟨101 - j, by omega⟩
  rw [show j + (101 - j) = 101 by omega] at hz
  exact h101 hz

/-- `secondOrderReturnTime incompleteGrammarMeasure incompleteGrammarCylinder = 102`. -/
theorem secondOrderReturnTime_incompleteGrammarCylinder :
    secondOrderReturnTime incompleteGrammarMeasure incompleteGrammarCylinder = 102 := by
  have hAm := measurableSet_incompleteGrammarCylinder
  have hτ1 := shortestReturn_incompleteGrammarCylinder
  have hmem : 102 ∈ escapingReturnSet incompleteGrammarMeasure incompleteGrammarCylinder := by
    let v : Fin 203 → Fin 499 := fun i ↦ if i.val = 101 then 1 else 0
    have hv_sub : wordCylinder v ⊆ incompleteGrammarBlockShift ⁻¹' (incompleteGrammarCylinder ∩
        (((TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder)ᶜ ∩
          (TauCeti.Probability.shift (Fin 500))^[102] ⁻¹' incompleteGrammarCylinder)) := by
      intro u hu
      refine ⟨(mem_preimage_incompleteGrammarCylinder_iff u).mpr fun i ↦ ?_, fun h1 ↦ ?_,
        (mem_shift_preimage_incompleteGrammarCylinder_iff u 102).mpr fun k ↦ ?_⟩
      · simpa [v, show i.val ≠ 101 by omega] using mem_wordCylinder_iff.mp hu ⟨i.val, by omega⟩
      · have hz := (mem_shift_preimage_incompleteGrammarCylinder_iff u 1).mp h1 ⟨100, by decide⟩
        have h101 := mem_wordCylinder_iff.mp hu ⟨101, by omega⟩
        simp only [v, ite_true] at h101
        rw [show (1 : ℕ) + 100 = 101 by decide] at hz; rw [h101] at hz
        exact absurd hz (by decide)
      · simpa [v, show 102 + k.val ≠ 101 by omega] using
          mem_wordCylinder_iff.mp hu ⟨102 + k.val, by omega⟩
    refine mem_escapingReturnSet_iff.mpr ⟨by omega, ?_⟩
    rw [hτ1, measureReal_def, cond_apply hAm incompleteGrammarMeasure, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      incompleteGrammarMeasure_real_eq
        (hAm.inter ((hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1)).compl.inter
          (hAm.preimage (TauCeti.Probability.measurable_shift_iterate 102))))]
    have hv_pos : 0 < incompleteGrammarBaseMeasure.real (wordCylinder v) := by
      rw [measureReal_wordCylinder_base]; positivity
    exact mul_pos (inv_pos.mpr (by rw [measureReal_incompleteGrammarCylinder]; positivity))
      (hv_pos.trans_le (measureReal_mono hv_sub))
  rw [secondOrderReturnTime_def]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨102, hmem⟩ fun j hj ↦ ?_)
  by_contra hlt
  have hgt : 1 < j := hτ1 ▸ mem_escapingReturnSet_gt_shortestReturn hj
  have h0 : (incompleteGrammarMeasure[|incompleteGrammarCylinder]).real
      (((TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder)ᶜ ∩
        ((TauCeti.Probability.shift (Fin 500))^[j] ⁻¹' incompleteGrammarCylinder)) = 0 := by
    rw [measureReal_def, cond_apply hAm incompleteGrammarMeasure, ENNReal.toReal_mul,
      ← measureReal_def, incompleteGrammarMeasure_real_eq
        (hAm.inter ((hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1)).compl.inter
          (hAm.preimage (TauCeti.Probability.measurable_shift_iterate j)))),
      base_preimage_escape_inter_shift_eq_empty (by omega) (by omega), measureReal_empty,
      mul_zero]
  have hpos := (mem_escapingReturnSet_iff.mp hj).2
  rw [hτ1, h0] at hpos; exact lt_irrefl 0 hpos

/-- `phiError incompleteGrammarMeasure incompleteGrammarWord ≤ 2 * μ.real A₀`. -/
theorem phiError_incompleteGrammarWord_le :
    phiError incompleteGrammarMeasure incompleteGrammarWord ≤
      2 * incompleteGrammarMeasure.real incompleteGrammarCylinder := by
  have hcyl : wordCylinder incompleteGrammarWord = incompleteGrammarCylinder := rfl
  have hle := phiError_le incompleteGrammarMeasure incompleteGrammarWord le_rfl
    (by rw [hcyl, secondOrderReturnTime_incompleteGrammarCylinder]; omega)
  rw [hcyl, shortestReturn_incompleteGrammarCylinder, Nat.cast_one, wordSuffix_self,
    hcyl, secondOrderReturnTime_incompleteGrammarCylinder,
    phiMixingCoeff_incompleteGrammarMeasure_eq_zero (by decide), add_zero] at hle
  linarith

/-- `(μ[|A₀]).real (hittingTimeGtReal A₀ 101) = potentialWell μ A₀ = 498 / 499`. -/
theorem cond_hittingTimeGtReal_101_incompleteGrammarCylinder :
    (incompleteGrammarMeasure[|incompleteGrammarCylinder]).real
      (hittingTimeGtReal incompleteGrammarCylinder 101) = 498 / 499 := by
  have hAm := measurableSet_incompleteGrammarCylinder
  have h101 : (101 : ℝ) = ((101 : ℕ) : ℝ) := by norm_num
  have hpre : incompleteGrammarBlockShift ⁻¹'
      (incompleteGrammarCylinder ∩ hittingTimeGtReal incompleteGrammarCylinder ((101 : ℕ) : ℝ)) =
      incompleteGrammarBlockShift ⁻¹'
        (incompleteGrammarCylinder ∩
          hittingTimeGtReal incompleteGrammarCylinder ((1 : ℕ) : ℝ)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, hittingTimeGtReal_natCast, Set.mem_ofPred_eq,
      hittingTime_gt_iff]
    refine ⟨fun ⟨huA, h⟩ ↦ ⟨huA, fun j hj1 hj' ↦ h j hj1 (by omega)⟩, fun ⟨huA, h⟩ ↦ ⟨huA, ?_⟩⟩
    intro j hj1 hj101
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact h 1 le_rfl le_rfl
    · intro hmem
      have hesc : u ∈ incompleteGrammarBlockShift ⁻¹' (incompleteGrammarCylinder ∩
          (((TauCeti.Probability.shift (Fin 500))^[1] ⁻¹' incompleteGrammarCylinder)ᶜ ∩
            (TauCeti.Probability.shift (Fin 500))^[j] ⁻¹' incompleteGrammarCylinder)) :=
        ⟨huA, fun h1 ↦ h 1 le_rfl le_rfl (by simpa [Function.iterate_one] using h1), hmem⟩
      rw [base_preimage_escape_inter_shift_eq_empty hj2 hj101] at hesc
      exact Set.notMem_empty u hesc
  rw [h101, measureReal_def, cond_apply hAm incompleteGrammarMeasure,
    incompleteGrammarMeasure_def, Measure.map_apply measurable_incompleteGrammarBlockShift
      (hAm.inter (measurableSet_hittingTimeGtReal hAm ((101 : ℕ) : ℝ))),
    hpre, ← Measure.map_apply measurable_incompleteGrammarBlockShift
      (hAm.inter (measurableSet_hittingTimeGtReal hAm ((1 : ℕ) : ℝ))),
    ← incompleteGrammarMeasure_def, ← cond_apply hAm incompleteGrammarMeasure, ← measureReal_def,
    hittingTimeGtReal_natCast,
    show ((1 : ℕ) : ℕ∞) = (shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℕ∞)
      by rw [shortestReturn_incompleteGrammarCylinder],
    ← potentialWell_def, potentialWell_incompleteGrammarCylinder]

private def escapeAtEvent (j : ℕ) : Set (ℕ → Fin 499) :=
  Set.pi (Finset.Ico (j - 1) (j + 101))
    (fun m ↦ if m = j - 1 then {(0 : Fin 499)}ᶜ else {0})

private lemma measurableSet_escapeAtEvent (j : ℕ) : MeasurableSet (escapeAtEvent j) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ by
    split_ifs
    · exact (measurableSet_singleton _).compl
    · exact measurableSet_singleton _

private lemma measureReal_escapeAtEvent {j : ℕ} (hj : 1 ≤ j) :
    incompleteGrammarBaseMeasure.real (escapeAtEvent j) =
      (498 / 499 : ℝ) * (1 / 499 : ℝ) ^ 101 := by
  have ht : ∀ m ∈ Finset.Ico (j - 1) (j + 101),
      MeasurableSet (if m = j - 1 then {(0 : Fin 499)}ᶜ else {0}) := fun _ _ ↦ by
    split_ifs
    · exact (measurableSet_singleton _).compl
    · exact measurableSet_singleton _
  rw [escapeAtEvent, incompleteGrammarBaseMeasure_def, measureReal_def,
    Measure.infinitePi_pi _ ht, ENNReal.toReal_prod, Finset.prod_Ico_eq_prod_range,
    show j + 101 - (j - 1) = 102 by omega, Finset.prod_range_succ']
  simp only [add_zero, ↓reduceIte, ← measureReal_def, uniformFin499_real_compl_zero]
  have htail : ∀ x ∈ Finset.range 101,
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 499))).real
        (if j - 1 + (x + 1) = j - 1 then {(0 : Fin 499)}ᶜ else {0}) = (1 / 499 : ℝ) :=
    fun x _ ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ by omega), uniformFin499_real_singleton]
  rw [Finset.prod_congr rfl htail, Finset.prod_const, Finset.card_range, mul_comm]

/-- `incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) ≤
1 - 100 * μ.real A₀`. -/
theorem measureReal_hittingTimeGtReal_101_le :
    incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) ≤
      1 - 100 * incompleteGrammarMeasure.real incompleteGrammarCylinder := by
  have hAm := measurableSet_incompleteGrammarCylinder
  have hdisj : (Finset.Icc 1 101 : Set ℕ).PairwiseDisjoint escapeAtEvent := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have hlt : ∀ {a b : ℕ}, 1 ≤ a → b ≤ 101 → a < b →
        u ∈ escapeAtEvent a → u ∈ escapeAtEvent b → False :=
      fun {a b} ha hb hab hua hub ↦ by
      have h1 := hua (b - 1) (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      have h2 := hub (b - 1) (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
      simp only [show b - 1 ≠ a - 1 by omega, ↓reduceIte, Set.mem_singleton_iff,
        Set.mem_compl_iff] at h1 h2
      exact h2 h1
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt hj₁.1 hj₂.2 h hu₁ hu₂)
      (fun h ↦ hlt hj₂.1 hj₁.2 h hu₂ hu₁)
  have hsub : ⋃ j ∈ Finset.Icc 1 101, escapeAtEvent j ⊆
      (incompleteGrammarBlockShift ⁻¹' hittingTimeGtReal incompleteGrammarCylinder 101)ᶜ := by
    intro u hu
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hu
    obtain ⟨j, ⟨hj1, hj101⟩, hu_j⟩ := hu
    rw [Set.mem_compl_iff, Set.mem_preimage, hittingTimeGtReal_eq, Nat.floor_ofNat,
      Set.mem_ofPred_eq, hittingTime_gt_iff]
    push Not
    refine ⟨j, hj1, hj101,
      (mem_shift_preimage_incompleteGrammarCylinder_iff u j).mpr fun k ↦ ?_⟩
    have hk := hu_j (j + k.val) (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    simpa [show j + k.val ≠ j - 1 by omega] using hk
  have hsum : (101 : ℝ) * (498 / 499 : ℝ) *
        incompleteGrammarMeasure.real incompleteGrammarCylinder ≤
      1 - incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) := by
    have hm_hit : MeasurableSet (incompleteGrammarBlockShift ⁻¹'
        hittingTimeGtReal incompleteGrammarCylinder 101) :=
      (measurableSet_hittingTimeGtReal hAm 101).preimage measurable_incompleteGrammarBlockShift
    have hcomp : incompleteGrammarBaseMeasure.real
        ((incompleteGrammarBlockShift ⁻¹' hittingTimeGtReal incompleteGrammarCylinder 101)ᶜ) =
        1 - incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) := by
      rw [measureReal_compl hm_hit, probReal_univ,
        incompleteGrammarMeasure_real_eq (measurableSet_hittingTimeGtReal hAm 101)]
    rw [← hcomp]
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_biUnion_finset hdisj (fun j _ ↦ measurableSet_escapeAtEvent j),
      Finset.sum_congr rfl fun j hj ↦ measureReal_escapeAtEvent (Finset.mem_Icc.mp hj).1,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, measureReal_incompleteGrammarCylinder]
    norm_num
  have hA_nn : 0 ≤ incompleteGrammarMeasure.real incompleteGrammarCylinder := measureReal_nonneg
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (100 : ℝ) ≤ 101 * (498 / 499)) hA_nn]

/-- Refutation of literal `Proposition \ref{PR}` (`4 * phiError`) without `n_A ≤ n + 1` at
`t = 101` on `incompleteGrammarMeasure`. -/
theorem refutation_literal_proposition_PR_incompleteGrammar :
    4 * phiError incompleteGrammarMeasure incompleteGrammarWord <
      |(incompleteGrammarMeasure[|incompleteGrammarCylinder]).real
          (hittingTimeGtReal incompleteGrammarCylinder 101) -
        potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
          incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101)| := by
  have hApos : 0 < incompleteGrammarMeasure.real incompleteGrammarCylinder := by
    rw [measureReal_incompleteGrammarCylinder]; positivity
  have hhit := measureReal_hittingTimeGtReal_101_le
  rw [cond_hittingTimeGtReal_101_incompleteGrammarCylinder,
    potentialWell_incompleteGrammarCylinder]
  have hle1 :
      incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlo : (498 / 499 : ℝ) * (100 * incompleteGrammarMeasure.real incompleteGrammarCylinder) ≤
      |(498 / 499 : ℝ) - (498 / 499 : ℝ) *
        incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101)| := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have herr := phiError_incompleteGrammarWord_le
  linarith

/-- Refutation of literal `Theorem \ref{theo:correct}`(2) with Remark 4 constants
(`n₀ = hittingApproxThreshold incompleteGrammarMeasure 1 = 1`, `C₄ = 14`) when `n_A > n + 1`. -/
theorem refutation_literal_remark4_phi_incompleteGrammar :
    hittingApproxThreshold incompleteGrammarMeasure 1 = 1 ∧
      (shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℝ) ≤ 101 ∧
      (101 : ℝ) ≤ (2 * incompleteGrammarMeasure.real incompleteGrammarCylinder)⁻¹ ∧
      phiSmallRetConst * phiError incompleteGrammarMeasure incompleteGrammarWord <
        |(incompleteGrammarMeasure[|incompleteGrammarCylinder]).real
            (hittingTimeGtReal incompleteGrammarCylinder 101) -
          potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
            Real.exp (-potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
              incompleteGrammarMeasure.real incompleteGrammarCylinder *
              ((101 : ℝ) -
                (shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℝ)))| := by
  have hA_eq := measureReal_incompleteGrammarCylinder
  have hApos : 0 < incompleteGrammarMeasure.real incompleteGrammarCylinder := by
    rw [hA_eq]; positivity
  have h101_le : (101 : ℝ) ≤ (2 * incompleteGrammarMeasure.real incompleteGrammarCylinder)⁻¹ := by
    rw [hA_eq, ← one_div, le_div_iff₀ (by positivity)]
    have hpow : (202 : ℝ) ≤ (499 : ℝ) ^ 101 := le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 499) (by decide : 1 ≤ 101))
    calc (101 : ℝ) * (2 * (1 / 499 : ℝ) ^ 101) = 202 / (499 : ℝ) ^ 101 := by
          rw [div_pow, one_pow]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hpow
  refine ⟨hittingApproxThreshold_incompleteGrammarMeasure, by
    rw [shortestReturn_incompleteGrammarCylinder]; norm_num, h101_le, ?_⟩
  rw [cond_hittingTimeGtReal_101_incompleteGrammarCylinder,
    potentialWell_incompleteGrammarCylinder, shortestReturn_incompleteGrammarCylinder,
    Nat.cast_one]
  set μA := incompleteGrammarMeasure.real incompleteGrammarCylinder
  set x : ℝ := (498 / 499 : ℝ) * μA * ((101 : ℝ) - 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have hx_le : x ≤ 101 * μA := by dsimp [x]; nlinarith
    have h2μ : (101 : ℝ) * (2 * μA) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h101_le (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    linarith
  have hexp_le : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  have h1_sub : x / 2 ≤ 1 - Real.exp (-x) := by
    have h1x : (1 + x)⁻¹ ≤ 1 - x / 2 := by rw [← one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hdiff_ge : (498 / 499 : ℝ) * (x / 2) ≤
      |(498 / 499 : ℝ) - (498 / 499 : ℝ) * Real.exp (-(498 / 499 : ℝ) * μA * (101 - 1))| := by
    rw [show -(498 / 499 : ℝ) * μA * (101 - 1) = -x by dsimp [x]; ring,
      abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)])]
    nlinarith
  have herr := phiError_incompleteGrammarWord_le
  rw [phiSmallRetConst_def]
  linarith [show (49 : ℝ) * μA ≤ (498 / 499 : ℝ) * (x / 2) by dsimp [x]; nlinarith]

/-- Confirmation that the repaired `repairedPhiError` small-$t$ hitting and return bounds hold at
`w₀ = incompleteGrammarWord` and `t = 101`. -/
theorem repaired_phi_bounds_hold_incompleteGrammar :
    |incompleteGrammarMeasure.real (hittingTimeGtReal incompleteGrammarCylinder 101) -
        Real.exp (-potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
          incompleteGrammarMeasure.real incompleteGrammarCylinder * 101)| ≤
      phiSmallHitConst *
        ((shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℝ) *
          incompleteGrammarMeasure.real incompleteGrammarCylinder +
          101 * incompleteGrammarMeasure.real incompleteGrammarCylinder *
            repairedPhiError incompleteGrammarMeasure incompleteGrammarWord) ∧
    |(incompleteGrammarMeasure[|incompleteGrammarCylinder]).real
          (hittingTimeGtReal incompleteGrammarCylinder 101) -
        potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
          Real.exp (-potentialWell incompleteGrammarMeasure incompleteGrammarCylinder *
            incompleteGrammarMeasure.real incompleteGrammarCylinder * ((101 : ℝ) -
              (shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℝ)))| ≤
      phiSmallRetConst * repairedPhiError incompleteGrammarMeasure incompleteGrammarWord := by
  have hAlt : incompleteGrammarMeasure.real incompleteGrammarCylinder < 1 := by
    rw [measureReal_incompleteGrammarCylinder]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by decide)
  have h101_le : (101 : ℝ) ≤ (2 * incompleteGrammarMeasure.real incompleteGrammarCylinder)⁻¹ :=
    refutation_literal_remark4_phi_incompleteGrammar.2.2.1
  have hτ_le : (shortestReturn incompleteGrammarMeasure incompleteGrammarCylinder : ℝ) ≤ 101 :=
    refutation_literal_remark4_phi_incompleteGrammar.2.1
  exact ⟨abs_hittingTimeGtReal_sub_exp_le_phi_small_repaired
      isStationaryProcess_incompleteGrammarMeasure isProcessPhiMixing_incompleteGrammarMeasure
      le_rfl incompleteGrammarWord measure_incompleteGrammarCylinder_ne_zero hAlt
      (by norm_num) h101_le,
    abs_cond_hittingTimeGtReal_sub_exp_le_phi_small_repaired
      isStationaryProcess_incompleteGrammarMeasure isProcessPhiMixing_incompleteGrammarMeasure
      le_rfl incompleteGrammarWord measure_incompleteGrammarCylinder_ne_zero hAlt hτ_le h101_le⟩

end Papers.arxiv_2101_12381

end
