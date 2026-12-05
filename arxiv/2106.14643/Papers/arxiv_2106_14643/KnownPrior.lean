module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14643.Defs

import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Known Biased Priors Against Limited Adversaries

Formalization of Section 4.1 (posterior well-posedness, biased inference costs, finiteness
thresholds, and Problem 1 existence) and Section 3.2 direct-release feasibility of
Duan–Xu–Yan–Topcu (`arXiv:2106.14643v1`) under standard Lean axioms.

## Main declarations

- Well-posedness of the biased posterior: `posteriorWellDefined_of_assump2a`,
  `wellPosedPosterior_iff_assump2a`.
- Conditional KL divergence and biased adversary cost decompositions: `condKLDiv`,
  `condKLDiv_nonneg_real`, `condKLDiv_self`, `condKLDiv_eq_ofReal`, `toReal_condKLDiv`,
  `adOptPriorCost_eq`, `adPostCost_eq`, `adPostCost_eq_tsum_of_assump2a`,
  `optPriorCost_le_adOptPriorCost`, `postCost_le_adPostCost`,
  `optPriorCostReal_le_adOptPriorCostReal`, `postCostReal_le_adPostCostReal`,
  `adLeakageReal_eq_klDiv_sub_klDiv`.
- Finiteness and well-definedness characterizations: `adOptPriorCost_ne_top_iff`,
  `forall_adPostCost_ne_top_iff`, `IsWellDefinedLeakage`, `IsWellDefinedFiniteLeakage`,
  `forall_isWellDefinedFiniteLeakage_iff`, `exists_adLeakageEReal_eq_bot`.
- Privacy-utility trade-off optimization against a known biased adversary: `IsProblem1Optimal`,
  `exists_feasibleMapping`, `exists_problem1_optimal`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Section 3.2: universal feasibility of `\eqref{eq:constraintdis}` via
  direct release (`exists_feasibleMapping`).
- Section 4.1:
  - Lemma 1: `wellPosedPosterior_iff_assump2a`.
  - Theorem 1 (`\label{thm:cost}`, `\eqref{eq:costimperfect_0}`, `\eqref{eq:costimperfect_z}`,
    `\eqref{eq:leakageimperfect}`): `condKLDiv`, `adOptPriorCost_eq`, `adPostCost_eq`, cost
    comparison inequalities, `adLeakageReal_eq_klDiv_sub_klDiv`.
  - Lemma 2: `adOptPriorCost_ne_top_iff`,
    `forall_adPostCost_ne_top_iff`, `forall_isWellDefinedFiniteLeakage_iff`,
    `exists_adLeakageEReal_eq_bot`.
  - Problem 1: `IsProblem1Optimal`, `exists_problem1_optimal`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2106_14643

noncomputable section

/-! ### Well-posedness of the biased posterior -/

section WellPosedness

variable {X Y Z : Type*}

/-- Under `Assump2a phatXY`, the biased posterior `condXGivenZ phatXY m z` is well-defined under
every privacy mapping `m`. -/
theorem posteriorWellDefined_of_assump2a {pXY phatXY : PMF (X × Y)} (h2a : Assump2a phatXY)
    (m : DiscreteChannel Y Z) : PosteriorWellDefined pXY phatXY m := by
  intro z hz
  rw [margZ_def, channelOutputPMF_def, PMF.bind_apply] at hz ⊢
  by_contra hsum0
  apply hz
  refine tsum_eq_zero_iff.mpr fun y ↦ ?_
  have hterm0 := (tsum_eq_zero_iff.mp hsum0) y
  rcases mul_eq_zero.mp hterm0 with hy0 | hm0
  · exact absurd hy0 ((assump2a_def phatXY |>.1 h2a) y)
  · simp [hm0]

/-- Biased posterior well-definedness holds under every privacy mapping `m` iff the biased
useful-variable marginal has full support on `Y`. -/
theorem wellPosedPosterior_iff_assump2a (ι : Y ↪ Z) {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) :
    (∀ m : DiscreteChannel Y Z, PosteriorWellDefined pXY phatXY m) ↔ Assump2a phatXY := by
  classical
  refine ⟨fun hwell y' ↦ ?_, fun h2a m ↦ posteriorWellDefined_of_assump2a h2a m⟩
  by_contra hy'0
  obtain ⟨y'', hy''⟩ := (margY phatXY).support_nonempty
  have hne : y'' ≠ y' := by
    intro heq
    rw [heq] at hy''
    exact hy'' hy'0
  let m : DiscreteChannel Y Z :=
    fun y ↦ if y = y' then PMF.pure (ι y') else PMF.pure (ι y'')
  have hm_ne : margZ pXY m (ι y') ≠ 0 := by
    rw [margZ_def, channelOutputPMF_def, PMF.bind_apply]
    intro hsum0
    have hterm0 := (tsum_eq_zero_iff.mp hsum0) y'
    simp only [m, ite_true, PMF.pure_apply_self, mul_one] at hterm0
    exact (assump1_def pXY |>.1 h1).2 y' hterm0
  have hm_hat0 : margZ phatXY m (ι y') = 0 := by
    rw [margZ_def, channelOutputPMF_def, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    by_cases hy : y = y'
    · subst hy
      simp [hy'0]
    · have hinj : ι y' ≠ ι y'' := fun h ↦ hne (ι.injective h).symm
      simp [m, hy, PMF.pure_apply, hinj]
  exact hwell m (ι y') hm_ne hm_hat0

end WellPosedness

/-! ### Conditional KL divergence and biased adversary inference costs -/

section ConditionalKLAndCosts

variable {X Y Z : Type*}

/-- Conditional Kullback–Leibler divergence `\mathcal{KL}(p_{X|Z} \Vert \hat{p}_{X|Z})`
weighted by `margZ pXY m z`, taking value `⊤` if some `z` has `margZ pXY m z ≠ 0` and
`margZ phatXY m z = 0`. -/
def condKLDiv (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : ℝ≥0∞ := by
  classical
  let _ : MeasurableSpace X := ⊤
  exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
    else if hzh : margZ phatXY m z = 0 then ⊤
    else margZ pXY m z *
      klDiv (condXGivenZ pXY m z hz).toMeasure (condXGivenZ phatXY m z hzh).toMeasure

/-- Definitional unfolding of `condKLDiv`. -/
lemma condKLDiv_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    condKLDiv pXY phatXY m = by
      classical
      let _ : MeasurableSpace X := ⊤
      exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
        else if hzh : margZ phatXY m z = 0 then ⊤
        else margZ pXY m z *
          klDiv (condXGivenZ pXY m z hz).toMeasure (condXGivenZ phatXY m z hzh).toMeasure := rfl

/-- Real-valued nonnegativity of `condKLDiv`. -/
theorem condKLDiv_nonneg_real (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    0 ≤ (condKLDiv pXY phatXY m).toReal :=
  ENNReal.toReal_nonneg

/-- At `phatXY = pXY`, `condKLDiv pXY pXY m` vanishes. -/
@[simp, grind =]
theorem condKLDiv_self (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    condKLDiv pXY pXY m = 0 := by
  classical
  let _ : MeasurableSpace X := ⊤
  rw [condKLDiv_def]
  refine tsum_eq_zero_iff.mpr fun z ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · simp [hz]
  · simp [hz]

private lemma condXGivenZ_support_subset_of_joint {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {z : Z} (hz : margZ pXY m z ≠ 0) (hzh : margZ phatXY m z ≠ 0)
    (hsupp : ∀ x : X, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    (condXGivenZ pXY m z hz).support ⊆ (condXGivenZ phatXY m z hzh).support := by
  intro x hx
  rw [PMF.mem_support_iff, condXGivenZ_apply] at hx ⊢
  have hxz : jointXZ pXY m (x, z) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  exact ENNReal.div_ne_zero.2 ⟨hsupp x hxz, (margZ phatXY m).apply_ne_top z⟩

private lemma jointXZ_support_of_assump2c {pXY phatXY : PMF (X × Y)}
    (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) (x : X) (z : Z)
    (hxz : jointXZ pXY m (x, z) ≠ 0) : jointXZ phatXY m (x, z) ≠ 0 := by
  rw [jointXZ_apply_tsum] at hxz ⊢
  intro hsum0
  apply hxz
  refine tsum_eq_zero_iff.mpr fun y ↦ ?_
  have hy0 := (tsum_eq_zero_iff.mp hsum0) y
  rcases mul_eq_zero.mp hy0 with hhat | hm
  · have hp0 : pXY (x, y) = 0 := by
      by_contra hne
      exact (assump2c_def pXY phatXY |>.1 h2c) x y hne hhat
    simp [hp0]
  · simp [hm]

private lemma posteriorWellDefined_of_assump2c [Finite X] {pXY phatXY : PMF (X × Y)}
    (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    PosteriorWellDefined pXY phatXY m := by
  let _ : Fintype X := Fintype.ofFinite X
  intro z hz
  rw [margZ_apply_eq_sum_jointXZ] at hz ⊢
  intro hsum0
  apply hz
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hx0 := Finset.sum_eq_zero_iff.mp hsum0 x (Finset.mem_univ x)
  by_contra hne
  exact jointXZ_support_of_assump2c h2c m x z hne hx0

private lemma margZ_ne_zero_of_jointXZ [Finite X] {pXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    margZ pXY m z ≠ 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [margZ_apply_eq_sum_jointXZ]
  intro h0
  exact hxz (Finset.sum_eq_zero_iff.mp h0 x (Finset.mem_univ x))

private lemma toMeasure_ac_of_support_subset [MeasurableSpace X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) : p.toMeasure ≪ q.toMeasure :=
  Measure.AbsolutelyContinuous.mk fun s hs hq0 ↦ by
    rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hq0
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hq0 x
      have hpx : p x = 0 := by
        by_contra hne
        exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma toReal_klDiv_pmf_eq_sum [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  rw [toReal_klDiv_of_measure_eq (toMeasure_ac_of_support_subset hsub) (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpx : p x = 0
  · simp [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x), hpx]
  · have hq_meas : q.toMeasure {x} ≠ 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsub ((p.mem_support_iff x).2 hpx)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hq_meas (measure_ne_top _ _),
      Measure.real, Measure.real,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma klDiv_pmf_ne_top [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) : klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
  klDiv_ne_top (toMeasure_ac_of_support_subset hsub) Integrable.of_finite

/-- Under `PosteriorWellDefined` and joint `(X, Z)` support inclusion on finite alphabets,
`condKLDiv pXY phatXY m` equals `ENNReal.ofReal (adPostCostReal pXY phatXY m - postCostReal pXY m)`.
-/
theorem condKLDiv_eq_ofReal [Fintype X] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} (hwell : PosteriorWellDefined pXY phatXY m)
    (hsupp : ∀ x : X, ∀ z : Z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    condKLDiv pXY phatXY m =
      ENNReal.ofReal (adPostCostReal pXY phatXY m - postCostReal pXY m) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let term : Z → ℝ := fun z ↦
    if hz : margZ pXY m z = 0 then 0
    else if hzh : margZ phatXY m z = 0 then 0
    else (margZ pXY m z).toReal *
      (klDiv (condXGivenZ pXY m z hz).toMeasure (condXGivenZ phatXY m z hzh).toMeasure).toReal
  have hterm_nn : ∀ z : Z, 0 ≤ term z := fun z ↦ by
    dsimp [term]
    split_ifs <;> [exact le_rfl; exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg]
  have hcond_eq : condKLDiv pXY phatXY m = ENNReal.ofReal (∑ z : Z, term z) := by
    rw [condKLDiv_def, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hterm_nn z]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : margZ pXY m z = 0
    · simp [term, hz]
    · have hzh : margZ phatXY m z ≠ 0 := hwell z hz
      have hfin : klDiv (condXGivenZ pXY m z hz).toMeasure
          (condXGivenZ phatXY m z hzh).toMeasure ≠ ⊤ :=
        klDiv_pmf_ne_top (condXGivenZ_support_subset_of_joint hz hzh fun x ↦ hsupp x z)
      simp only [term, dite_eq_right hz, dite_eq_right hzh]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((margZ pXY m).apply_ne_top z), ENNReal.ofReal_toReal hfin]
  have hdiff_eq : adPostCostReal pXY phatXY m - postCostReal pXY m = ∑ z : Z, term z := by
    rw [adPostCostReal_def, Finset.sum_comm, postCostReal_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : margZ pXY m z = 0
    · have hxz0 : ∀ x : X, jointXZ pXY m (x, z) = 0 := fun x ↦ by
        by_contra hne
        exact (margZ_ne_zero_of_jointXZ hne) hz
      simp [term, hz, hxz0]
    · have hzh : margZ phatXY m z ≠ 0 := hwell z hz
      have hsub := condXGivenZ_support_subset_of_joint hz hzh fun x ↦ hsupp x z
      dsimp only [term]
      rw [dite_eq_right hz, dite_eq_right hz, dite_eq_right hzh, toReal_klDiv_pmf_eq_sum hsub,
        pmfShannonEntropyReal_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxz : jointXZ pXY m (x, z) = 0
      · have hc0 : condXGivenZ pXY m z hz x = 0 := by simp [condXGivenZ_apply, hxz]
        simp [hxz, hc0]
      · have hxz_hat : jointXZ phatXY m (x, z) ≠ 0 := hsupp x z hxz
        have hz_pos : 0 < (margZ pXY m z).toReal :=
          ENNReal.toReal_pos hz ((margZ pXY m).apply_ne_top z)
        have hzh_pos : 0 < (margZ phatXY m z).toReal :=
          ENNReal.toReal_pos hzh ((margZ phatXY m).apply_ne_top z)
        have hxz_pos : 0 < (jointXZ pXY m (x, z)).toReal :=
          ENNReal.toReal_pos hxz ((jointXZ pXY m).apply_ne_top (x, z))
        have hxzh_pos : 0 < (jointXZ phatXY m (x, z)).toReal :=
          ENNReal.toReal_pos hxz_hat ((jointXZ phatXY m).apply_ne_top (x, z))
        rw [toReal_condXGivenZ_apply, toReal_condXGivenZ_apply, Real.negMulLog_def]
        dsimp only
        rw [Real.log_div (div_pos hxz_pos hz_pos).ne' (div_pos hxzh_pos hzh_pos).ne',
          Real.log_div hzh_pos.ne' hxzh_pos.ne', Real.log_div hxz_pos.ne' hz_pos.ne',
          Real.log_div hxzh_pos.ne' hzh_pos.ne']
        have hcancel : (margZ pXY m z).toReal *
            ((jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal) =
            (jointXZ pXY m (x, z)).toReal := mul_div_cancel₀ _ hz_pos.ne'
        calc (jointXZ pXY m (x, z)).toReal *
              (Real.log (margZ phatXY m z).toReal - Real.log (jointXZ phatXY m (x, z)).toReal) -
            (margZ pXY m z).toReal *
              (-((jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal) *
                (Real.log (jointXZ pXY m (x, z)).toReal - Real.log (margZ pXY m z).toReal))
            = (jointXZ pXY m (x, z)).toReal *
                (Real.log (margZ phatXY m z).toReal - Real.log (jointXZ phatXY m (x, z)).toReal) +
              ((margZ pXY m z).toReal *
                ((jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal)) *
                (Real.log (jointXZ pXY m (x, z)).toReal - Real.log (margZ pXY m z).toReal) := by
              ring
          _ = (jointXZ pXY m (x, z)).toReal *
                (Real.log (margZ phatXY m z).toReal - Real.log (jointXZ phatXY m (x, z)).toReal) +
              (jointXZ pXY m (x, z)).toReal *
                (Real.log (jointXZ pXY m (x, z)).toReal - Real.log (margZ pXY m z).toReal) := by
              rw [hcancel]
          _ = ((margZ pXY m z).toReal *
                ((jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal)) *
                (Real.log (jointXZ pXY m (x, z)).toReal - Real.log (margZ pXY m z).toReal -
                  (Real.log (jointXZ phatXY m (x, z)).toReal -
                    Real.log (margZ phatXY m z).toReal)) := by
              rw [hcancel]; ring
          _ = (margZ pXY m z).toReal *
                ((jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal *
                  (Real.log (jointXZ pXY m (x, z)).toReal - Real.log (margZ pXY m z).toReal -
                    (Real.log (jointXZ phatXY m (x, z)).toReal -
                      Real.log (margZ phatXY m z).toReal))) := by
              ring
  rw [hcond_eq, hdiff_eq]

/-- The extended-real adversary prior cost equals the optimal prior cost plus the prior KL
divergence. -/
theorem adOptPriorCost_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    (pXY phatXY : PMF (X × Y)) :
    adOptPriorCost pXY phatXY =
      optPriorCost (margX pXY) + klDiv (margX pXY).toMeasure (margX phatXY).toMeasure := by
  rw [adOptPriorCost_def, priorCost_def, optPriorCost_def,
    pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv]

/-- The extended-real adversary posterior cost equals the optimal posterior cost plus the
conditional KL divergence `condKLDiv pXY phatXY m`. -/
theorem adPostCost_eq (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    adPostCost pXY phatXY m = postCost pXY m + condKLDiv pXY phatXY m := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [adPostCost_def, postCost_def, condKLDiv_def, ← tsum_add]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · simp [hz]
  · by_cases hzh : margZ phatXY m z = 0
    · simp [hz, hzh]
    · simp only [dite_eq_right hz, dite_eq_right hzh, optCondCostAt_def,
        pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, mul_add]

/-- Under `Assump2a phatXY`, the biased posterior `condXGivenZ phatXY m z` is everywhere
well-defined on `margZ pXY m z ≠ 0`, and `adPostCost pXY phatXY m` expands without singular
branches. -/
theorem adPostCost_eq_tsum_of_assump2a {pXY phatXY : PMF (X × Y)}
    (h2a : Assump2a phatXY) (m : DiscreteChannel Y Z) :
    adPostCost pXY phatXY m =
      let _ : MeasurableSpace X := ⊤
      postCost pXY m + ∑' z : Z, if hz : margZ pXY m z = 0 then 0
        else margZ pXY m z * klDiv (condXGivenZ pXY m z hz).toMeasure
          (condXGivenZ phatXY m z
            (posteriorWellDefined_of_assump2a h2a m z hz)).toMeasure := by
  classical
  let _ : MeasurableSpace X := ⊤
  have hwell := posteriorWellDefined_of_assump2a (pXY := pXY) h2a m
  rw [adPostCost_eq, condKLDiv_def]
  congr 1
  refine tsum_congr fun z ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · rw [dite_eq_left hz, dite_eq_left hz]
  · rw [dite_eq_right hz, dite_eq_right (hwell z hz), dite_eq_right hz]

/-- Prior cost comparison inequality in `ℝ≥0∞`: `optPriorCost (margX pXY) ≤ adOptPriorCost pXY
phatXY`. -/
theorem optPriorCost_le_adOptPriorCost (pXY phatXY : PMF (X × Y)) :
    optPriorCost (margX pXY) ≤ adOptPriorCost pXY phatXY := by
  rw [adOptPriorCost_def]
  exact optPriorCost_le_priorCost (margX pXY) (margX phatXY)

/-- When `phatXY = pXY`, `adOptPriorCost pXY pXY = optPriorCost (margX pXY)`. -/
@[simp, grind =]
theorem adOptPriorCost_self (pXY : PMF (X × Y)) :
    adOptPriorCost pXY pXY = optPriorCost (margX pXY) := by
  rw [adOptPriorCost_def, priorCost_def, optPriorCost_def, pmfCrossEntropy_self]

/-- Posterior cost comparison inequality in `ℝ≥0∞`: `postCost pXY m ≤ adPostCost pXY phatXY m`.
-/
theorem postCost_le_adPostCost (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    postCost pXY m ≤ adPostCost pXY phatXY m := by
  rw [adPostCost_eq]
  exact le_self_add

/-- When `phatXY = pXY`, `adPostCost pXY pXY m = postCost pXY m`. -/
@[simp, grind =]
theorem adPostCost_self (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    adPostCost pXY pXY m = postCost pXY m := by
  rw [adPostCost_eq, condKLDiv_self, add_zero]

/-- Real-valued prior cost comparison inequality under `Assump2b phatXY`:
`optPriorCostReal (margX pXY) ≤ adOptPriorCostReal pXY phatXY`. -/
theorem optPriorCostReal_le_adOptPriorCostReal [Fintype X] {pXY phatXY : PMF (X × Y)}
    (h2b : Assump2b phatXY) :
    optPriorCostReal (margX pXY) ≤ adOptPriorCostReal pXY phatXY := by
  have hsub : (margX pXY).support ⊆ (margX phatXY).support := fun x _ ↦
    (margX phatXY).mem_support_iff x |>.2 ((assump2b_def phatXY |>.1 h2b) x)
  have hfin : adOptPriorCost pXY phatXY ≠ ⊤ := by
    rw [adOptPriorCost_def, priorCost_eq_ofReal hsub]
    exact ENNReal.ofReal_ne_top
  rw [← toReal_optPriorCost, adOptPriorCostReal_def, ← toReal_priorCost hsub,
    ← adOptPriorCost_def]
  exact ENNReal.toReal_mono hfin (optPriorCost_le_adOptPriorCost pXY phatXY)

/-- When `phatXY = pXY`, `adOptPriorCostReal pXY pXY = optPriorCostReal (margX pXY)`. -/
@[simp, grind =]
theorem adOptPriorCostReal_self [Fintype X] (pXY : PMF (X × Y)) :
    adOptPriorCostReal pXY pXY = optPriorCostReal (margX pXY) := by
  rw [← toReal_optPriorCost, ← adOptPriorCost_self pXY, adOptPriorCost_def,
    toReal_priorCost subset_rfl, adOptPriorCostReal_def]

/-- Real-valued posterior cost comparison inequality under `Assump2c pXY phatXY`:
`postCostReal pXY m ≤ adPostCostReal pXY phatXY m`. -/
theorem postCostReal_le_adPostCostReal [Fintype X] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    postCostReal pXY m ≤ adPostCostReal pXY phatXY m := by
  have hwell := posteriorWellDefined_of_assump2c h2c m
  have hsupp : ∀ x z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0 :=
    fun x z ↦ jointXZ_support_of_assump2c h2c m x z
  have hfin : adPostCost pXY phatXY m ≠ ⊤ := by
    rw [adPostCost_eq_ofReal hwell hsupp]
    exact ENNReal.ofReal_ne_top
  rw [← toReal_postCost, ← toReal_adPostCost hwell hsupp]
  exact ENNReal.toReal_mono hfin (postCost_le_adPostCost pXY phatXY m)

/-- When `phatXY = pXY`, `adPostCostReal pXY pXY m = postCostReal pXY m`. -/
@[simp, grind =]
theorem adPostCostReal_self [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    adPostCostReal pXY pXY m = postCostReal pXY m := by
  rw [← toReal_postCost, ← adPostCost_self pXY m,
    toReal_adPostCost (fun _ hz ↦ hz) (fun _ _ h ↦ h)]

/-- Real-valued bridge `(condKLDiv pXY phatXY m).toReal = adPostCostReal pXY phatXY m -
postCostReal pXY m` under `PosteriorWellDefined` and joint `(X, Z)` support inclusion. -/
theorem toReal_condKLDiv [Fintype X] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} (hwell : PosteriorWellDefined pXY phatXY m)
    (hsupp : ∀ x : X, ∀ z : Z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    (condKLDiv pXY phatXY m).toReal = adPostCostReal pXY phatXY m - postCostReal pXY m := by
  have hfin_ad : adPostCost pXY phatXY m ≠ ⊤ := by
    rw [adPostCost_eq_ofReal hwell hsupp]
    exact ENNReal.ofReal_ne_top
  have hfin_post : postCost pXY m ≠ ⊤ := by
    rw [postCost_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  have hfin_kl : condKLDiv pXY phatXY m ≠ ⊤ := by
    have hle : condKLDiv pXY phatXY m ≤ adPostCost pXY phatXY m := by
      rw [adPostCost_eq]
      exact le_add_self
    exact ne_top_of_le_ne_top hfin_ad hle
  have hsum := congrArg ENNReal.toReal (adPostCost_eq pXY phatXY m)
  rw [ENNReal.toReal_add hfin_post hfin_kl, toReal_adPostCost hwell hsupp, toReal_postCost] at hsum
  linarith

/-- When `phatXY = pXY`, `adLeakageReal pXY pXY m = infoLeakage pXY m`. -/
@[simp, grind =]
theorem adLeakageReal_self [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    adLeakageReal pXY pXY m = infoLeakage pXY m := by
  rw [adLeakageReal_def, adOptPriorCostReal_self, adPostCostReal_self, infoLeakage_def]

/-- KL-divergence difference formula for real-valued adversary information leakage `\hat{L}` under
`Assump1 pXY` and `Assump2c pXY phatXY`. -/
theorem adLeakageReal_eq_klDiv_sub_klDiv [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (m : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY m =
      (klDiv (jointXZ pXY m).toMeasure (jointProdXZ phatXY phatXY m).toMeasure).toReal -
        (klDiv (jointXZ pXY m).toMeasure (jointXZ phatXY m).toMeasure).toReal := by
  obtain ⟨_, h2b⟩ := assump2c_implies_assump2a_and_assump2b h1 h2c
  have hsupp_xz : ∀ x z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0 :=
    fun x z ↦ jointXZ_support_of_assump2c h2c m x z
  have hsub_xz : (jointXZ pXY m).support ⊆ (jointXZ phatXY m).support := fun ⟨x, z⟩ hxz ↦
    ((jointXZ phatXY m).mem_support_iff (x, z)).2
      (hsupp_xz x z (((jointXZ pXY m).mem_support_iff (x, z)).1 hxz))
  have hsub_prod : (jointXZ pXY m).support ⊆ (jointProdXZ phatXY phatXY m).support := by
    rintro ⟨x, z⟩ hxz
    have hxz' : jointXZ pXY m (x, z) ≠ 0 := ((jointXZ pXY m).mem_support_iff (x, z)).1 hxz
    have hz_true : margZ pXY m z ≠ 0 := margZ_ne_zero_of_jointXZ hxz'
    have hz_hat : margZ phatXY m z ≠ 0 :=
      (posteriorWellDefined_of_assump2c h2c m) z hz_true
    have hx_hat : margX phatXY x ≠ 0 := (assump2b_def phatXY |>.1 h2b) x
    rw [PMF.mem_support_iff, jointProdXZ_apply]
    exact mul_ne_zero hx_hat hz_hat
  rw [toReal_klDiv_of_measure_eq (toMeasure_ac_of_support_subset hsub_prod) (by simp),
    toReal_klDiv_of_measure_eq (toMeasure_ac_of_support_subset hsub_xz) (by simp),
    integral_fintype (f := llr (jointXZ pXY m).toMeasure (jointProdXZ phatXY phatXY m).toMeasure)
      (μ := (jointXZ pXY m).toMeasure) Integrable.of_finite,
    integral_fintype (f := llr (jointXZ pXY m).toMeasure (jointXZ phatXY m).toMeasure)
      (μ := (jointXZ pXY m).toMeasure) Integrable.of_finite,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  have hprior : (∑ x : X, -(margX pXY x).toReal * Real.log (margX phatXY x).toReal) =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal * (-Real.log (margX phatXY x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul]
    have hm : (margX pXY x).toReal = ∑ z : Z, (jointXZ pXY m (x, z)).toReal := by
      rw [← map_fst_jointXZ pXY m, PMF.map_fst_apply_fintype,
        ENNReal.toReal_sum fun z _ ↦ (jointXZ pXY m).apply_ne_top (x, z)]
    rw [hm]; ring
  rw [adLeakageReal_def, adOptPriorCostReal_def, priorCostReal_def, adPostCostReal_def, hprior,
    ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [Measure.real,
      (jointXZ pXY m).toMeasure_apply_singleton (x, z) (measurableSet_singleton _), hxz]
  · have hxz_hat : jointXZ phatXY m (x, z) ≠ 0 := hsupp_xz x z hxz
    have hz_true : margZ pXY m z ≠ 0 := margZ_ne_zero_of_jointXZ hxz
    have hz_hat : margZ phatXY m z ≠ 0 := (posteriorWellDefined_of_assump2c h2c m) z hz_true
    have hx_hat : margX phatXY x ≠ 0 := (assump2b_def phatXY |>.1 h2b) x
    have hprod_ne : (jointProdXZ phatXY phatXY m).toMeasure {(x, z)} ≠ 0 := by
      rw [(jointProdXZ phatXY phatXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
        jointProdXZ_apply]
      exact mul_ne_zero hx_hat hz_hat
    have hxz_hat_meas : (jointXZ phatXY m).toMeasure {(x, z)} ≠ 0 := by
      rwa [(jointXZ phatXY m).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (x, z) hprod_ne (measure_ne_top _ _),
      Measure.llr_eq_log_real_div_real_singleton _ _ (x, z) hxz_hat_meas (measure_ne_top _ _),
      Measure.real, Measure.real, Measure.real,
      (jointXZ pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (jointProdXZ phatXY phatXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (jointXZ phatXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      toReal_jointProdXZ_apply]
    have hxz_pos : 0 < (jointXZ pXY m (x, z)).toReal :=
      ENNReal.toReal_pos hxz ((jointXZ pXY m).apply_ne_top (x, z))
    have hxzh_pos : 0 < (jointXZ phatXY m (x, z)).toReal :=
      ENNReal.toReal_pos hxz_hat ((jointXZ phatXY m).apply_ne_top (x, z))
    have hx_pos : 0 < (margX phatXY x).toReal :=
      ENNReal.toReal_pos hx_hat ((margX phatXY).apply_ne_top x)
    have hz_pos : 0 < (margZ phatXY m z).toReal :=
      ENNReal.toReal_pos hz_hat ((margZ phatXY m).apply_ne_top z)
    rw [Real.log_div hxz_pos.ne' (mul_pos hx_pos hz_pos).ne',
      Real.log_div hxz_pos.ne' hxzh_pos.ne', Real.log_div hz_pos.ne' hxzh_pos.ne',
      Real.log_mul hx_pos.ne' hz_pos.ne']
    ring

end ConditionalKLAndCosts

/-! ### Necessary and sufficient conditions for finite costs and leakage -/

section InfiniteCosts

variable {X Y Z : Type*}

/-- Well-definedness predicate for the limited adversary's leakage: the biased posterior is
well-defined under `m` and the biased `X`-marginal has full support. -/
def IsWellDefinedLeakage (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : Prop :=
  PosteriorWellDefined pXY phatXY m ∧ Assump2b phatXY

/-- Definitional unfolding of `IsWellDefinedLeakage`. -/
lemma isWellDefinedLeakage_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    IsWellDefinedLeakage pXY phatXY m ↔ PosteriorWellDefined pXY phatXY m ∧ Assump2b phatXY :=
  Iff.rfl

/-- Combined well-definedness and finiteness predicate for the limited adversary's leakage under
privacy mapping `m`. -/
def IsWellDefinedFiniteLeakage (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : Prop :=
  PosteriorWellDefined pXY phatXY m ∧ Assump2b phatXY ∧
    adOptPriorCost pXY phatXY ≠ ⊤ ∧ adPostCost pXY phatXY m ≠ ⊤

/-- Definitional unfolding of `IsWellDefinedFiniteLeakage`. -/
lemma isWellDefinedFiniteLeakage_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    IsWellDefinedFiniteLeakage pXY phatXY m ↔
      PosteriorWellDefined pXY phatXY m ∧ Assump2b phatXY ∧
        adOptPriorCost pXY phatXY ≠ ⊤ ∧ adPostCost pXY phatXY m ≠ ⊤ :=
  Iff.rfl

/-- On a finite private alphabet `X` under `Assump1 pXY`, the biased prior cost
`adOptPriorCost pXY phatXY` is finite iff `Assump2b phatXY` holds. -/
theorem adOptPriorCost_ne_top_iff [Finite X] {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) :
    adOptPriorCost pXY phatXY ≠ ⊤ ↔ Assump2b phatXY := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [adOptPriorCost_eq]
  have hopt : optPriorCost (margX pXY) ≠ ⊤ := by
    rw [optPriorCost_def, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  rw [ne_eq, ENNReal.add_eq_top, not_or, and_iff_right hopt, ← ne_eq, klDiv_ne_top_iff,
    and_iff_left Integrable.of_finite]
  refine ⟨fun hac x hx0 ↦ ?_, fun h2b ↦ Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  · have hq0 : (margX phatXY).toMeasure {x} = 0 := by
      rw [(margX phatXY).toMeasure_apply_singleton x (measurableSet_singleton x), hx0]
    have hp0 := hac hq0
    rw [(margX pXY).toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
    exact (assump1_def pXY |>.1 h1).1 x hp0
  · rw [(margX pXY).toMeasure_apply hs]
    rw [(margX phatXY).toMeasure_apply hs, tsum_eq_zero_iff] at h0
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hhat0 : margX phatXY x = 0 := by simpa [hxs] using h0 x
      exact absurd hhat0 ((assump2b_def phatXY |>.1 h2b) x)
    · simp [hxs]

/-- Singularity criterion: if `margZ pXY m z' ≠ 0`, `margZ phatXY m z' ≠ 0`, `jointXZ pXY m
(x', z') ≠ 0`, and `jointXZ phatXY m (x', z') = 0`, then `adPostCost pXY phatXY m = ⊤`. -/
theorem adPostCost_eq_top_of_witness [Finite X] [Finite Z]
    {pXY phatXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {x' : X} {z' : Z}
    (hz : margZ pXY m z' ≠ 0) (hzh : margZ phatXY m z' ≠ 0)
    (hxz : jointXZ pXY m (x', z') ≠ 0) (hxzh : jointXZ phatXY m (x', z') = 0) :
    adPostCost pXY phatXY m = ⊤ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [adPostCost_def, tsum_fintype, ENNReal.sum_eq_top]
  refine ⟨z', Finset.mem_univ z', ?_⟩
  rw [dite_eq_right hz, dite_eq_right hzh, ENNReal.mul_eq_top]
  left
  refine ⟨hz, ?_⟩
  rw [pmfCrossEntropy_def, tsum_fintype, ENNReal.sum_eq_top]
  refine ⟨x', Finset.mem_univ x', ?_⟩
  rw [ENNReal.mul_eq_top]
  left
  refine ⟨?_, ?_⟩
  · rw [condXGivenZ_apply]
    exact ENNReal.div_ne_zero.2 ⟨hxz, (margZ pXY m).apply_ne_top z'⟩
  · rw [condXGivenZ_apply, hxzh, ENNReal.zero_div, ENNReal.log_zero, EReal.neg_bot,
      EReal.toENNReal_top]

/-- Pointwise output positivity under a pure action `m y' z' = 1` when `margY pXY y' ≠ 0`. -/
theorem margZ_ne_zero_of_pure {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {y' : Y}
    {z' : Z} (hy : margY pXY y' ≠ 0) (hm : m y' z' = 1) : margZ pXY m z' ≠ 0 := by
  rw [margZ_def, channelOutputPMF_def, PMF.bind_apply]
  intro h0; have ht := (tsum_eq_zero_iff.mp h0) y'; rw [hm, mul_one] at ht; exact hy ht

/-- Joint `(X, Z)` positivity under a pure action `m y' z' = 1` when `pXY (x', y') ≠ 0`. -/
theorem jointXZ_ne_zero_of_pure {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {x' : X}
    {y' : Y} {z' : Z} (hp : pXY (x', y') ≠ 0) (hm : m y' z' = 1) :
    jointXZ pXY m (x', z') ≠ 0 := by
  rw [jointXZ_apply_tsum]
  intro h0; have ht := (tsum_eq_zero_iff.mp h0) y'; rw [hm, mul_one] at ht; exact hp ht

/-- On finite alphabets with direct-release embedding `ι : Y ↪ Z`, given `Assump1 pXY` and
`Assump2a phatXY`, `adPostCost pXY phatXY m` is finite for every privacy mapping `m` iff
`Assump2c pXY phatXY` holds. -/
theorem forall_adPostCost_ne_top_iff [Finite X] [Finite Z] (ι : Y ↪ Z)
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2a : Assump2a phatXY) :
    (∀ m : DiscreteChannel Y Z, adPostCost pXY phatXY m ≠ ⊤) ↔ Assump2c pXY phatXY := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Z := Fintype.ofFinite Z
  refine ⟨fun hfin ↦ ?_, fun h2c m ↦ ?_⟩
  · by_contra hnot2c; rw [assump2c_def] at hnot2c; push Not at hnot2c
    obtain ⟨x', y', hpxy, hhat0⟩ := hnot2c
    let zOther : Z := if h : ∃ y'' : Y, y'' ≠ y' then ι h.choose else ι y'
    let m : DiscreteChannel Y Z :=
      fun y ↦ if y = y' then PMF.pure (ι y') else PMF.pure zOther
    have hm1 : m y' (ι y') = 1 := by simp [m]
    have hxzh : jointXZ phatXY m (x', ι y') = 0 := by
      rw [jointXZ_apply_tsum]
      refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      by_cases hy : y = y'
      · subst hy; simp [hhat0]
      · have hex : ∃ y'' : Y, y'' ≠ y' := ⟨y, hy⟩
        have hinj : ι y' ≠ zOther := by
          dsimp [zOther]; rw [dite_eq_left hex]
          exact fun h ↦ hex.choose_spec (ι.injective h).symm
        simp [m, hy, PMF.pure_apply, hinj]
    exact hfin m (adPostCost_eq_top_of_witness
      (margZ_ne_zero_of_pure ((assump1_def pXY |>.1 h1).2 y') hm1)
      (margZ_ne_zero_of_pure ((assump2a_def phatXY |>.1 h2a) y') hm1)
      (jointXZ_ne_zero_of_pure hpxy hm1) hxzh)
  · rw [adPostCost_eq_ofReal (posteriorWellDefined_of_assump2c h2c m)
      (fun x z ↦ jointXZ_support_of_assump2c h2c m x z)]
    exact ENNReal.ofReal_ne_top

/-- Under `Assump1 pXY` and `Assump2a phatXY` with `ι : Y ↪ Z`, the limited adversary's
information leakage is well-defined and finite for every privacy mapping `m` iff
`Assump2c pXY phatXY` holds. -/
theorem forall_isWellDefinedFiniteLeakage_iff [Finite X] [Finite Z] (ι : Y ↪ Z)
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2a : Assump2a phatXY) :
    (∀ m : DiscreteChannel Y Z, IsWellDefinedFiniteLeakage pXY phatXY m) ↔
      Assump2c pXY phatXY := by
  refine ⟨fun h m ↦ (forall_adPostCost_ne_top_iff ι h1 h2a).1 (fun m' ↦ (h m').2.2.2) m,
    fun h2c m ↦ ?_⟩
  have h2b : Assump2b phatXY := (assump2c_implies_assump2a_and_assump2b h1 h2c).2
  exact ⟨(wellPosedPosterior_iff_assump2a ι h1).2 h2a m, h2b,
    (adOptPriorCost_ne_top_iff h1).2 h2b, (forall_adPostCost_ne_top_iff ι h1 h2a).2 h2c m⟩

/-- When `Assump1 pXY`, `Assump2a phatXY`, and `Assump2b phatXY` hold but `Assump2c pXY phatXY`
fails, there exists a privacy mapping `m` yielding `adLeakageEReal pXY phatXY m = ⊥`. -/
theorem exists_adLeakageEReal_eq_bot [Finite X] [Finite Z] (ι : Y ↪ Z)
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2a : Assump2a phatXY)
    (h2b : Assump2b phatXY) (hnot2c : ¬ Assump2c pXY phatXY) :
    ∃ m : DiscreteChannel Y Z, adLeakageEReal pXY phatXY m = ⊥ := by
  have hprior : adOptPriorCost pXY phatXY ≠ ⊤ := (adOptPriorCost_ne_top_iff h1).2 h2b
  have hnotall : ¬ ∀ m : DiscreteChannel Y Z, adPostCost pXY phatXY m ≠ ⊤ := by
    rw [forall_adPostCost_ne_top_iff ι h1 h2a]; exact hnot2c
  push Not at hnotall; obtain ⟨m, hm⟩ := hnotall
  refine ⟨m, ?_⟩
  rw [adLeakageEReal_def, hm, EReal.coe_ennreal_top, ← ENNReal.coe_toNNReal hprior]; simp

end InfiniteCosts

/-! ### Optimization problem against a known biased adversary and attainment -/

section Problem1

variable {X Y Z : Type*}

/-- Optimality predicate for a feasible privacy mapping minimizing `adLeakageReal pXY phatXY`
subject to expected distortion at most `δ`. -/
def IsProblem1Optimal [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (d : Y → Z → ℝ) (δ : ℝ) (mOpt : DiscreteChannel Y Z) : Prop :=
  IsFeasibleMapping pXY d δ mOpt ∧
    ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
      adLeakageReal pXY phatXY mOpt ≤ adLeakageReal pXY phatXY m

/-- Definitional unfolding of `IsProblem1Optimal`. -/
lemma isProblem1Optimal_def [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (d : Y → Z → ℝ) (δ : ℝ) (mOpt : DiscreteChannel Y Z) :
    IsProblem1Optimal pXY phatXY d δ mOpt ↔
      IsFeasibleMapping pXY d δ mOpt ∧
        ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
          adLeakageReal pXY phatXY mOpt ≤ adLeakageReal pXY phatXY m :=
  Iff.rfl

/-- Under a valid distortion `d` relative to `ι : Y ↪ Z` and any nonnegative tolerance `0 ≤ δ`,
there exists a feasible privacy mapping `m`. -/
theorem exists_feasibleMapping [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    {ι : Y ↪ Z} {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m :=
  ⟨identityChannel ι, identityChannel_isFeasible pXY hd hδ⟩

private lemma continuousOn_sum_finset {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) {S : Set E} (F : ι → E → ℝ) (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun M ↦ ∑ i ∈ s, F i M) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hsum : (fun M ↦ ∑ i ∈ insert a s, F i M) = fun M ↦ F a M + ∑ i ∈ s, F i M := by
      ext M; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_mul_log_of_le {E : Type*} [TopologicalSpace E] {S : Set E}
    {a b : E → ℝ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ha_nn : ∀ M ∈ S, 0 ≤ a M) {c : ℝ} (hc : 0 < c)
    (hcb : ∀ M ∈ S, c * a M ≤ b M) (hb_le : ∀ M ∈ S, b M ≤ 1) :
    ContinuousOn (fun M ↦ a M * Real.log (b M)) S := by
  intro M₀ hM₀
  by_cases hb0 : b M₀ = 0
  · have ha0 : a M₀ = 0 := le_antisymm (by nlinarith [hcb M₀ hM₀]) (ha_nn M₀ hM₀)
    rw [ContinuousWithinAt, ha0, zero_mul]
    have hbound : Filter.Tendsto (fun M ↦ c⁻¹ * Real.negMulLog (b M)) (nhdsWithin M₀ S)
        (nhds 0) := by
      have hcont : Continuous fun x : ℝ ↦ c⁻¹ * Real.negMulLog x := by fun_prop
      have ht := hcont.continuousAt.comp_continuousWithinAt (hb M₀ hM₀)
      change Filter.Tendsto (fun M ↦ c⁻¹ * Real.negMulLog (b M)) (nhdsWithin M₀ S)
        (nhds (c⁻¹ * Real.negMulLog (b M₀))) at ht
      rwa [hb0, Real.negMulLog_zero, mul_zero] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
    filter_upwards [self_mem_nhdsWithin] with M hM
    rw [Real.norm_eq_abs]
    by_cases hbM0 : b M = 0
    · have haM0 : a M = 0 := le_antisymm (by nlinarith [hcb M hM]) (ha_nn M hM)
      simp [haM0, hbM0]
    · have hbM_pos : 0 < b M := lt_of_le_of_ne (by nlinarith [ha_nn M hM, hcb M hM])
        (Ne.symm hbM0)
      have hlog_nonpos : Real.log (b M) ≤ 0 := Real.log_nonpos hbM_pos.le (hb_le M hM)
      rw [abs_mul, abs_of_nonneg (ha_nn M hM), abs_of_nonpos hlog_nonpos, Real.negMulLog_def]
      have ha_le : a M ≤ c⁻¹ * b M := by
        rw [inv_mul_eq_div, le_div_iff₀' hc]
        exact hcb M hM
      have hneg_nonneg : 0 ≤ -Real.log (b M) := neg_nonneg.mpr hlog_nonpos
      calc a M * (-Real.log (b M))
          ≤ (c⁻¹ * b M) * (-Real.log (b M)) := mul_le_mul_of_nonneg_right ha_le hneg_nonneg
        _ = c⁻¹ * (-b M * Real.log (b M)) := by ring
  · exact (ha M₀ hM₀).mul ((Real.continuousAt_log hb0).comp_continuousWithinAt (hb M₀ hM₀))

/-- Under `Assump1 pXY`, `Assump2c pXY phatXY`, valid distortion `d`, and `0 ≤ δ`, there exists an
optimal privacy mapping minimizing `adLeakageReal pXY phatXY` over the feasible set. -/
theorem exists_problem1_optimal [Fintype X] [Fintype Y] [Fintype Z]
    {ι : Y ↪ Z} {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ mOpt : DiscreteChannel Y Z, IsProblem1Optimal pXY phatXY d δ mOpt := by
  let S : Set (Y → Z → ℝ) := {M : Y → Z → ℝ |
    IsSimplexRowMatrix M ∧ ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z ≤ δ}
  have hS_eq : S = (⋂ y : Y, ⋂ z : Z, {M : Y → Z → ℝ | 0 ≤ M y z}) ∩
      (⋂ y : Y, {M : Y → Z → ℝ | ∑ z : Z, M y z = 1}) ∩
      {M : Y → Z → ℝ | ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z ≤ δ} := by
    ext M
    simp [S, isSimplexRowMatrix_def]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine ((isClosed_iInter fun y ↦ isClosed_iInter fun z ↦ isClosed_le continuous_const
      (by fun_prop : Continuous fun M : Y → Z → ℝ ↦ M y z)).inter
      (isClosed_iInter fun y ↦ isClosed_eq
        (by fun_prop : Continuous fun M : Y → Z → ℝ ↦ ∑ z : Z, M y z) continuous_const)).inter ?_
    exact isClosed_le
      (by fun_prop : Continuous fun M : Y → Z → ℝ ↦
        ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z)
      continuous_const
  have hS_sub : S ⊆ Set.Icc (0 : Y → Z → ℝ) 1 := by
    intro M hM
    refine ⟨hM.1.1, fun y z ↦ ?_⟩
    exact (Finset.single_le_sum (fun z' _ ↦ hM.1.1 y z') (Finset.mem_univ z)).trans_eq (hM.1.2 y)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  let M₀ : Y → Z → ℝ := fun y z ↦ channelMatrix (identityChannel ι) y z
  have hM₀_mem : M₀ ∈ S := by
    refine ⟨isSimplexRowMatrix_channelMatrix (identityChannel ι), ?_⟩
    have hfeas := identityChannel_isFeasible pXY hd hδ
    rw [isFeasibleMapping_def, expectedDistortion_def] at hfeas
    exact hfeas
  have hS_ne : S.Nonempty := ⟨M₀, hM₀_mem⟩
  let supp : Finset (X × Y) := Finset.univ.filter (fun xy : X × Y ↦ pXY xy ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨x₀, y₀⟩ := pXY.support_nonempty.some
    have hx₀ := (assump1_def pXY |>.1 h1).1 x₀
    rw [margX_apply] at hx₀
    by_contra hempty
    apply hx₀
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_contra hne
    have hmem : (x₀, y) ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hmem
    exact Finset.notMem_empty _ hmem
  let ratios : Finset ℝ := supp.image (fun xy : X × Y ↦ (phatXY xy).toReal / (pXY xy).toReal)
  have hratios_ne : ratios.Nonempty := hsupp_ne.image _
  let c : ℝ := ratios.min' hratios_ne
  have hc_pos : 0 < c := by
    obtain ⟨xy, hxy_supp, hxy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hratios_ne)
    have hp_ne : pXY xy ≠ 0 := (Finset.mem_filter.mp hxy_supp).2
    have hhat_ne : phatXY xy ≠ 0 := (assump2c_def pXY phatXY |>.1 h2c) xy.1 xy.2 hp_ne
    have hp_pos : 0 < (pXY xy).toReal := ENNReal.toReal_pos hp_ne (pXY.apply_ne_top xy)
    have hhat_pos : 0 < (phatXY xy).toReal := ENNReal.toReal_pos hhat_ne (phatXY.apply_ne_top xy)
    dsimp [c]
    rw [← hxy_eq]
    exact div_pos hhat_pos hp_pos
  have hc_le : ∀ x y, c * (pXY (x, y)).toReal ≤ (phatXY (x, y)).toReal := by
    intro x y
    by_cases hp0 : pXY (x, y) = 0
    · simp [hp0, ENNReal.toReal_nonneg]
    · have hp_pos : 0 < (pXY (x, y)).toReal := ENNReal.toReal_pos hp0 (pXY.apply_ne_top (x, y))
      have hmem : (phatXY (x, y)).toReal / (pXY (x, y)).toReal ∈ ratios :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩)
      have hc_le_div : c ≤ (phatXY (x, y)).toReal / (pXY (x, y)).toReal :=
        Finset.min'_le ratios _ hmem
      calc c * (pXY (x, y)).toReal
          ≤ ((phatXY (x, y)).toReal / (pXY (x, y)).toReal) * (pXY (x, y)).toReal :=
            mul_le_mul_of_nonneg_right hc_le_div hp_pos.le
        _ = (phatXY (x, y)).toReal := div_mul_cancel₀ _ hp_pos.ne'
  let aFun : X → Z → (Y → Z → ℝ) → ℝ :=
    fun x z M ↦ ∑ y : Y, (pXY (x, y)).toReal * M y z
  let vFun : X → Z → (Y → Z → ℝ) → ℝ :=
    fun x z M ↦ ∑ y : Y, (phatXY (x, y)).toReal * M y z
  let wFun : Z → (Y → Z → ℝ) → ℝ :=
    fun z M ↦ ∑ y : Y, (margY phatXY y).toReal * M y z
  let Φ : (Y → Z → ℝ) → ℝ := fun M ↦
    adOptPriorCostReal pXY phatXY - ∑ x : X, ∑ z : Z,
      (aFun x z M * Real.log (wFun z M) - aFun x z M * Real.log (vFun x z M))
  have hpy_le : ∀ x y, (phatXY (x, y)).toReal ≤ (margY phatXY y).toReal := fun x y ↦ by
    rw [toReal_margY_apply]
    exact Finset.single_le_sum (f := fun x' ↦ (phatXY (x', y)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hcv : ∀ x z M, (∀ y z, 0 ≤ M y z) → c * aFun x z M ≤ vFun x z M := fun x z M hM ↦ by
    dsimp only [aFun, vFun]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    calc c * ((pXY (x, y)).toReal * M y z) = (c * (pXY (x, y)).toReal) * M y z := by ring
      _ ≤ (phatXY (x, y)).toReal * M y z := mul_le_mul_of_nonneg_right (hc_le x y) (hM y z)
  have hvw : ∀ x z M, (∀ y z, 0 ≤ M y z) → vFun x z M ≤ wFun z M := fun x z M hM ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hpy_le x y) (hM y z)
  have hw_le1 : ∀ z M, M ∈ S → wFun z M ≤ 1 := fun z M hM ↦ calc
    ∑ y : Y, (margY phatXY y).toReal * M y z
      ≤ ∑ y : Y, (margY phatXY y).toReal * 1 := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left ((hS_sub hM).2 y z) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, (margY phatXY).sum_toReal_eq_one]
  have hΦ_cont : ContinuousOn Φ S := by
    refine continuousOn_const.sub (continuousOn_sum_finset Finset.univ _ fun x _ ↦
      continuousOn_sum_finset Finset.univ _ fun z _ ↦ ContinuousOn.sub ?_ ?_)
    · exact continuousOn_mul_log_of_le (by fun_prop) (by fun_prop)
        (fun M hM ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM.1.1 y z))
        hc_pos (fun M hM ↦ (hcv x z M hM.1.1).trans (hvw x z M hM.1.1)) (fun M hM ↦ hw_le1 z M hM)
    · exact continuousOn_mul_log_of_le (by fun_prop) (by fun_prop)
        (fun M hM ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM.1.1 y z))
        hc_pos (fun M hM ↦ hcv x z M hM.1.1)
        (fun M hM ↦ (hvw x z M hM.1.1).trans (hw_le1 z M hM))
  have hΦ_eq : ∀ (m : DiscreteChannel Y Z) (hm : (fun y z ↦ channelMatrix m y z) ∈ S),
      Φ (fun y z ↦ channelMatrix m y z) = adLeakageReal pXY phatXY m := by
    intro m hm
    dsimp only [Φ]; rw [adLeakageReal_def, adPostCostReal_def]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have ha_eq : aFun x z (fun y z' ↦ channelMatrix m y z') = (jointXZ pXY m (x, z)).toReal := by
      rw [toReal_jointXZ_apply]; rfl
    have hv_eq : vFun x z (fun y z' ↦ channelMatrix m y z') = (jointXZ phatXY m (x, z)).toReal :=
      by rw [toReal_jointXZ_apply]; rfl
    have hw_eq : wFun z (fun y z' ↦ channelMatrix m y z') = (margZ phatXY m z).toReal := by
      rw [toReal_margZ_apply]; rfl
    rw [ha_eq, hv_eq, hw_eq]
    by_cases ha0 : (jointXZ pXY m (x, z)).toReal = 0
    · rw [ha0]; ring
    · have ha_pos : 0 < (jointXZ pXY m (x, z)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
      have hv_pos : 0 < (jointXZ phatXY m (x, z)).toReal := by
        have h1' : 0 < c * (jointXZ pXY m (x, z)).toReal := mul_pos hc_pos ha_pos
        have h2' := hcv x z (fun y z' ↦ channelMatrix m y z') hm.1.1
        rw [ha_eq, hv_eq] at h2'; linarith
      have hw_pos : 0 < (margZ phatXY m z).toReal := by
        have h2' := hvw x z (fun y z' ↦ channelMatrix m y z') hm.1.1
        rw [hv_eq, hw_eq] at h2'; linarith
      rw [Real.log_div hw_pos.ne' hv_pos.ne']; ring
  obtain ⟨Mopt, hMopt_mem, hMopt_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont
  let mOpt : DiscreteChannel Y Z := channelOfMatrix Mopt hMopt_mem.1
  have hmOpt_mat : (fun y z ↦ channelMatrix mOpt y z) = Mopt := by
    ext y z; rw [channelMatrix_channelOfMatrix]; rfl
  refine ⟨mOpt, ?_, fun m hm_feas ↦ ?_⟩
  · rw [isFeasibleMapping_def, expectedDistortion_def]
    calc ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * (mOpt y z).toReal * d y z
        = ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * Mopt y z * d y z :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
            rw [toReal_channelOfMatrix_apply]
      _ ≤ δ := hMopt_mem.2
  · have hm_mem : (fun y z ↦ channelMatrix m y z) ∈ S := by
      refine ⟨isSimplexRowMatrix_channelMatrix m, ?_⟩
      rw [isFeasibleMapping_def, expectedDistortion_def] at hm_feas; exact hm_feas
    have hmOpt_leak : Φ Mopt = adLeakageReal pXY phatXY mOpt := by
      rw [← hmOpt_mat]; exact hΦ_eq mOpt (hmOpt_mat ▸ hMopt_mem)
    rw [← hmOpt_leak, ← hΦ_eq m hm_mem]; exact hMopt_min hm_mem

end Problem1

end

end Papers.arxiv_2106_14643
