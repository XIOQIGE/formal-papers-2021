module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05073.PrincipalValueBridge
public import Papers.arxiv_2104_05073.SpinCorrelators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Subleading Finite-Size Spin Correlators and Mixed Horizontal Derivatives

This module formalizes the mixed horizontal partial derivative identities for leading connected and
full spin correlation functions, subset sign-indicator integrals, and the `O(R⁻¹/²)` subleading
connected and full spin correlation corrections (including the `n = 1, 2, 3` explicit formulas and
`n = 2` clustering limits) from Alessio Squarcini, *"Multipoint correlation functions at phase
separation. Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* `integral_passageProb_prod_sign_subset`, `mixedPartialX_sum_prodOrthantIntegral`,
  `mixedPartialX_spinConnectedCorrelator`, `mixedPartialX_spinCorrelator`.
* `spinConnectedSubleading_eq_sum_deriv_x`, `subleadingCoeffI_zero_cFactor`,
  `spinConnectedSubleading_zero_cFactor`, `spinCorrelatorSubleading_zero_cFactor`,
  `spinConnectedSubleading_restrictSubset_univ`,
  `spinConnectedSubleading_restrictSubset_singleton`,
  `spinConnectedSubleading_restrictSubset_map_removeIdx`.
* `spinConnectedSubleading_one`, `spinCorrelatorSubleading_one`, `setIntegral_Iic_passageProb_two`,
  `deriv_stripClusterFun_two_fst`, `deriv_stripClusterFun_two_snd`,
  `spinConnectedSubleading_two_eq_deriv_eta`, `spinConnectedSubleading_two`,
  `spinConnectedSubleading_two_ne_unsigned_eta_sum`, `spinCorrelatorSubleading_two`,
  `tendsto_spinCorrelatorSubleading_two_fst_atBot`,
  `tendsto_spinCorrelatorSubleading_two_fst_atTop`,
  `tendsto_spinCorrelatorSubleading_two_snd_atBot`,
  `tendsto_spinCorrelatorSubleading_two_snd_atTop`, `spinCorrelatorSubleading_three`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 2.1 (`(06012021_2105)`, L476–478), Sec. 3.1 (`(29012021_1117)`, L1577), and Sec. 3.2
  (`(08042021_1125)`, L1610–1618, `(08042021_0954)`, `(08042021_1121)`, L1641–1644).

## Formalization Notes

* In Sec. 3.2 of `arXiv:2104.05073v1` (`multipoint.tex`, line 1610), the unnumbered display for
  `[G_2^{\mathrm{CP}}]_1` omits the minus sign from `I_{k, 2} = -c_{ab}^{(\sigma_k)}
  \widehat{\sigma}_{3 - k}` in `(29012021_1117)` (present in `(08042021_0954)` and line 1894).
  `spinConnectedSubleading_two_eq_deriv_eta` and `spinConnectedSubleading_two` formalize the
  repaired sign, and `spinConnectedSubleading_two_ne_unsigned_eta_sum` provides a counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2104_05073

/-! ### 1. Mixed Horizontal Partial Derivatives of `G_n^CP` and `G_n` -/

section MixedPartialsLeading

private lemma integral_pi_insertNth_swap {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin (m + 1)) {f : (Fin (m + 1) → ℝ) → E} (hf : Integrable f volume) :
    ∫ u : Fin (m + 1) → ℝ, f u = ∫ u' : Fin m → ℝ, ∫ t : ℝ, f (i.insertNth t u') := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have he : (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2)) = f ∘ e := by
    ext z; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hint : Integrable (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, he]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp e.measurableEmbedding f, show (fun z => f (e z)) = _ from he.symm,
    Measure.volume_eq_prod, ← integral_prod_swap,
    integral_prod (fun z : (Fin m → ℝ) × ℝ => f (i.insertNth z.swap.1 z.swap.2)) hint.swap]; rfl

private lemma integrable_passageProb_mul_of_bound {n : ℕ} (c : StripConfig n)
    {w : (Fin n → ℝ) → ℝ} (hw_meas : Measurable w) {M : ℝ} (_hM : 0 ≤ M)
    (hw_bound : ∀ u : Fin n → ℝ, |w u| ≤ M) :
    Integrable (fun u : Fin n → ℝ => passageProb { c with x := u } * w u) volume := by
  obtain ⟨C, _, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  refine ((Integrable.fintype_prod fun _ : Fin n => integrable_exp_neg_mul_sq hα).const_mul
    (C * M)).mono' ((continuous_passageProb_x c).measurable.mul hw_meas).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hbound u) (hw_bound u) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Expectation of the subset sign product `∏ j ∈ V, (if u j ≤ c.x j then 1 else -1)` under
`passageProb { c with x := u }` equals `stripClusterFun (c.restrictSubset V)`. -/
theorem integral_passageProb_prod_sign_subset :
    ∀ {n : ℕ} (c : StripConfig n) (V : Finset (Fin n)),
      (∫ u : Fin n → ℝ,
        passageProb { c with x := u } * ∏ j ∈ V, if u j ≤ c.x j then (1 : ℝ) else -1) =
        stripClusterFun (c.restrictSubset V)
  | _, c, V => by
    by_cases hV : V = Finset.univ
    · subst hV; rw [stripClusterFun_restrictSubset_univ, stripClusterFun_eq_integral_passageProb]
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ V := by
        by_contra h; push Not at h; exact hV (Finset.eq_univ_iff_forall.mpr h)
      rcases Nat.exists_eq_succ_of_ne_zero j₀.pos.ne' with ⟨m, rfl⟩
      let L : Finset (Fin m) := Finset.univ.filter fun i => j₀.succAbove i ∈ V
      have hVL : V = L.map (removeIdx j₀) := by
        ext j; simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          removeIdx_def]
        refine ⟨fun hj => ?_, fun ⟨_, hi, h⟩ => h ▸ hi⟩
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = j₀ => hj₀ (h ▸ hj))
        exact ⟨i, hj, rfl⟩
      have hint : Integrable (fun u : Fin (m + 1) → ℝ =>
          passageProb { c with x := u } * ∏ j ∈ V, if u j ≤ c.x j then (1 : ℝ) else -1) volume :=
        integrable_passageProb_mul_of_bound c (Finset.measurable_prod V fun j _ =>
          Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply j))
            measurable_const measurable_const) zero_le_one fun u => by
          rw [Finset.abs_prod]
          exact (Finset.prod_eq_one fun _ _ => by split_ifs <;> norm_num).le
      rw [integral_pi_insertNth_swap j₀ hint]
      have hinner : ∀ u' : Fin m → ℝ,
          (∫ t : ℝ, passageProb { c with x := j₀.insertNth (α := fun _ => ℝ) t u' } *
            ∏ j ∈ V, if (j₀.insertNth (α := fun _ => ℝ) t u') j ≤ c.x j then (1 : ℝ) else -1) =
          passageProb { c.removePoint j₀ with x := u' } *
            ∏ i ∈ L, if u' i ≤ (c.removePoint j₀).x i then (1 : ℝ) else -1 := fun u' => by
        let cBase : StripConfig (m + 1) := { c with x := j₀.insertNth 0 u' }
        have hprod : ∀ t : ℝ, (∏ j ∈ V, if (j₀.insertNth (α := fun _ => ℝ) t u') j ≤ c.x j then
            (1 : ℝ) else -1) = ∏ i ∈ L, if u' i ≤ (c.removePoint j₀).x i then (1 : ℝ) else -1 :=
          fun t => by
            rw [hVL, Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
            change (if j₀.insertNth (α := fun _ => ℝ) t u' (j₀.succAbove i) ≤
                c.x (j₀.succAbove i) then (1 : ℝ) else -1) = _
            rw [j₀.insertNth_apply_succAbove]; rfl
        have hupd : ∀ t : ℝ, ({ c with x := j₀.insertNth (α := fun _ => ℝ) t u' } :
            StripConfig (m + 1)) = cBase.updateX j₀ t := fun t => by
          ext k <;> [rfl; rfl; skip; rfl]; simp only [StripConfig.updateX_x, cBase]
          by_cases hk : k = j₀
          · subst hk; simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; simp
        simp_rw [hprod, integral_mul_const, hupd, integral_passageProb_updateX,
          show cBase.removePoint j₀ = { c.removePoint j₀ with x := u' } by ext i <;> simp [cBase]]
      rw [integral_congr_ae (ae_of_all _ hinner),
        integral_passageProb_prod_sign_subset (c.removePoint j₀) L, hVL,
        stripClusterFun_restrictSubset_map_removeIdx]

private def HasMixedPartialX : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ) → Prop
  | 0, F, G => F = G
  | _ + 1, F, G => ∃ H : ℝ → (Fin _ → ℝ) → ℝ,
      (∀ s, HasMixedPartialX (fun x' => F (Fin.cons s x')) (H s)) ∧
        ∀ x, HasDerivAt (fun s => H s (Fin.tail x)) (G x) (x 0)

private lemma HasMixedPartialX.eval :
    ∀ {n : ℕ} {F G : (Fin n → ℝ) → ℝ}, HasMixedPartialX F G → ∀ x, mixedPartialX F x = G x
  | 0, _, _, h, x => by rw [mixedPartialX_zero]; exact congrFun h x
  | _ + 1, _, _, ⟨H, hH, hd⟩, x => by
    rw [mixedPartialX_succ, show (fun s => mixedPartialX (fun x' => _) (Fin.tail x)) =
      fun s => H s (Fin.tail x) from funext fun s => (hH s).eval (Fin.tail x)]; exact (hd x).deriv

private lemma HasMixedPartialX.const_mul (a : ℝ) :
    ∀ {n : ℕ} {F G : (Fin n → ℝ) → ℝ}, HasMixedPartialX F G →
      HasMixedPartialX (fun x => a * F x) (fun x => a * G x)
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, ⟨H, hH, hd⟩ =>
    ⟨fun s x' => a * H s x', fun s => (hH s).const_mul a, fun x => (hd x).const_mul a⟩

private lemma HasMixedPartialX.add :
    ∀ {n : ℕ} {F₁ G₁ F₂ G₂ : (Fin n → ℝ) → ℝ}, HasMixedPartialX F₁ G₁ → HasMixedPartialX F₂ G₂ →
      HasMixedPartialX (fun x => F₁ x + F₂ x) (fun x => G₁ x + G₂ x)
  | 0, _, _, _, _, h₁, h₂ => by cases h₁; cases h₂; rfl
  | _ + 1, _, _, _, _, ⟨H₁, hH₁, hd₁⟩, ⟨H₂, hH₂, hd₂⟩ =>
    ⟨fun s x' => H₁ s x' + H₂ s x', fun s => (hH₁ s).add (hH₂ s), fun x => (hd₁ x).add (hd₂ x)⟩

private lemma HasMixedPartialX.finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {F G : ι → (Fin n → ℝ) → ℝ} (h : ∀ i ∈ s, HasMixedPartialX (F i) (G i)) :
    HasMixedPartialX (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fun {m} => Nat.rec rfl (fun _ ih =>
      ⟨fun _ _ => 0, fun _ => ih, fun x => hasDerivAt_const (x 0) 0⟩) m :
      ∀ {m : ℕ}, HasMixedPartialX (fun _ : Fin m → ℝ => (0 : ℝ)) (fun _ => 0))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ t in Set.Iic s, f t) (f s₀) s₀ := by
  have heq : ∀ s, ∫ t in Set.Iic s, f t = (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..s, f t :=
    fun s => by
      rcases le_total 0 s with hs | hs
      · rw [intervalIntegral.integral_of_le hs, ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hs]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs]
        have h0 := setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn (f := f) (s := Set.Iic s) (t := Set.Ioc s 0)
        rw [Set.Iic_union_Ioc_eq_Iic hs] at h0; linarith
  rw [funext heq]; exact (intervalIntegral.integral_hasDerivAt_right hf_int.intervalIntegrable
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 s₀)) hf_cont.continuousAt).const_add _

private def prodOrthantIntegral {n : ℕ} (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∫ u : Fin n → ℝ,
    g u * ∏ j : Fin n, (a j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b j)

private lemma hasMixedPartialX_prodOrthantIntegral :
    ∀ {n : ℕ} (a b : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}, Continuous g →
      ∀ {C α : ℝ}, 0 ≤ C → 0 < α →
      (∀ u : Fin n → ℝ, |g u| ≤ C * ∏ j : Fin n, Real.exp (-α * (u j) ^ 2)) →
      HasMixedPartialX (prodOrthantIntegral a b g) (fun x => (∏ j : Fin n, a j) * g x)
  | 0, _, _, g, _, _, _, _, _, _ => by
    simp only [HasMixedPartialX]; ext x
    rw [prodOrthantIntegral, integral_unique, measureReal_def, volume_pi, Measure.pi_univ]
    simp [Subsingleton.elim _ x]
  | m + 1, a, b, g, hg_cont, C, α, hC, hα, hg_bound => by
    have hdom := integrable_exp_neg_mul_sq hα
    have hc1 : ∀ u' : Fin m → ℝ, Continuous (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t u') :=
      fun _ => continuous_pi fun j => Fin.cases continuous_id (fun _ => continuous_const) j
    have hslice_dom : ∀ u' t, |g (Fin.cons t u')| ≤ C * Real.exp (-α * t ^ 2) := fun u' t => by
      have hb := hg_bound (Fin.cons t u'); rw [Fin.prod_univ_succ, Fin.cons_zero] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hC)
      rw [← Real.exp_sum, Real.exp_le_one_iff]
      exact Finset.sum_nonpos fun i _ => by nlinarith [sq_nonneg (u' i)]
    have hslice_int : ∀ u' : Fin m → ℝ, Integrable (fun t : ℝ => g (Fin.cons t u')) volume :=
      fun u' => (hdom.const_mul C).mono' (hg_cont.comp (hc1 u')).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hslice_dom u' t)
    have hcont_set : ∀ (S : Set ℝ), MeasurableSet S →
        Continuous (fun u' : Fin m → ℝ => ∫ t in S, g (Fin.cons t u')) := fun S hS => by
      simp_rw [← integral_indicator hS]
      refine continuous_of_dominated (bound := fun t => C * Real.exp (-α * t ^ 2))
        (fun u' => (hg_cont.comp (hc1 u')).aestronglyMeasurable.indicator hS)
        (fun u' => ae_of_all _ fun t => by
          by_cases ht : t ∈ S <;>
            simp only [Set.indicator, ht, ↓reduceIte, Real.norm_eq_abs, norm_zero]
          exacts [hslice_dom u' t, by positivity])
        (hdom.const_mul C) (ae_of_all _ fun t => by
          by_cases ht : t ∈ S <;> simp only [Set.indicator, ht, ↓reduceIte]
          · exact hg_cont.comp
              (continuous_pi fun j => Fin.cases continuous_const continuous_apply j)
          · exact continuous_const)
    let I1 : ℝ := ∫ t : ℝ, Real.exp (-α * t ^ 2)
    let gSlice : ℝ → (Fin m → ℝ) → ℝ := fun s u' =>
      a 0 * (∫ t in Set.Iic s, g (Fin.cons t u')) + b 0 * ∫ t : ℝ, g (Fin.cons t u')
    have hgSlice_cont : ∀ s, Continuous (gSlice s) := fun s =>
      (continuous_const.mul (hcont_set (Set.Iic s) measurableSet_Iic)).add (continuous_const.mul
        (by simpa [setIntegral_univ] using hcont_set Set.univ MeasurableSet.univ))
    have hgSlice_bound : ∀ s u', |gSlice s u'| ≤
        ((|a 0| + |b 0|) * C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := fun s u' => by
      have hset_le : ∀ S : Set ℝ, |∫ t in S, g (Fin.cons t u')| ≤
          (C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := fun S =>
        (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          ((setIntegral_le_integral (hslice_int u').norm (ae_of_all _ fun _ => norm_nonneg _)).trans
            ((integral_mono (hslice_int u').norm (hdom.const_mul
              (C * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2))) fun t => by
                have hb := hg_bound (Fin.cons t u'); rw [Fin.prod_univ_succ, Fin.cons_zero] at hb
                rw [Real.norm_eq_abs]; simpa [mul_assoc, mul_left_comm, mul_comm] using hb).trans_eq
              (by rw [integral_const_mul]; dsimp [I1]; ring)))
      have habs : |gSlice s u'| ≤
          |a 0| * |∫ t in Set.Iic s, g (Fin.cons t u')| + |b 0| * |∫ t : ℝ, g (Fin.cons t u')| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      nlinarith [mul_le_mul_of_nonneg_left (hset_le (Set.Iic s)) (abs_nonneg (a 0)),
        mul_le_mul_of_nonneg_left (setIntegral_univ (f := fun t => g (Fin.cons t u')) ▸
          hset_le Set.univ) (abs_nonneg (b 0))]
    have horth_eq : ∀ s x', prodOrthantIntegral a b g (Fin.cons s x') =
        prodOrthantIntegral (Fin.tail a) (Fin.tail b) (gSlice s) x' := fun s x' => by
      let ind : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun u j =>
        a j * (Set.Iic (Fin.cons (α := fun _ => ℝ) s x' j)).indicator (fun _ => (1 : ℝ)) (u j) + b j
      have hf_m1 : Integrable (fun u : Fin (m + 1) → ℝ => g u * ∏ j, ind u j) volume :=
        ((Integrable.fintype_prod fun _ : Fin (m + 1) => hdom).const_mul
          (C * ∏ j : Fin (m + 1), (|a j| + |b j|))).mono'
          (hg_cont.aestronglyMeasurable.mul (Finset.measurable_prod _ fun j _ =>
            (measurable_const.mul (measurable_const.indicator (measurableSet_Iic.preimage
              (measurable_pi_apply j)))).add measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            have hp_le : (∏ j, |ind u j|) ≤ ∏ j, (|a j| + |b j|) := by
              gcongr with j; dsimp only [ind]; by_cases hu : u j ≤ Fin.cons (α := fun _ => ℝ) s x' j
              · rw [Set.indicator_of_mem hu, mul_one]; exact abs_add_le _ _
              · rw [Set.indicator_of_notMem hu, mul_zero, zero_add]
                exact le_add_of_nonneg_left (abs_nonneg _)
            exact (mul_le_mul (hg_bound u) hp_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              (by positivity)).trans_eq (by ring))
      rw [prodOrthantIntegral, integral_pi_insertNth_swap 0 hf_m1, prodOrthantIntegral]
      refine integral_congr_ae (ae_of_all _ fun u' => ?_)
      have hsplit : ∀ t : ℝ, g ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u') *
          (∏ j, ind ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u') j) =
          (a 0 * (Set.Iic s).indicator (fun t => g (Fin.cons t u')) t + b 0 * g (Fin.cons t u')) *
            ∏ i : Fin m, (Fin.tail a i * (Set.Iic (x' i)).indicator (fun _ => (1 : ℝ)) (u' i) +
              Fin.tail b i) := fun t => by
        have hins0 : (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u' = Fin.cons t u' := by
          ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
        dsimp only [ind]; rw [hins0, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, Fin.tail, ← mul_assoc]; congr 1
        by_cases ht : t ∈ Set.Iic s <;> { simp [ht]; ring }
      simp_rw [hsplit, integral_mul_const]; congr 1
      rw [integral_add (((hslice_int u').indicator measurableSet_Iic).const_mul (a 0))
        ((hslice_int u').const_mul (b 0)), integral_const_mul, integral_const_mul,
        integral_indicator measurableSet_Iic]
    refine ⟨fun s x' => (∏ i : Fin m, Fin.tail a i) * gSlice s x', fun s => ?_, fun x => ?_⟩
    · simpa [funext (horth_eq s)] using hasMixedPartialX_prodOrthantIntegral (Fin.tail a)
        (Fin.tail b) (hgSlice_cont s) (mul_nonneg (mul_nonneg (by positivity) hC)
          (integral_nonneg fun _ => (Real.exp_pos _).le)) hα (hgSlice_bound s)
    · have hd := ((hasDerivAt_integral_Iic (hg_cont.comp (hc1 (Fin.tail x)))
        (hslice_int (Fin.tail x)) (x 0)).const_mul (a 0)).add_const
        (b 0 * ∫ t : ℝ, g (Fin.cons t (Fin.tail x)))
      simpa [gSlice, Fin.prod_univ_succ, Fin.tail, Fin.cons_self_tail, mul_assoc, mul_left_comm,
        mul_comm] using hd.const_mul (∏ i : Fin m, Fin.tail a i)

/-- Mixed horizontal partial derivative of a finite linear combination of Gaussian-dominated
affine orthant integrals. -/
theorem mixedPartialX_sum_prodOrthantIntegral {ι : Type*} {n : ℕ} (s : Finset ι)
    (w : ι → ℝ) (a b : ι → Fin n → ℝ) (g : ι → (Fin n → ℝ) → ℝ)
    (hg_cont : ∀ i ∈ s, Continuous (g i))
    (hg_bound : ∀ i ∈ s, ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ u : Fin n → ℝ, |g i u| ≤ C * ∏ j : Fin n, Real.exp (-α * (u j) ^ 2))
    (x : Fin n → ℝ) :
    mixedPartialX (fun x => ∑ i ∈ s, w i * ∫ u : Fin n → ℝ, g i u *
      ∏ j : Fin n, (a i j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b i j)) x =
      ∑ i ∈ s, w i * ((∏ j : Fin n, a i j) * g i x) := by
  classical
  have hterm : ∀ i ∈ s, HasMixedPartialX
      (fun x => w i * prodOrthantIntegral (a i) (b i) (g i) x)
      (fun x => w i * ((∏ j : Fin n, a i j) * g i x)) := fun i hi => by
    obtain ⟨C, hC, α, hα, hb⟩ := hg_bound i hi
    exact (hasMixedPartialX_prodOrthantIntegral (a i) (b i) (hg_cont i hi) hC hα hb).const_mul
      (w i)
  exact (HasMixedPartialX.finset_sum s hterm).eval x

private lemma mixedPartialX_const_mul :
    ∀ {n : ℕ} (a : ℝ) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
      mixedPartialX (fun y => a * F y) x = a * mixedPartialX F x
  | 0, _, _, _ => by simp
  | _ + 1, a, F, x => by
    rw [mixedPartialX_succ, mixedPartialX_succ,
      show (fun t => mixedPartialX (fun x' => a * F (Fin.cons t x')) (Fin.tail x)) =
        fun t => a * mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x) from
        funext fun t => mixedPartialX_const_mul a _ _, deriv_const_mul_field]

/-- Mixed horizontal partial derivative of the leading-order connected `n`-point spin correlation
function `spinConnectedCorrelator`, yielding `(∏ j, -vevJump (vevA j) (vevB j)) * passageProb c`.
-/
theorem mixedPartialX_spinConnectedCorrelator {n : ℕ} (c : StripConfig n)
    (vevA vevB : Fin n → ℝ) :
    mixedPartialX (fun x => spinConnectedCorrelator { c with x := x } vevA vevB) c.x =
      (∏ j : Fin n, -vevJump (vevA j) (vevB j)) * passageProb c := by
  simp_rw [spinConnectedCorrelator_def]
  rw [mixedPartialX_const_mul, mixedPartialX_stripClusterFun, ← mul_assoc]
  congr 1; rw [show (2 : ℝ) ^ n = ∏ _j : Fin n, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [vevHalfJump_def, vevJump_def]; ring

/-- Mixed horizontal partial derivative of the full `n`-point spin correlation function
`spinCorrelator`, agreeing with `mixedPartialX_spinConnectedCorrelator` because every disconnected
sector (`V ≠ Finset.univ`) is independent of at least one horizontal coordinate. -/
theorem mixedPartialX_spinCorrelator {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    mixedPartialX (fun x => spinCorrelator { c with x := x } vevA vevB) c.x =
      (∏ j : Fin n, -vevJump (vevA j) (vevB j)) * passageProb c := by
  let W : Finset (Fin n) → ℝ := fun V =>
    (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
      (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j))
  let a : Finset (Fin n) → Fin n → ℝ := fun V j => if j ∈ V then 2 else 0
  let b : Finset (Fin n) → Fin n → ℝ := fun V j => if j ∈ V then -1 else 1
  have heq_fn : (fun x => spinCorrelator { c with x := x } vevA vevB) =
      fun x => ∑ V ∈ Finset.univ, W V * ∫ u : Fin n → ℝ, passageProb { c with x := u } *
        ∏ j : Fin n, (a V j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b V j) := by
    ext x; rw [spinCorrelator_eq_sum_powerset]
    refine Finset.sum_congr rfl fun V _ => congrArg (W V * ·) ?_
    rw [← integral_passageProb_prod_sign_subset { c with x := x } V]
    refine integral_congr_ae (ae_of_all _ fun u => congrArg (passageProb { c with x := u } * ·) ?_)
    have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ V),
        (a V j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b V j)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [a, b, (Finset.mem_filter.mp hj).2]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ V),
      show Finset.univ.filter (fun j : Fin n => j ∈ V) = V by ext j; simp, hp2, mul_one]
    refine Finset.prod_congr rfl fun j hjV => ?_; simp only [a, b, hjV, ↓reduceIte]
    by_cases hu : u j ≤ x j <;> simp [hu]; ring
  rw [heq_fn, mixedPartialX_sum_prodOrthantIntegral Finset.univ W a b _
    (fun _ _ => continuous_passageProb_x c) (fun _ _ => exists_gaussian_bound_passageProb c),
    Finset.sum_eq_single Finset.univ]
  · simp only [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.mem_univ, ↓reduceIte,
      Finset.prod_const, Finset.card_fin, a, W, ← mul_assoc]
    congr 1; rw [show (2 : ℝ) ^ n = ∏ _j : Fin n, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [vevHalfJump_def, vevJump_def]; ring
  · intro V _ hVne
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ V := by
      by_contra h; push Not at h; exact hVne (Finset.eq_univ_iff_forall.mpr h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [a, hj₀]), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end MixedPartialsLeading

/-! ### 2. Connected `O(R⁻¹/²)` Correction, Ising Vanishing, and Subset Compatibility -/

section ConnectedSubleading

/-- Chain-rule reduction of `spinConnectedSubleading` from rescaled horizontal derivatives
`∂_{η_k}` to unrescaled horizontal derivatives `∂_{x_k}` with prefactor `1 / (2 * c.m)`. -/
theorem spinConnectedSubleading_eq_sum_deriv_x {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      1 / (2 * c.m) * ∑ k : Fin n, subleadingCoeffI vevA vevB cFactor k *
        deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k) := by
  rw [spinConnectedSubleading_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    have hlam_pos := corrScale_pos c.hR c.hm
    have h2m_pos : 0 < 2 * c.m := mul_pos two_pos c.hm
    have hpref : 1 / √(2 * c.m * c.R) * corrScale c.R c.m = 1 / (2 * c.m) := by
      rw [corrScale_def, Real.sqrt_div c.hR.le,
        show 2 * c.m * c.R = (2 * c.m) * c.R by ring, Real.sqrt_mul h2m_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr c.hR, Real.sqrt_ne_zero'.mpr h2m_pos]
      rw [Real.sq_sqrt h2m_pos.le]; field_simp [c.hm.ne']
    have hchain : ∀ k : Fin (m + 1),
        deriv (fun ηk => stripClusterFun (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k) =
          corrScale c.R c.m * deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k) :=
      fun k => by
        have hmul : corrScale c.R c.m * c.eta k = c.x k := by
          rw [StripConfig.eta_def, rescaledX_def, mul_div_cancel₀ _ hlam_pos.ne']
        have hd_f := hmul ▸ hasDerivAt_stripClusterFun_updateX c k
        have hd_c := hd_f.comp (c.eta k) ((hasDerivAt_id (c.eta k)).const_mul (corrScale c.R c.m))
        change deriv ((fun s => stripClusterFun (c.updateX k s)) ∘
          fun ηk => corrScale c.R c.m * ηk) (c.eta k) = _
        rw [hd_c.deriv, ← hmul, hd_f.deriv]; ring
    simp_rw [hchain]; rw [← hpref, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Vanishing of `subleadingCoeffI` when the interfacial form-factor coefficient `cFactor` is `0`.
-/
@[simp]
theorem subleadingCoeffI_zero_cFactor {n : ℕ} (vevA vevB : Fin n → ℝ) (k : Fin n) :
    subleadingCoeffI vevA vevB 0 k = 0 := by simp [subleadingCoeffI_def]

/-- Vanishing of the connected `O(R⁻¹/²)` spin correlator correction when `cFactor = 0` (as in the
planar Ising model). -/
@[simp]
theorem spinConnectedSubleading_zero_cFactor {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinConnectedSubleading c vevA vevB 0 = 0 := by simp [spinConnectedSubleading_def]

/-- Vanishing of the full `O(R⁻¹/²)` spin correlator correction when `cFactor = 0` (as in the
planar Ising model). -/
@[simp]
theorem spinCorrelatorSubleading_zero_cFactor {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSubleading c vevA vevB 0 = 0 := by
  simp [spinCorrelatorSubleading_def]

private lemma spinConnectedSubleading_castOrderIso {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c₁ : StripConfig m₁) (c₂ : StripConfig m₂) (vevA₁ vevB₁ cFactor₁ : Fin m₁ → ℝ)
    (vevA₂ vevB₂ cFactor₂ : Fin m₂ → ℝ) (hR : c₁.R = c₂.R) (hm : c₁.m = c₂.m)
    (hx : c₁.x = c₂.x ∘ Fin.castOrderIso h) (hy : c₁.y = c₂.y ∘ Fin.castOrderIso h)
    (hA : vevA₁ = vevA₂ ∘ Fin.castOrderIso h) (hB : vevB₁ = vevB₂ ∘ Fin.castOrderIso h)
    (hC : cFactor₁ = cFactor₂ ∘ Fin.castOrderIso h) :
    spinConnectedSubleading c₁ vevA₁ vevB₁ cFactor₁ =
      spinConnectedSubleading c₂ vevA₂ vevB₂ cFactor₂ := by
  subst h
  have hc : c₁ = c₂ := by ext i <;> [exact hR; exact hm; exact congrFun hx i; exact congrFun hy i]
  subst hc hA hB hC; rfl

/-- Compatibility of `spinConnectedSubleading` with restriction to `Finset.univ`. -/
theorem spinConnectedSubleading_restrictSubset_univ {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    spinConnectedSubleading (c.restrictSubset Finset.univ)
        (vevA ∘ subsetEmbed Finset.univ) (vevB ∘ subsetEmbed Finset.univ)
        (cFactor ∘ subsetEmbed Finset.univ) =
      spinConnectedSubleading c vevA vevB cFactor := by
  have he : ⇑(subsetEmbed (Finset.univ : Finset (Fin n))) =
      ⇑(Fin.castOrderIso (Finset.card_fin n)) :=
    (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _)
      (Fin.castOrderIso (Finset.card_fin n)).strictMono).symm
  exact spinConnectedSubleading_castOrderIso (Finset.card_fin n) _ c _ _ _ _ _ _ (by simp)
    (by simp) (by rw [StripConfig.restrictSubset_x, he]) (by rw [StripConfig.restrictSubset_y, he])
    (by rw [he]) (by rw [he]) (by rw [he])

/-- Compatibility of `spinConnectedSubleading` with restriction to a singleton `{j}`. -/
theorem spinConnectedSubleading_restrictSubset_singleton {n : ℕ} (c : StripConfig n) (j : Fin n)
    (vevA vevB cFactor : Fin n → ℝ) :
    spinConnectedSubleading (c.restrictSubset {j})
        (vevA ∘ subsetEmbed {j}) (vevB ∘ subsetEmbed {j}) (cFactor ∘ subsetEmbed {j}) =
      spinConnectedSubleading (c.restrictSingleton j)
        (fun _ => vevA j) (fun _ => vevB j) (fun _ => cFactor j) := by
  have he : ∀ k : Fin ({j} : Finset (Fin n)).card, subsetEmbed {j} k = j := fun k =>
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) rfl k)
  exact spinConnectedSubleading_castOrderIso (Finset.card_singleton j) _ _ _ _ _ _ _ _ (by simp)
    (by simp) (by ext k; simp [he]) (by ext k; simp [he]) (by ext k; simp [he])
    (by ext k; simp [he]) (by ext k; simp [he])

/-- Compatibility of `spinConnectedSubleading` with `(n - 1)`-element complement subsets
`Finset.univ.map (removeIdx j)`. -/
theorem spinConnectedSubleading_restrictSubset_map_removeIdx {n : ℕ} (c : StripConfig (n + 1))
    (j : Fin (n + 1)) (vevA vevB cFactor : Fin (n + 1) → ℝ) :
    spinConnectedSubleading (c.restrictSubset (Finset.univ.map (removeIdx j)))
        (vevA ∘ subsetEmbed (Finset.univ.map (removeIdx j)))
        (vevB ∘ subsetEmbed (Finset.univ.map (removeIdx j)))
        (cFactor ∘ subsetEmbed (Finset.univ.map (removeIdx j))) =
      spinConnectedSubleading (c.removePoint j)
        (vevA ∘ removeIdx j) (vevB ∘ removeIdx j) (cFactor ∘ removeIdx j) := by
  have h : (Finset.univ.map (removeIdx j)).card = n := (Finset.card_map _).trans (Finset.card_fin n)
  have heq : ⇑(subsetEmbed (Finset.univ.map (removeIdx j))) =
      fun k => removeIdx j (Fin.castOrderIso h k) :=
    (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_map_of_mem _ (Finset.mem_univ _))
      ((Fin.strictMono_succAbove j).comp (Fin.castOrderIso h).strictMono)).symm
  exact spinConnectedSubleading_castOrderIso h _ _ _ _ _ _ _ _ (by simp) (by simp)
    (by rw [StripConfig.restrictSubset_x, heq]; rfl)
    (by rw [StripConfig.restrictSubset_y, heq]; rfl)
    (by rw [heq]; rfl) (by rw [heq]; rfl) (by rw [heq]; rfl)

end ConnectedSubleading

/-! ### 3. Explicit `O(R⁻¹/²)` Formulas for `n = 1, 2, 3` and Two-Point Clustering -/

section LowDimSubleading

/-- Explicit `O(R⁻¹/²)` connected one-point magnetization correction
`[G_1^CP]_1 = (cFactor 0 / c.m) * passageProb c`. -/
theorem spinConnectedSubleading_one (c : StripConfig 1) (vevA vevB cFactor : Fin 1 → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor = (cFactor 0 / c.m) * passageProb c := by
  have huniv : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ]; simp
  have hc_ins : ∀ u' : Fin 0 → ℝ,
      ({ c with x := (0 : Fin 1).insertNth (c.x 0) u' } : StripConfig 1) = c := fun _ => by
    ext i <;> [rfl; rfl; skip; rfl]; fin_cases i; simp
  rw [spinConnectedSubleading_eq_sum_deriv_x, Fin.sum_univ_one, subleadingCoeffI_def,
    show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide, Finset.prod_empty, mul_one,
    deriv_stripClusterFun_updateX]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hc_ins]
  rw [integral_unique, huniv, one_smul]; field_simp [c.hm.ne']

/-- Explicit `O(R⁻¹/²)` full one-point magnetization correction
`[G_1]_1 = (cFactor 0 / c.m) * passageProb c`. -/
theorem spinCorrelatorSubleading_one (c : StripConfig 1) (vevA vevB cFactor : Fin 1 → ℝ) :
    spinCorrelatorSubleading c vevA vevB cFactor = (cFactor 0 / c.m) * passageProb c := by
  rw [spinCorrelatorSubleading_def,
    show (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty = {Finset.univ} by decide,
    Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, one_mul,
    spinConnectedSubleading_restrictSubset_univ, spinConnectedSubleading_one]

private lemma passageProb_two_eq_chi_gaussian (d : StripConfig 2) :
    let ρ := bridgeCorrCoeff (d.tau 0) (d.tau 1)
    passageProb d =
      1 / (Real.pi * corrScale d.R d.m ^ 2 * kappaFactor (d.tau 0) * kappaFactor (d.tau 1) *
          √(1 - ρ ^ 2)) *
        Real.exp (-(d.chi 0 ^ 2 - 2 * ρ * d.chi 0 * d.chi 1 + d.chi 1 ^ 2) / (1 - ρ ^ 2)) := by
  intro ρ
  have hlt : d.tau 1 < d.tau 0 := d.tau_strictAnti (by decide : (0 : Fin 2) < 1)
  have h0_abs := d.abs_tau_lt_one 0; have h1_abs := d.abs_tau_lt_one 1
  have h0 := abs_lt.mp h0_abs; have h1 := abs_lt.mp h1_abs
  have hk0_pos := kappaFactor_pos h0_abs; have hk1_pos := kappaFactor_pos h1_abs
  have hk0_sq := kappaFactor_sq h0_abs.le; have hk1_sq := kappaFactor_sq h1_abs.le
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by
    have := bridgeCorrCoeff_pos h0_abs h1_abs
    have := bridgeCorrCoeff_lt_one h0_abs h1_abs hlt; nlinarith
  have hρ_eq : ρ * (kappaFactor (d.tau 0) * kappaFactor (d.tau 1)) =
      (1 - d.tau 0) * (1 + d.tau 1) := by
    dsimp [ρ]; rw [bridgeCorrCoeff_def, max_eq_left hlt.le, min_eq_right hlt.le,
      div_mul_cancel₀ _ (mul_pos hk0_pos hk1_pos).ne']
  have h1ρ_eq : 1 - ρ ^ 2 = 2 * (d.tau 0 - d.tau 1) / ((1 + d.tau 0) * (1 - d.tau 1)) := by
    have hρ_sq : ρ ^ 2 * ((1 - d.tau 0 ^ 2) * (1 - d.tau 1 ^ 2)) =
        (1 - d.tau 0) ^ 2 * (1 + d.tau 1) ^ 2 := by
      rw [← hk0_sq, ← hk1_sq]
      linear_combination (ρ * kappaFactor (d.tau 0) * kappaFactor (d.tau 1) +
        (1 - d.tau 0) * (1 + d.tau 1)) * hρ_eq
    field_simp [show 1 + d.tau 0 ≠ 0 by linarith, show 1 - d.tau 1 ≠ 0 by linarith]
    exact mul_right_cancel₀ (mul_ne_zero (by linarith : 1 - d.tau 0 ≠ 0)
      (by linarith : 1 + d.tau 1 ≠ 0)) (by linear_combination -hρ_sq)
  have hrad : kappaFactor (d.tau 0) * kappaFactor (d.tau 1) * √(1 - ρ ^ 2) =
      √(2 * (1 - d.tau 0) * (d.tau 0 - d.tau 1) * (1 + d.tau 1)) := by
    symm; rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by positivity), mul_pow, mul_pow, hk0_sq, hk1_sq, Real.sq_sqrt h1ρ_pos.le,
      h1ρ_eq]; field_simp [show 1 + d.tau 0 ≠ 0 by linarith, show 1 - d.tau 1 ≠ 0 by linarith]; ring
  have heta : ∀ i : Fin 2, d.eta i = kappaFactor (d.tau i) * d.chi i := fun i => by
    rw [StripConfig.chi_def, chiVar_def, StripConfig.eta_def, StripConfig.tau_def]
    exact (mul_div_cancel₀ _ (kappaFactor_pos (d.abs_tau_lt_one i)).ne').symm
  have hcross : ρ * (1 + d.tau 0) * (1 - d.tau 1) =
      kappaFactor (d.tau 0) * kappaFactor (d.tau 1) := by
    apply mul_left_cancel₀ (mul_pos hk0_pos hk1_pos).ne'
    have hk_sq : (kappaFactor (d.tau 0) * kappaFactor (d.tau 1)) ^ 2 =
        (1 - d.tau 0 ^ 2) * (1 - d.tau 1 ^ 2) := by rw [mul_pow, hk0_sq, hk1_sq]
    linear_combination (1 + d.tau 0) * (1 - d.tau 1) * hρ_eq - hk_sq
  have hexp : -(1 / 2 : ℝ) * (d.eta 0 ^ 2 / (1 - d.tau 0) +
      (d.eta 0 - d.eta 1) ^ 2 / (d.tau 0 - d.tau 1) + d.eta 1 ^ 2 / (1 + d.tau 1)) =
      -(d.chi 0 ^ 2 - 2 * ρ * d.chi 0 * d.chi 1 + d.chi 1 ^ 2) / (1 - ρ ^ 2) := by
    have h01 : d.eta 0 * d.eta 1 = ρ * (1 + d.tau 0) * (1 - d.tau 1) * d.chi 0 * d.chi 1 := by
      rw [heta 0, heta 1]; linear_combination d.chi 0 * d.chi 1 * hcross.symm
    rw [sub_sq, mul_assoc 2, h01, heta 0, heta 1, mul_pow, mul_pow, hk0_sq, hk1_sq, h1ρ_eq]
    field_simp [show 1 - d.tau 0 ≠ 0 by linarith, show d.tau 0 - d.tau 1 ≠ 0 by linarith,
      show 1 + d.tau 1 ≠ 0 by linarith, show 1 + d.tau 0 ≠ 0 by linarith,
      show 1 - d.tau 1 ≠ 0 by linarith, show 2 * (d.tau 0 - d.tau 1) ≠ 0 by linarith]; ring
  rw [passageProb_two, ← hrad, hexp]; congr 1; ring

/-- Conditional left-orthant integral of `passageProb` for two insertions, pinning insertion `k`
at `c.x k` and integrating coordinate `j ≠ k` over `(-∞, c.x j]`. -/
theorem setIntegral_Iic_passageProb_two (c : StripConfig 2) {j k : Fin 2} (hjk : j ≠ k) :
    let ρ := bridgeCorrCoeff (c.tau 0) (c.tau 1)
    (∫ t in Set.Iic (c.x j), passageProb (c.updateX j t)) =
      (1 / 2 : ℝ) * passageProb (c.restrictSingleton k) *
        (1 + TauCeti.Real.erf ((c.chi j - ρ * c.chi k) / √(1 - ρ ^ 2))) := by
  intro ρ
  have hlt : c.tau 1 < c.tau 0 := c.tau_strictAnti (by decide : (0 : Fin 2) < 1)
  have hlam_pos := corrScale_pos c.hR c.hm
  have hkj_pos := kappaFactor_pos (c.abs_tau_lt_one j)
  have hkk_pos := kappaFactor_pos (c.abs_tau_lt_one k)
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by
    have := bridgeCorrCoeff_pos (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1)
    have := bridgeCorrCoeff_lt_one (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1) hlt; nlinarith
  let σ : ℝ := kappaFactor (c.tau j) * corrScale c.R c.m * √(1 - ρ ^ 2)
  have hσ_pos : 0 < σ := mul_pos (mul_pos hkj_pos hlam_pos) (Real.sqrt_pos.mpr h1ρ_pos)
  let μ : ℝ := kappaFactor (c.tau j) * corrScale c.R c.m * ρ * c.chi k
  let v : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hv_ne : v ≠ 0 := fun hv => by
    have h0 : σ ^ 2 / 2 = 0 := congrArg NNReal.toReal hv; nlinarith [sq_pos_of_pos hσ_pos]
  have h2v : √(2 * (v : ℝ)) = σ := by
    rw [show (2 : ℝ) * (v : ℝ) = σ ^ 2 by change 2 * (σ ^ 2 / 2) = σ ^ 2; ring,
      Real.sqrt_sq hσ_pos.le]
  have hfac : ∀ t : ℝ, passageProb (c.updateX j t) =
      passageProb (c.restrictSingleton k) * ProbabilityTheory.gaussianPDFReal μ v t := fun t => by
    have hchik : (c.updateX j t).chi k = c.chi k := by
      simp [StripConfig.chi_def, chiVar_def, rescaledX_def, hjk.symm]
    have hchij : (c.updateX j t).chi j = t / (kappaFactor (c.tau j) * corrScale c.R c.m) := by
      simp [StripConfig.chi_def, chiVar_def, rescaledX_def, ← StripConfig.tau_def]; ring
    have hden_swap : kappaFactor (c.tau 0) * kappaFactor (c.tau 1) =
        kappaFactor (c.tau k) * kappaFactor (c.tau j) := by
      fin_cases j <;> fin_cases k <;> simp_all [mul_comm]
    have hquad_swap : (c.updateX j t).chi 0 ^ 2 - 2 * ρ * (c.updateX j t).chi 0 *
          (c.updateX j t).chi 1 + (c.updateX j t).chi 1 ^ 2 =
        c.chi k ^ 2 - 2 * ρ * c.chi k * (t / (kappaFactor (c.tau j) * corrScale c.R c.m)) +
          (t / (kappaFactor (c.tau j) * corrScale c.R c.m)) ^ 2 := by
      rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by fin_cases j <;> fin_cases k <;> simp_all)
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [ (rw [hchij, hchik]; dsimp only [ρ]; ring);
          rw [hchij, hchik] ]
    have hexp_eq : -(c.chi k ^ 2 - 2 * ρ * c.chi k *
          (t / (kappaFactor (c.tau j) * corrScale c.R c.m)) +
          (t / (kappaFactor (c.tau j) * corrScale c.R c.m)) ^ 2) / (1 - ρ ^ 2) =
        -(c.chi k) ^ 2 + (-(t - μ) ^ 2 / (2 * (v : ℝ))) := by
      have hσ_sq : σ ^ 2 = (kappaFactor (c.tau j) * corrScale c.R c.m) ^ 2 * (1 - ρ ^ 2) := by
        dsimp [σ]; rw [mul_pow, Real.sq_sqrt h1ρ_pos.le]
      rw [show (2 : ℝ) * (v : ℝ) = σ ^ 2 by change 2 * (σ ^ 2 / 2) = σ ^ 2; ring, hσ_sq]
      dsimp [μ]; field_simp [hkj_pos.ne', hlam_pos.ne', h1ρ_pos.ne']; ring
    have h2piv : √(2 * Real.pi * (v : ℝ)) = √Real.pi * σ := by
      rw [show 2 * Real.pi * (v : ℝ) = Real.pi * σ ^ 2 by
        change 2 * Real.pi * (σ ^ 2 / 2) = _; ring, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hσ_pos.le]
    rw [passageProb_two_eq_chi_gaussian (c.updateX j t), passageProb_one (c.restrictSingleton k),
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [show (c.updateX j t).tau = c.tau from rfl, StripConfig.updateX_R,
      StripConfig.updateX_m, StripConfig.restrictSingleton_R, StripConfig.restrictSingleton_m,
      StripConfig.tau_restrictSingleton, StripConfig.chi_restrictSingleton]
    rw [mul_assoc (Real.pi * corrScale c.R c.m ^ 2), hden_swap, ← mul_assoc]
    dsimp only [ρ] at hquad_swap; rw [hquad_swap, hexp_eq, h2piv, Real.exp_add]; dsimp only [σ, ρ]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hkk_pos.ne', hkj_pos.ne',
      hlam_pos.ne', (Real.sqrt_pos.mpr h1ρ_pos).ne']; rw [Real.sq_sqrt Real.pi_pos.le]
  simp_rw [hfac, integral_const_mul, TauCeti.Probability.integral_Iic_gaussianPDFReal μ hv_ne, h2v]
  have hxj : c.x j = kappaFactor (c.tau j) * corrScale c.R c.m * c.chi j := by
    simp only [StripConfig.chi_def, chiVar_def, rescaledX_def, ← StripConfig.tau_def]
    field_simp [hkj_pos.ne', hlam_pos.ne']
  rw [show (c.x j - μ) / σ = (c.chi j - ρ * c.chi k) / √(1 - ρ ^ 2) by
    rw [hxj]; dsimp [μ, σ]; field_simp [hkj_pos.ne', hlam_pos.ne', (Real.sqrt_pos.mpr h1ρ_pos).ne']]
  ring

private lemma integral_finOne_eq (f : ℝ → ℝ) : (∫ u' : Fin 1 → ℝ, f (u' 0)) = ∫ t : ℝ, f t :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f

private lemma deriv_stripClusterFun_two_aux (c : StripConfig 2) {j k : Fin 2} (hjk : j ≠ k) :
    deriv (fun s => stripClusterFun (c.updateX j s)) (c.x j) =
      2 * passageProb (c.restrictSingleton j) * TauCeti.Real.erf
        ((c.chi k - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi j) /
          √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) := by
  rw [deriv_stripClusterFun_updateX c j]
  have hk0 : j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 := by fin_cases j <;> fin_cases k <;> simp_all
  have hsucc : j.succAbove 0 = k := by rcases hk0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hk_succ : k.succAbove 0 = j := by rcases hk0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hins : ∀ u' : Fin 1 → ℝ,
      ({ c with x := j.insertNth (c.x j) u' } : StripConfig 2) = c.updateX k (u' 0) := fun u' => by
    ext i <;> [rfl; rfl; skip; rfl]
    by_cases hik : i = k
    · subst hik; rw [StripConfig.updateX_x, Function.update_self, ← hsucc]
      exact j.insertNth_apply_succAbove (α := fun _ => ℝ) (c.x j) u' 0
    · have hij : i = j := by fin_cases j <;> fin_cases k <;> fin_cases i <;> simp_all
      subst hij; simp [hik]
  simp only [Fin.prod_univ_one, hins, hsucc]
  rw [integral_finOne_eq (fun t => passageProb (c.updateX k t) * if t ≤ c.x k then (1 : ℝ) else -1)]
  have hsplit : (fun t : ℝ => passageProb (c.updateX k t) * if t ≤ c.x k then (1 : ℝ) else -1) =
      fun t => 2 * (Set.Iic (c.x k)).indicator (fun s => passageProb (c.updateX k s)) t -
        passageProb (c.updateX k t) := funext fun t => by
    by_cases ht : t ≤ c.x k <;> simp [ht]; ring
  have hint : Integrable (fun t : ℝ => passageProb (c.updateX k t)) volume := by
    by_contra h
    linarith [integral_undef h, integral_passageProb_updateX c k, passageProb_pos (c.removePoint k)]
  have hrem : c.removePoint k = c.restrictSingleton j := by
    ext i <;> [simp; simp; simp [Fin.eq_zero i, hk_succ]; simp [Fin.eq_zero i, hk_succ]]
  rw [hsplit, integral_sub ((hint.indicator measurableSet_Iic).const_mul 2) hint,
    integral_const_mul, integral_indicator measurableSet_Iic, integral_passageProb_updateX, hrem,
    setIntegral_Iic_passageProb_two c hjk.symm]; ring

/-- First horizontal partial derivative `∂_{x_0} 𝒢_2` of the two-point strip cluster function in
terms of the marginal passage probability `P_1(x_0, y_0)` and `erf`. -/
theorem deriv_stripClusterFun_two_fst (c : StripConfig 2) :
    deriv (fun s => stripClusterFun (c.updateX 0 s)) (c.x 0) =
      2 * passageProb (c.restrictSingleton 0) *
        TauCeti.Real.erf
          ((c.chi 1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 0) /
            √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) :=
  deriv_stripClusterFun_two_aux c (by decide : (0 : Fin 2) ≠ 1)

/-- Second horizontal partial derivative `∂_{x_1} 𝒢_2` of the two-point strip cluster function in
terms of the marginal passage probability `P_1(x_1, y_1)` and `erf`. -/
theorem deriv_stripClusterFun_two_snd (c : StripConfig 2) :
    deriv (fun s => stripClusterFun (c.updateX 1 s)) (c.x 1) =
      2 * passageProb (c.restrictSingleton 1) *
        TauCeti.Real.erf
          ((c.chi 0 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 1) /
            √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) :=
  deriv_stripClusterFun_two_aux c (by decide : (1 : Fin 2) ≠ 0)

/-- Repaired rescaled-derivative representation of `[G_2^CP]_1`, retaining the minus sign from
`I_{k, 2} = -c_{ab}^{(\sigma_k)} \widehat{\sigma}_{3 - k}` in `(29012021_1117)`. -/
theorem spinConnectedSubleading_two_eq_deriv_eta (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      1 / √(2 * c.m * c.R) *
        (-(cFactor 0 * vevHalfJump (vevA 1) (vevB 1)) *
            deriv (fun η0 =>
              stripClusterFun (c.updateX 0 (corrScale c.R c.m * η0))) (c.eta 0) -
          cFactor 1 * vevHalfJump (vevA 0) (vevB 0) *
            deriv (fun η1 =>
              stripClusterFun (c.updateX 1 (corrScale c.R c.m * η1))) (c.eta 1)) := by
  rw [spinConnectedSubleading_def, Fin.sum_univ_two, subleadingCoeffI_def, subleadingCoeffI_def,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.prod_singleton, Finset.prod_singleton]; ring

/-- Explicit `O(R⁻¹/²)` connected two-point spin correlation correction `[G_2^CP]_1` in terms of
marginal passage probabilities `P_1` and `erf` (matching `(08042021_0954)` and line 1894, and
repairing the omitted minus sign on line 1610). -/
theorem spinConnectedSubleading_two (c : StripConfig 2) (vevA vevB cFactor : Fin 2 → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      -(cFactor 0 / c.m) * passageProb (c.restrictSingleton 0) *
          vevHalfJump (vevA 1) (vevB 1) *
          TauCeti.Real.erf
            ((c.chi 1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 0) /
              √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) -
        (cFactor 1 / c.m) * passageProb (c.restrictSingleton 1) *
          vevHalfJump (vevA 0) (vevB 0) *
          TauCeti.Real.erf
            ((c.chi 0 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 1) /
              √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) := by
  rw [spinConnectedSubleading_eq_sum_deriv_x, Fin.sum_univ_two, subleadingCoeffI_def,
    subleadingCoeffI_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton,
    Finset.prod_singleton, deriv_stripClusterFun_two_fst, deriv_stripClusterFun_two_snd]
  field_simp [c.hm.ne']; ring

/-- Concrete genuine-carrier counterexample showing that the unsigned sum printed on line 1610 of
`arXiv:2104.05073v1` disagrees with `spinConnectedSubleading` on `StripConfig 2`. -/
theorem spinConnectedSubleading_two_ne_unsigned_eta_sum :
    ∃ (c : StripConfig 2) (vevA vevB cFactor : Fin 2 → ℝ),
      spinConnectedSubleading c vevA vevB cFactor ≠
        1 / √(2 * c.m * c.R) *
          (cFactor 0 * vevHalfJump (vevA 1) (vevB 1) *
              deriv (fun η0 =>
                stripClusterFun (c.updateX 0 (corrScale c.R c.m * η0))) (c.eta 0) +
            cFactor 1 * vevHalfJump (vevA 0) (vevB 0) *
              deriv (fun η1 =>
                stripClusterFun (c.updateX 1 (corrScale c.R c.m * η1))) (c.eta 1)) := by
  let c : StripConfig 2 := uniformStripConfig 2 2 1 two_pos one_pos ![0, 1]
  refine ⟨c, fun _ => 1, fun _ => -1, ![1, 0], fun heq => ?_⟩
  have hrep := spinConnectedSubleading_two_eq_deriv_eta c (fun _ => 1) (fun _ => -1) ![1, 0]
  have hzero : spinConnectedSubleading c (fun _ => 1) (fun _ => -1) ![1, 0] = 0 := by linarith
  rw [spinConnectedSubleading_two] at hzero
  have hchi0 : c.chi 0 = 0 := by
    simp [c, uniformStripConfig_def, StripConfig.chi_def, chiVar_def, rescaledX_def]
  have hchi1_pos : 0 < c.chi 1 :=
    div_pos (div_pos one_pos (corrScale_pos c.hR c.hm)) (kappaFactor_pos (c.abs_tau_lt_one 1))
  have hρ_lt := bridgeCorrCoeff_lt_one (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1)
    (c.tau_strictAnti (by decide : (0 : Fin 2) < 1))
  have hρ_pos := bridgeCorrCoeff_pos (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1)
  have herf_pos : 0 < TauCeti.Real.erf ((c.chi 1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 0) /
      √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2)) := by
    rw [hchi0, mul_zero, sub_zero]
    exact TauCeti.Real.erf_pos (div_pos hchi1_pos (Real.sqrt_pos.mpr (by nlinarith)))
  have hp_pos := passageProb_pos (c.restrictSingleton 0)
  rw [show (![1, 0] : Fin 2 → ℝ) 0 = 1 from rfl, show (![1, 0] : Fin 2 → ℝ) 1 = 0 from rfl,
    show c.m = 1 from rfl, show vevHalfJump (1 : ℝ) (-1) = 1 by simp [vevHalfJump_def]] at hzero
  nlinarith

/-- Explicit `O(R⁻¹/²)` full two-point spin correlation correction `[G_2]_1`, combining connected
and single-leg disconnected contributions in terms of `P_1` and `erf`. -/
theorem spinCorrelatorSubleading_two (c : StripConfig 2) (vevA vevB cFactor : Fin 2 → ℝ) :
    spinCorrelatorSubleading c vevA vevB cFactor =
      (cFactor 0 / c.m) * passageProb (c.restrictSingleton 0) *
          (vevAvg (vevA 1) (vevB 1) -
            vevHalfJump (vevA 1) (vevB 1) *
              TauCeti.Real.erf
                ((c.chi 1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 0) /
                  √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2))) +
        (cFactor 1 / c.m) * passageProb (c.restrictSingleton 1) *
          (vevAvg (vevA 0) (vevB 0) -
            vevHalfJump (vevA 0) (vevB 0) *
              TauCeti.Real.erf
                ((c.chi 0 - bridgeCorrCoeff (c.tau 0) (c.tau 1) * c.chi 1) /
                  √(1 - bridgeCorrCoeff (c.tau 0) (c.tau 1) ^ 2))) := by
  rw [spinCorrelatorSubleading_def,
    show (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty =
      {Finset.univ, {0}, {1}} by decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sdiff_self, show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide, Finset.prod_empty, one_mul,
    Finset.prod_singleton, Finset.prod_singleton, spinConnectedSubleading_restrictSubset_univ,
    spinConnectedSubleading_restrictSubset_singleton,
    spinConnectedSubleading_restrictSubset_singleton, spinConnectedSubleading_two,
    spinConnectedSubleading_one, spinConnectedSubleading_one,
    StripConfig.restrictSingleton_m, StripConfig.restrictSingleton_m]; ring

private lemma tendsto_spinCorrelatorSubleading_two_limit (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) {j k : Fin 2} (hjk : j ≠ k) (isTop : Bool) :
    Tendsto (fun t => spinCorrelatorSubleading (c.updateX j t) vevA vevB cFactor)
      (if isTop then atTop else atBot)
      (𝓝 ((if isTop then vevB j else vevA j) * (cFactor k / c.m) *
        passageProb (c.restrictSingleton k))) := by
  let ρ := bridgeCorrCoeff (c.tau 0) (c.tau 1)
  have hlt : c.tau 1 < c.tau 0 := c.tau_strictAnti (by decide : (0 : Fin 2) < 1)
  have hρ_pos := bridgeCorrCoeff_pos (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1)
  have hρ_lt := bridgeCorrCoeff_lt_one (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1) hlt
  have hs_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hα_pos : 0 < (corrScale c.R c.m * kappaFactor (c.tau j))⁻¹ :=
    inv_pos.mpr (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  let l : Filter ℝ := if isTop then atTop else atBot; let sgn : ℝ := if isTop then 1 else -1
  have hchi_eq : ∀ t : ℝ, (c.updateX j t).chi j =
      (corrScale c.R c.m * kappaFactor (c.tau j))⁻¹ * t := fun t => by
    simp [StripConfig.chi_def, chiVar_def, rescaledX_def, ← StripConfig.tau_def]; ring
  have hp : ∀ hsq : Tendsto (fun t : ℝ => ((c.updateX j t).chi j) ^ 2) l atTop,
      Tendsto (fun t : ℝ => passageProb ((c.updateX j t).restrictSingleton j)) l (𝓝 0) :=
    fun hsq => by
      rw [show (fun t : ℝ => passageProb ((c.updateX j t).restrictSingleton j)) = fun t =>
          1 / (√Real.pi * kappaFactor (c.tau j) * corrScale c.R c.m) *
            Real.exp (-((c.updateX j t).chi j) ^ 2) from funext fun t => by
          rw [passageProb_one ((c.updateX j t).restrictSingleton j)]; simp [StripConfig.tau_def]]
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul _
  have hlimbs : Tendsto (fun t => passageProb ((c.updateX j t).restrictSingleton j)) l (𝓝 0) ∧
      Tendsto (fun t => TauCeti.Real.erf ((c.chi k - ρ * (c.updateX j t).chi j) / √(1 - ρ ^ 2)))
        l (𝓝 (-sgn)) ∧
      Tendsto (fun t => TauCeti.Real.erf (((c.updateX j t).chi j - ρ * c.chi k) / √(1 - ρ ^ 2)))
        l (𝓝 sgn) := by
    cases isTop <;> simp only [l, sgn, Bool.false_eq_true, ↓reduceIte]
    · have hchi := (Tendsto.const_mul_atBot hα_pos tendsto_id).congr fun t => (hchi_eq t).symm
      refine ⟨hp (((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_neg_atBot_atTop.comp hchi)).congr fun _ => by simp),
        (TauCeti.Real.tendsto_erf_atTop.comp (Filter.tendsto_atTop.2 fun b => by
          filter_upwards [(Filter.tendsto_atBot.mp hchi) ((c.chi k - b * √(1 - ρ ^ 2)) / ρ)]
            with t ht; rw [le_div_iff₀ hs_pos]; linarith [(le_div_iff₀ hρ_pos).mp ht])).trans_eq
          (congrArg nhds (by norm_num)),
        TauCeti.Real.tendsto_erf_atBot.comp (Filter.tendsto_atBot.2 fun b => by
          filter_upwards [(Filter.tendsto_atBot.mp hchi) (b * √(1 - ρ ^ 2) + ρ * c.chi k)]
            with t ht; rw [div_le_iff₀ hs_pos]; linarith)⟩
    · have hchi := (Tendsto.const_mul_atTop hα_pos tendsto_id).congr fun t => (hchi_eq t).symm
      refine ⟨hp ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hchi),
        TauCeti.Real.tendsto_erf_atBot.comp (Filter.tendsto_atBot.2 fun b => by
          filter_upwards [(Filter.tendsto_atTop.mp hchi) ((c.chi k - b * √(1 - ρ ^ 2)) / ρ)]
            with t ht; rw [div_le_iff₀ hs_pos]; linarith [(div_le_iff₀ hρ_pos).mp ht]),
        TauCeti.Real.tendsto_erf_atTop.comp (Filter.tendsto_atTop.2 fun b => by
          filter_upwards [(Filter.tendsto_atTop.mp hchi) (b * √(1 - ρ ^ 2) + ρ * c.chi k)]
            with t ht; rw [le_div_iff₀ hs_pos]; linarith)⟩
  have ht1 : Tendsto (fun t : ℝ => (cFactor j / c.m) *
      passageProb ((c.updateX j t).restrictSingleton j) * (vevAvg (vevA k) (vevB k) -
        vevHalfJump (vevA k) (vevB k) * TauCeti.Real.erf
          ((c.chi k - ρ * (c.updateX j t).chi j) / √(1 - ρ ^ 2)))) l (𝓝 0) := by
    simpa using (hlimbs.1.const_mul _).mul ((tendsto_const_nhds (x := vevAvg (vevA k) (vevB k))).sub
      (hlimbs.2.1.const_mul (vevHalfJump (vevA k) (vevB k))))
  have hval : (cFactor k / c.m) * passageProb (c.restrictSingleton k) *
      (vevAvg (vevA j) (vevB j) - vevHalfJump (vevA j) (vevB j) * sgn) =
      (if isTop then vevB j else vevA j) * (cFactor k / c.m) *
        passageProb (c.restrictSingleton k) := by
    cases isTop <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    · linear_combination (cFactor k / c.m) * passageProb (c.restrictSingleton k) *
        vevAvg_add_vevHalfJump (vevA j) (vevB j)
    · linear_combination (cFactor k / c.m) * passageProb (c.restrictSingleton k) *
        vevAvg_sub_vevHalfJump (vevA j) (vevB j)
  have ht2 := hval ▸ (((tendsto_const_nhds (x := vevAvg (vevA j) (vevB j))).sub
    (hlimbs.2.2.const_mul (vevHalfJump (vevA j) (vevB j)))).const_mul
    ((cFactor k / c.m) * passageProb (c.restrictSingleton k)))
  refine (ht1.add ht2).congr (fun t => ?_) |>.trans (by rw [zero_add])
  have hsingk : (c.updateX j t).restrictSingleton k = c.restrictSingleton k := by
    ext i <;> [simp; simp; skip; skip] <;> { fin_cases i; simp [hjk.symm] }
  have hchik : (c.updateX j t).chi k = c.chi k := by
    simp [StripConfig.chi_def, chiVar_def, rescaledX_def, hjk.symm]
  rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by fin_cases j <;> fin_cases k <;> simp_all)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [spinCorrelatorSubleading_two (c.updateX 0 t), hsingk, hchik]
    simp [StripConfig.updateX_m, show (c.updateX 0 t).tau = c.tau from rfl, ρ]
  · rw [spinCorrelatorSubleading_two (c.updateX 1 t), hsingk, hchik]
    simp [StripConfig.updateX_m, show (c.updateX 1 t).tau = c.tau from rfl, ρ]; ring

/-- Clustering limit of `[G_2]_1` as `x_0 → -∞`, factorizing into `vevA 0` times the one-point
subleading correction at insertion `1`. -/
theorem tendsto_spinCorrelatorSubleading_two_fst_atBot (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    Tendsto (fun t => spinCorrelatorSubleading (c.updateX 0 t) vevA vevB cFactor) atBot
      (𝓝 (vevA 0 * (cFactor 1 / c.m) * passageProb (c.restrictSingleton 1))) :=
  tendsto_spinCorrelatorSubleading_two_limit c vevA vevB cFactor (by decide : (0 : Fin 2) ≠ 1) false

/-- Clustering limit of `[G_2]_1` as `x_0 → +∞`, factorizing into `vevB 0` times the one-point
subleading correction at insertion `1`. -/
theorem tendsto_spinCorrelatorSubleading_two_fst_atTop (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    Tendsto (fun t => spinCorrelatorSubleading (c.updateX 0 t) vevA vevB cFactor) atTop
      (𝓝 (vevB 0 * (cFactor 1 / c.m) * passageProb (c.restrictSingleton 1))) :=
  tendsto_spinCorrelatorSubleading_two_limit c vevA vevB cFactor (by decide : (0 : Fin 2) ≠ 1) true

/-- Clustering limit of `[G_2]_1` as `x_1 → -∞`, factorizing into `vevA 1` times the one-point
subleading correction at insertion `0`. -/
theorem tendsto_spinCorrelatorSubleading_two_snd_atBot (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    Tendsto (fun t => spinCorrelatorSubleading (c.updateX 1 t) vevA vevB cFactor) atBot
      (𝓝 (vevA 1 * (cFactor 0 / c.m) * passageProb (c.restrictSingleton 0))) :=
  tendsto_spinCorrelatorSubleading_two_limit c vevA vevB cFactor (by decide : (1 : Fin 2) ≠ 0) false

/-- Clustering limit of `[G_2]_1` as `x_1 → +∞`, factorizing into `vevB 1` times the one-point
subleading correction at insertion `0`. -/
theorem tendsto_spinCorrelatorSubleading_two_snd_atTop (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    Tendsto (fun t => spinCorrelatorSubleading (c.updateX 1 t) vevA vevB cFactor) atTop
      (𝓝 (vevB 1 * (cFactor 0 / c.m) * passageProb (c.restrictSingleton 0))) :=
  tendsto_spinCorrelatorSubleading_two_limit c vevA vevB cFactor (by decide : (1 : Fin 2) ≠ 0) true

/-- Explicit `O(R⁻¹/²)` three-point spin correlation expansion `[G_3]_1` into the three-body
connected correction, three `vevAvg * [G_2^CP]_1` terms, and three `vevAvg * vevAvg * [G_1^CP]_1`
terms. -/
theorem spinCorrelatorSubleading_three (c : StripConfig 3) (vevA vevB cFactor : Fin 3 → ℝ) :
    spinCorrelatorSubleading c vevA vevB cFactor =
      spinConnectedSubleading c vevA vevB cFactor +
        vevAvg (vevA 0) (vevB 0) * spinConnectedSubleading (c.removePoint 0)
          (vevA ∘ removeIdx 0) (vevB ∘ removeIdx 0) (cFactor ∘ removeIdx 0) +
        vevAvg (vevA 1) (vevB 1) * spinConnectedSubleading (c.removePoint 1)
          (vevA ∘ removeIdx 1) (vevB ∘ removeIdx 1) (cFactor ∘ removeIdx 1) +
        vevAvg (vevA 2) (vevB 2) * spinConnectedSubleading (c.removePoint 2)
          (vevA ∘ removeIdx 2) (vevB ∘ removeIdx 2) (cFactor ∘ removeIdx 2) +
        vevAvg (vevA 0) (vevB 0) * vevAvg (vevA 1) (vevB 1) * spinConnectedSubleading
          (c.restrictSingleton 2) (fun _ => vevA 2) (fun _ => vevB 2) (fun _ => cFactor 2) +
        vevAvg (vevA 0) (vevB 0) * vevAvg (vevA 2) (vevB 2) * spinConnectedSubleading
          (c.restrictSingleton 1) (fun _ => vevA 1) (fun _ => vevB 1) (fun _ => cFactor 1) +
        vevAvg (vevA 1) (vevB 1) * vevAvg (vevA 2) (vevB 2) * spinConnectedSubleading
          (c.restrictSingleton 0) (fun _ => vevA 0) (fun _ => vevB 0) (fun _ => cFactor 0) := by
  have h12 : ({1, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 0) := by decide
  have h02 : ({0, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 1) := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) = Finset.univ.map (removeIdx 2) := by decide
  rw [spinCorrelatorSubleading_def,
    show (Finset.univ : Finset (Finset (Fin 3))).filter Finset.Nonempty =
      {Finset.univ, {1, 2}, {0, 2}, {0, 1}, {2}, {1}, {0}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sdiff_self, show (Finset.univ : Finset (Fin 3)) \ {1, 2} = {0} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {0, 2} = {1} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} by decide, Finset.prod_empty, one_mul,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    spinConnectedSubleading_restrictSubset_univ, h12, h02, h01]
  simp_rw [Finset.prod_singleton, spinConnectedSubleading_restrictSubset_map_removeIdx,
    spinConnectedSubleading_restrictSubset_singleton]; ring

end LowDimSubleading

end Papers.arxiv_2104_05073
