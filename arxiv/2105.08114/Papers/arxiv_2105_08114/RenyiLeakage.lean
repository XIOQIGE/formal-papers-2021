module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy
public import Papers.arxiv_2105_08114.Defs

import PaperLib.InformationTheory.Renyi.Monotonicity
import PaperLib.InformationTheory.Renyi.MutualInformation
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rényi Divergence Information Leakage in Probabilistic PIR

Rényi-divergence information leakage $\rho_\alpha = D_\alpha(P \Vert U)$, finite-alphabet closed
forms across $\alpha \in (0, 1) \cup (1, \infty)$, $\alpha = 1$, and $\alpha = \infty$, order
continuity limits, zero-leakage characterization, uniform-reference Rényi-entropy complementarity,
and normalized Rényi leakage $\bar{\rho}_\alpha = D_\alpha(P \Vert U) / H_\alpha(U)$
(`arXiv:2105.08114v1`, Sections III.A and IV.C) proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.renyiLeakage`: Rényi divergence leakage
  $\rho_\alpha = D_\alpha(P \Vert U)$.
- `Papers.arxiv_2105_08114.renyiLeakage_eq_zero_iff`: $\rho_\alpha = 0 \iff P = U$ for
  full-support $U$ and $\alpha \ne 0$.
- `Papers.arxiv_2105_08114.renyiLeakage_ofReal_eq`,
  `Papers.arxiv_2105_08114.renyiLeakage_one_eq`,
  `Papers.arxiv_2105_08114.renyiLeakage_top_eq`: closed-form finite-sum and max-divergence
  formulas for $\rho_\alpha$, $\rho_1$, and $\rho_\infty$.
- `Papers.arxiv_2105_08114.tendsto_renyiLeakage_nhdsNE_one`,
  `Papers.arxiv_2105_08114.tendsto_renyiLeakage_atTop`: order-continuity limits
  $\lim_{\alpha \to 1} \rho_\alpha = \rho_1$ and $\lim_{\alpha \to \infty} \rho_\alpha =
  \rho_\infty$.
- `Papers.arxiv_2105_08114.renyiLeakage_uniform_add_entropy`,
  `Papers.arxiv_2105_08114.renyiLeakage_uniform_ofReal_eq`,
  `Papers.arxiv_2105_08114.renyiLeakage_uniform_one_eq`,
  `Papers.arxiv_2105_08114.renyiLeakage_uniform_top_eq`: uniform-reference complementarity
  $\rho_\alpha + H_\alpha(P) = \log M$ and objective formulas.
- `Papers.arxiv_2105_08114.normalizedRenyiLeakage`,
  `Papers.arxiv_2105_08114.normalizedRenyiLeakage_uniform_eq`: normalized information leakage
  $\bar{\rho}_\alpha = D_\alpha(P \Vert U) / H_\alpha(U)$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section III.A: `renyiLeakage`, `renyiLeakage_ofReal_eq`, `renyiLeakage_one_eq`,
  `renyiLeakage_top_eq`, `tendsto_renyiLeakage_nhdsNE_one`, `tendsto_renyiLeakage_atTop`,
  `renyiLeakage_eq_zero_iff`, `renyiLeakage_uniform_add_entropy`.
- Section III.B:
  `renyiLeakage_uniform_ofReal_eq`, `renyiLeakage_uniform_one_eq`,
  `renyiLeakage_uniform_top_eq`.
- Section IV.C: `normalizedRenyiLeakage`,
  `normalizedRenyiLeakage_uniform_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2105_08114

/-- Information leakage $\rho_\alpha = D_\alpha(P \Vert U)$ measured by the Rényi divergence of
extended order $\alpha \in [0, \infty]$ from reference distribution `u` to option distribution
`p`. -/
def renyiLeakage {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (p u : PMF X) : ℝ :=
  (renyiDiv α p.toMeasure u.toMeasure).toReal

/-- Definitional unfolding of `renyiLeakage`. -/
lemma renyiLeakage_def {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (p u : PMF X) :
    renyiLeakage α p u = (renyiDiv α p.toMeasure u.toMeasure).toReal := by rfl

/-- Nonnegativity of Rényi divergence leakage $\rho_\alpha \ge 0$. -/
theorem renyiLeakage_nonneg {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (p u : PMF X) :
    0 ≤ renyiLeakage α p u :=
  ENNReal.toReal_nonneg

private lemma essSup_singleton_eq_iSup {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (hν : ∀ x : X, ν {x} ≠ 0) (f : X → ℝ≥0∞) :
    essSup f ν = ⨆ x, f x :=
  le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall (le_iSup f)))
    (iSup_le fun x ↦ by
      by_contra! hlt
      have h0 : ν {y | ¬ f y ≤ essSup f ν} = 0 := ae_iff.1 (ENNReal.ae_le_essSup f)
      exact hν x (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt)) h0))

/-- When the reference distribution `u` on a finite discrete space `X` has full support,
`renyiDiv α p.toMeasure u.toMeasure` is finite for every $\alpha \in [0, \infty]$ and every
`p : PMF X`. -/
theorem renyiDiv_pmf_ne_top {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (α : ℝ≥0∞) (p : PMF X) {u : PMF X}
    (hu : ∀ x : X, u x ≠ 0) :
    renyiDiv α p.toMeasure u.toMeasure ≠ ∞ := by
  have hne : Nonempty X := p.support_nonempty.nonempty
  have hu_meas : ∀ x : X, u.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [u.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact hu x
  have hac : p.toMeasure ≪ u.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hu_meas
  have hle : renyiDiv α p.toMeasure u.toMeasure ≤ renyiDiv ∞ p.toMeasure u.toMeasure :=
    renyiDiv_le_renyiDiv le_top
  refine ne_top_of_le_ne_top ?_ hle
  rw [renyiDiv_top, maxDiv_of_ac hac, essSup_singleton_eq_iSup hu_meas]
  have hrn : ∀ x : X, p.toMeasure.rnDeriv u.toMeasure x = p x / u x := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hu_meas x) (measure_ne_top _ _),
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      u.toMeasure_apply_singleton x (measurableSet_singleton x)]
  simp_rw [hrn]
  set S : ℝ≥0∞ := ⨆ x : X, p x / u x
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hS_pos : 0 < S :=
    (ENNReal.div_pos ((p.mem_support_iff a).1 ha) (u.apply_ne_top a)).trans_le
      (le_iSup (fun x ↦ p x / u x) a)
  have hS_top : S ≠ ∞ := by
    have ⟨x₀, hx₀⟩ := Finite.exists_max (fun x : X ↦ p x / u x)
    have hSup : S = p x₀ / u x₀ := le_antisymm (iSup_le hx₀) (le_iSup (fun x ↦ p x / u x) x₀)
    rw [hSup]
    exact ENNReal.div_ne_top (p.apply_ne_top x₀) (hu x₀)
  rw [ENNReal.log_pos_real hS_pos.ne' hS_top, EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_ne_top

/-- Under full-support `u` on a finite discrete space `X` and $\alpha \ne 0$, information leakage
equals zero if and only if $P = U$ (perfect privacy). -/
theorem renyiLeakage_eq_zero_iff {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ≥0∞} (hα : α ≠ 0) (p : PMF X) {u : PMF X}
    (hu : ∀ x : X, u x ≠ 0) :
    renyiLeakage α p u = 0 ↔ p = u := by
  rw [renyiLeakage_def, ENNReal.toReal_eq_zero_iff, or_iff_left (renyiDiv_pmf_ne_top α p hu),
    renyiDiv_eq_zero_iff hα]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun μ : Measure X ↦ μ {x}) h
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x),
      u.toMeasure_apply_singleton x (measurableSet_singleton x)] at hx
  · rintro rfl
    rfl

/-- Explicit finite-sum formula
$\rho_\alpha = \frac{1}{\alpha - 1} \log \sum_x \frac{p(x)^\alpha}{u(x)^{\alpha - 1}}$ for
$0 < \alpha < \infty$ with $\alpha \ne 1$ and full-support `u`. -/
theorem renyiLeakage_ofReal_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) {u : PMF X}
    (hu : ∀ x : X, u x ≠ 0) :
    renyiLeakage (ENNReal.ofReal α) p u =
      (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α / (u x).toReal ^ (α - 1)) := by
  have hu_meas : ∀ x : X, u.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [u.toMeasure_apply_singleton x (measurableSet_singleton x)]; exact hu x
  have hac : p.toMeasure ≪ u.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hu_meas
  have hrn : ∀ x : X, p.toMeasure.rnDeriv u.toMeasure x = p x / u x := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hu_meas x) (measure_ne_top _ _),
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      u.toMeasure_apply_singleton x (measurableSet_singleton x)]
  set T : ℝ := ∑ x : X, (p x).toReal ^ α / (u x).toReal ^ (α - 1)
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hu_pos : ∀ x : X, 0 < (u x).toReal := fun x ↦ ENNReal.toReal_pos (hu x) (u.apply_ne_top x)
  have hT_pos : 0 < T := by
    have ha_pos : 0 < (p a).toReal ^ α / (u a).toReal ^ (α - 1) :=
      div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha)
        (p.apply_ne_top a)) α) (Real.rpow_pos_of_pos (hu_pos a) _)
    exact ha_pos.trans_le (Finset.single_le_sum (fun x _ ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg (hu_pos x).le _)) (Finset.mem_univ a))
  have hhell : hellingerIntegral α p.toMeasure u.toMeasure = ENNReal.ofReal T := by
    rw [hellingerIntegral_of_pos_of_ac hα₀ hac, lintegral_fintype]
    have hterm : ∀ x : X, (p.toMeasure.rnDeriv u.toMeasure x) ^ α * u.toMeasure {x} =
        ENNReal.ofReal ((p x).toReal ^ α / (u x).toReal ^ (α - 1)) := fun x ↦ by
      rw [hrn x, u.toMeasure_apply_singleton x (measurableSet_singleton x)]
      have hdiv : p x / u x = ENNReal.ofReal ((p x).toReal / (u x).toReal) := by
        rw [ENNReal.ofReal_div_of_pos (hu_pos x), ENNReal.ofReal_toReal (p.apply_ne_top x),
          ENNReal.ofReal_toReal (u.apply_ne_top x)]
      have hu_eq : u x = ENNReal.ofReal (u x).toReal :=
        (ENNReal.ofReal_toReal (u.apply_ne_top x)).symm
      rw [hdiv, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg (hu_pos x).le)
        hα₀.le]
      nth_rw 2 [hu_eq]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg
        (hu_pos x).le) α)]
      congr 1
      rw [Real.div_rpow ENNReal.toReal_nonneg (hu_pos x).le, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Real.rpow_neg (hu_pos x).le, ← Real.rpow_add_one (hu_pos x).ne',
        ← Real.rpow_neg (hu_pos x).le]
      congr 1
      ring
    simp_rw [hterm]
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α) (Real.rpow_nonneg (hu_pos x).le _)]
  have hnonneg : 0 ≤ (α - 1)⁻¹ * Real.log T := by
    have hdiv := renyiDiv_ofReal hα₀ hα₁ p.toMeasure u.toMeasure
    rw [hhell, ENNReal.log_ofReal_of_pos hT_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal] at hdiv
    by_contra! hneg
    have hzero : ENNReal.ofReal ((α - 1)⁻¹ * Real.log T) = 0 := ENNReal.ofReal_of_nonpos hneg.le
    rw [← hdiv] at hzero
    have hp_eq_u : p.toMeasure = u.toMeasure :=
      (renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hα₀).ne').1 hzero
    have hT_one : T = 1 := by
      have hp_u : p = u := by
        ext x
        have hx := congrArg (fun μ : Measure X ↦ μ {x}) hp_eq_u
        rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x),
          u.toMeasure_apply_singleton x (measurableSet_singleton x)] at hx
      subst hp_u
      have hterm1 : ∀ x : X, (p x).toReal ^ α / (p x).toReal ^ (α - 1) = (p x).toReal := fun x ↦ by
        rw [← Real.rpow_sub (hu_pos x)]; ring_nf; exact Real.rpow_one _
      simp_rw [T, hterm1]
      exact p.sum_toReal_eq_one
    rw [hT_one, Real.log_one, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  rw [renyiLeakage_def, renyiDiv_ofReal hα₀ hα₁, hhell, ENNReal.log_ofReal_of_pos hT_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnonneg]

/-- Explicit Kullback–Leibler leakage formula
$\rho_1 = \sum_x p(x) \log (p(x) / u(x))$ at $\alpha = 1$ for full-support `u`. -/
theorem renyiLeakage_one_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {u : PMF X} (hu : ∀ x : X, u x ≠ 0) :
    renyiLeakage 1 p u = ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (u x).toReal) := by
  have hu_meas : ∀ x : X, u.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [u.toMeasure_apply_singleton x (measurableSet_singleton x)]; exact hu x
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := p.toMeasure) hu_meas
  have hpreal : ∀ x : X, p.toMeasure.real {x} = (p x).toReal := fun x ↦ by
    rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]
  have hureal : ∀ x : X, u.toMeasure.real {x} = (u x).toReal := fun x ↦ by
    rw [Measure.real, u.toMeasure_apply_singleton x (measurableSet_singleton x)]
  have huniv_p : p.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have huniv_u : u.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  simp_rw [hpreal, hureal, huniv_p, huniv_u, add_sub_cancel_right] at hkl
  have hnn : 0 ≤ ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (u x).toReal) := by
    have := discreteKLDiv_nonneg (p := fun x ↦ (p x).toReal) (q := fun x ↦ (u x).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one u.sum_toReal_eq_one
      (fun x hx ↦ absurd ((ENNReal.toReal_eq_zero_iff (u x)).1 hx |>.resolve_right
        (u.apply_ne_top x)) (hu x))
    rwa [discreteKLDiv_eq_sum] at this
  rw [renyiLeakage_def, renyiDiv_one, hkl, ENNReal.toReal_ofReal hnn]

/-- Explicit max-divergence leakage formula
$\rho_\infty = \log \sup_x (p(x) / u(x))$ at $\alpha = \infty$ for full-support `u`. -/
theorem renyiLeakage_top_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {u : PMF X} (hu : ∀ x : X, u x ≠ 0) :
    renyiLeakage ∞ p u = Real.log (⨆ x : X, (p x).toReal / (u x).toReal) := by
  cases nonempty_fintype X
  have hne : Nonempty X := p.support_nonempty.nonempty
  have hu_meas : ∀ x : X, u.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [u.toMeasure_apply_singleton x (measurableSet_singleton x)]; exact hu x
  have hac : p.toMeasure ≪ u.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hu_meas
  have hrn : ∀ x : X, p.toMeasure.rnDeriv u.toMeasure x = p x / u x := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hu_meas x) (measure_ne_top _ _),
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      u.toMeasure_apply_singleton x (measurableSet_singleton x)]
  rw [renyiLeakage_def, renyiDiv_top, maxDiv_of_ac hac, essSup_singleton_eq_iSup hu_meas]
  simp_rw [hrn]
  have ⟨x₀, hx₀⟩ := Finite.exists_max (fun x : X ↦ p x / u x)
  have hSup : (⨆ x : X, p x / u x) = p x₀ / u x₀ :=
    le_antisymm (iSup_le hx₀) (le_iSup (fun x ↦ p x / u x) x₀)
  have htop : p x₀ / u x₀ ≠ ∞ := ENNReal.div_ne_top (p.apply_ne_top x₀) (hu x₀)
  have hge1 : (1 : ℝ≥0∞) ≤ p x₀ / u x₀ := by
    by_contra! hlt
    have hall : ∀ x : X, p x < u x := fun x ↦ by
      have hle := (hx₀ x).trans_lt hlt
      have hle' := (ENNReal.div_lt_iff (Or.inl (hu x)) (Or.inl (u.apply_ne_top x))).1 hle
      simpa using hle'
    obtain ⟨x₁, _⟩ := p.support_nonempty
    have hsum_lt : ∑ x : X, (p x).toReal < ∑ x : X, (u x).toReal :=
      Finset.sum_lt_sum (fun x _ ↦ ENNReal.toReal_mono (u.apply_ne_top x) (hall x).le)
        ⟨x₁, Finset.mem_univ x₁, (ENNReal.toReal_lt_toReal (p.apply_ne_top x₁)
          (u.apply_ne_top x₁)).2 (hall x₁)⟩
    rw [p.sum_toReal_eq_one, u.sum_toReal_eq_one] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  have hpos : p x₀ / u x₀ ≠ 0 := (zero_lt_one.trans_le hge1).ne'
  have hrSup : (⨆ x : X, (p x).toReal / (u x).toReal) = (p x₀ / u x₀).toReal := by
    have htoReal : ∀ x : X, (p x).toReal / (u x).toReal = (p x / u x).toReal := fun x ↦
      (ENNReal.toReal_div (p x) (u x)).symm
    simp_rw [htoReal]
    exact le_antisymm
      (ciSup_le fun x ↦ ENNReal.toReal_mono htop (hx₀ x))
      (le_ciSup (f := fun x : X ↦ (p x / u x).toReal) (Finite.bddAbove_range _) x₀)
  have hreal_ge1 : 1 ≤ (p x₀ / u x₀).toReal := by
    simpa using ENNReal.toReal_mono htop hge1
  rw [hSup, ENNReal.log_pos_real hpos htop, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal (Real.log_nonneg hreal_ge1), hrSup]

/-- Continuity limit $\lim_{\alpha \to 1} \rho_\alpha = \rho_1$ across the punctured neighborhood
of $\alpha = 1$. -/
theorem tendsto_renyiLeakage_nhdsNE_one {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {u : PMF X} (hu : ∀ x : X, u x ≠ 0) :
    Tendsto (fun α : ℝ ↦ renyiLeakage (ENNReal.ofReal α) p u)
      (nhdsWithin 1 {1}ᶜ) (nhds (renyiLeakage 1 p u)) := by
  have hfin1 : renyiDiv 1 p.toMeasure u.toMeasure ≠ ∞ := renyiDiv_pmf_ne_top 1 p hu
  have hfin2 : renyiDiv (ENNReal.ofReal (2 : ℝ)) p.toMeasure u.toMeasure ≠ ∞ :=
    renyiDiv_pmf_ne_top _ p hu
  have hlt : Tendsto (fun α : ℝ ↦ renyiLeakage (ENNReal.ofReal α) p u)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (renyiLeakage 1 p u)) := by
    have h := tendsto_renyiDiv_ofReal_nhdsLT_one (μ := p.toMeasure) (ν := u.toMeasure)
    rw [← renyiDiv_one] at h
    exact (ENNReal.tendsto_toReal hfin1).comp h
  have hgt : Tendsto (fun α : ℝ ↦ renyiLeakage (ENNReal.ofReal α) p u)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (renyiLeakage 1 p u)) := by
    have h := tendsto_renyiDiv_ofReal_nhdsGT_one (μ := p.toMeasure) (ν := u.toMeasure)
      one_lt_two hfin2
    rw [← renyiDiv_one] at h
    exact (ENNReal.tendsto_toReal hfin1).comp h
  rw [← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  exact ⟨hlt, hgt⟩

/-- Continuity limit $\lim_{\alpha \to \infty} \rho_\alpha = \rho_\infty$. -/
theorem tendsto_renyiLeakage_atTop {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {u : PMF X} (hu : ∀ x : X, u x ≠ 0) :
    Tendsto (fun α : ℝ ↦ renyiLeakage (ENNReal.ofReal α) p u)
      Filter.atTop (nhds (renyiLeakage ∞ p u)) := by
  have hfintop : renyiDiv ∞ p.toMeasure u.toMeasure ≠ ∞ := renyiDiv_pmf_ne_top ∞ p hu
  have h := tendsto_renyiDiv_ofReal_atTop (μ := p.toMeasure) (ν := u.toMeasure)
  rw [← renyiDiv_top] at h
  exact (ENNReal.tendsto_toReal hfintop).comp h

/-- Complementarity identity $\rho_\alpha(P \Vert U) + H_\alpha(P) = \log M$ when the reference
distribution $U$ is uniform on `Fin M` ($M > 0$). -/
theorem renyiLeakage_uniform_add_entropy {M : ℕ} (hM : 0 < M) (α : ℝ≥0∞) (p : PMF (Fin M)) :
    renyiLeakage α p (uniformFinPMF M hM) + (pmfRenyiEntropy α p).toReal = Real.log M := by
  have hU : ∀ m : Fin M, (uniformFinPMF M hM).toMeasure {m} =
      (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [(uniformFinPMF M hM).toMeasure_apply_singleton m (measurableSet_singleton m),
      uniformFinPMF_apply, Fintype.card_fin]
  have hid := renyiDiv_add_pmfRenyiEntropy_eq_log_card α p hU
  rw [Fintype.card_fin] at hid
  have hu_ne : ∀ m : Fin M, uniformFinPMF M hM m ≠ 0 := fun m ↦ by
    rw [uniformFinPMF_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top M)
  have hfin1 : renyiDiv α p.toMeasure (uniformFinPMF M hM).toMeasure ≠ ∞ :=
    renyiDiv_pmf_ne_top α p hu_ne
  have hfin2 : pmfRenyiEntropy α p ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hid
    exact ENNReal.ofReal_ne_top hid.symm
  have hlog_nn : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hM)
  have htoReal := congrArg ENNReal.toReal hid
  rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal hlog_nn, ← renyiLeakage_def]
    at htoReal

/-- Uniform-reference Rényi leakage formula
$\rho_\alpha = \frac{1}{\alpha - 1} \log (\sum_{m=1}^M p_m^\alpha) + \log M$ for
$0 < \alpha < \infty$, $\alpha \ne 1$. -/
theorem renyiLeakage_uniform_ofReal_eq {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (p : PMF (Fin M)) :
    renyiLeakage (ENNReal.ofReal α) p (uniformFinPMF M hM) =
      (α - 1)⁻¹ * Real.log (∑ m : Fin M, (p m).toReal ^ α) + Real.log M := by
  have hu_ne : ∀ m : Fin M, uniformFinPMF M hM m ≠ 0 := fun m ↦ by
    rw [uniformFinPMF_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top M)
  rw [renyiLeakage_ofReal_eq hα₀ hα₁ p hu_ne]
  have hMpos : (0 : ℝ) < M := by positivity
  have hterm : ∀ m : Fin M,
      (p m).toReal ^ α / (uniformFinPMF M hM m).toReal ^ (α - 1) =
      (p m).toReal ^ α * (M : ℝ) ^ (α - 1) := fun m ↦ by
    rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Real.inv_rpow hMpos.le, div_inv_eq_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hS_pos : 0 < ∑ m : Fin M, (p m).toReal ^ α :=
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a))
      α).trans_le (Finset.single_le_sum (fun m _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Finset.mem_univ a))
  have hMr_pos : 0 < (M : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hMpos _
  rw [Real.log_mul hS_pos.ne' hMr_pos.ne', Real.log_rpow hMpos]
  field_simp [sub_ne_zero.2 hα₁]

/-- Uniform-reference KL leakage formula
$\rho_1 = \sum_{m=1}^M p_m \log p_m + \log M$ at $\alpha = 1$. -/
theorem renyiLeakage_uniform_one_eq {M : ℕ} (hM : 0 < M) (p : PMF (Fin M)) :
    renyiLeakage 1 p (uniformFinPMF M hM) =
      (∑ m : Fin M, (p m).toReal * Real.log (p m).toReal) + Real.log M := by
  have hu_ne : ∀ m : Fin M, uniformFinPMF M hM m ≠ 0 := fun m ↦ by
    rw [uniformFinPMF_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top M)
  rw [renyiLeakage_one_eq p hu_ne]
  have hMpos : (0 : ℝ) < M := by positivity
  have hterm : ∀ m : Fin M,
      (p m).toReal * Real.log ((p m).toReal / (uniformFinPMF M hM m).toReal) =
      (p m).toReal * Real.log (p m).toReal + (p m).toReal * Real.log M := fun m ↦ by
    rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul]
    rcases eq_or_ne (p m).toReal 0 with h0 | h0
    · simp [h0]
    · rw [Real.log_mul h0 hMpos.ne']; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Uniform-reference max-divergence leakage formula
$\rho_\infty = \log (\sup_m p_m) + \log M$ at $\alpha = \infty$. -/
theorem renyiLeakage_uniform_top_eq {M : ℕ} (hM : 0 < M) (p : PMF (Fin M)) :
    renyiLeakage ∞ p (uniformFinPMF M hM) =
      Real.log (⨆ m : Fin M, (p m).toReal) + Real.log M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hu_ne : ∀ m : Fin M, uniformFinPMF M hM m ≠ 0 := fun m ↦ by
    rw [uniformFinPMF_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top M)
  rw [renyiLeakage_top_eq p hu_ne]
  have hMpos : (0 : ℝ) < M := by positivity
  have hterm : (fun m : Fin M ↦ (p m).toReal / (uniformFinPMF M hM m).toReal) =
      fun m : Fin M ↦ (p m).toReal * (M : ℝ) := funext fun m ↦ by
    rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul]
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hSup_pos : 0 < ⨆ m : Fin M, (p m).toReal :=
    (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)).trans_le
      (le_ciSup (f := fun m : Fin M ↦ (p m).toReal) (Finite.bddAbove_range _) a)
  rw [hterm, ← Real.iSup_mul_of_nonneg hMpos.le, Real.log_mul hSup_pos.ne' hMpos.ne']

/-- Normalized information leakage $\bar{\rho}_\alpha = D_\alpha(P \Vert U) / H_\alpha(U)$
normalizing Rényi divergence by the Rényi entropy of the privacy-achieving reference `u`. -/
def normalizedRenyiLeakage {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (p u : PMF X) : ℝ :=
  renyiLeakage α p u / (pmfRenyiEntropy α u).toReal

/-- Definitional unfolding of `normalizedRenyiLeakage`. -/
lemma normalizedRenyiLeakage_def {X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (p u : PMF X) :
    normalizedRenyiLeakage α p u = renyiLeakage α p u / (pmfRenyiEntropy α u).toReal := by rfl

/-- When $U$ is uniform on `Fin M` ($M \ge 1$), $H_\alpha(U) = \log M$ and therefore
$\bar{\rho}_\alpha = \rho_\alpha / \log M$. -/
theorem normalizedRenyiLeakage_uniform_eq {M : ℕ} (hM : 0 < M) (α : ℝ≥0∞) (p : PMF (Fin M)) :
    normalizedRenyiLeakage α p (uniformFinPMF M hM) =
      renyiLeakage α p (uniformFinPMF M hM) / Real.log M := by
  rw [normalizedRenyiLeakage_def]
  congr 1
  have hent := pmfRenyiEntropy_of_apply_eq_inv_card (X := Fin M) α
    (p := uniformFinPMF M hM) (fun m ↦ by simp)
  rw [Fintype.card_fin] at hent
  rw [hent, ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast hM))]

end Papers.arxiv_2105_08114
