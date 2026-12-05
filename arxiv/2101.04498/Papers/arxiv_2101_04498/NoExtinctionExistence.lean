module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.CriticalBranching
public import Papers.arxiv_2101_04498.CriticalBranchingMoments
public import Papers.arxiv_2101_04498.NoExtinctionLaplace
public import Papers.arxiv_2101_04498.NoExtinctionLaplaceSol

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Branching Without Extinction: Existence, Normalization, Symmetry, and Moments

This module constructs the canonical time-domain probability distribution $P_m(t)$ ($m \ge 1$,
$t \ge 0$) for the critical binary branching process without extinction in Section 3
(`\label{sec:no}`, `main.tex:264-320`) of P. L. Krapivsky and S. Redner, *Immortal Branching
Processes* (`arXiv:2101.04498`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_04498.noExtinctionConv`,
  `Papers.arxiv_2101_04498.noExtinctionProbOne`,
  `Papers.arxiv_2101_04498.noExtinctionProb`: renewal construction of $P_1(t)$ and $P_m(t)$.
- `Papers.arxiv_2101_04498.isNoExtinctionSol_noExtinctionProb`: verification of the master
  equation `\eqref{single}` and `\eqref{master}` ($m \ge 2$).
- `Papers.arxiv_2101_04498.hasSum_noExtinctionProb`,
  `Papers.arxiv_2101_04498.noExtinctionMeasure`: probability normalization and probability
  measure on $\mathbb{N}$.
- `Papers.arxiv_2101_04498.noExtinctionProb_le_two_mul_pow`,
  `Papers.arxiv_2101_04498.noExtinctionLaplace_noExtinctionProb_eq`,
  `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_noExtinctionProb_ode_printed_false`:
  geometric tail bound, Laplace instantiation, and unconditional Eq. (8) sign-discrepancy
  witness.
- `Papers.arxiv_2101_04498.noExtinctionProb_one_eq_tsum_sq`,
  `Papers.arxiv_2101_04498.hasDerivAt_noExtinctionProb_one_nonpos`,
  `Papers.arxiv_2101_04498.antitoneOn_noExtinctionProb_one`: symmetry identity and
  monotonicity of $P_1(t)$.
- `Papers.arxiv_2101_04498.summable_pow_mul_noExtinctionProb_succ`,
  `Papers.arxiv_2101_04498.tsum_pow_mul_noExtinctionProb_eq`,
  `Papers.arxiv_2101_04498.exists_dom_deriv_noExtinctionProb`: moment summability, renewal
  representation, and local derivative domination.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### Private analytic helpers for Volterra convolution and series -/

private lemma div_one_add_le_div_one_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma div_one_add_lt_one {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

private lemma criticalBranchingProb_succ_le_pow {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    criticalBranchingProb (n + 1) t ≤ (T / (1 + T)) ^ n := by
  rw [criticalBranchingProb_succ, pow_add, ← div_div, ← div_pow]
  have hpow : (t / (1 + t)) ^ n ≤ (T / (1 + T)) ^ n :=
    pow_le_pow_left₀ (by positivity) (div_one_add_le_div_one_add ht0 htT) n
  have h1sq : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
  exact (div_le_self (by positivity) h1sq).trans hpow

private lemma summable_succ_pow_mul_geom (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ n) := by
  refine (summable_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦
    (summable_pow_mul_geometric_of_norm_lt_one j hr).mul_left (Nat.choose k j : ℝ)).congr
    fun n ↦ ?_
  have hexp : (((n + 1 : ℕ) : ℝ) ^ k) =
      ∑ j ∈ Finset.range (k + 1), (n : ℝ) ^ j * (Nat.choose k j : ℝ) := by
    push_cast; simpa [one_pow] using add_pow (n : ℝ) 1 k
  rw [hexp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma summable_add_two_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 2 * q ^ n) := by
  have hq_lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_succ_pow_mul_geom 2 hq_lt).mul_left 4)
  have hle : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast; nlinarith
  exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hq0 n)).trans_eq (by ring)

private lemma intervalIntegral_conv_comm (f g : ℝ → ℝ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, f (t - τ) * g τ) = ∫ τ in (0 : ℝ)..t, f τ * g (t - τ) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u : ℝ ↦ f u * g (t - u)) t
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  exact h

private lemma intervalIntegral_comp_sub_left_id (f : ℝ → ℝ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, f (t - τ)) = ∫ u in (0 : ℝ)..t, f u := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) f t
  simp only [sub_zero, sub_self] at h
  exact h

private lemma continuousOn_comp_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (t : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ f (t - τ)) (Set.Icc 0 t) :=
  hf.comp (continuousOn_const.sub continuousOn_id) fun (_ : ℝ) hτ ↦ sub_nonneg.mpr hτ.2

private lemma continuousOn_inv_one_add_sq :
    ContinuousOn (fun τ : ℝ ↦ 1 / (1 + τ) ^ 2) (Set.Ici 0) :=
  (funext fun τ ↦ (criticalBranchingProb_one τ).symm) ▸ continuousOn_criticalBranchingProb_Ici 1

private lemma continuousOn_volterra_integrand {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) (t : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ f τ * g (t - τ)) (Set.Icc 0 t) :=
  (hf.mono Set.Icc_subset_Ici_self).mul (continuousOn_comp_sub hg t)

private lemma intervalIntegrable_volterra_integrand {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ : ℝ ↦ f τ * g (t - τ)) MeasureTheory.volume 0 t :=
  (Set.uIcc_of_le ht ▸ continuousOn_volterra_integrand hf hg t).intervalIntegrable

private lemma volterraConv_sub_bound {f g : ℝ → ℝ} {T Mf Mg η a b : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hMf : 0 ≤ Mf) (hη : 0 ≤ η)
    (hf_bdd : ∀ x ∈ Set.Icc 0 T, |f x| ≤ Mf) (hg_bdd : ∀ x ∈ Set.Icc 0 T, |g x| ≤ Mg)
    (hg_uc : ∀ x ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 T, |x - y| ≤ b - a → |g x - g y| ≤ η) :
    |(∫ τ in (0 : ℝ)..b, f τ * g (b - τ)) - (∫ τ in (0 : ℝ)..a, f τ * g (a - τ))| ≤
      Mf * η * T + Mf * Mg * (b - a) := by
  have hcb := continuousOn_volterra_integrand hf hg b
  have hi_0a_b : IntervalIntegrable (fun τ : ℝ ↦ f τ * g (b - τ)) MeasureTheory.volume 0 a :=
    ((Set.uIcc_of_le ha0).symm ▸ hcb.mono (Set.Icc_subset_Icc_right hab)).intervalIntegrable
  have hi_ab_b : IntervalIntegrable (fun τ : ℝ ↦ f τ * g (b - τ)) MeasureTheory.volume a b :=
    ((Set.uIcc_of_le hab).symm ▸ hcb.mono (Set.Icc_subset_Icc_left ha0)).intervalIntegrable
  have hi_0a_a := intervalIntegrable_volterra_integrand hf hg ha0
  have hsplit : (∫ τ in (0 : ℝ)..b, f τ * g (b - τ)) - (∫ τ in (0 : ℝ)..a, f τ * g (a - τ)) =
      (∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))) +
        ∫ τ in a..b, f τ * g (b - τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a_b hi_ab_b]
    have hsub : (∫ τ in (0 : ℝ)..a, f τ * g (b - τ)) - (∫ τ in (0 : ℝ)..a, f τ * g (a - τ)) =
        ∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ)) := by
      rw [← intervalIntegral.integral_sub hi_0a_b hi_0a_a]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    linarith
  rw [hsplit]
  have h1 : |∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))| ≤ Mf * η * T := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf * η)
      (a := 0) (b := a) (f := fun τ : ℝ ↦ f τ * (g (b - τ) - g (a - τ))) fun τ hτ ↦ by
        rw [Set.uIoc_of_le ha0] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hf_bdd τ ⟨hτ.1.le, hτ.2.trans (hab.trans hbT)⟩) ?_ (abs_nonneg _) hMf
        refine hg_uc (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          (a - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ ?_
        rw [show (b - τ) - (a - τ) = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hab.trans hbT) (mul_nonneg hMf hη))
  have h2 : |∫ τ in a..b, f τ * g (b - τ)| ≤ Mf * Mg * (b - a) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf * Mg)
      (a := a) (b := b) (f := fun τ : ℝ ↦ f τ * g (b - τ)) fun τ hτ ↦ by
        rw [Set.uIoc_of_le hab] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd τ ⟨ha0.trans hτ.1.le, hτ.2.trans hbT⟩)
          (hg_bdd (b - τ) ⟨by linarith [hτ.2], by linarith [ha0.trans hτ.1.le]⟩)
          (abs_nonneg _) hMf
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma continuousOn_volterraConv {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ * g (t - τ)) (Set.Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let T : ℝ := t₀ + 1
  have ht₀0 : 0 ≤ t₀ := Set.mem_Ici.mp ht₀
  have hT_pos : 0 < T := by dsimp [T]; linarith
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (Set.Icc_subset_Ici_self (b := 0) (a := T)))
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Set.Icc_subset_Ici_self (b := 0) (a := T)))
  let Mf : ℝ := max Cf 0
  let Mg : ℝ := max Cg 0
  have hMf : 0 ≤ Mf := le_max_right _ _
  have hMg : 0 ≤ Mg := le_max_right _ _
  have hf_bdd : ∀ x ∈ Set.Icc 0 T, |f x| ≤ Mf := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hCf x hx).trans (le_max_left _ _)
  have hg_bdd : ∀ x ∈ Set.Icc 0 T, |g x| ≤ Mg := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hCg x hx).trans (le_max_left _ _)
  let η : ℝ := ε / (2 * (Mf * T + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.mono (Set.Icc_subset_Ici_self (b := 0) (a := T)))) η hη_pos
  have hδ₃_pos : 0 < ε / (2 * (Mf * Mg + 1)) := div_pos hε (by positivity)
  refine ⟨min 1 (min (δ₁ / 2) (ε / (2 * (Mf * Mg + 1)))),
    lt_min zero_lt_one (lt_min (half_pos hδ₁) hδ₃_pos), fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |t - t₀| < 1 := hdist.trans_le (min_le_left _ _)
  have hd2 : |t - t₀| < δ₁ / 2 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : |t - t₀| < ε / (2 * (Mf * Mg + 1)) :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htT : t ≤ T := by dsimp [T]; linarith [(abs_lt.mp hd1).2]
  have ht₀T : t₀ ≤ T := by dsimp [T]; linarith
  have hstep1 : Mf * η * T < ε / 2 := by
    have hfrac : Mf * T / (Mf * T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc Mf * η * T = (ε / 2) * (Mf * T / (Mf * T + 1)) := by dsimp [η]; field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hfrac (half_pos hε)
      _ = ε / 2 := mul_one _
  have hstep2 : Mf * Mg * |t - t₀| < ε / 2 := by
    have hfrac : Mf * Mg / (Mf * Mg + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc Mf * Mg * |t - t₀| ≤ Mf * Mg * (ε / (2 * (Mf * Mg + 1))) :=
          mul_le_mul_of_nonneg_left hd3.le (mul_nonneg hMf hMg)
      _ = (ε / 2) * (Mf * Mg / (Mf * Mg + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hfrac (half_pos hε)
      _ = ε / 2 := mul_one _
  have huc_le : ∀ x ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 T, |x - y| ≤ |t - t₀| → |g x - g y| ≤ η :=
    fun x hx y hy hxy ↦ (huc x hx y hy (by rw [Real.dist_eq]; linarith)).le
  rcases le_total t₀ t with hle | hle
  · have hbd := volterraConv_sub_bound hf hg ht₀ hle htT hMf hη_pos.le hf_bdd hg_bdd
      (fun x hx y hy hxy ↦ huc_le x hx y hy (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)]))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hstep2; linarith
  · have hbd := volterraConv_sub_bound hf hg ht hle ht₀T hMf hη_pos.le hf_bdd hg_bdd
      (fun x hx y hy hxy ↦ huc_le x hx y hy
        (hxy.trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)])))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hstep2
    rw [abs_sub_comm]
    linarith

private lemma volterraConv_eq_integral_deriv {f g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg' : ContinuousOn g' (Set.Ici 0))
    (hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt g (g' u) u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, f τ * g (t - τ)) =
      ∫ s in (0 : ℝ)..t, (g 0 * f s + ∫ τ in (0 : ℝ)..s, f τ * g' (s - τ)) := by
  let f₀ : ℝ → ℝ := fun u ↦ f (max u 0)
  let g'₀ : ℝ → ℝ := fun u ↦ g' (max u 0)
  have hf₀ : Continuous f₀ :=
    hf.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hg'₀ : Continuous g'₀ :=
    hg'.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K : ℝ → ℝ → ℝ :=
    fun s τ ↦ Set.indicator S (fun p : ℝ × ℝ ↦ f₀ p.2 * g'₀ (p.1 - p.2)) (s, τ)
  have hint_box : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ f₀ p.2 * g'₀ (p.1 - p.2))
      (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) :=
    (((hf₀.comp continuous_snd).mul
      (hg'₀.comp (continuous_fst.sub continuous_snd))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_K : MeasureTheory.Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hint_box.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hswap := MeasureTheory.integral_integral_swap hint_K
  have hlhs : (∫ s in Set.Ioc 0 t, ∫ τ in Set.Ioc 0 t, K s τ) =
      ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, f τ * g' (s - τ) := by
    rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hK_eq : (fun τ : ℝ ↦ K s τ) =
        Set.indicator (Set.Iio s) (fun τ : ℝ ↦ f₀ τ * g'₀ (s - τ)) := by
      ext τ; simp [K, S, Set.indicator_apply]
    have hinter : Set.Ioc (0 : ℝ) t ∩ Set.Iio s = Set.Ioo (0 : ℝ) s :=
      Set.ext fun τ ↦ ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le.trans hs.2⟩, h3⟩⟩
    rw [hK_eq, MeasureTheory.setIntegral_indicator measurableSet_Iio, hinter,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1.le] at hτ
    simp [f₀, g'₀, max_eq_left hτ.1, max_eq_left (sub_nonneg.mpr hτ.2)]
  have hrhs : (∫ τ in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, K s τ) =
      ∫ τ in (0 : ℝ)..t, f τ * (g (t - τ) - g 0) := by
    rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hK_eq : (fun s : ℝ ↦ K s τ) =
        Set.indicator (Set.Ioi τ) (fun s : ℝ ↦ f₀ τ * g'₀ (s - τ)) := by
      ext s; simp [K, S, Set.indicator_apply]
    have hinter : Set.Ioc (0 : ℝ) t ∩ Set.Ioi τ = Set.Ioc τ t :=
      Set.ext fun s ↦ ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hτ.1.trans h1, h2⟩, h1⟩⟩
    rw [hK_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioi, hinter,
      ← intervalIntegral.integral_of_le hτ.2]
    have hcongr : (∫ s in τ..t, f₀ τ * g'₀ (s - τ)) = f τ * ∫ s in τ..t, g' (s - τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hτ.2] at hs
      simp [f₀, g'₀, max_eq_left hτ.1.le, max_eq_left (sub_nonneg.mpr hs.1)]
    have hftc : (∫ s in τ..t, g' (s - τ)) = g (t - τ) - g 0 := by
      have hhd : ∀ s ∈ Set.uIcc τ t, HasDerivAt (fun u : ℝ ↦ g (u - τ)) (g' (s - τ)) s := by
        intro s hs; rw [Set.uIcc_of_le hτ.2] at hs
        exact ((hderiv (s - τ) (sub_nonneg.mpr hs.1)).scomp s
          ((hasDerivAt_id' s).sub_const τ)).congr_deriv (by ring)
      have hcont_g' : ContinuousOn (fun s : ℝ ↦ g' (s - τ)) (Set.uIcc τ t) :=
        Set.uIcc_of_le hτ.2 ▸ hg'.comp (continuousOn_id.sub continuousOn_const)
          fun (_ : ℝ) hs ↦ sub_nonneg.mpr hs.1
      simpa [sub_self] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont_g'.intervalIntegrable
    rw [hcongr, hftc]
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ g 0 * f s) MeasureTheory.volume 0 t :=
    (continuousOn_const.mul
      (hf.mono (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, f τ * g' (s - τ))
      MeasureTheory.volume 0 t :=
    ((continuousOn_volterraConv hf hg').mono
      (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  have hi_fg := intervalIntegrable_volterra_integrand hf
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt) ht
  have hi_fg0 : IntervalIntegrable (fun τ : ℝ ↦ f τ * g 0) MeasureTheory.volume 0 t :=
    ((hf.mono
      (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_add hi1 hi2, ← hlhs, hswap, hrhs]
  have hcomb : (∫ τ in (0 : ℝ)..t, f τ * (g (t - τ) - g 0)) =
      (∫ τ in (0 : ℝ)..t, f τ * g (t - τ)) - ∫ τ in (0 : ℝ)..t, g 0 * f τ := by
    rw [show (∫ τ in (0 : ℝ)..t, g 0 * f τ) = ∫ τ in (0 : ℝ)..t, f τ * g 0 from
      intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _,
      ← intervalIntegral.integral_sub hi_fg hi_fg0]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  linarith

private lemma hasDerivWithinAt_volterraConv {f g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg' : ContinuousOn g' (Set.Ici 0))
    (hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt g (g' u) u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, f τ * g (s - τ))
      (g 0 * f t + ∫ τ in (0 : ℝ)..t, f τ * g' (t - τ)) (Set.Ici 0) t := by
  let D : ℝ → ℝ := fun s ↦ g 0 * f s + ∫ τ in (0 : ℝ)..s, f τ * g' (s - τ)
  let D₀ : ℝ → ℝ := fun s ↦ D (max s 0)
  have hD₀_cont : Continuous D₀ :=
    ((continuousOn_const.mul hf).add (continuousOn_volterraConv hf hg')).comp_continuous
      (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hftc : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, D₀ u) (D t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hD₀_cont.intervalIntegrable 0 t)
      hD₀_cont.stronglyMeasurable.stronglyMeasurableAtFilter hD₀_cont.continuousAt
    simpa [D₀, max_eq_left ht] using h
  have hvol : ∀ u : ℝ, 0 ≤ u →
      (∫ s in (0 : ℝ)..u, D₀ s) = ∫ τ in (0 : ℝ)..u, f τ * g (u - τ) := fun u hu ↦ by
    rw [volterraConv_eq_integral_deriv hf hg' hderiv hu]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu] at hs
    change D (max s 0) = _
    rw [max_eq_left hs.1]
  exact hftc.hasDerivWithinAt.congr (fun s hs ↦ (hvol s hs).symm) (hvol t ht).symm

private lemma eq_of_hasDerivAt_zero_Ioo_aux {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b)) (hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt g 0 u) :
    g b = g a := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hab hcont hderiv
  have hzero : (g b - g a) / (b - a) = 0 := hslope.symm
  rw [div_eq_zero_iff] at hzero
  exact sub_eq_zero.mp (hzero.resolve_right (sub_ne_zero.mpr hab.ne'))

/-! ### 1. Renewal construction of `P₁` and `Pₘ` -/

/-- Iterated Volterra convolution of the classical single-cell probability
$P_1^{\mathrm{crit}}(t) = (1 + t)^{-2}$ used to construct the immortal single-cell probability
$P_1(t) = \sum_{n \ge 0} \mathrm{noExtinctionConv}\,n\,t$. -/
noncomputable def noExtinctionConv : ℕ → ℝ → ℝ
  | 0, t => 1 / (1 + t) ^ 2
  | n + 1, t => ∫ τ in (0 : ℝ)..t, noExtinctionConv n (t - τ) * (1 / (1 + τ) ^ 2)

@[simp]
theorem noExtinctionConv_zero (t : ℝ) : noExtinctionConv 0 t = 1 / (1 + t) ^ 2 := by
  rw [noExtinctionConv]

theorem noExtinctionConv_succ (n : ℕ) (t : ℝ) :
    noExtinctionConv (n + 1) t =
      ∫ τ in (0 : ℝ)..t, noExtinctionConv n (t - τ) * (1 / (1 + τ) ^ 2) := by
  rw [noExtinctionConv]

@[simp]
theorem noExtinctionConv_zero_right (n : ℕ) :
    noExtinctionConv n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [noExtinctionConv_zero]
  | succ k => simp [noExtinctionConv_succ]

/-- Continuity of the $n$-th iterated convolution on $[0, \infty)$. -/
theorem continuousOn_noExtinctionConv (n : ℕ) :
    ContinuousOn (noExtinctionConv n) (Set.Ici 0) := by
  induction n with
  | zero => exact (funext noExtinctionConv_zero) ▸ continuousOn_inv_one_add_sq
  | succ k ih =>
    have heq : noExtinctionConv (k + 1) =
        fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, noExtinctionConv k τ * (1 / (1 + (t - τ)) ^ 2) :=
      funext fun t ↦ intervalIntegral_conv_comm (noExtinctionConv k) (fun u ↦ 1 / (1 + u) ^ 2) t
    exact heq ▸ continuousOn_volterraConv ih continuousOn_inv_one_add_sq

/-- Nonnegativity of the $n$-th iterated convolution on $[0, \infty)$. -/
theorem noExtinctionConv_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ noExtinctionConv n t := by
  induction n generalizing t with
  | zero => simp only [noExtinctionConv_zero]; positivity
  | succ k ih =>
    rw [noExtinctionConv_succ]
    exact intervalIntegral.integral_nonneg ht fun τ hτ ↦
      mul_nonneg (ih (sub_nonneg.mpr hτ.2)) (by positivity)

/-- Geometric upper bound $\mathrm{noExtinctionConv}\,n\,t \le (t / (1 + t))^n$ for $t \ge 0$. -/
theorem noExtinctionConv_le_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionConv n t ≤ (t / (1 + t)) ^ n := by
  induction n generalizing t with
  | zero =>
    simp only [noExtinctionConv_zero, pow_zero]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  | succ k ih =>
    rw [noExtinctionConv_succ]
    have hint1 : IntervalIntegrable
        (fun τ : ℝ ↦ noExtinctionConv k (t - τ) * (1 / (1 + τ) ^ 2)) MeasureTheory.volume 0 t :=
      (Set.uIcc_of_le ht ▸ ((continuousOn_comp_sub (continuousOn_noExtinctionConv k) t).mul
        (continuousOn_inv_one_add_sq.mono Set.Icc_subset_Ici_self))).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun τ : ℝ ↦ (t / (1 + t)) ^ k * (1 / (1 + τ) ^ 2)) MeasureTheory.volume 0 t :=
      (Set.uIcc_of_le ht ▸ (continuousOn_const.mul
        (continuousOn_inv_one_add_sq.mono Set.Icc_subset_Ici_self))).intervalIntegrable
    have hmono : (∫ τ in (0 : ℝ)..t, noExtinctionConv k (t - τ) * (1 / (1 + τ) ^ 2)) ≤
        ∫ τ in (0 : ℝ)..t, (t / (1 + t)) ^ k * (1 / (1 + τ) ^ 2) := by
      refine intervalIntegral.integral_mono_on ht hint1 hint2 fun τ hτ ↦ ?_
      have hsub : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      exact mul_le_mul_of_nonneg_right ((ih hsub).trans (pow_le_pow_left₀ (by positivity)
        (div_one_add_le_div_one_add hsub (by linarith [hτ.1])) k)) (by positivity)
    have hint_eval : (∫ τ in (0 : ℝ)..t, (1 : ℝ) / (1 + τ) ^ 2) = t / (1 + t) := by
      simpa [criticalBranchingProb_one] using
        intervalIntegral_mul_criticalBranchingProb (m := 1) le_rfl le_rfl ht
    calc (∫ τ in (0 : ℝ)..t, noExtinctionConv k (t - τ) * (1 / (1 + τ) ^ 2))
      _ ≤ ∫ τ in (0 : ℝ)..t, (t / (1 + t)) ^ k * (1 / (1 + τ) ^ 2) := hmono
      _ = (t / (1 + t)) ^ k * ∫ τ in (0 : ℝ)..t, (1 : ℝ) / (1 + τ) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ = (t / (1 + t)) ^ (k + 1) := by rw [hint_eval, pow_succ]

/-- Renewal series defining the immortal single-cell probability
$P_1(t) = \sum_{n \ge 0} \mathrm{noExtinctionConv}\,n\,t$. -/
noncomputable def noExtinctionProbOne (t : ℝ) : ℝ :=
  ∑' n : ℕ, noExtinctionConv n t

/-- Explicit series definition of `noExtinctionProbOne`. -/
theorem noExtinctionProbOne_def (t : ℝ) :
    noExtinctionProbOne t = ∑' n : ℕ, noExtinctionConv n t := by
  rw [noExtinctionProbOne]

private lemma summable_noExtinctionConv {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ noExtinctionConv n t) :=
  Summable.of_nonneg_of_le (fun n ↦ noExtinctionConv_nonneg n ht)
    (fun n ↦ noExtinctionConv_le_pow n ht)
    (summable_geometric_of_lt_one (by positivity) (div_one_add_lt_one ht))

/-- Continuity of `noExtinctionProbOne` on $[0, \infty)$. -/
theorem continuousOn_noExtinctionProbOne : ContinuousOn noExtinctionProbOne (Set.Ici 0) := by
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [Set.mem_Ici.mp ht₀]
  have hcont_Icc : ContinuousOn noExtinctionProbOne (Set.Icc 0 T) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ (T / (1 + T)) ^ n)
      (fun n ↦ (continuousOn_noExtinctionConv n).mono Set.Icc_subset_Ici_self)
      (summable_geometric_of_lt_one (by positivity) (div_one_add_lt_one hT)) fun n t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (noExtinctionConv_nonneg n ht.1)]
    exact (noExtinctionConv_le_pow n ht.1).trans
      (pow_le_pow_left₀ (by positivity [ht.1]) (div_one_add_le_div_one_add ht.1 ht.2) n)
  have hmem : Set.Icc 0 T ∈ nhdsWithin t₀ (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by rw [Set.mem_Iio]; dsimp [T]; linarith,
      fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_Icc t₀ ⟨ht₀, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Nonnegativity of `noExtinctionProbOne` on $[0, \infty)$. -/
theorem noExtinctionProbOne_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ noExtinctionProbOne t :=
  tsum_nonneg fun n ↦ noExtinctionConv_nonneg n ht

@[simp]
theorem noExtinctionProbOne_zero : noExtinctionProbOne 0 = 1 := by
  rw [noExtinctionProbOne_def, tsum_eq_single 0] <;> simp

/-- Renewal integral equation for $P_1(t)$ on $[0, \infty)$:
$$P_1(t) = \frac{1}{(1 + t)^2} + \int_0^t P_1(\tau)\,\frac{1}{(1 + (t - \tau))^2}\,d\tau.$$ -/
theorem noExtinctionProbOne_renewal {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionProbOne t =
      1 / (1 + t) ^ 2 + ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * (1 / (1 + (t - τ)) ^ 2) := by
  rw [noExtinctionProbOne_def, (summable_noExtinctionConv ht).tsum_eq_zero_add,
    noExtinctionConv_zero]
  congr 1
  have hterm : ∀ n : ℕ, noExtinctionConv (n + 1) t =
      ∫ τ in Set.Ioc (0 : ℝ) t, noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2) := fun n ↦ by
    rw [noExtinctionConv_succ,
      intervalIntegral_conv_comm (noExtinctionConv n) (fun u : ℝ ↦ 1 / (1 + u) ^ 2) t,
      intervalIntegral.integral_of_le ht]
  simp_rw [hterm]
  have hint_n : ∀ n : ℕ, MeasureTheory.IntegrableOn
      (fun τ : ℝ ↦ noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2)) (Set.Ioc 0 t) := fun n ↦
    (continuousOn_volterra_integrand (continuousOn_noExtinctionConv n)
      continuousOn_inv_one_add_sq t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_norm : Summable fun n : ℕ ↦
      ∫ τ in Set.Ioc (0 : ℝ) t, ‖noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2)‖ := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) (div_one_add_lt_one ht)).mul_right t)
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (t / (1 + t)) ^ n) (Set.Ioc 0 t) :=
      MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
    calc (∫ τ in Set.Ioc (0 : ℝ) t, ‖noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2)‖)
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) t, (t / (1 + t)) ^ n := by
          refine MeasureTheory.setIntegral_mono_on (hint_n n).norm hconst measurableSet_Ioc
            fun τ hτ ↦ ?_
          have hsub : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
          have hnn_term : 0 ≤ noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2) :=
            mul_nonneg (noExtinctionConv_nonneg n hτ.1.le) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_term]
          have h1 : noExtinctionConv n τ ≤ (t / (1 + t)) ^ n :=
            (noExtinctionConv_le_pow n hτ.1.le).trans
              (pow_le_pow_left₀ (div_nonneg hτ.1.le (by linarith [hτ.1]))
                (div_one_add_le_div_one_add hτ.1.le hτ.2) n)
          have h2 : (1 : ℝ) ≤ (1 + (t - τ)) ^ 2 := by nlinarith
          have hinv : (t / (1 + t)) ^ n / (1 + (t - τ)) ^ 2 ≤ (t / (1 + t)) ^ n :=
            div_le_self (pow_nonneg (div_nonneg ht (by linarith)) n) h2
          calc noExtinctionConv n τ * (1 / (1 + (t - τ)) ^ 2)
            _ = noExtinctionConv n τ / (1 + (t - τ)) ^ 2 := by ring
            _ ≤ (t / (1 + t)) ^ n / (1 + (t - τ)) ^ 2 :=
                div_le_div_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ (t / (1 + t)) ^ n := hinv
      _ = (t / (1 + t)) ^ n * t := by simp [ht, mul_comm]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hsum_norm,
    intervalIntegral.integral_of_le ht]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  rw [noExtinctionProbOne_def, tsum_mul_right]

/-- Commuted renewal integral equation for $P_1(t)$ on $[0, \infty)$. -/
theorem noExtinctionProbOne_renewal_comm {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionProbOne t =
      1 / (1 + t) ^ 2 + ∫ τ in (0 : ℝ)..t, noExtinctionProbOne (t - τ) * (1 / (1 + τ) ^ 2) := by
  rw [noExtinctionProbOne_renewal ht]
  congr 1
  exact (intervalIntegral_conv_comm noExtinctionProbOne (fun u : ℝ ↦ 1 / (1 + u) ^ 2) t).symm

/-- Population-size probability $P_m(t)$ ($m \ge 0$, $t \ge 0$) for the critical binary branching
process without extinction, constructed via the renewal formula
$P_m(t) = P_m^{\mathrm{crit}}(t) + \int_0^t P_1(\tau)\,P_m^{\mathrm{crit}}(t - \tau)\,d\tau$
for $m \ge 1$ and $P_0(t) = 0$. -/
noncomputable def noExtinctionProb (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then 0
  else criticalBranchingProb m t +
    ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb m (t - τ)

/-- Explicit piecewise formula for `noExtinctionProb`. -/
theorem noExtinctionProb_def (m : ℕ) (t : ℝ) :
    noExtinctionProb m t =
      if m = 0 then 0
      else criticalBranchingProb m t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb m (t - τ) := by
  rw [noExtinctionProb]

@[simp]
theorem noExtinctionProb_zero_left (t : ℝ) : noExtinctionProb 0 t = 0 := by
  simp [noExtinctionProb_def]

theorem noExtinctionProb_of_pos {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    noExtinctionProb m t =
      criticalBranchingProb m t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb m (t - τ) := by
  have hm0 : m ≠ 0 := by omega
  simp [noExtinctionProb_def, hm0]

/-- Identification $P_1(t) = \mathrm{noExtinctionProbOne}\,t$ for all $t \ge 0$. -/
theorem noExtinctionProb_one_eq {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionProb 1 t = noExtinctionProbOne t := by
  rw [noExtinctionProb_of_pos le_rfl, noExtinctionProbOne_renewal ht]
  simp_rw [criticalBranchingProb_one]

@[simp]
theorem noExtinctionProb_zero_right (m : ℕ) :
    noExtinctionProb m 0 = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | k <;> simp [noExtinctionProb_of_pos]

/-- Nonnegativity of $P_m(t)$ for all $m \in \mathbb{N}$ and $t \ge 0$. -/
theorem noExtinctionProb_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ noExtinctionProb m t := by
  rcases m with _ | n
  · simp
  · rw [noExtinctionProb_of_pos (Nat.succ_pos n)]
    refine add_nonneg (criticalBranchingProb_nonneg (n + 1) ht) ?_
    exact intervalIntegral.integral_nonneg ht fun τ hτ ↦
      mul_nonneg (noExtinctionProbOne_nonneg hτ.1)
        (criticalBranchingProb_nonneg (n + 1) (sub_nonneg.mpr hτ.2))

/-- Continuity of $t \mapsto P_m(t)$ on $[0, \infty)$ for all $m \in \mathbb{N}$. -/
theorem continuousOn_noExtinctionProb (m : ℕ) :
    ContinuousOn (noExtinctionProb m) (Set.Ici 0) := by
  rcases m with _ | n
  · exact (funext noExtinctionProb_zero_left) ▸ continuousOn_const
  · rw [funext (noExtinctionProb_of_pos (Nat.succ_pos n))]
    exact (continuousOn_criticalBranchingProb_Ici (n + 1)).add
      (continuousOn_volterraConv continuousOn_noExtinctionProbOne
        (continuousOn_criticalBranchingProb_Ici (n + 1)))

/-! ### 2. Master equation, probability normalization, and probability measure -/

private lemma hasDerivWithinAt_noExtinctionProb_of_pos {m : ℕ} (hm : 1 ≤ m) {g' : ℝ → ℝ}
    (hg'_cont : ContinuousOn g' (Set.Ici 0))
    (hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt (criticalBranchingProb m) (g' u) u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (noExtinctionProb m)
      (g' t + criticalBranchingProb m 0 * noExtinctionProbOne t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * g' (t - τ)) (Set.Ici 0) t := by
  have hconv := hasDerivWithinAt_volterraConv continuousOn_noExtinctionProbOne hg'_cont hderiv ht
  have hsum := (hderiv t ht).hasDerivWithinAt.add hconv
  rw [funext (noExtinctionProb_of_pos hm)]
  exact hsum.congr_deriv (by ring)

/-- The renewal distribution `noExtinctionProb` satisfies the immortal branching master equation
`IsNoExtinctionSol` on $[0, \infty)$. -/
theorem isNoExtinctionSol_noExtinctionProb : IsNoExtinctionSol noExtinctionProb := by
  rw [isNoExtinctionSol_def]
  have hint_prod : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun τ : ℝ ↦ noExtinctionProbOne τ * criticalBranchingProb k (t - τ))
        MeasureTheory.volume 0 t :=
    fun k t ht ↦ intervalIntegrable_volterra_integrand continuousOn_noExtinctionProbOne
      (continuousOn_criticalBranchingProb_Ici k) ht
  have hp_eq : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ,
      criticalBranchingProb k t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb k (t - τ) =
        noExtinctionProb k t := fun k hk t ↦ (noExtinctionProb_of_pos hk t).symm
  refine ⟨fun t ht ↦ ?_, fun m hm t ht ↦ ?_⟩
  · let g' : ℝ → ℝ := fun u ↦ 2 * criticalBranchingProb 2 u - 2 * criticalBranchingProb 1 u
    have hg'_cont : ContinuousOn g' (Set.Ici 0) :=
      (continuousOn_const.mul (continuousOn_criticalBranchingProb_Ici 2)).sub
        (continuousOn_const.mul (continuousOn_criticalBranchingProb_Ici 1))
    have hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt (criticalBranchingProb 1) (g' u) u := fun u hu ↦
      (hasDerivAt_criticalBranchingProb (m := 1) le_rfl (t := u) (by linarith)).congr_deriv
        (by dsimp [g']; norm_num)
    refine (hasDerivWithinAt_noExtinctionProb_of_pos le_rfl hg'_cont hderiv ht).congr_deriv ?_
    have hint_g' : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * g' (t - τ)) =
        2 * (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb 2 (t - τ)) -
          2 * (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb 1 (t - τ)) := by
      have h1 : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * g' (t - τ)) =
          ∫ τ in (0 : ℝ)..t,
            (2 * (noExtinctionProbOne τ * criticalBranchingProb 2 (t - τ)) -
              2 * (noExtinctionProbOne τ * criticalBranchingProb 1 (t - τ))) :=
        intervalIntegral.integral_congr fun τ _ ↦ by dsimp [g']; ring
      rw [h1, intervalIntegral.integral_sub
          ((hint_prod 2 t ht).const_mul 2) ((hint_prod 1 t ht).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_g', criticalBranchingProb_zero_right, ← noExtinctionProb_one_eq ht,
      ← hp_eq 1 le_rfl t, ← hp_eq 2 (by omega) t]
    dsimp [g']; simp only [one_mul]; ring
  · let g' : ℝ → ℝ := fun u ↦
      ((m : ℝ) + 1) * criticalBranchingProb (m + 1) u -
        2 * (m : ℝ) * criticalBranchingProb m u +
        ((m : ℝ) - 1) * criticalBranchingProb (m - 1) u
    have hg'_cont : ContinuousOn g' (Set.Ici 0) :=
      ((continuousOn_const.mul (continuousOn_criticalBranchingProb_Ici (m + 1))).sub
        (continuousOn_const.mul (continuousOn_criticalBranchingProb_Ici m))).add
        (continuousOn_const.mul (continuousOn_criticalBranchingProb_Ici (m - 1)))
    have hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt (criticalBranchingProb m) (g' u) u := fun u hu ↦
      hasDerivAt_criticalBranchingProb (by omega) (by linarith)
    refine (hasDerivWithinAt_noExtinctionProb_of_pos (by omega) hg'_cont hderiv ht).congr_deriv ?_
    have hint_g' : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * g' (t - τ)) =
        ((m : ℝ) + 1) * (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ *
            criticalBranchingProb (m + 1) (t - τ)) -
          2 * (m : ℝ) * (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ *
            criticalBranchingProb m (t - τ)) +
          ((m : ℝ) - 1) * (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ *
            criticalBranchingProb (m - 1) (t - τ)) := by
      have h1 : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * g' (t - τ)) =
          ∫ τ in (0 : ℝ)..t,
            ((((m : ℝ) + 1) * (noExtinctionProbOne τ * criticalBranchingProb (m + 1) (t - τ)) -
              2 * (m : ℝ) * (noExtinctionProbOne τ * criticalBranchingProb m (t - τ))) +
              ((m : ℝ) - 1) * (noExtinctionProbOne τ * criticalBranchingProb (m - 1) (t - τ))) :=
        intervalIntegral.integral_congr fun τ _ ↦ by dsimp [g']; ring
      rw [h1,
        intervalIntegral.integral_add
          (((hint_prod (m + 1) t ht).const_mul _).sub ((hint_prod m t ht).const_mul _))
          ((hint_prod (m - 1) t ht).const_mul _),
        intervalIntegral.integral_sub
          ((hint_prod (m + 1) t ht).const_mul _) ((hint_prod m t ht).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hm1 : m ≠ 1 := by omega
    rw [hint_g', criticalBranchingProb_zero_right,
      (Ne.ite_eq_right_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr hm1, zero_mul, add_zero,
      ← hp_eq (m + 1) (by omega) t, ← hp_eq m (by omega) t, ← hp_eq (m - 1) (by omega) t]
    dsimp [g']; ring

private lemma renewal_survival_eq_one {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + t) + ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * (1 / (1 + (t - τ))) = 1 := by
  let S : ℝ → ℝ := fun s ↦
    1 / (1 + s) + ∫ τ in (0 : ℝ)..s, noExtinctionProbOne τ * (1 / (1 + (s - τ)))
  have hg'_cont : ContinuousOn (fun u : ℝ ↦ -(1 / (1 + u) ^ 2)) (Set.Ici 0) :=
    continuousOn_inv_one_add_sq.neg
  have hderiv : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (fun x : ℝ ↦ 1 / (1 + x)) (-(1 / (1 + u) ^ 2)) u := fun u hu ↦
    ((hasDerivAt_const u (1 : ℝ)).fun_div
      ((hasDerivAt_id' u).const_add 1) (by linarith)).congr_deriv (by ring)
  have hS_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt S 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := (hderiv s hs).hasDerivWithinAt.add
      (hasDerivWithinAt_volterraConv continuousOn_noExtinctionProbOne hg'_cont hderiv hs)
    refine h1.congr_deriv ?_
    have hint_neg : (∫ τ in (0 : ℝ)..s, noExtinctionProbOne τ * -(1 / (1 + (s - τ)) ^ 2)) =
        -(∫ τ in (0 : ℝ)..s, noExtinctionProbOne τ * (1 / (1 + (s - τ)) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hint_neg, add_zero, div_one, one_mul]
    linarith [noExtinctionProbOne_renewal hs]
  have hS0 : S 0 = 1 := by dsimp [S]; simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hS0
  · have hcont : ContinuousOn S (Set.Icc 0 t) :=
      fun s hs ↦ (hS_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hIoo : ∀ s ∈ Set.Ioo 0 t, HasDerivAt S 0 s :=
      fun s hs ↦ (hS_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    change S t = 1
    rw [eq_of_hasDerivAt_zero_Ioo_aux ht_pos hcont hIoo, hS0]

private lemma tsum_pow_mul_volterra_critical (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k *
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ)) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
          ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ)) =
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingMoment k (t - τ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_noExtinctionProbOne.mono (Set.Icc_subset_Ici_self (b := 0) (a := t)))
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hP1_le : ∀ τ ∈ Set.Icc 0 t, noExtinctionProbOne τ ≤ M := fun τ hτ ↦ by
    have h := hC τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (noExtinctionProbOne_nonneg hτ.1)] at h
    exact h.trans (le_max_left _ _)
  let F : ℕ → ℝ → ℝ := fun n τ ↦
    ((n + 1 : ℕ) : ℝ) ^ k * (noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ))
  have hF_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (F n) (Set.Ioc 0 t) := fun n ↦
    (continuousOn_const.mul (continuousOn_volterra_integrand continuousOn_noExtinctionProbOne
      (continuousOn_criticalBranchingProb_Ici (n + 1)) t)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hr : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact div_one_add_lt_one ht
  have hF_bound : ∀ n : ℕ, (∫ τ in Set.Ioc (0 : ℝ) t, ‖F n τ‖) ≤
      (M * t) * (((n + 1 : ℕ) : ℝ) ^ k * (t / (1 + t)) ^ n) := fun n ↦ by
    have hconst : MeasureTheory.IntegrableOn
        (fun _ : ℝ ↦ M * (((n + 1 : ℕ) : ℝ) ^ k * (t / (1 + t)) ^ n)) (Set.Ioc 0 t) :=
      MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
    calc (∫ τ in Set.Ioc (0 : ℝ) t, ‖F n τ‖)
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) t, M * (((n + 1 : ℕ) : ℝ) ^ k * (t / (1 + t)) ^ n) := by
          refine MeasureTheory.setIntegral_mono_on (hF_int n).norm hconst measurableSet_Ioc
            fun τ hτ ↦ ?_
          have hsub : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
          have hnn : 0 ≤ F n τ := mul_nonneg (by positivity)
            (mul_nonneg (noExtinctionProbOne_nonneg hτ.1.le)
              (criticalBranchingProb_nonneg (n + 1) hsub))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have h1 : noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ) ≤
              M * (t / (1 + t)) ^ n :=
            mul_le_mul (hP1_le τ ⟨hτ.1.le, hτ.2⟩)
              (criticalBranchingProb_succ_le_pow hsub (sub_le_self t hτ.1.le) n)
              (criticalBranchingProb_nonneg (n + 1) hsub) hM
          calc F n τ
            _ = ((n + 1 : ℕ) : ℝ) ^ k *
                  (noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ)) := rfl
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * (M * (t / (1 + t)) ^ n) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = M * (((n + 1 : ℕ) : ℝ) ^ k * (t / (1 + t)) ^ n) := by ring
      _ = (M * t) * (((n + 1 : ℕ) : ℝ) ^ k * (t / (1 + t)) ^ n) := by
          simp [ht, mul_comm, mul_assoc]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ τ in Set.Ioc (0 : ℝ) t, ‖F n τ‖ :=
    Summable.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hF_bound ((summable_succ_pow_mul_geom k hr).mul_left (M * t))
  have hterm_eq : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
      (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ)) =
      ∫ τ in Set.Ioc (0 : ℝ) t, F n τ := fun n ↦ by
    rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_const_mul]
  have hsum_F : Summable fun n : ℕ ↦ ∫ τ in Set.Ioc (0 : ℝ) t, F n τ :=
    Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
        mul_nonneg (by positivity) (mul_nonneg (noExtinctionProbOne_nonneg hτ.1.le)
          (criticalBranchingProb_nonneg (n + 1) (sub_nonneg.mpr hτ.2))))
      (fun n ↦ (le_abs_self _).trans
        (MeasureTheory.norm_integral_le_integral_norm (f := F n)))
      hsum_norm
  refine ⟨by simpa only [hterm_eq] using hsum_F, ?_⟩
  simp_rw [hterm_eq]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm,
    intervalIntegral.integral_of_le ht]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  rw [criticalBranchingMoment_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by dsimp [F]; ring

/-- Total probability mass over positive population sizes $\sum_{n \ge 0} P_{n + 1}(t) = 1$ for
all $t \ge 0$. -/
theorem hasSum_noExtinctionProb_succ {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ noExtinctionProb (n + 1) t) 1 := by
  obtain ⟨hsum_conv, htsum_conv⟩ := tsum_pow_mul_volterra_critical 0 ht
  simp only [pow_zero, one_mul] at hsum_conv htsum_conv
  have hfun : (fun n : ℕ ↦ noExtinctionProb (n + 1) t) =
      fun n : ℕ ↦ criticalBranchingProb (n + 1) t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ) :=
    funext fun n ↦ noExtinctionProb_of_pos (Nat.succ_pos n) t
  have hsum_all : Summable (fun n : ℕ ↦ noExtinctionProb (n + 1) t) :=
    hfun ▸ (summable_criticalBranchingProb_succ ht).add hsum_conv
  refine hsum_all.hasSum_iff.mpr ?_
  rw [hfun, (summable_criticalBranchingProb_succ ht).tsum_add hsum_conv,
    tsum_criticalBranchingProb_succ ht, htsum_conv]
  have hcongr : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingMoment 0 (t - τ)) =
      ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * (1 / (1 + (t - τ))) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [criticalBranchingMoment_zero (sub_nonneg.mpr hτ.2)]
  rw [hcongr]
  exact renewal_survival_eq_one ht

/-- Total probability mass $\sum_{m \ge 0} P_m(t) = 1$ for all $t \ge 0$. -/
theorem hasSum_noExtinctionProb {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m : ℕ ↦ noExtinctionProb m t) 1 := by
  rw [← hasSum_nat_add_iff' (k := 1)]
  simpa using hasSum_noExtinctionProb_succ ht

/-- Upper bound $P_m(t) \le 1$ for all $m \in \mathbb{N}$ and $t \ge 0$. -/
theorem noExtinctionProb_le_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionProb m t ≤ 1 := by
  have hs := hasSum_noExtinctionProb ht
  exact (hs.summable.le_tsum m fun k _ ↦ noExtinctionProb_nonneg k ht).trans_eq hs.tsum_eq

/-- Uniform absolute bound $|P_m(t)| \le 1$ for all $m \in \mathbb{N}$ and $t \ge 0$. -/
theorem abs_noExtinctionProb_le_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |noExtinctionProb m t| ≤ 1 :=
  (abs_of_nonneg (noExtinctionProb_nonneg m ht)).trans_le (noExtinctionProb_le_one m ht)

/-- Probability measure on $\mathbb{N}$ associated with `noExtinctionProb` at time $t \ge 0$,
defaulting to the Dirac mass $\delta_1$ for $t < 0$. -/
noncomputable def noExtinctionMeasure (t : ℝ) : MeasureTheory.Measure ℕ :=
  if 0 ≤ t then
    MeasureTheory.Measure.sum fun m : ℕ ↦
      ENNReal.ofReal (noExtinctionProb m t) • MeasureTheory.Measure.dirac m
  else
    MeasureTheory.Measure.dirac 1

/-- Explicit piecewise definition of `noExtinctionMeasure`. -/
theorem noExtinctionMeasure_def (t : ℝ) :
    noExtinctionMeasure t =
      if 0 ≤ t then
        MeasureTheory.Measure.sum fun m : ℕ ↦
          ENNReal.ofReal (noExtinctionProb m t) • MeasureTheory.Measure.dirac m
      else
        MeasureTheory.Measure.dirac 1 := by
  rw [noExtinctionMeasure]

@[simp]
theorem noExtinctionMeasure_singleton (t : ℝ) (m : ℕ) :
    noExtinctionMeasure t {m} =
      if 0 ≤ t then ENNReal.ofReal (noExtinctionProb m t)
      else if m = 1 then 1 else 0 := by
  by_cases ht : 0 ≤ t
  · simp only [noExtinctionMeasure_def, ht, ↓reduceIte,
      MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton m), smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton m), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  · simp only [noExtinctionMeasure_def, ht, ↓reduceIte,
      MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton m), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, eq_comm]

/-- Singleton measure evaluation `(noExtinctionMeasure t) {m} = ENNReal.ofReal (P_m(t))`
for $t \ge 0$. -/
theorem noExtinctionMeasure_singleton_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionMeasure t {m} = ENNReal.ofReal (noExtinctionProb m t) := by
  simp [ht]

/-- Real-valued singleton measure evaluation `(noExtinctionMeasure t).real {m} = P_m(t)`
for $t \ge 0$. -/
theorem noExtinctionMeasure_real_singleton_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (noExtinctionMeasure t).real {m} = noExtinctionProb m t := by
  rw [MeasureTheory.measureReal_def, noExtinctionMeasure_singleton_of_nonneg m ht,
    ENNReal.toReal_ofReal (noExtinctionProb_nonneg m ht)]

/-- `noExtinctionMeasure t` is a probability measure on $\mathbb{N}$ for every
$t \in \mathbb{R}$. -/
instance instIsProbabilityMeasureNoExtinctionMeasure (t : ℝ) :
    MeasureTheory.IsProbabilityMeasure (noExtinctionMeasure t) := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  by_cases ht : 0 ≤ t
  · simp only [noExtinctionMeasure_def, ht, ↓reduceIte,
      MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    have hs := hasSum_noExtinctionProb ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ noExtinctionProb_nonneg m ht) hs.summable,
      hs.tsum_eq, ENNReal.ofReal_one]
  · simp only [noExtinctionMeasure_def, ht, ↓reduceIte]
    exact MeasureTheory.IsProbabilityMeasure.measure_univ

/-! ### 3. Compact-uniform geometric tail bound, Laplace instantiation, and Eq. (8) witness -/

/-- Pointwise geometric tail bound
$P_m(t) \le 2 \bigl(\frac{t}{1 + t}\bigr)^{m - 1}$ for all $m \ge 1$ and $t \ge 0$. -/
theorem noExtinctionProb_le_two_mul_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) :
    noExtinctionProb m t ≤ 2 * (t / (1 + t)) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  rw [noExtinctionProb_of_pos hm, Nat.add_sub_cancel]
  have h1 := criticalBranchingProb_succ_le_pow ht0 le_rfl n
  have hint_lhs := intervalIntegrable_volterra_integrand continuousOn_noExtinctionProbOne
    (continuousOn_criticalBranchingProb_Ici (n + 1)) ht0
  have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ criticalBranchingProb (n + 1) (t - τ))
      MeasureTheory.volume 0 t :=
    (Set.uIcc_of_le ht0 ▸
      continuousOn_comp_sub (continuousOn_criticalBranchingProb_Ici (n + 1)) t).intervalIntegrable
  have hle : (∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ)) ≤
      ∫ τ in (0 : ℝ)..t, criticalBranchingProb (n + 1) (t - τ) := by
    refine intervalIntegral.integral_mono_on ht0 hint_lhs hint_rhs fun τ hτ ↦ ?_
    have hP1 : noExtinctionProbOne τ ≤ 1 :=
      (noExtinctionProb_one_eq hτ.1).symm ▸ noExtinctionProb_le_one 1 hτ.1
    simpa using mul_le_mul_of_nonneg_right hP1
      (criticalBranchingProb_nonneg (n + 1) (sub_nonneg.mpr hτ.2))
  have hmul := intervalIntegral_mul_criticalBranchingProb (m := n + 1) hm le_rfl ht0
  rw [intervalIntegral.integral_const_mul, zero_div, zero_pow (Nat.succ_ne_zero n), sub_zero]
    at hmul
  have heval : (∫ τ in (0 : ℝ)..t, criticalBranchingProb (n + 1) (t - τ)) =
      (t / (1 + t)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral_comp_sub_left_id (fun u : ℝ ↦ criticalBranchingProb (n + 1) u) t]
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  have hbd : (t / (1 + t)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ (t / (1 + t)) ^ n := by
    have hdiv : (t / (1 + t)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ (t / (1 + t)) ^ (n + 1) :=
      div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
    have hpow1 : (t / (1 + t)) ^ (n + 1) ≤ (t / (1 + t)) ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (div_one_add_lt_one ht0).le
    exact hdiv.trans hpow1
  linarith

/-- Unconditional Laplace-domain identification for `noExtinctionProb`: for all $m \ge 1$ and
$s > 0$, $\widetilde{P}_m(s)$ agrees with the closed-form Laplace solution `\eqref{Pm:final}`. -/
theorem noExtinctionLaplace_noExtinctionProb_eq {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    noExtinctionLaplace noExtinctionProb m s = noExtinctionLaplaceProb m s :=
  noExtinctionLaplace_eq_noExtinctionLaplaceProb isNoExtinctionSol_noExtinctionProb
    (fun k _ ↦ noExtinctionProb_zero_right k) (fun k _ _ ht ↦ abs_noExtinctionProb_le_one k ht)
    hm hs

/-- Unconditional counterexample witness for Eq. (8) (`\eqref{gen:eq}`, `main.tex:304`):
the printed `- z` sign fails for the constructed solution `noExtinctionProb` at every $s > 0$
and $z \in (-1, 1) \setminus \{0\}$. -/
theorem noExtinctionLaplaceGenFun_noExtinctionProb_ode_printed_false {s z : ℝ} (hs : 0 < s)
    (hz : |z| < 1) (hz_ne : z ≠ 0) :
    s * noExtinctionLaplaceGenFun noExtinctionProb s z ≠
      (z - 1) ^ 2 * deriv (noExtinctionLaplaceGenFun noExtinctionProb s) z +
        (z - 1) * noExtinctionLaplace noExtinctionProb 1 s - z :=
  noExtinctionLaplaceGenFun_ode_printed_false isNoExtinctionSol_noExtinctionProb
    (fun k _ ↦ noExtinctionProb_zero_right k) (fun k _ _ ht ↦ abs_noExtinctionProb_le_one k ht)
    hs hz hz_ne

/-! ### 4. Chapman--Kolmogorov symmetry identity and monotonicity of `P₁` -/

private noncomputable def noExtinctionDeriv (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => -noExtinctionProb 1 t + 2 * noExtinctionProb 2 t
  | k + 1 =>
      (((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t -
        2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t +
        (((k + 2 : ℕ) : ℝ) - 1) * noExtinctionProb (k + 1) t

private noncomputable def noExtinctionBdry (u v : ℝ) (M : ℕ) : ℝ :=
  (((M + 2 : ℕ) : ℝ) * noExtinctionProb (M + 2) u -
    ((M + 1 : ℕ) : ℝ) * noExtinctionProb (M + 1) u) *
  (((M + 1 : ℕ) : ℝ) * noExtinctionProb (M + 1) v)

private lemma hasDerivAt_noExtinctionProb_succ (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (noExtinctionProb (n + 1)) (noExtinctionDeriv n t) t := by
  obtain ⟨h1, h2⟩ := (isNoExtinctionSol_def noExtinctionProb).mp isNoExtinctionSol_noExtinctionProb
  cases n with
  | zero => exact (h1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  | succ k => exact (h2 (k + 2) (by omega) t ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma noExtinctionProb_succ_le_two_mul {n : ℕ} {q t : ℝ} (ht0 : 0 ≤ t)
    (hq : t / (1 + t) ≤ q) :
    noExtinctionProb (n + 1) t ≤ 2 * q ^ n :=
  (noExtinctionProb_le_two_mul_pow (m := n + 1) (Nat.succ_pos n) ht0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) two_pos.le)

private lemma abs_noExtinctionDeriv_le (n : ℕ) {q t : ℝ} (ht0 : 0 ≤ t)
    (hq : t / (1 + t) ≤ q) (hq1 : q ≤ 1) :
    |noExtinctionDeriv n t| ≤ 8 * ((n + 2 : ℕ) : ℝ) * q ^ (n - 1) := by
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ t / (1 + t)).trans hq
  cases n with
  | zero =>
    dsimp [noExtinctionDeriv]
    have h1 := noExtinctionProb_succ_le_two_mul (n := 0) ht0 hq
    have h2 := noExtinctionProb_succ_le_two_mul (n := 1) ht0 hq
    have htri : |-noExtinctionProb 1 t + 2 * noExtinctionProb 2 t| ≤
        noExtinctionProb 1 t + 2 * noExtinctionProb 2 t := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_of_nonneg (noExtinctionProb_nonneg 1 ht0), abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (noExtinctionProb_nonneg 2 ht0)]
    simp only [pow_zero, pow_one, mul_one] at h1 h2 ⊢
    norm_num; linarith
  | succ k =>
    dsimp [noExtinctionDeriv]
    have h1 := noExtinctionProb_succ_le_two_mul (n := k + 2) ht0 hq
    have h2 := noExtinctionProb_succ_le_two_mul (n := k + 1) ht0 hq
    have h3 := noExtinctionProb_succ_le_two_mul (n := k) ht0 hq
    have hpow2 : q ^ (k + 2) ≤ q ^ k :=
      (pow_add q k 2).symm ▸ mul_le_of_le_one_right (pow_nonneg hq0 k) (pow_le_one₀ hq0 hq1)
    have hpow1 : q ^ (k + 1) ≤ q ^ k :=
      (pow_succ q k).symm ▸ mul_le_of_le_one_right (pow_nonneg hq0 k) hq1
    have c1 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 := by positivity
    have c2 : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by positivity
    have c3 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have htri : |(((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t -
          2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t +
          (((k + 2 : ℕ) : ℝ) - 1) * noExtinctionProb (k + 1) t| ≤
        (((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t +
          2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t +
          (((k + 2 : ℕ) : ℝ) - 1) * noExtinctionProb (k + 1) t := by
      refine (abs_add_le _ _).trans ?_
      have hab : |(((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t -
          2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t| ≤
          (((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t +
          2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (mul_nonneg c1 (noExtinctionProb_nonneg (k + 3) ht0)),
          abs_of_nonneg (mul_nonneg c2 (noExtinctionProb_nonneg (k + 2) ht0))]
      rw [abs_of_nonneg (mul_nonneg c3 (noExtinctionProb_nonneg (k + 1) ht0))]
      linarith
    have ha : noExtinctionProb (k + 3) t ≤ 2 * q ^ k := h1.trans (by linarith)
    have hb : noExtinctionProb (k + 2) t ≤ 2 * q ^ k := h2.trans (by linarith)
    have hfin : 8 * ((k + 2 : ℕ) : ℝ) * q ^ k ≤ 8 * ((k + 1 + 2 : ℕ) : ℝ) * q ^ k := by
      have hpow0 : 0 ≤ q ^ k := pow_nonneg hq0 k
      push_cast; nlinarith
    have hcomb : (((k + 2 : ℕ) : ℝ) + 1) * noExtinctionProb (k + 3) t +
        2 * ((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) t +
        (((k + 2 : ℕ) : ℝ) - 1) * noExtinctionProb (k + 1) t ≤
        8 * ((k + 2 : ℕ) : ℝ) * q ^ k := by
      linarith [mul_le_mul_of_nonneg_left ha c1, mul_le_mul_of_nonneg_left hb c2,
        mul_le_mul_of_nonneg_left h3 c3]
    exact htri.trans (hcomb.trans hfin)

private lemma mul_abs_noExtinctionDeriv_mul_prob_le (n : ℕ) {q u v : ℝ}
    (hu0 : 0 ≤ u) (huq : u / (1 + u) ≤ q) (hv0 : 0 ≤ v) (hvq : v / (1 + v) ≤ q) (hq1 : q ≤ 1) :
    ((n + 1 : ℕ) : ℝ) * |noExtinctionDeriv n u| * noExtinctionProb (n + 1) v ≤
      16 * (((n + 2 : ℕ) : ℝ) ^ 2 * q ^ n) := by
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ u / (1 + u)).trans huq
  have hd : |noExtinctionDeriv n u| ≤ 8 * ((n + 2 : ℕ) : ℝ) :=
    (abs_noExtinctionDeriv_le n hu0 huq hq1).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0 hq1))
  have hp := noExtinctionProb_succ_le_two_mul (n := n) hv0 hvq
  have hM : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
  calc ((n + 1 : ℕ) : ℝ) * |noExtinctionDeriv n u| * noExtinctionProb (n + 1) v
    _ ≤ ((n + 2 : ℕ) : ℝ) * (8 * ((n + 2 : ℕ) : ℝ)) * (2 * q ^ n) := by
        gcongr; exact noExtinctionProb_nonneg (n + 1) hv0
    _ = 16 * (((n + 2 : ℕ) : ℝ) ^ 2 * q ^ n) := by ring

private lemma sum_range_succ_noExtinctionDeriv_mul (M : ℕ) (u v : ℝ) :
    (∑ n ∈ Finset.range (M + 1),
        ((n + 1 : ℕ) : ℝ) * noExtinctionDeriv n u * noExtinctionProb (n + 1) v) =
      noExtinctionBdry u v M -
      ∑ k ∈ Finset.range M,
        ((((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) u -
            ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) u) *
          (((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) v -
            ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) v)) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, noExtinctionDeriv, noExtinctionBdry]
    push_cast; ring
  | succ K ih =>
    rw [Finset.sum_range_succ _ (K + 1), ih, Finset.sum_range_succ _ K]
    simp only [noExtinctionDeriv, noExtinctionBdry]
    push_cast; ring

private lemma tendsto_noExtinctionBdry_zero {q u v : ℝ} (hq1 : q < 1)
    (hu0 : 0 ≤ u) (huq : u / (1 + u) ≤ q) (hv0 : 0 ≤ v) :
    Filter.Tendsto (noExtinctionBdry u v) Filter.atTop (nhds 0) := by
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ u / (1 + u)).trans huq
  have hsum : Summable fun M : ℕ ↦ 8 * (((M + 2 : ℕ) : ℝ) ^ 2 * q ^ M) :=
    (summable_add_two_sq_mul_geom hq0 hq1).mul_left 8
  refine squeeze_zero_norm (fun M ↦ ?_) hsum.tendsto_atTop_zero
  have h1 := noExtinctionProb_succ_le_two_mul (n := M + 1) hu0 huq
  have h2 := noExtinctionProb_succ_le_two_mul (n := M) hu0 huq
  have hpow1 : q ^ (M + 1) ≤ q ^ M :=
    (pow_succ q M).symm ▸ mul_le_of_le_one_right (pow_nonneg hq0 M) hq1.le
  have hM : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (M + 1)
  have hA : |((M + 2 : ℕ) : ℝ) * noExtinctionProb (M + 2) u -
      ((M + 1 : ℕ) : ℝ) * noExtinctionProb (M + 1) u| ≤ 4 * ((M + 2 : ℕ) : ℝ) * q ^ M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (noExtinctionProb_nonneg (M + 2) hu0)),
      abs_of_nonneg (mul_nonneg (by positivity) (noExtinctionProb_nonneg (M + 1) hu0))]
    have hA1 : ((M + 2 : ℕ) : ℝ) * noExtinctionProb (M + 2) u ≤ 2 * ((M + 2 : ℕ) : ℝ) * q ^ M := by
      have : noExtinctionProb (M + 2) u ≤ 2 * q ^ M := h1.trans (by linarith)
      nlinarith
    have hA2 : ((M + 1 : ℕ) : ℝ) * noExtinctionProb (M + 1) u ≤ 2 * ((M + 2 : ℕ) : ℝ) * q ^ M := by
      nlinarith [pow_nonneg hq0 M]
    linarith
  have hB : |((M + 1 : ℕ) : ℝ) * noExtinctionProb (M + 1) v| ≤ 2 * ((M + 2 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (noExtinctionProb_nonneg (M + 1) hv0))]
    nlinarith [noExtinctionProb_le_one (M + 1) hv0]
  rw [Real.norm_eq_abs, noExtinctionBdry, abs_mul]
  exact (mul_le_mul hA hB (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Chapman--Kolmogorov symmetry identity for the immortal single-cell probability:
$$P_1(t) = \sum_{n \ge 0} (n + 1)\,P_{n + 1}(t / 2)^2 \qquad (t \ge 0).$$ -/
theorem noExtinctionProb_one_eq_tsum_sq {t : ℝ} (ht : 0 ≤ t) :
    noExtinctionProb 1 t =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (noExtinctionProb (n + 1) (t / 2)) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_div, noExtinctionProb_zero_right,
      (Ne.ite_eq_left_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr rfl, tsum_eq_single 0]
    · simp
    · intro n hn
      have hn1 : n + 1 ≠ 1 := by omega
      rw [noExtinctionProb_zero_right, (Ne.ite_eq_right_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr hn1,
        sq, mul_zero, mul_zero]
  · let q : ℝ := t / (1 + t)
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq1 : q < 1 := div_one_add_lt_one ht
    have hq_lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
    let g : ℕ → ℝ → ℝ := fun n u ↦
      ((n + 1 : ℕ) : ℝ) * noExtinctionProb (n + 1) (t - u) * noExtinctionProb (n + 1) u
    let g' : ℕ → ℝ → ℝ := fun n u ↦
      ((n + 1 : ℕ) : ℝ) *
        (-noExtinctionDeriv n (t - u) * noExtinctionProb (n + 1) u +
          noExtinctionProb (n + 1) (t - u) * noExtinctionDeriv n u)
    let φ : ℝ → ℝ := fun u ↦ ∑' n : ℕ, g n u
    have hg_bound : ∀ n : ℕ, ∀ u ∈ Set.Icc 0 t,
        ‖g n u‖ ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 1 * q ^ n) := fun n u hu ↦ by
      have h1 := noExtinctionProb_succ_le_two_mul (n := n) (sub_nonneg.mpr hu.2)
        (div_one_add_le_div_one_add (sub_nonneg.mpr hu.2) (sub_le_self t hu.1))
      have h2 := noExtinctionProb_succ_le_two_mul (n := n) hu.1
        (div_one_add_le_div_one_add hu.1 hu.2)
      have hnn : 0 ≤ g n u := mul_nonneg
        (mul_nonneg (by positivity) (noExtinctionProb_nonneg (n + 1) (sub_nonneg.mpr hu.2)))
        (noExtinctionProb_nonneg (n + 1) hu.1)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hprod : noExtinctionProb (n + 1) (t - u) * noExtinctionProb (n + 1) u ≤ 4 * q ^ n := by
        have hqn1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
        nlinarith [pow_nonneg hq0 n,
          mul_le_mul h1 h2 (noExtinctionProb_nonneg (n + 1) hu.1) (by positivity)]
      calc g n u
        _ = ((n + 1 : ℕ) : ℝ) *
              (noExtinctionProb (n + 1) (t - u) * noExtinctionProb (n + 1) u) := by
            dsimp [g]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * q ^ n) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 4 * (((n + 1 : ℕ) : ℝ) ^ 1 * q ^ n) := by rw [pow_one]; ring
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
      refine continuousOn_tsum (u := fun n : ℕ ↦ 4 * (((n + 1 : ℕ) : ℝ) ^ 1 * q ^ n))
        (fun n ↦ ?_) ((summable_succ_pow_mul_geom 1 hq_lt).mul_left 4) hg_bound
      exact (continuousOn_const.mul
        (continuousOn_comp_sub (continuousOn_noExtinctionProb (n + 1)) t)).mul
        ((continuousOn_noExtinctionProb (n + 1)).mono Set.Icc_subset_Ici_self)
    have hφ_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt φ 0 u := by
      intro u hu
      let w : ℕ → ℝ := fun n ↦ 32 * (((n + 2 : ℕ) : ℝ) ^ 2 * q ^ n)
      have hw_sum : Summable w := (summable_add_two_sq_mul_geom hq0 hq1).mul_left 32
      have hg_deriv : ∀ n : ℕ, ∀ y ∈ Set.Ioo 0 t, HasDerivAt (g n) (g' n y) y := fun n y hy ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ noExtinctionProb (n + 1) (t - x))
            (-noExtinctionDeriv n (t - y)) y := by
          have hc := (hasDerivAt_noExtinctionProb_succ n (sub_pos.mpr hy.2)).scomp y
            ((hasDerivAt_id' y).const_sub t)
          exact hc.congr_deriv (by ring)
        have hmul := (h1.fun_mul (hasDerivAt_noExtinctionProb_succ n hy.1)).const_mul
          ((n + 1 : ℕ) : ℝ)
        exact (hmul.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by dsimp [g]; ring)).congr_deriv
          (by dsimp [g'])
      have hg'_bound : ∀ n : ℕ, ∀ y ∈ Set.Ioo 0 t, ‖g' n y‖ ≤ w n := fun n y hy ↦ by
        have h1 := mul_abs_noExtinctionDeriv_mul_prob_le n (sub_nonneg.mpr hy.2.le)
          (div_one_add_le_div_one_add (sub_nonneg.mpr hy.2.le) (sub_le_self t hy.1.le))
          hy.1.le (div_one_add_le_div_one_add hy.1.le hy.2.le) hq1.le
        have h2 := mul_abs_noExtinctionDeriv_mul_prob_le n hy.1.le
          (div_one_add_le_div_one_add hy.1.le hy.2.le) (sub_nonneg.mpr hy.2.le)
          (div_one_add_le_div_one_add (sub_nonneg.mpr hy.2.le) (sub_le_self t hy.1.le)) hq1.le
        rw [Real.norm_eq_abs]; dsimp [g', w]
        have htri : |-noExtinctionDeriv n (t - y) * noExtinctionProb (n + 1) y +
            noExtinctionProb (n + 1) (t - y) * noExtinctionDeriv n y| ≤
            |noExtinctionDeriv n (t - y)| * noExtinctionProb (n + 1) y +
              |noExtinctionDeriv n y| * noExtinctionProb (n + 1) (t - y) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_neg, abs_mul,
            abs_of_nonneg (noExtinctionProb_nonneg (n + 1) hy.1.le),
            abs_of_nonneg (noExtinctionProb_nonneg (n + 1) (sub_nonneg.mpr hy.2.le)),
            mul_comm (noExtinctionProb (n + 1) (t - y))]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      have hg0_sum : Summable fun n : ℕ ↦ g n u :=
        Summable.of_norm_bounded ((summable_succ_pow_mul_geom 1 hq_lt).mul_left 4)
          (fun n ↦ hg_bound n u ⟨hu.1.le, hu.2.le⟩)
      have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hw_sum isOpen_Ioo
        isPreconnected_Ioo hg_deriv hg'_bound hu hg0_sum hu
      have hsum_zero : (∑' n : ℕ, g' n u) = 0 := by
        have hsum_g' : Summable (fun n : ℕ ↦ g' n u) :=
          Summable.of_norm_bounded hw_sum fun n ↦ hg'_bound n u hu
        have hlim1 : Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), g' n u)
            Filter.atTop (nhds (∑' n : ℕ, g' n u)) :=
          (hsum_g'.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
        have hlim2 : Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), g' n u)
            Filter.atTop (nhds 0) := by
          have hpart : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 1), g' n u) =
              noExtinctionBdry u (t - u) M - noExtinctionBdry (t - u) u M := fun M ↦ by
            have hA := sum_range_succ_noExtinctionDeriv_mul M (t - u) u
            have hB := sum_range_succ_noExtinctionDeriv_mul M u (t - u)
            have hsplit : (∑ n ∈ Finset.range (M + 1), g' n u) =
                (∑ n ∈ Finset.range (M + 1),
                  ((n + 1 : ℕ) : ℝ) * noExtinctionDeriv n u * noExtinctionProb (n + 1) (t - u)) -
                (∑ n ∈ Finset.range (M + 1),
                  ((n + 1 : ℕ) : ℝ) * noExtinctionDeriv n (t - u) *
                    noExtinctionProb (n + 1) u) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun n _ ↦ by dsimp [g']; ring
            have hsym : (∑ k ∈ Finset.range M,
                ((((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) u -
                    ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) u) *
                  (((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) (t - u) -
                    ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) (t - u)))) =
                ∑ k ∈ Finset.range M,
                ((((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) (t - u) -
                    ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) (t - u)) *
                  (((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) u -
                    ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) u)) :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            rw [hsplit, hA, hB, hsym]; ring
          simp_rw [hpart]
          simpa using
            (tendsto_noExtinctionBdry_zero hq1 hu.1.le
              (div_one_add_le_div_one_add hu.1.le hu.2.le) (sub_nonneg.mpr hu.2.le)).sub
            (tendsto_noExtinctionBdry_zero hq1 (sub_nonneg.mpr hu.2.le)
              (div_one_add_le_div_one_add (sub_nonneg.mpr hu.2.le) (sub_le_self t hu.1.le))
              hu.1.le)
        exact tendsto_nhds_unique hlim1 hlim2
      simpa [φ, hsum_zero] using htsum_deriv
    have heq := eq_of_hasDerivAt_zero_Ioo_aux (half_pos ht_pos)
      (hφ_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
      (fun u hu ↦ hφ_deriv u ⟨hu.1, hu.2.trans (half_lt_self ht_pos)⟩)
    have hφ0 : φ 0 = noExtinctionProb 1 t := by
      dsimp [φ, g]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have hn1 : n + 1 ≠ 1 := by omega
        rw [noExtinctionProb_zero_right,
          (Ne.ite_eq_right_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr hn1, mul_zero]
    have hφ_half : φ (t / 2) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (noExtinctionProb (n + 1) (t / 2)) ^ 2 :=
      tsum_congr fun n ↦ by dsimp [g]; rw [show t - t / 2 = t / 2 by ring]; ring
    rw [← hφ0, ← heq, hφ_half]

/-- Nonpositivity of the derivative of $P_1(t)$ for all $t > 0$. -/
theorem hasDerivAt_noExtinctionProb_one_nonpos {t : ℝ} (ht : 0 < t) :
    deriv (noExtinctionProb 1) t ≤ 0 := by
  let T : ℝ := 2 * t
  let q : ℝ := T / (1 + T)
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := div_one_add_lt_one hT_pos.le
  have hq_lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have ht2_0 : (0 : ℝ) ≤ t / 2 := by linarith
  have ht2_T : t / 2 ≤ T := by dsimp [T]; linarith
  let U : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have ht_mem : t ∈ U := ⟨half_lt_self ht, by linarith⟩
  let h : ℕ → ℝ → ℝ := fun n s ↦ ((n + 1 : ℕ) : ℝ) * (noExtinctionProb (n + 1) (s / 2)) ^ 2
  let h' : ℕ → ℝ → ℝ := fun n s ↦
    ((n + 1 : ℕ) : ℝ) * noExtinctionDeriv n (s / 2) * noExtinctionProb (n + 1) (s / 2)
  let w : ℕ → ℝ := fun n ↦ 16 * (((n + 2 : ℕ) : ℝ) ^ 2 * q ^ n)
  have hw_sum : Summable w := (summable_add_two_sq_mul_geom hq0 hq1).mul_left 16
  have hh_deriv : ∀ n : ℕ, ∀ s ∈ U, HasDerivAt (h n) (h' n s) s := fun n s hs ↦ by
    have hs2 : 0 < s / 2 := by linarith [hs.1]
    have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id' s).div_const 2
    have hc : HasDerivAt (fun x : ℝ ↦ noExtinctionProb (n + 1) (x / 2))
        (noExtinctionDeriv n (s / 2) * (1 / 2)) s := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (hasDerivAt_noExtinctionProb_succ n hs2).scomp s hhalf
    exact ((hc.fun_pow 2).const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv (by dsimp [h']; ring)
  have hh'_bound : ∀ n : ℕ, ∀ s ∈ U, ‖h' n s‖ ≤ w n := fun n s hs ↦ by
    have hs0 : 0 ≤ s / 2 := by linarith [hs.1]
    have hsT : s / 2 ≤ T := by dsimp [T]; linarith [hs.2]
    have h1 := mul_abs_noExtinctionDeriv_mul_prob_le n hs0
      (div_one_add_le_div_one_add hs0 hsT) hs0 (div_one_add_le_div_one_add hs0 hsT) hq1.le
    rw [Real.norm_eq_abs]; dsimp [h', w]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
      abs_of_nonneg (noExtinctionProb_nonneg (n + 1) hs0)]
    exact h1
  have hh0_sum : Summable fun n : ℕ ↦ h n t := by
    refine Summable.of_nonneg_of_le (fun n ↦ by dsimp [h]; positivity) (fun n ↦ ?_)
      ((summable_succ_pow_mul_geom 1 hq_lt).mul_left 4)
    have hp := noExtinctionProb_succ_le_two_mul (n := n) ht2_0
      (div_one_add_le_div_one_add ht2_0 ht2_T)
    have hsq : (noExtinctionProb (n + 1) (t / 2)) ^ 2 ≤ 4 * q ^ n := by
      have h1 : (noExtinctionProb (n + 1) (t / 2)) ^ 2 ≤ (2 * q ^ n) ^ 2 :=
        pow_le_pow_left₀ (noExtinctionProb_nonneg (n + 1) ht2_0) hp 2
      have hqn1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
      nlinarith [pow_nonneg hq0 n]
    dsimp [h]; rw [pow_one]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hw_sum isOpen_Ioo
    isPreconnected_Ioo hh_deriv hh'_bound ht_mem hh0_sum ht_mem
  have hP1_deriv : HasDerivAt (noExtinctionProb 1) (∑' n : ℕ, h' n t) t := by
    refine htsum_deriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    exact noExtinctionProb_one_eq_tsum_sq (by linarith [hs.1])
  rw [hP1_deriv.deriv]
  have hsum_h' : Summable (fun n : ℕ ↦ h' n t) :=
    Summable.of_norm_bounded hw_sum fun n ↦ hh'_bound n t ht_mem
  have hlim1 : Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), h' n t)
      Filter.atTop (nhds (∑' n : ℕ, h' n t)) :=
    (hsum_h'.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_bdry := tendsto_noExtinctionBdry_zero hq1 ht2_0
    (div_one_add_le_div_one_add ht2_0 ht2_T) ht2_0
  refine le_of_tendsto_of_tendsto hlim1 hlim_bdry (Filter.Eventually.of_forall fun M ↦ ?_)
  have hpart := sum_range_succ_noExtinctionDeriv_mul M (t / 2) (t / 2)
  have hsum_sq : 0 ≤ ∑ k ∈ Finset.range M,
      ((((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) (t / 2) -
          ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) (t / 2)) *
        (((k + 2 : ℕ) : ℝ) * noExtinctionProb (k + 2) (t / 2) -
          ((k + 1 : ℕ) : ℝ) * noExtinctionProb (k + 1) (t / 2))) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  change (∑ n ∈ Finset.range (M + 1),
      ((n + 1 : ℕ) : ℝ) * noExtinctionDeriv n (t / 2) * noExtinctionProb (n + 1) (t / 2)) ≤ _
  linarith

/-- Monotonicity (antitonicity) of the immortal single-cell probability $P_1(t)$ on
$[0, \infty)$. -/
theorem antitoneOn_noExtinctionProb_one : AntitoneOn (noExtinctionProb 1) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_noExtinctionProb 1) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hasDerivAt_noExtinctionProb_succ 0 ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht ↦ hasDerivAt_noExtinctionProb_one_nonpos ht

/-! ### 5. Moments of `noExtinctionProb` and local derivative domination -/

/-- Summability of the $k$-th moment series $\sum_{n \ge 0} (n + 1)^k P_{n + 1}(t)$ for all
$k \in \mathbb{N}$ and $t \ge 0$. -/
theorem summable_pow_mul_noExtinctionProb_succ (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * noExtinctionProb (n + 1) t) := by
  have hr : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact div_one_add_lt_one ht
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (noExtinctionProb_nonneg (n + 1) ht))
    (fun n ↦ ?_) ((summable_succ_pow_mul_geom k hr).mul_left 2)
  have hle := noExtinctionProb_succ_le_two_mul (n := n) ht le_rfl
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- Renewal identity for the $k$-th integer moment of `noExtinctionProb`:
$$\sum_{m \ge 1} m^k P_m(t) =
  \langle m^k \rangle_{\mathrm{crit}}(t) +
  \int_0^t P_1(\tau)\,\langle m^k \rangle_{\mathrm{crit}}(t - \tau)\,d\tau \qquad (t \ge 0).$$ -/
theorem tsum_pow_mul_noExtinctionProb_eq (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * noExtinctionProb (n + 1) t) =
      criticalBranchingMoment k t +
        ∫ τ in (0 : ℝ)..t, noExtinctionProb 1 τ * criticalBranchingMoment k (t - τ) := by
  obtain ⟨hsum_conv, htsum_conv⟩ := tsum_pow_mul_volterra_critical k ht
  have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * noExtinctionProb (n + 1) t) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * criticalBranchingProb (n + 1) t +
        ((n + 1 : ℕ) : ℝ) ^ k *
          ∫ τ in (0 : ℝ)..t, noExtinctionProbOne τ * criticalBranchingProb (n + 1) (t - τ) := by
    ext n; rw [noExtinctionProb_of_pos (Nat.succ_pos n), mul_add]
  rw [hfun, (summable_pow_mul_criticalBranchingProb_succ_of_nonneg k ht).tsum_add hsum_conv,
    ← criticalBranchingMoment_def, htsum_conv]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht] at hτ
  rw [noExtinctionProb_one_eq hτ.1]

/-- Local uniform summable domination of $(n + 1)^k P'_{n + 1}(w)$ on a neighborhood of any
$t > 0$, enabling term-by-term differentiation of integer moments. -/
theorem exists_dom_deriv_noExtinctionProb (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∃ r > 0, ∀ n : ℕ, ∀ w ∈ Metric.ball t r,
      ‖((n + 1 : ℕ) : ℝ) ^ k * deriv (noExtinctionProb (n + 1)) w‖ ≤ u n := by
  let T : ℝ := 2 * t
  let q : ℝ := T / (1 + T)
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := div_one_add_lt_one hT_pos.le
  have hq_lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ k * (8 * ((n + 2 : ℕ) : ℝ) * q ^ (n - 1))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [u]; positivity) (fun n ↦ ?_)
      ((summable_succ_pow_mul_geom (k + 1) hq_lt).mul_left (24 * 2 ^ k))
    have h1 : ((n + 1 + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ k * ((n + 1 : ℕ) : ℝ) ^ k :=
      (mul_pow (2 : ℝ) ((n + 1 : ℕ) : ℝ) k).symm ▸
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    have h2 : ((n + 1 + 2 : ℕ) : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow0 : 0 ≤ q ^ n := pow_nonneg hq0 n
    change ((n + 1 + 1 : ℕ) : ℝ) ^ k * (8 * ((n + 1 + 2 : ℕ) : ℝ) * q ^ (n + 1 - 1)) ≤
      24 * 2 ^ k * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * q ^ n)
    rw [show n + 1 - 1 = n by omega]
    calc ((n + 1 + 1 : ℕ) : ℝ) ^ k * (8 * ((n + 1 + 2 : ℕ) : ℝ) * q ^ n)
      _ ≤ (2 ^ k * ((n + 1 : ℕ) : ℝ) ^ k) * (8 * (3 * ((n + 1 : ℕ) : ℝ)) * q ^ n) := by gcongr
      _ = 24 * 2 ^ k * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * q ^ n) := by rw [pow_succ]; ring
  refine ⟨u, hu_sum, t / 2, half_pos ht, fun n w hw ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hw
  have hw_pos : 0 < w := by linarith [(abs_lt.mp hw).1]
  have hwT : w ≤ T := by dsimp [T]; linarith [(abs_lt.mp hw).2]
  rw [(hasDerivAt_noExtinctionProb_succ n hw_pos).deriv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left
    (abs_noExtinctionDeriv_le n hw_pos.le (div_one_add_le_div_one_add hw_pos.le hwT) hq1.le)
    (by positivity)

end Papers.arxiv_2101_04498

end
