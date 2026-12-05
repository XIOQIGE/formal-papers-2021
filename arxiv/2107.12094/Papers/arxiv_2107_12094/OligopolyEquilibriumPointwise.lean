module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ClientHeterogeneous
public import Papers.arxiv_2107_12094.OligopolyNecessary
public import Papers.arxiv_2107_12094.OligopolyODEExistence
public import Papers.arxiv_2107_12094.OligopolyODEUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Pointwise Optimality Estimates for the Oligopoly Verification Theorem (`arXiv:2107.12094`)

Formalizes the three-variable functions `effY3`, `odeNumA3`, `odeDenMinus3`, `odeDenPlus3`,
`etaMinus3`, and `etaPlus3`, their partial-derivative signs, diagonal nonnegativity (`η_- ≥ 0` on
`(-∞, 0)` and `η_+ ≥ 0` on `(0, ∞)` including the case `γ_d = 0`), boundary estimates across zero,
pointwise optimality inequalities (`July26.tex:1137-1279`), and asymptotic slope-limit inequalities
for truncated compatible deviations.
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section ThreeArgDefinitions

/-- Three-variable effective type `y(n, x, z) = z + γ_c n + γ_c (K - 1) x`
(`July26.tex:1140-1141`). -/
noncomputable def effY3 (K : ℕ) (γc n x z : ℝ) : ℝ :=
  z + γc * n + γc * ((K : ℝ) - 1) * x

theorem effY3_def (K : ℕ) (γc n x z : ℝ) :
    effY3 K γc n x z = z + γc * n + γc * ((K : ℝ) - 1) * x := by
  rfl

@[simp, grind =]
theorem effY3_apply (K : ℕ) (γc n x z : ℝ) :
    effY3 K γc n x z = z + γc * n + γc * ((K : ℝ) - 1) * x := by
  rfl

@[grind =]
theorem effY3_diag (K : ℕ) (γc n z : ℝ) :
    effY3 K γc n n z = z + (K : ℝ) * γc * n := by
  simp only [effY3_apply]
  ring

/-- Three-variable numerator `A(n, x, z) = γ_d n - z + g(y(n, x, z))` (`July26.tex:1155`). -/
noncomputable def odeNumA3 (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  γd * n - z + g (effY3 K γc n x z)

theorem odeNumA3_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) :
    odeNumA3 K γc γd g n x z = γd * n - z + g (effY3 K γc n x z) := by
  rfl

@[simp, grind =]
theorem odeNumA3_apply (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) :
    odeNumA3 K γc γd g n x z = γd * n - z + g (effY3 K γc n x z) := by
  rfl

@[grind =]
theorem odeNumA3_diag (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA3 K γc γd g n n z = odeNumA K γc γd g n z := by
  simp only [odeNumA3_apply, effY3_diag, odeNumA_apply]

/-- Three-variable left denominator `B_-(n, x, z) = (F/f)(y(n, x, z)) - A(n, x, z)`
(`July26.tex:1156`). -/
noncomputable def odeDenMinus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z

theorem odeDenMinus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenMinus3 K γc γd f g n x z =
      effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z := by
  rfl

@[simp, grind =]
theorem odeDenMinus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenMinus3 K γc γd f g n x z =
      effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z := by
  rfl

@[grind =]
theorem odeDenMinus3_diag (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenMinus3 K γc γd f g n n z = odeDenMinus K γc γd f g n z := by
  simp only [odeDenMinus3_apply, effY3_diag, odeNumA3_diag, odeDenMinus_def]

/-- Three-variable right denominator `B_+(n, x, z) = -(\ol F/f)(y(n, x, z)) - A(n, x, z)`
(`July26.tex:1157`). -/
noncomputable def odeDenPlus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) - odeNumA3 K γc γd g n x z

theorem odeDenPlus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenPlus3 K γc γd f g n x z =
      -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) -
        odeNumA3 K γc γd g n x z := by
  rfl

@[simp, grind =]
theorem odeDenPlus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenPlus3 K γc γd f g n x z =
      -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) -
        odeNumA3 K γc γd g n x z := by
  rfl

@[grind =]
theorem odeDenPlus3_diag (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenPlus3 K γc γd f g n n z = odeDenPlus K γc γd f g n z := by
  simp only [odeDenPlus3_apply, effY3_diag, odeNumA3_diag, odeDenPlus_def]

/-- Three-variable left Fubini integrand `\eta_-(n, x, z)` (`July26.tex:1140`). -/
noncomputable def etaMinus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  (γd * n - z) * effCDF f (effY3 K γc n x z) + ∫ t in Set.Iic (effY3 K γc n x z), g t * f t

theorem etaMinus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaMinus3 K γc γd f g n x z =
      (γd * n - z) * effCDF f (effY3 K γc n x z) +
        ∫ t in Set.Iic (effY3 K γc n x z), g t * f t := by
  rfl

@[simp, grind =]
theorem etaMinus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaMinus3 K γc γd f g n x z =
      (γd * n - z) * effCDF f (effY3 K γc n x z) +
        ∫ t in Set.Iic (effY3 K γc n x z), g t * f t := by
  rfl

/-- Three-variable right Fubini integrand `\eta_+(n, x, z)` (`July26.tex:1141`). -/
noncomputable def etaPlus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  (z - γd * n) * effSurvival f (effY3 K γc n x z) -
    ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t

theorem etaPlus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaPlus3 K γc γd f g n x z =
      (z - γd * n) * effSurvival f (effY3 K γc n x z) -
        ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t := by
  rfl

@[simp, grind =]
theorem etaPlus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaPlus3 K γc γd f g n x z =
      (z - γd * n) * effSurvival f (effY3 K γc n x z) -
        ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t := by
  rfl

end ThreeArgDefinitions

section IntegrabilityAndPartials

private lemma eff_abs_gf_integrable {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ |y| * f y) volume ∧ Integrable (fun y ↦ g y * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, _, hCg⟩
  have h1 : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  refine ⟨h1, ((hf_int.add h1).const_mul C).mono'
    (hg_cd.continuous.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))⟩

private lemma eff_pos_deriv_pt {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cont hf_int hf2_int
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) :
      0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    (show (fun x ↦ ∫ t in Set.Iic x, h t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), h t) +
        ∫ t in (0 : ℝ)..x, h t from funext fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, intervalIntegral.integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith) ▸
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    (show (fun x ↦ ∫ t in Set.Ioi x, h t) = fun x ↦ (∫ t, h t) - ∫ t in Set.Iic x, h t from
      funext fun x ↦ by
        have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith) ▸ ((hIic hc hi y).const_sub _).congr_deriv (by ring)
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall (effCDF_def f)),
    fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
      (Eventually.of_forall (effSurvival_def f)),
    fun y ↦ hIic hgf_c hgf_int y, fun y ↦ hIoi hgf_c hgf_int y⟩

private lemma tendsto_setIntegral_Iic_atBot {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Iic z, h t) atBot (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ ∫ t, (Set.Iic z).indicator h t) atBot (𝓝 (∫ _, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖)
      (Eventually.of_forall fun z ↦ hi.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun z ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Iic z <;> simp [ht])
      hi.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr'
        ((eventually_lt_atBot t).mono fun z hz ↦ by
          dsimp only
          rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hz))]))
  rw [integral_zero] at h0
  exact h0.congr fun z ↦ MeasureTheory.integral_indicator measurableSet_Iic

private lemma tendsto_setIntegral_Ioi_atTop {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi z, h t) atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ ∫ t, (Set.Ioi z).indicator h t) atTop (𝓝 (∫ _, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖)
      (Eventually.of_forall fun z ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun z ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Ioi z <;> simp [ht])
      hi.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr'
        ((eventually_gt_atTop t).mono fun z hz ↦ by
          dsimp only
          rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hz.le))]))
  rw [integral_zero] at h0
  exact h0.congr fun z ↦ MeasureTheory.integral_indicator measurableSet_Ioi

private lemma tendsto_setIntegral_Iic_atTop {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Iic z, h t) atTop (𝓝 (∫ t, h t)) := by
  have heq (z : ℝ) : ∫ t in Set.Iic z, h t = (∫ t, h t) - ∫ t in Set.Ioi z, h t := by
    have hs := integral_add_compl (measurableSet_Iic (a := z)) hi
    rw [Set.compl_Iic] at hs; linarith
  have ht := (tendsto_const_nhds (x := ∫ t, h t)).sub (tendsto_setIntegral_Ioi_atTop hi)
  rw [sub_zero] at ht
  exact ht.congr fun z ↦ (heq z).symm

private lemma tendsto_setIntegral_Ioi_atBot {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi z, h t) atBot (𝓝 (∫ t, h t)) := by
  have heq (z : ℝ) : ∫ t in Set.Ioi z, h t = (∫ t, h t) - ∫ t in Set.Iic z, h t := by
    have hs := integral_add_compl (measurableSet_Iic (a := z)) hi
    rw [Set.compl_Iic] at hs; linarith
  have ht := (tendsto_const_nhds (x := ∫ t, h t)).sub (tendsto_setIntegral_Iic_atBot hi)
  rw [sub_zero] at ht
  exact ht.congr fun z ↦ (heq z).symm

private lemma eff_pos_of_int {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) := by
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self⟩

private lemma tendsto_abs_mul_effCDF_atBot {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hf1_int : Integrable (fun y ↦ |y| * f y) volume) :
    Tendsto (fun z : ℝ ↦ |z| * effCDF f z) atBot (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ ?_)
    (tendsto_setIntegral_Iic_atBot hf1_int)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, effCDF_def,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (hf_pos _).le),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hf_int.integrableOn.const_mul |z|) hf1_int.integrableOn
    measurableSet_Iic fun t ht ↦ ?_
  rw [abs_of_nonpos hz, abs_of_nonpos (ht.trans hz)]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) (hf_pos t).le

private lemma tendsto_abs_mul_effSurvival_atTop {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hf1_int : Integrable (fun y ↦ |y| * f y) volume) :
    Tendsto (fun z : ℝ ↦ |z| * effSurvival f z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    (tendsto_setIntegral_Ioi_atTop hf1_int)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, effSurvival_def,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (hf_pos _).le),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hf_int.integrableOn.const_mul |z|) hf1_int.integrableOn
    measurableSet_Ioi fun t ht ↦ ?_
  rw [abs_of_nonneg hz, abs_of_nonneg (hz.trans ht.le)]
  exact mul_le_mul_of_nonneg_right ht.le (hf_pos t).le

private lemma tendsto_const_add_atBot {h : ℝ → ℝ} (c : ℝ) (hh : Tendsto h atBot atBot) :
    Tendsto (fun t ↦ c + h t) atBot atBot :=
  tendsto_atBot.mpr fun B ↦ (hh.eventually (eventually_le_atBot (B - c))).mono fun _ ht ↦
    by linarith

private lemma tendsto_const_add_atTop {h : ℝ → ℝ} (c : ℝ) (hh : Tendsto h atTop atTop) :
    Tendsto (fun t ↦ c + h t) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (hh.eventually (eventually_ge_atTop (B - c))).mono fun _ ht ↦
    by linarith

private lemma le_of_hasDerivAt_nonneg_Ioo {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ φ' x) : φ a ≤ φ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonneg (hnn ξ hξ) (sub_nonneg.mpr hab)]

private lemma ge_of_hasDerivAt_nonpos_Ioo {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnp : ∀ x ∈ Ioo a b, φ' x ≤ 0) : φ b ≤ φ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonpos_of_nonpos_of_nonneg (hnp ξ hξ) (sub_nonneg.mpr hab)]

private lemma eff_div_hasDerivAt {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (y : ℝ) :
    HasDerivAt (fun u ↦ effCDF f u / f u) (deriv (fun u ↦ effCDF f u / f u) y) y ∧
      HasDerivAt (fun u ↦ effSurvival f u / f u)
        (deriv (fun u ↦ effSurvival f u / f u) y) y := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ t, f t := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hFd : HasDerivAt (effCDF f) (f y) y := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ x in (0 : ℝ)..t, f x := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt).const_add _
  have hFbd : HasDerivAt (effSurvival f) (-f y) y :=
    (show effSurvival f = fun t ↦ (∫ x, f x) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hFd.const_sub _)
  have hfd := (hf_cd.differentiable one_ne_zero y).hasDerivAt
  exact ⟨(hFd.fun_div hfd (hf_pos y).ne').differentiableAt.hasDerivAt,
    (hFbd.fun_div hfd (hf_pos y).ne').differentiableAt.hasDerivAt⟩

end IntegrabilityAndPartials

section PartialsAndMonotonicity

private lemma odeSol_limit_props {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p) :
    Tendsto p (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) p)) ∧
      Tendsto p (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) p)) ∧
      limUnder (𝓝[<] 0) p ≤ limUnder (𝓝[>] 0) p ∧
      sInf {u : ℝ | effCDF f u / f u + u - g u = 0} ≤ limUnder (𝓝[<] 0) p ∧
      limUnder (𝓝[>] 0) p ≤ sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} ∧
      (∀ t < 0, p t < limUnder (𝓝[<] 0) p) ∧
      (∀ t > 0, limUnder (𝓝[>] 0) p < p t) := by
  obtain ⟨hM, hP, _, p0M, p0P, h0M, h0P, h0le⟩ := odeSol_barrier_enclosure hB hp
  have hM_eq : limUnder (𝓝[<] 0) p = p0M := h0M.limUnder_eq
  have hP_eq : limUnder (𝓝[>] 0) p = p0P := h0P.limUnder_eq
  rw [hM_eq, hP_eq]
  have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  have hv_lim : Tendsto (odeLowerMinus K γc γd f g) (𝓝[<] 0)
      (𝓝 (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})) :=
    hv_s.1 ▸ (hv_s.2.1 0 le_rfl).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
  have hvP_lim : Tendsto (odeUpperPlus K γc γd f g) (𝓝[>] 0)
      (𝓝 (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0})) :=
    hvP_s.1 ▸ (hvP_s.2.1 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hsm := (isOligopolyODESol_iff.mp hp).1
  refine ⟨h0M, h0P, h0le,
    le_of_tendsto_of_tendsto hv_lim h0M
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hM t ht).1.le),
    le_of_tendsto_of_tendsto h0P hvP_lim
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hP t ht).2.le),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : p t < p (t / 2) := hsm ht.ne (by linarith : t / 2 ≠ 0) (by linarith)
    have hle : p (t / 2) ≤ p0M := ge_of_tendsto h0M (eventually_of_mem
      (Ioo_mem_nhdsLT (by linarith : t / 2 < 0)) fun s hs ↦
        (hsm (by linarith : t / 2 ≠ 0) hs.2.ne hs.1).le)
    exact hlt.trans_le hle
  · have hlt : p (t / 2) < p t := hsm (by linarith : t / 2 ≠ 0) ht.ne' (by linarith)
    have hle : p0P ≤ p (t / 2) := le_of_tendsto h0P (eventually_of_mem
      (Ioo_mem_nhdsGT (by linarith : 0 < t / 2)) fun s hs ↦
        (hsm hs.1.ne' (by linarith : t / 2 ≠ 0) hs.2).le)
    exact hle.trans_lt hlt

private lemma effY3_hasDerivAt_fst (K : ℕ) (γc n x z : ℝ) :
    HasDerivAt (fun t ↦ effY3 K γc t x z) γc n := by
  have h0 := (((hasDerivAt_id' n).const_mul γc).const_add z).add_const
    (γc * ((K : ℝ) - 1) * x)
  exact ((show (fun t ↦ effY3 K γc t x z) =
      fun t ↦ z + γc * t + γc * ((K : ℝ) - 1) * x from funext fun t ↦ by
        simp only [effY3_apply]).symm ▸ h0).congr_deriv (by ring)

private lemma odeNumA3_hasDerivAt_fst {K : ℕ} {γc γd : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (n x z : ℝ) :
    HasDerivAt (fun t ↦ odeNumA3 K γc γd g t x z)
      (γd + deriv g (effY3 K γc n x z) * γc) n := by
  have hy_d := effY3_hasDerivAt_fst K γc n x z
  have hA := (((hasDerivAt_id' n).const_mul γd).sub_const z).fun_add
    ((hg_cd.differentiable one_ne_zero _).hasDerivAt.comp n hy_d)
  exact ((show (fun t ↦ odeNumA3 K γc γd g t x z) =
      fun t ↦ γd * t - z + g (effY3 K γc t x z) from funext fun t ↦ by
        simp only [odeNumA3_apply]).symm ▸ hA).congr_deriv (by ring)

private lemma odeNumA3_monotone_fst {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (x z : ℝ) :
    Monotone (fun n ↦ odeNumA3 K γc γd g n x z) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, _, _, _, hg_cd, _, _, hCg_le, hg_bnd, _⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hKγ : γc ≤ (K : ℝ) * γc := le_mul_of_one_le_left hγc.le hK1
  have hdiv : γd / ((K : ℝ) * γc) ≤ γd / γc := div_le_div_of_nonneg_left hγd hγc hKγ
  have hdg : ∀ y, 0 ≤ γd + γc * deriv g y := fun y ↦ by
    have h1 : 1 - deriv g y ≤ γd / ((K : ℝ) * γc) + 1 := by
      calc 1 - deriv g y ≤ Cg := (hg_bnd y).2
        _ ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) := hCg_le
        _ = γd / ((K : ℝ) * γc) + 1 := by field_simp [(mul_pos (by linarith : (0 : ℝ) < K) hγc).ne']
    have h2 : -deriv g y ≤ γd / γc := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hγc.le
    rw [mul_neg, mul_div_cancel₀ _ hγc.ne'] at h3
    linarith
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeNumA3 K γc γd g t x z)
      (γd + γc * deriv g (effY3 K γc n x z)) n :=
    (odeNumA3_hasDerivAt_fst hg_cd n x z).congr_deriv (by ring)
  exact monotone_of_deriv_nonneg (fun n ↦ (hd n).differentiableAt)
    fun n ↦ (hd n).deriv ▸ hdg _

private lemma odeDenMinus3_antitone_fst {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hFOli : AssFOli γc γd f g p)
    {n₁ n₂ x z : ℝ} (hn : n₁ ≤ n₂) (hy : effY3 K γc n₂ x z ≤ limUnder (𝓝[<] 0) p) :
    odeDenMinus3 K γc γd f g n₂ x z ≤ odeDenMinus3 K γc γd f g n₁ x z := by
  rw [assFOli_def] at hFOli
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeDenMinus3 K γc γd f g t x z)
      (γc * (deriv (fun u ↦ effCDF f u / f u) (effY3 K γc n x z) -
        deriv g (effY3 K γc n x z)) - γd) n := by
    have hq_d := (eff_div_hasDerivAt hf_cd hf_pos hf_int (effY3 K γc n x z)).1.comp n
      (effY3_hasDerivAt_fst K γc n x z)
    exact (hq_d.fun_sub (odeNumA3_hasDerivAt_fst hg_cd n x z)).congr_deriv (by ring)
  refine ge_of_hasDerivAt_nonpos_Ioo hn
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t) fun t ht ↦ ?_
  have hyt : effY3 K γc t x z ≤ limUnder (𝓝[<] 0) p := by
    have : effY3 K γc t x z ≤ effY3 K γc n₂ x z := by
      simp only [effY3_apply]; nlinarith [ht.2.le]
    exact this.trans hy
  have hF_le := mul_le_mul_of_nonneg_left (hFOli.1 _ hyt) hγc.le
  rw [mul_div_cancel₀ _ hγc.ne'] at hF_le
  linarith

private lemma odeDenPlus3_antitone_fst {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hFOli : AssFOli γc γd f g p)
    {n₁ n₂ x z : ℝ} (hn : n₁ ≤ n₂) (hy : limUnder (𝓝[>] 0) p ≤ effY3 K γc n₁ x z) :
    odeDenPlus3 K γc γd f g n₂ x z ≤ odeDenPlus3 K γc γd f g n₁ x z := by
  rw [assFOli_def] at hFOli
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeDenPlus3 K γc γd f g t x z)
      (γc * (deriv (fun u ↦ -(effSurvival f u / f u)) (effY3 K γc n x z) -
        deriv g (effY3 K γc n x z)) - γd) n := by
    have hq_d : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
        (deriv (fun u ↦ -(effSurvival f u / f u)) (effY3 K γc n x z)) (effY3 K γc n x z) :=
      (eff_div_hasDerivAt hf_cd hf_pos hf_int
        (effY3 K γc n x z)).2.fun_neg.differentiableAt.hasDerivAt
    refine ((hq_d.comp n (effY3_hasDerivAt_fst K γc n x z)).fun_sub
      (odeNumA3_hasDerivAt_fst hg_cd n x z)).congr_deriv ?_
    ring
  refine ge_of_hasDerivAt_nonpos_Ioo hn
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t) fun t ht ↦ ?_
  have hyt : limUnder (𝓝[>] 0) p ≤ effY3 K γc t x z := by
    have : effY3 K γc n₁ x z ≤ effY3 K γc t x z := by
      simp only [effY3_apply]; nlinarith [ht.1.le]
    exact hy.trans this
  have hF_le := mul_le_mul_of_nonneg_left (hFOli.2 _ hyt) hγc.le
  rw [mul_div_cancel₀ _ hγc.ne'] at hF_le
  linarith

private lemma barrier_phiM_nonneg_of_ge_yMinus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {u : ℝ}
    (hu : sInf {y : ℝ | effCDF f y / f y + y - g y = 0} ≤ u) :
    0 ≤ effCDF f u / f u + u - g u := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  have hF_pos := (eff_pos_of_int hf_pos hf_cd.continuous hf_int).1
  have hw_s := odeUpperMinus_props hB
  have hv_s := odeLowerMinus_props hB
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0
    rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA
    linarith
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  have hg_diff := hg_cd.differentiable one_ne_zero
  rcases le_or_gt u z0 with huz | hzu
  · let φ : ℝ → ℝ := fun y ↦ effCDF f y / f y + y - g y
    have hd (y : ℝ) : HasDerivAt φ (1 + deriv (fun t ↦ effCDF f t / f t) y - deriv g y) y := by
      have h1 := ((eff_div_hasDerivAt hf_cd hf_pos hf_int y).1.fun_add (hasDerivAt_id y)).fun_sub
        (hg_diff y).hasDerivAt
      exact h1.congr_deriv (by ring)
    have hc : ContinuousOn φ (Icc yMinus u) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hu hc (fun y _ ↦ hd y) fun y hy ↦
      hδ.le.trans (hfM_bnd y (hy.2.le.trans huz)).1
    change φ yMinus ≤ φ u at hle
    linarith
  · have hd (y : ℝ) : HasDerivAt (fun t ↦ t - g t) (1 - deriv g y) y :=
      (hasDerivAt_id y).fun_sub (hg_diff y).hasDerivAt
    have hc : ContinuousOn (fun t ↦ t - g t) (Icc z0 u) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hzu.le hc (fun y _ ↦ hd y) fun y _ ↦
      hδ.le.trans (hg_bnd y).1
    have hdiv : 0 < effCDF f u / f u := div_pos (hF_pos u) (hf_pos u)
    change z0 - g z0 ≤ u - g u at hle
    linarith

private lemma barrier_phiP_nonpos_of_le_yPlus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {u : ℝ}
    (hu : u ≤ sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}) :
    -(effSurvival f u / f u) + u - g u ≤ 0 := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  have hFb_pos := (eff_pos_of_int hf_pos hf_cd.continuous hf_int).2
  have hw_s := odeUpperMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0
    rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA
    linarith
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  have hg_diff := hg_cd.differentiable one_ne_zero
  rcases le_or_gt z0 u with hzu | huz
  · let φ : ℝ → ℝ := fun y ↦ -(effSurvival f y / f y) + y - g y
    have hd (y : ℝ) :
        HasDerivAt φ (1 - deriv (fun t ↦ effSurvival f t / f t) y - deriv g y) y := by
      have hq := (eff_div_hasDerivAt hf_cd hf_pos hf_int y).2
      have h1 := (hq.fun_neg.fun_add (hasDerivAt_id y)).fun_sub (hg_diff y).hasDerivAt
      exact h1.congr_deriv (by ring)
    have hc : ContinuousOn φ (Icc u yPlus) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hu hc (fun y _ ↦ hd y) fun y hy ↦
      hδ.le.trans (hfP_bnd y (hzu.trans hy.1.le)).1
    change φ u ≤ φ yPlus at hle
    linarith
  · have hd (y : ℝ) : HasDerivAt (fun t ↦ t - g t) (1 - deriv g y) y :=
      (hasDerivAt_id y).fun_sub (hg_diff y).hasDerivAt
    have hc : ContinuousOn (fun t ↦ t - g t) (Icc u z0) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo huz.le hc (fun y _ ↦ hd y) fun y _ ↦
      hδ.le.trans (hg_bnd y).1
    have hdiv : 0 < effSurvival f u / f u := div_pos (hFb_pos u) (hf_pos u)
    change u - g u ≤ z0 - g z0 at hle
    linarith

/-- Nonnegativity of `odeDenMinus3 K γc γd f g n 0 z` for `n < 0` and `p_*(0-) ≤ z`
(`July26.tex:1176-1182`). -/
theorem odeDenMinus3_zero_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : n < 0) (hz : limUnder (𝓝[<] 0) p ≤ z) :
    0 ≤ odeDenMinus3 K γc γd f g n 0 z := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, hγd, _⟩
  obtain ⟨_, _, _, hyM_le, _⟩ := odeSol_limit_props hB hp
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hv_s := odeLowerMinus_props hB
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  by_cases hy : yMinus ≤ z + γc * n
  · have hid : odeDenMinus3 K γc γd f g n 0 z =
        (effCDF f (z + γc * n) / f (z + γc * n) + (z + γc * n) - g (z + γc * n)) -
          (γd + γc) * n := by
      simp only [odeDenMinus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]; ring
    rw [hid]
    have h1 := barrier_phiM_nonneg_of_ge_yMinus hB hy
    have h2 : (γd + γc) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn.le
    linarith
  · push Not at hy
    let n' := (yMinus - z) / γc
    have hnn' : n ≤ n' := (le_div_iff₀ hγc).mpr (by linarith)
    have hn'0 : n' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hyM_le.trans hz]) hγc.le
    have hy_eq : effY3 K γc n' 0 z = yMinus := by
      simp only [effY3_apply, mul_zero, add_zero, n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
    have hanti := odeDenMinus3_antitone_fst hB hFOli (x := 0) (z := z) hnn'
      (hy_eq.symm ▸ hyM_le)
    have hB' : odeDenMinus3 K γc γd f g n' 0 z = -(γd + γc) * n' := by
      simp only [odeDenMinus3_apply, odeNumA3_apply, hy_eq]
      have hz_eq : z = yMinus - γc * n' := by
        dsimp only [n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
      rw [hz_eq]; linarith [hyM_eq]
    rw [hB'] at hanti
    have hnn : 0 ≤ -(γd + γc) * n' :=
      by nlinarith [show 0 ≤ γd + γc by linarith]
    linarith

/-- Nonpositivity of `odeDenPlus3 K γc γd f g n 0 z` for `n > 0` and `z ≤ p_*(0+)`. -/
theorem odeDenPlus3_zero_nonpos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : 0 < n) (hz : z ≤ limUnder (𝓝[>] 0) p) :
    odeDenPlus3 K γc γd f g n 0 z ≤ 0 := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, hγd, _⟩
  obtain ⟨_, _, _, _, hpP_le, _⟩ := odeSol_limit_props hB hp
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hvP_s := odeUpperPlus_props hB
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  by_cases hy : z + γc * n ≤ yPlus
  · have hid : odeDenPlus3 K γc γd f g n 0 z =
        (-(effSurvival f (z + γc * n) / f (z + γc * n)) + (z + γc * n) - g (z + γc * n)) -
          (γd + γc) * n := by
      simp only [odeDenPlus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]; ring
    rw [hid]
    have h1 := barrier_phiP_nonpos_of_le_yPlus hB hy
    have h2 : 0 ≤ (γd + γc) * n := mul_nonneg (by linarith) hn.le
    linarith
  · push Not at hy
    let n' := (yPlus - z) / γc
    have hn'n : n' ≤ n := (div_le_iff₀ hγc).mpr (by linarith)
    have h0n' : 0 ≤ n' := div_nonneg (by linarith [hz.trans hpP_le]) hγc.le
    have hy_eq : effY3 K γc n' 0 z = yPlus := by
      simp only [effY3_apply, mul_zero, add_zero, n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
    have hanti := odeDenPlus3_antitone_fst hB hFOli (x := 0) (z := z) hn'n
      (hy_eq.symm ▸ hpP_le)
    have hB' : odeDenPlus3 K γc γd f g n' 0 z = -(γd + γc) * n' := by
      simp only [odeDenPlus3_apply, odeNumA3_apply, hy_eq]
      have hz_eq : z = yPlus - γc * n' := by
        dsimp only [n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
      rw [hz_eq]; linarith [hyP_eq]
    rw [hB'] at hanti
    have hnp : -(γd + γc) * n' ≤ 0 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ γd + γc) h0n']
    linarith

end PartialsAndMonotonicity

section DiagonalNonnegativity

private lemma etaMinus3_diag_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : n < 0) :
    HasDerivAt (fun t ↦ etaMinus3 K γc γd f g t t (p t))
      (γd * effCDF f (p n + (K : ℝ) * γc * n) +
        γc * f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) n := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, hM, _⟩
  obtain ⟨hBne, hp_eq⟩ := hM n hn
  have hpd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hn.ne)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
  have hy_d : HasDerivAt yFn (deriv p n + (K : ℝ) * γc) n :=
    (hpd.fun_add ((hasDerivAt_id' n).const_mul ((K : ℝ) * γc))).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ γd * t - p t) (γd - deriv p n) n :=
    (((hasDerivAt_id' n).const_mul γd).fun_sub hpd).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFd (yFn n)).comp n hy_d)).fun_add ((hHd (yFn n)).comp n hy_d)
  have hfun : (fun t ↦ etaMinus3 K γc γd f g t t (p t)) =
      fun t ↦ (γd * t - p t) * effCDF f (yFn t) + ∫ u in Set.Iic (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaMinus3_apply, effY3_diag, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hid : deriv p n * odeDenMinus K γc γd f g n (p n) =
      ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) := by
    rw [hp_eq, div_mul_cancel₀ _ hBne]
  rw [odeDenMinus_def] at hid
  dsimp only [Function.comp_apply, yFn]
  have hfnz : f (p n + (K : ℝ) * γc * n) ≠ 0 := (hf_pos _).ne'
  have hid' : deriv p n * (effCDF f (p n + (K : ℝ) * γc * n) -
      f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) =
      f (p n + (K : ℝ) * γc * n) * (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n)) := by
    have h1 := congr_arg (· * f (p n + (K : ℝ) * γc * n)) hid
    field_simp [hfnz] at h1
    linarith
  rw [odeNumA_apply] at hid' ⊢
  linear_combination -hid'

private lemma etaPlus3_diag_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun t ↦ etaPlus3 K γc γd f g t t (p t))
      (-(γd * effSurvival f (p n + (K : ℝ) * γc * n)) +
        γc * f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) n := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, _, hP⟩
  obtain ⟨hBne, hp_eq⟩ := hP n hn
  have hpd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hn.ne')).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
  have hy_d : HasDerivAt yFn (deriv p n + (K : ℝ) * γc) n :=
    (hpd.fun_add ((hasDerivAt_id' n).const_mul ((K : ℝ) * γc))).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ p t - γd * t) (deriv p n - γd) n :=
    (hpd.fun_sub ((hasDerivAt_id' n).const_mul γd)).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFbd (yFn n)).comp n hy_d)).fun_sub ((hHbd (yFn n)).comp n hy_d)
  have hfun : (fun t ↦ etaPlus3 K γc γd f g t t (p t)) =
      fun t ↦ (p t - γd * t) * effSurvival f (yFn t) - ∫ u in Set.Ioi (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaPlus3_apply, effY3_diag, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hid : deriv p n * odeDenPlus K γc γd f g n (p n) =
      ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) := by
    rw [hp_eq, div_mul_cancel₀ _ hBne]
  rw [odeDenPlus_def] at hid
  dsimp only [Function.comp_apply, yFn]
  have hfnz : f (p n + (K : ℝ) * γc * n) ≠ 0 := (hf_pos _).ne'
  have hid' : deriv p n * (-(effSurvival f (p n + (K : ℝ) * γc * n)) -
      f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) =
      f (p n + (K : ℝ) * γc * n) * (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n)) := by
    have h1 := congr_arg (· * f (p n + (K : ℝ) * γc * n)) hid
    field_simp [hfnz] at h1
    linarith
  rw [odeNumA_apply] at hid' ⊢
  linear_combination -hid'

/-- Diagonal nonnegativity on `(-∞, 0)`: `0 ≤ η_-(n, n, p_*(n))` for all `n < 0`
(valid for all `γd ≥ 0` and finite or infinite `ℓ_*`). -/
theorem etaMinus3_diag_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    {n : ℝ} (hn : n < 0) :
    0 ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _⟩
  obtain ⟨hf1_int, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hlim_diag : Tendsto (fun t ↦ etaMinus3 K γc γd f g t t (p t)) atBot (𝓝 0) := by
    have hw_s := odeUpperMinus_props hB
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    have hz0_eq : z0 - g z0 = 0 := by
      have hA := hw_s.2.2.2.1 0
      rw [hw_s.2.1, odeNumA_apply] at hA
      simp only [mul_zero, zero_sub, add_zero] at hA
      linarith
    have henc := (odeSol_barrier_enclosure hB hp).1
    let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
    let c : ℝ := γd + (K : ℝ) * γc
    have hc_pos : 0 < c := by positivity
    have hy_bnd : ∀ t < 0, c * (-t) ≤ Cg * (z0 - yFn t) := fun t ht ↦ by
      let yw := odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
      have hyw_le : yw ≤ z0 := hw_s.2.2.2.2.1 t ht.le
      have hyw_eq : yw - g yw = c * t := by
        have hA := hw_s.2.2.2.1 t; rw [odeNumA_apply] at hA; dsimp only [yw, c]; linarith
      have hg_diff := hg_cd.differentiable one_ne_zero
      have hmvt : (z0 - g z0) - (yw - g yw) ≤ Cg * (z0 - yw) := by
        have hd (y : ℝ) : HasDerivAt (fun u ↦ Cg * u - (u - g u)) (Cg - (1 - deriv g y)) y :=
          (((hasDerivAt_id' y).const_mul Cg).fun_sub
            ((hasDerivAt_id' y).fun_sub (hg_diff y).hasDerivAt)).congr_deriv (by ring)
        have hc : ContinuousOn (fun u ↦ Cg * u - (u - g u)) (Icc yw z0) :=
          ((continuous_const.mul continuous_id).sub
            (continuous_id.sub hg_cd.continuous)).continuousOn
        have h1 := le_of_hasDerivAt_nonneg_Ioo hyw_le hc (fun u _ ↦ hd u)
          fun u _ ↦ sub_nonneg.mpr (hg_bnd u).2
        change Cg * yw - (yw - g yw) ≤ Cg * z0 - (z0 - g z0) at h1
        linarith
      have hy_lt : yFn t < yw := by dsimp only [yFn, yw]; linarith [(henc t ht).1, (henc t ht).2]
      rw [hz0_eq, hyw_eq] at hmvt
      nlinarith
    have hy_bot : Tendsto yFn atBot atBot := by
      refine tendsto_atBot_mono' atBot ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦ by
        have := hy_bnd t ht
        have : yFn t ≤ z0 + (c / Cg) * t := by
          have := (div_le_iff₀ hCg).mpr (by linarith : c * (-t) ≤ (z0 - yFn t) * Cg)
          linarith [show (c * -t) / Cg = -(c / Cg * t) by ring]
        exact this) ?_
      exact tendsto_const_add_atBot z0 (tendsto_id.const_mul_atBot (div_pos hc_pos hCg))
    have hF_lim : Tendsto (fun t ↦ effCDF f (yFn t)) atBot (𝓝 0) :=
      ((tendsto_setIntegral_Iic_atBot hf_int).comp hy_bot).congr fun t ↦ (effCDF_def f _).symm
    have hyF_lim : Tendsto (fun t ↦ |yFn t| * effCDF f (yFn t)) atBot (𝓝 0) :=
      (tendsto_abs_mul_effCDF_atBot hf_pos hf_int hf1_int).comp hy_bot
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Iic (yFn t), g u * f u) atBot (𝓝 0) :=
      (tendsto_setIntegral_Iic_atBot hgf_int).comp hy_bot
    have h1_lim : Tendsto (fun t ↦ (γd * t - p t) * effCDF f (yFn t)) atBot (𝓝 0) := by
      have hsum : Tendsto (fun t ↦ Cg * |z0| * effCDF f (yFn t) +
          (Cg + 1) * (|yFn t| * effCDF f (yFn t))) atBot (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (hF_lim.const_mul (Cg * |z0|)).add (hyF_lim.const_mul (Cg + 1))
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_pos _).le]
      have hbd1 := hy_bnd t ht
      have ht_abs : c * |t| ≤ Cg * (|z0| + |yFn t|) := by
        rw [abs_of_neg ht]
        nlinarith [le_abs_self z0, neg_le_abs (yFn t)]
      have hcoef : |γd * t - p t| ≤ Cg * |z0| + (Cg + 1) * |yFn t| := by
        have heq : γd * t - p t = c * t - yFn t := by dsimp [c, yFn]; ring
        rw [heq]
        calc |c * t - yFn t| ≤ |c * t| + |yFn t| := abs_sub _ _
          _ = c * |t| + |yFn t| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ Cg * (|z0| + |yFn t|) + |yFn t| := add_le_add ht_abs le_rfl
          _ = Cg * |z0| + (Cg + 1) * |yFn t| := by ring
      calc |γd * t - p t| * effCDF f (yFn t)
          ≤ (Cg * |z0| + (Cg + 1) * |yFn t|) * effCDF f (yFn t) :=
            mul_le_mul_of_nonneg_right hcoef (hF_pos _).le
        _ = Cg * |z0| * effCDF f (yFn t) + (Cg + 1) * (|yFn t| * effCDF f (yFn t)) := by ring
    simpa only [etaMinus3_apply, effY3_diag, add_zero] using h1_lim.add hH_lim
  refine le_of_tendsto hlim_diag ((eventually_le_atBot n).mono fun m hm ↦ ?_)
  have hd : ∀ t ∈ Icc m n, HasDerivAt (fun x ↦ etaMinus3 K γc γd f g x x (p x))
      (γd * effCDF f (p t + (K : ℝ) * γc * t) +
        γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t)) t :=
    fun t ht ↦ etaMinus3_diag_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp
      (ht.2.trans_lt hn)
  exact le_of_hasDerivAt_nonneg_Ioo hm
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht)) fun t ht ↦ add_nonneg
      (mul_nonneg hγd (hF_pos _).le) (mul_nonneg (mul_nonneg hγc.le (hf_pos _).le)
        (hap t (ht.2.trans hn)).2.1)

/-- Diagonal nonnegativity on `(0, ∞)`: `0 ≤ η_+(n, n, p_*(n))` for all `n > 0`
(valid for all `γd ≥ 0` and finite or infinite `r_*`). -/
theorem etaPlus3_diag_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    {n : ℝ} (hn : 0 < n) :
    0 ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _⟩
  obtain ⟨hf1_int, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).2.1
  have hlim_diag : Tendsto (fun t ↦ etaPlus3 K γc γd f g t t (p t)) atTop (𝓝 0) := by
    have hw_s := odeUpperMinus_props hB
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    have hz0_eq : z0 - g z0 = 0 := by
      have hA := hw_s.2.2.2.1 0
      rw [hw_s.2.1, odeNumA_apply] at hA
      simp only [mul_zero, zero_sub, add_zero] at hA
      linarith
    have henc := (odeSol_barrier_enclosure hB hp).2.1
    let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
    let c : ℝ := γd + (K : ℝ) * γc
    have hc_pos : 0 < c := by positivity
    have hy_bnd : ∀ t > 0, c * t ≤ Cg * (yFn t - z0) := fun t ht ↦ by
      let yw := odeLowerPlus K γc γd g t + (K : ℝ) * γc * t
      have hyw_ge : z0 ≤ yw := by
        have := hw_s.2.2.2.2.2.1 t ht.le
        rw [← hw_s.1] at this
        exact this
      have hyw_eq : yw - g yw = c * t := by
        have hA := hw_s.2.2.2.1 t; rw [← hw_s.1, odeNumA_apply] at hA; dsimp only [yw, c]; linarith
      have hg_diff := hg_cd.differentiable one_ne_zero
      have hmvt : (yw - g yw) - (z0 - g z0) ≤ Cg * (yw - z0) := by
        have hd (y : ℝ) : HasDerivAt (fun u ↦ Cg * u - (u - g u)) (Cg - (1 - deriv g y)) y :=
          (((hasDerivAt_id' y).const_mul Cg).fun_sub
            ((hasDerivAt_id' y).fun_sub (hg_diff y).hasDerivAt)).congr_deriv (by ring)
        have hc : ContinuousOn (fun u ↦ Cg * u - (u - g u)) (Icc z0 yw) :=
          ((continuous_const.mul continuous_id).sub
            (continuous_id.sub hg_cd.continuous)).continuousOn
        have h1 := le_of_hasDerivAt_nonneg_Ioo hyw_ge hc (fun u _ ↦ hd u)
          fun u _ ↦ sub_nonneg.mpr (hg_bnd u).2
        change Cg * z0 - (z0 - g z0) ≤ Cg * yw - (yw - g yw) at h1
        linarith
      have hy_gt : yw < yFn t := by dsimp only [yFn, yw]; linarith [(henc t ht).1]
      rw [hz0_eq, hyw_eq] at hmvt
      nlinarith
    have hy_top : Tendsto yFn atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have := hy_bnd t ht
        have : z0 + (c / Cg) * t ≤ yFn t := by
          have := (div_le_iff₀ hCg).mpr (by linarith : c * t ≤ (yFn t - z0) * Cg)
          linarith [show (c * t) / Cg = (c / Cg) * t by ring]
        exact this) ?_
      exact tendsto_const_add_atTop z0 (tendsto_id.const_mul_atTop (div_pos hc_pos hCg))
    have hFb_lim : Tendsto (fun t ↦ effSurvival f (yFn t)) atTop (𝓝 0) :=
      ((tendsto_setIntegral_Ioi_atTop hf_int).comp hy_top).congr fun t ↦ (effSurvival_def f _).symm
    have hyFb_lim : Tendsto (fun t ↦ |yFn t| * effSurvival f (yFn t)) atTop (𝓝 0) :=
      (tendsto_abs_mul_effSurvival_atTop hf_pos hf_int hf1_int).comp hy_top
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Ioi (yFn t), g u * f u) atTop (𝓝 0) :=
      (tendsto_setIntegral_Ioi_atTop hgf_int).comp hy_top
    have h1_lim : Tendsto (fun t ↦ (p t - γd * t) * effSurvival f (yFn t)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun t ↦ Cg * |z0| * effSurvival f (yFn t) +
          (Cg + 1) * (|yFn t| * effSurvival f (yFn t))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (hFb_lim.const_mul (Cg * |z0|)).add (hyFb_lim.const_mul (Cg + 1))
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFb_pos _).le]
      have ht_abs : c * |t| ≤ Cg * (|z0| + |yFn t|) := by
        rw [abs_of_pos ht]
        nlinarith [hy_bnd t ht, neg_le_abs z0, le_abs_self (yFn t)]
      have hcoef : |p t - γd * t| ≤ Cg * |z0| + (Cg + 1) * |yFn t| := by
        have heq : p t - γd * t = yFn t - c * t := by dsimp [c, yFn]; ring
        rw [heq]
        calc |yFn t - c * t| ≤ |yFn t| + |c * t| := abs_sub _ _
          _ = c * |t| + |yFn t| := by rw [abs_mul, abs_of_pos hc_pos, add_comm]
          _ ≤ Cg * (|z0| + |yFn t|) + |yFn t| := add_le_add ht_abs le_rfl
          _ = Cg * |z0| + (Cg + 1) * |yFn t| := by ring
      calc |p t - γd * t| * effSurvival f (yFn t)
          ≤ (Cg * |z0| + (Cg + 1) * |yFn t|) * effSurvival f (yFn t) :=
            mul_le_mul_of_nonneg_right hcoef (hFb_pos _).le
        _ = Cg * |z0| * effSurvival f (yFn t) + (Cg + 1) * (|yFn t| * effSurvival f (yFn t)) := by
            ring
    simpa only [etaPlus3_apply, effY3_diag, sub_zero] using h1_lim.sub hH_lim
  refine le_of_tendsto hlim_diag ((eventually_ge_atTop n).mono fun m hm ↦ ?_)
  have hd : ∀ t ∈ Icc n m, HasDerivAt (fun x ↦ etaPlus3 K γc γd f g x x (p x))
      (-(γd * effSurvival f (p t + (K : ℝ) * γc * t)) +
        γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t)) t :=
    fun t ht ↦ etaPlus3_diag_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp
      (hn.trans_le ht.1)
  exact ge_of_hasDerivAt_nonpos_Ioo hm
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht)) fun t ht ↦ by
      have hA := (hap t (hn.trans ht.1)).2.1
      have h1 : -(γd * effSurvival f (p t + (K : ℝ) * γc * t)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg hγd (hFb_pos _).le)
      have h2 : γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγc.le (hf_pos _).le) hA
      linarith

end DiagonalNonnegativity

section PointwiseOptimality

private lemma etaMinus3_xi_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (n : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (fun t ↦ etaMinus3 K γc γd f g n t (p t))
      (f (effY3 K γc n ξ (p ξ)) * (((K : ℝ) - 1) * γc * odeNumA3 K γc γd g n ξ (p ξ) -
        deriv p ξ * odeDenMinus3 K γc γd f g n ξ (p ξ))) ξ := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hpd : HasDerivAt p (deriv p ξ) ξ :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξ)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ effY3 K γc n t (p t)
  have hy_d : HasDerivAt yFn (deriv p ξ + γc * ((K : ℝ) - 1)) ξ := by
    have h1 := (hpd.add_const (γc * n)).fun_add
      ((hasDerivAt_id' ξ).const_mul (γc * ((K : ℝ) - 1)))
    exact ((show yFn = fun t ↦ p t + γc * n + γc * ((K : ℝ) - 1) * t from
      funext fun _ ↦ by simp only [yFn, effY3_apply]).symm ▸ h1).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ γd * n - p t) (-deriv p ξ) ξ :=
    ((hasDerivAt_const ξ (γd * n)).fun_sub hpd).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFd (yFn ξ)).comp ξ hy_d)).fun_add ((hHd (yFn ξ)).comp ξ hy_d)
  have hfun : (fun t ↦ etaMinus3 K γc γd f g n t (p t)) =
      fun t ↦ (γd * n - p t) * effCDF f (yFn t) + ∫ u in Set.Iic (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaMinus3_apply, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (effY3 K γc n ξ (p ξ)) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply, yFn]
  simp only [odeDenMinus3_apply, odeNumA3_apply]
  field_simp [hfnz]; ring

private lemma etaPlus3_xi_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (n : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (fun t ↦ etaPlus3 K γc γd f g n t (p t))
      (f (effY3 K γc n ξ (p ξ)) * (((K : ℝ) - 1) * γc * odeNumA3 K γc γd g n ξ (p ξ) -
        deriv p ξ * odeDenPlus3 K γc γd f g n ξ (p ξ))) ξ := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hpd : HasDerivAt p (deriv p ξ) ξ :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξ)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ effY3 K γc n t (p t)
  have hy_d : HasDerivAt yFn (deriv p ξ + γc * ((K : ℝ) - 1)) ξ := by
    have h1 := (hpd.add_const (γc * n)).fun_add
      ((hasDerivAt_id' ξ).const_mul (γc * ((K : ℝ) - 1)))
    exact ((show yFn = fun t ↦ p t + γc * n + γc * ((K : ℝ) - 1) * t from
      funext fun _ ↦ by simp only [yFn, effY3_apply]).symm ▸ h1).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ p t - γd * n) (deriv p ξ) ξ :=
    hpd.sub_const (γd * n)
  have h1 := (hc_d.fun_mul ((hFbd (yFn ξ)).comp ξ hy_d)).fun_sub ((hHbd (yFn ξ)).comp ξ hy_d)
  have hfun : (fun t ↦ etaPlus3 K γc γd f g n t (p t)) =
      fun t ↦ (p t - γd * n) * effSurvival f (yFn t) - ∫ u in Set.Ioi (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaPlus3_apply, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (effY3 K γc n ξ (p ξ)) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply, yFn]
  simp only [odeDenPlus3_apply, odeNumA3_apply]
  field_simp [hfnz]; ring

private lemma cont_eff_and_gf_int {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Continuous (effCDF f) ∧ Continuous (effSurvival f) ∧
      Continuous (fun y ↦ ∫ u in Set.Iic y, g u * f u) ∧
      Continuous (fun y ↦ ∫ u in Set.Ioi y, g u * f u) := by
  obtain ⟨_, _, hFd, hFbd, hHd, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  exact ⟨continuous_iff_continuousAt.mpr fun y ↦ (hFd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hFbd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hHd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hHbd y).continuousAt⟩

private lemma etaMinus3_zero_z_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (n u : ℝ) :
    HasDerivAt (fun z ↦ etaMinus3 K γc γd f g n 0 z)
      (-(f (u + γc * n) * odeDenMinus3 K γc γd f g n 0 u)) u := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hy : HasDerivAt (fun z ↦ z + γc * n) 1 u := (hasDerivAt_id' u).add_const (γc * n)
  have hc : HasDerivAt (fun z ↦ γd * n - z) (-1) u :=
    ((hasDerivAt_const u (γd * n)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have h1 := (hc.fun_mul ((hFd (u + γc * n)).comp u hy)).fun_add ((hHd (u + γc * n)).comp u hy)
  have hfun : (fun z ↦ etaMinus3 K γc γd f g n 0 z) =
      fun z ↦ (γd * n - z) * effCDF f (z + γc * n) + ∫ s in Set.Iic (z + γc * n), g s * f s :=
    funext fun z ↦ by simp only [etaMinus3_apply, effY3_apply, mul_zero, add_zero]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (u + γc * n) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply]
  simp only [odeDenMinus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]
  field_simp [hfnz]; ring

private lemma etaPlus3_zero_z_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (n u : ℝ) :
    HasDerivAt (fun z ↦ etaPlus3 K γc γd f g n 0 z)
      (-(f (u + γc * n) * odeDenPlus3 K γc γd f g n 0 u)) u := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hy : HasDerivAt (fun z ↦ z + γc * n) 1 u := (hasDerivAt_id' u).add_const (γc * n)
  have hc : HasDerivAt (fun z ↦ z - γd * n) 1 u := (hasDerivAt_id' u).sub_const (γd * n)
  have h1 := (hc.fun_mul ((hFbd (u + γc * n)).comp u hy)).fun_sub ((hHbd (u + γc * n)).comp u hy)
  have hfun : (fun z ↦ etaPlus3 K γc γd f g n 0 z) =
      fun z ↦ (z - γd * n) * effSurvival f (z + γc * n) -
        ∫ s in Set.Ioi (z + γc * n), g s * f s :=
    funext fun z ↦ by simp only [etaPlus3_apply, effY3_apply, mul_zero, add_zero]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (u + γc * n) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply]
  simp only [odeDenPlus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]
  field_simp [hfnz]; ring

/-- Pointwise optimality for `η_-` on the left half-line (`n < 0`, `ξ < 0`). -/
theorem etaMinus3_le_diag_of_neg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : n < 0) (hξ : ξ < 0) :
    etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, _, _, _, _, hp_lt, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hm := (isOligopolyODESol_iff.mp hp).2.2.1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : t < 0) :=
    etaMinus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne
  rcases le_or_gt ξ n with hξn | hnξ
  · refine le_of_hasDerivAt_nonneg_Ioo hξn
      (fun t ht ↦ (hd t (ht.2.trans_lt hn)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hn)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hn
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.2.le
    have hy_le : effY3 K γc n t (p t) ≤ limUnder (𝓝[<] 0) p := by
      simp only [effY3_apply]
      nlinarith [hp_lt t ht0, mul_neg_of_pos_of_neg hγc hn,
        mul_nonpos_of_nonneg_of_nonpos hK1 ht0.le]
    have hB_le : odeDenMinus3 K γc γd f g n t (p t) ≤ odeDenMinus K γc γd f g t (p t) := by
      simpa only [odeDenMinus3_diag] using odeDenMinus3_antitone_fst hB hFOli ht.2.le hy_le
    have hp_eq : deriv p t * odeDenMinus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hm t ht0).2, div_mul_cancel₀ _ (hm t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonneg (hf_pos _).le (by linarith)
  · refine ge_of_hasDerivAt_nonpos_Ioo hnξ.le
      (fun t ht ↦ (hd t (ht.2.trans_lt hξ)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hξ)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hξ
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.1.le
    have hy_le : effY3 K γc t t (p t) ≤ limUnder (𝓝[<] 0) p := by
      simp only [effY3_diag]
      nlinarith [hp_lt t ht0, mul_neg_of_pos_of_neg hγc ht0,
        show (0 : ℝ) < (K : ℝ) * γc by positivity]
    have hB_le : odeDenMinus K γc γd f g t (p t) ≤ odeDenMinus3 K γc γd f g n t (p t) := by
      simpa only [odeDenMinus3_diag] using odeDenMinus3_antitone_fst hB hFOli ht.1.le hy_le
    have hp_eq : deriv p t * odeDenMinus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hm t ht0).2, div_mul_cancel₀ _ (hm t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (by linarith)

/-- Pointwise optimality for `η_-` at `x = 0` (`n < 0`, `p_*(0-) ≤ z`). -/
theorem etaMinus3_zero_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : n < 0) (hz : limUnder (𝓝[<] 0) p ≤ z) :
    etaMinus3 K γc γd f g n 0 z ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨h0M, _⟩ := odeSol_limit_props hB hp
  obtain ⟨hFc, _, hHc, _⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hz_le : etaMinus3 K γc γd f g n 0 z ≤ etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) := by
    refine ge_of_hasDerivAt_nonpos_Ioo hz
      (fun u _ ↦ (etaMinus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n
        u).continuousAt.continuousWithinAt)
      (fun u _ ↦ etaMinus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n u)
      fun u hu ↦ neg_nonpos.mpr (mul_nonneg (hf_pos _).le
        (odeDenMinus3_zero_nonneg hB hp hFOli hn hu.1.le))
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) (𝓝[<] 0)
      (𝓝 (etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[<] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[<] 0) p))) := by
      simp only [effY3_apply]
      exact (h0M.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaMinus3_apply]
    exact ((tendsto_const_nhds.sub h0M).mul (hFc.continuousAt.tendsto.comp hy)).add
      (hHc.continuousAt.tendsto.comp hy)
  have h0_le : etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) ≤
      etaMinus3 K γc γd f g n n (p n) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
      etaMinus3_le_diag_of_neg hB hG hf2_int hp hFOli hn ht)
  exact hz_le.trans h0_le

/-- Pointwise optimality for `η_-` on the opposite half-line (`n < 0 < ξ`). -/
theorem etaMinus3_le_diag_of_pos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : n < 0) (hξ : 0 < ξ) :
    etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, h0P, h0le, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hFc, _, hHc, _⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).2.1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : 0 < t) :=
    etaMinus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne'
  have hanti : ∀ s ∈ Ioo 0 ξ,
      etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n s (p s) := fun s hs ↦ by
    refine ge_of_hasDerivAt_nonpos_Ioo hs.2.le
      (fun t ht ↦ (hd t (hs.1.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hs.1.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hs.1.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA_le : odeNumA3 K γc γd g n t (p t) ≤ 0 := by
      have h1 : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
        simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) (hn.trans ht0).le
      exact h1.trans (hap t ht0).2.1
    have hB_pos : 0 < odeDenMinus3 K γc γd f g n t (p t) := by
      rw [odeDenMinus3_apply]
      have hdiv : 0 < effCDF f (effY3 K γc n t (p t)) / f (effY3 K γc n t (p t)) :=
        div_pos (hF_pos _) (hf_pos _)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hK1 hA_le).trans (mul_nonneg hp_d.le hB_pos.le)))
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) (𝓝[>] 0)
      (𝓝 (etaMinus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[>] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[>] 0) p))) := by
      simp only [effY3_apply]
      exact (h0P.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaMinus3_apply]
    exact ((tendsto_const_nhds.sub h0P).mul (hFc.continuousAt.tendsto.comp hy)).add
      (hHc.continuousAt.tendsto.comp hy)
  have hle_0P : etaMinus3 K γc γd f g n ξ (p ξ) ≤
      etaMinus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hξ) fun s hs ↦ hanti s hs)
  exact hle_0P.trans (etaMinus3_zero_le_diag hB hG hf2_int hp hFOli hn h0le)

/-- Truncation bound for `η_-` when `deriv P₁ n ≥ r_*` (`r_* < ⊤`, `n < 0`). -/
theorem etaMinus3_rlim_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n : ℝ} (hn : n < 0)
    (hr : sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) < ⊤) :
    (γd * n - (sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0)).toReal) * (∫ u, f u) +
        ∫ u, g u * f u ≤
      etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, _, _, _, _, _, hp_gt⟩ := odeSol_limit_props hB hp
  let rStar := sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0)
  have hr_ne_bot : rStar ≠ ⊥ :=
    ((EReal.bot_lt_coe (p 1)).trans_le
      (le_sSup (s := (fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) ⟨1, zero_lt_one, rfl⟩)).ne'
  have hr_coe : ((rStar.toReal : ℝ) : EReal) = rStar := EReal.coe_toReal hr.ne hr_ne_bot
  have hsm := (isOligopolyODESol_iff.mp hp).1
  have hp_lim : Tendsto p atTop (𝓝 rStar.toReal) := by
    rw [← EReal.tendsto_coe, hr_coe]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [lt_sSup_iff] at ha; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, at₀⟩ := ha
      exact (eventually_ge_atTop t₀).mono fun t ht ↦ at₀.trans_le
        (EReal.coe_le_coe_iff.mpr (hsm.monotoneOn ht₀.ne' (ht₀.trans_le ht).ne' ht))
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
        (le_sSup (s := (fun u : ℝ ↦ (p u : EReal)) '' Set.Ioi 0) ⟨t, ht, rfl⟩).trans_lt hb
  have hK1 : 0 < γc * ((K : ℝ) - 1) := by
    have : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    nlinarith
  have hy_top : Tendsto (fun t ↦ effY3 K γc n t (p t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      (tendsto_const_add_atTop (limUnder (𝓝[>] 0) p + γc * n)
        (tendsto_id.const_mul_atTop hK1))
    simp only [effY3_apply]
    dsimp only [Function.comp_apply, id_eq]
    linarith [hp_gt t ht]
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) atTop
      (𝓝 ((γd * n - rStar.toReal) * (∫ u, f u) + ∫ u, g u * f u)) := by
    simp only [etaMinus3_apply]
    have hF_lim : Tendsto (fun t ↦ effCDF f (effY3 K γc n t (p t))) atTop (𝓝 (∫ u, f u)) :=
      ((tendsto_setIntegral_Iic_atTop hf_int).comp hy_top).congr fun t ↦ (effCDF_def f _).symm
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Iic (effY3 K γc n t (p t)), g u * f u) atTop
        (𝓝 (∫ u, g u * f u)) := (tendsto_setIntegral_Iic_atTop hgf_int).comp hy_top
    exact ((tendsto_const_nhds.sub hp_lim).mul hF_lim).add hH_lim
  exact le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    etaMinus3_le_diag_of_pos hB hG hf2_int hp hFOli hn ht)

/-- Pointwise optimality for `η_+` on the right half-line (`0 < n`, `0 < ξ`). -/
theorem etaPlus3_le_diag_of_pos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : 0 < n) (hξ : 0 < ξ) :
    etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, _, _, _, _, _, hp_gt⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  have hP := (isOligopolyODESol_iff.mp hp).2.2.2
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : 0 < t) :=
    etaPlus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne'
  rcases le_or_gt ξ n with hξn | hnξ
  · refine le_of_hasDerivAt_nonneg_Ioo hξn
      (fun t ht ↦ (hd t (hξ.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hξ.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hξ.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.2.le
    have hy_ge : limUnder (𝓝[>] 0) p ≤ effY3 K γc t t (p t) := by
      simp only [effY3_diag]
      nlinarith [hp_gt t ht0, show (0 : ℝ) < (K : ℝ) * γc by positivity]
    have hB_le : odeDenPlus3 K γc γd f g n t (p t) ≤ odeDenPlus K γc γd f g t (p t) := by
      simpa only [odeDenPlus3_diag] using odeDenPlus3_antitone_fst hB hFOli ht.2.le hy_ge
    have hp_eq : deriv p t * odeDenPlus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hP t ht0).2, div_mul_cancel₀ _ (hP t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonneg (hf_pos _).le (by linarith)
  · refine ge_of_hasDerivAt_nonpos_Ioo hnξ.le
      (fun t ht ↦ (hd t (hn.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hn.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hn.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.1.le
    have hy_ge : limUnder (𝓝[>] 0) p ≤ effY3 K γc n t (p t) := by
      simp only [effY3_apply]
      nlinarith [hp_gt t ht0, mul_pos hγc hn, mul_nonneg hK1 ht0.le]
    have hB_le : odeDenPlus K γc γd f g t (p t) ≤ odeDenPlus3 K γc γd f g n t (p t) := by
      simpa only [odeDenPlus3_diag] using odeDenPlus3_antitone_fst hB hFOli ht.1.le hy_ge
    have hp_eq : deriv p t * odeDenPlus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hP t ht0).2, div_mul_cancel₀ _ (hP t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (by linarith)

/-- Pointwise optimality for `η_+` at `x = 0` (`0 < n`, `z ≤ p_*(0+)`). -/
theorem etaPlus3_zero_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : 0 < n) (hz : z ≤ limUnder (𝓝[>] 0) p) :
    etaPlus3 K γc γd f g n 0 z ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, h0P, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, hFbc, _, hHbc⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hz_le : etaPlus3 K γc γd f g n 0 z ≤ etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) := by
    refine le_of_hasDerivAt_nonneg_Ioo hz
      (fun u _ ↦ (etaPlus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n
        u).continuousAt.continuousWithinAt)
      (fun u _ ↦ etaPlus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n u)
      fun u hu ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le
        (odeDenPlus3_zero_nonpos hB hp hFOli hn hu.2.le))
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) (𝓝[>] 0)
      (𝓝 (etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[>] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[>] 0) p))) := by
      simp only [effY3_apply]
      exact (h0P.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaPlus3_apply]
    exact ((h0P.sub tendsto_const_nhds).mul (hFbc.continuousAt.tendsto.comp hy)).sub
      (hHbc.continuousAt.tendsto.comp hy)
  have h0_le : etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) ≤
      etaPlus3 K γc γd f g n n (p n) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
      etaPlus3_le_diag_of_pos hB hG hf2_int hp hFOli hn ht)
  exact hz_le.trans h0_le

/-- Pointwise optimality for `η_+` on the opposite half-line (`ξ < 0 < n`). -/
theorem etaPlus3_le_diag_of_neg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : 0 < n) (hξ : ξ < 0) :
    etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨h0M, _, h0le, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, hFbc, _, hHbc⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : t < 0) :=
    etaPlus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne
  have hmono : ∀ s ∈ Ioo ξ 0,
      etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n s (p s) := fun s hs ↦ by
    refine le_of_hasDerivAt_nonneg_Ioo hs.1.le
      (fun t ht ↦ (hd t (ht.2.trans_lt hs.2)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hs.2)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hs.2
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA_ge : 0 ≤ odeNumA3 K γc γd g n t (p t) := by
      have h1 : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
        simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) (ht0.trans hn).le
      exact (hap t ht0).2.1.trans h1
    have hB_neg : odeDenPlus3 K γc γd f g n t (p t) < 0 := by
      rw [odeDenPlus3_apply]
      have hdiv : 0 < effSurvival f (effY3 K γc n t (p t)) / f (effY3 K γc n t (p t)) :=
        div_pos (hFb_pos _) (hf_pos _)
      linarith
    exact mul_nonneg (hf_pos _).le (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hp_d.le hB_neg.le).trans (mul_nonneg hK1 hA_ge)))
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) (𝓝[<] 0)
      (𝓝 (etaPlus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[<] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[<] 0) p))) := by
      simp only [effY3_apply]
      exact (h0M.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaPlus3_apply]
    exact ((h0M.sub tendsto_const_nhds).mul (hFbc.continuousAt.tendsto.comp hy)).sub
      (hHbc.continuousAt.tendsto.comp hy)
  have hle_0M : etaPlus3 K γc γd f g n ξ (p ξ) ≤
      etaPlus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hξ) fun s hs ↦ hmono s hs)
  exact hle_0M.trans (etaPlus3_zero_le_diag hB hG hf2_int hp hFOli hn h0le)

/-- Truncation bound for `η_+` when `deriv P₁ n ≤ ℓ_*` (`⊥ < ℓ_*`, `n > 0`). -/
theorem etaPlus3_llim_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n : ℝ} (hn : 0 < n)
    (hl : ⊥ < sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)) :
    ((sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)).toReal - γd * n) * (∫ u, f u) -
        ∫ u, g u * f u ≤
      etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, _, _, _, _, hp_lt, _⟩ := odeSol_limit_props hB hp
  let lStar := sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)
  have hl_ne_top : lStar ≠ ⊤ :=
    ((sInf_le ⟨-1, by norm_num, rfl⟩ : lStar ≤ (p (-1) : EReal)).trans_lt
      (EReal.coe_lt_top _)).ne
  have hl_coe : ((lStar.toReal : ℝ) : EReal) = lStar := EReal.coe_toReal hl_ne_top hl.ne'
  have hsm := (isOligopolyODESol_iff.mp hp).1
  have hp_lim : Tendsto p atBot (𝓝 lStar.toReal) := by
    rw [← EReal.tendsto_coe, hl_coe]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦
        ha.trans_le (sInf_le ⟨t, ht, rfl⟩)
    · rw [gt_iff_lt, sInf_lt_iff] at hb; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, bt₀⟩ := hb
      exact (eventually_le_atBot t₀).mono fun t ht ↦
        (EReal.coe_le_coe_iff.mpr (hsm.monotoneOn (ht.trans_lt ht₀).ne ht₀.ne ht)).trans_lt bt₀
  have hK1 : 0 < γc * ((K : ℝ) - 1) := by
    have : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    nlinarith
  have hy_bot : Tendsto (fun t ↦ effY3 K γc n t (p t)) atBot atBot := by
    refine tendsto_atBot_mono' atBot ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦ ?_)
      (tendsto_const_add_atBot (limUnder (𝓝[<] 0) p + γc * n)
        (tendsto_id.const_mul_atBot hK1))
    simp only [effY3_apply]
    dsimp only [Function.comp_apply, id_eq]
    linarith [hp_lt t ht]
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) atBot
      (𝓝 ((lStar.toReal - γd * n) * (∫ u, f u) - ∫ u, g u * f u)) := by
    simp only [etaPlus3_apply]
    have hFb_lim : Tendsto (fun t ↦ effSurvival f (effY3 K γc n t (p t))) atBot (𝓝 (∫ u, f u)) :=
      ((tendsto_setIntegral_Ioi_atBot hf_int).comp hy_bot).congr fun t ↦ (effSurvival_def f _).symm
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Ioi (effY3 K γc n t (p t)), g u * f u) atBot
        (𝓝 (∫ u, g u * f u)) := (tendsto_setIntegral_Ioi_atBot hgf_int).comp hy_bot
    exact ((hp_lim.sub tendsto_const_nhds).mul hFb_lim).sub hH_lim
  exact le_of_tendsto hlim ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦
    etaPlus3_le_diag_of_neg hB hG hf2_int hp hFOli hn ht)

end PointwiseOptimality

end Papers.arxiv_2107_12094


