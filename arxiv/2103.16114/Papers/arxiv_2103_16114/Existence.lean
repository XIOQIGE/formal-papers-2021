module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wangjin Yao, Liping Dong, and Jing Zeng,
   "Variational approach to the existence of solutions for non-instantaneous impulsive
   differential equations with perturbation", arXiv:2103.16114 (v1),
   https://arxiv.org/abs/2103.16114. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16114.Preliminaries
public import Papers.arxiv_2103_16114.VariationalFunctional

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Palais–Smale Compactness and Existence of Weak Solutions via Mountain Pass Theorem

Formalization of Lemma 2.5 (Palais–Smale compactness of the impulsive energy functional under
`(H1)` and `(H2)`), the mountain pass geometric bounds on spheres and along large rays, the main
existence result Theorem 1.2 under `(H1)`–`(H3)`, and a concrete joint non-vacuity witness on a
non-degenerate perturbed impulsive problem for `main.tex`
(`arXiv:2103.16114v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_16114.palais_smale_energyFunctional`,
  `isPalaisSmale_energyFunctional`, `palais_smale_energyFunctional_w1p0`: Palais–Smale
  compactness of the variational energy functional on $D_0^{1,2}(0, T)$ and $W_0^{1,2}(0, T)$
  under standing Carathéodory-$C^1$ regularity, `(H1)`, and `(H2)`.
* `Papers.arxiv_2103_16114.mountainPassRadius`, `mountainPassRadius_def`,
  `mountainPassRadius_pos`, `mountainPassAlpha`, `mountainPassAlpha_def`,
  `mountainPassAlpha_pos`, `energyFunctional_ge_on_sphere`,
  `exists_energyFunctional_valley_le_zero`: mountain pass sphere radius $\rho = (2\beta)^{-1}$,
  positive barrier height $\alpha > 0$ under `(H3)`, sphere lower bound $I|_{\partial B_\rho} \ge
  \alpha$, and ray-asymptotic valley point $e = \xi w$ with $\|e\| > \rho$ and $I(e) \le 0$.
* `Papers.arxiv_2103_16114.exists_nontrivial_critical_point_energyFunctional`,
  `theorem_1_2_exists_weak_solution`: existence of a nontrivial mountain-pass critical point
  $g \in D_0^{1,2}(0, T)$ with $I(g) \ge \alpha > 0$ and a nontrivial weak solution
  $u \in W_0^{1,2}(0, T)$ of the perturbed non-instantaneous impulsive Dirichlet problem under
  `(H1)`–`(H3)`.
* `Papers.arxiv_2103_16114.exists_joint_H1_H2_H3_nontrivial_witness`: concrete non-degenerate
  impulsive problem on $[0, 1]$ satisfying all standing hypotheses and `(H1)`–`(H3)` jointly for
  which $u = 0$ is not a weak solution and Theorem 1.2 yields a nontrivial weak solution.

## Source correspondence

* Section 1 (`main.tex`, lines 234–236, Theorem 1.2):
  `theorem_1_2_exists_weak_solution`.
* Section 2 (`main.tex`, lines 369–446, Lemma 2.5):
  `palais_smale_energyFunctional`, `isPalaisSmale_energyFunctional`, and
  `palais_smale_energyFunctional_w1p0`.
* Section 3 (`main.tex`, lines 448–505, display `(3.1)`):
  `mountainPassRadius`, `mountainPassAlpha`, `energyFunctional_ge_on_sphere`,
  `exists_energyFunctional_valley_le_zero`, `exists_nontrivial_critical_point_energyFunctional`,
  and `theorem_1_2_exists_weak_solution`.

## Formalization Notes

* Minor display typos in the proofs of Lemma 2.5 and Theorem 1.2
  of `arXiv:2103.16114v1`: line 397 includes an extra factor of $\beta$ in the bound for
  $|I'(u_k)u_k|$, line 438 prints $\|u_k - u\|$ without the exponent $2$ in the expansion of
  $\langle I'(u_k) - I'(u), u_k - u \rangle$, and line 498 omits the norm bars around $w$ in
  $\frac{1}{2}\xi^2 \|w\|^2$. None of these display typos affect the validity of the statements or
  the proofs formalized here.
-/

public section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2103_16114

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureRestrictIooExistence {T : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Lemma 2.5 (`main.tex`, lines 369–446): Palais–Smale compactness of `energyFunctional` -/

section PalaisSmale

private lemma integrableOn_Ioc_mul_continuous {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume) (hg : Continuous g) :
    IntegrableOn (fun τ ↦ f τ * g τ) (Ioc a b) volume :=
  ((hf.congr_set_ae Ioc_ae_eq_Icc.symm).mul_continuousOn hg.continuousOn
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma quadratic_coercive_bound {c₀ C₁ B x : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁)
    (hineq : c₀ * x ^ 2 ≤ C₁ + B * x) :
    x ≤ max 1 ((C₁ + B) / c₀) := by
  by_cases hx1 : x ≤ 1
  · exact hx1.trans (le_max_left _ _)
  · push Not at hx1
    have hmul : (c₀ * x) * x ≤ (C₁ + B) * x := by
      calc (c₀ * x) * x = c₀ * x ^ 2 := by ring
        _ ≤ C₁ + B * x := hineq
        _ ≤ C₁ * x + B * x := by nlinarith
        _ = (C₁ + B) * x := by ring
    have hcx : c₀ * x ≤ C₁ + B := le_of_mul_le_mul_right hmul (zero_lt_one.trans hx1)
    exact ((le_div_iff₀ hc₀).mpr (by linarith)).trans (le_max_right _ _)

private lemma isBounded_range_of_palaisSmale_seq {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {u : ℕ → TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2}
    (hbdd : Bornology.IsBounded
      (Set.range (energyFunctional N hpart.horizon_pos s t αImp F p ∘ u)))
    (hfd : Filter.Tendsto
      (fun k ↦ fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) (u k))
      Filter.atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u) := by
  have hT := hpart.horizon_pos
  let I := energyFunctional N hT s t αImp F p
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_range_of_tendsto _ hfd).subset_closedBall 0
  let C₁ : ℝ := max (max R₀ R₁) 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hI_le (k : ℕ) : |I (u k)| ≤ C₁ := by
    have hk : ‖I (u k)‖ ≤ R₀ := by simpa using hR₀ (mem_range_self k)
    exact (Real.norm_eq_abs _ ▸ hk).trans ((le_max_left R₀ R₁).trans (le_max_left _ 1))
  have hf_le (k : ℕ) : ‖fderiv ℝ I (u k)‖ ≤ C₁ := by
    have hk : ‖fderiv ℝ I (u k)‖ ≤ R₁ := by simpa using hR₁ (mem_range_self k)
    exact hk.trans ((le_max_right R₀ R₁).trans (le_max_left _ 1))
  obtain ⟨μ, hH2μ⟩ := (assumptionH2_iff _ _ _ _).mp hH2
  obtain ⟨_, _, _, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  let μmin : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one μ
  have hμmin_gt : 2 < μmin :=
    (Finset.lt_inf'_iff _).mpr fun i hi ↦
      (((assumptionH2With_iff _ _ _ _ _).mp hH2μ) i
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have hμmin_le {i : ℕ} (hi : i ≤ N) : μmin ≤ μ i :=
    Finset.inf'_le μ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hμmin_pos : 0 < μmin := by linarith
  let θ : ℝ := 1 / μmin
  have hθ_pos : 0 < θ := one_div_pos.mpr hμmin_pos
  have hθ_lt : θ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hμmin_gt
  have hc₀ : 0 < 1 / 2 - θ := by linarith
  let J_imp : ℝ := ∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|
  let J_pert : ℝ := ∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖
  have hJ_imp_nn : 0 ≤ J_imp := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hJ_pert_nn : 0 ≤ J_pert :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  let B : ℝ := θ * C₁ + (1 - θ) * (J_imp * embeddingConst T) +
    (1 - θ) * (2 * embeddingConst T * J_pert)
  let R : ℝ := max 1 ((C₁ + B) / (1 / 2 - θ))
  refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  let diffRep (i : ℕ) (τ : ℝ) : ℝ :=
    TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
      TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1)))
  have hnonlin_nn (i : ℕ) (hi : i ≤ N) :
      0 ≤ ∫ τ in Ioc (s i) (t (i + 1)),
        (θ * (deriv (F i τ) (diffRep i τ) * diffRep i τ) - F i τ (diffRep i τ)) := by
    refine integral_nonneg_of_ae ?_
    have hH2_i := ((assumptionH2With_iff _ _ _ _ _).mp hH2μ) i hi
    filter_upwards [(hH1_i i hi).2, hH2_i.2] with τ hτ1 hτ2
    dsimp only [Pi.zero_apply]
    by_cases hx : diffRep i τ = 0
    · simp [hx, hτ1.2.1]
    · obtain ⟨hpos, har⟩ := hτ2 (diffRep i τ) hx
      have hμi_pos : 0 < μ i := by linarith [hH2_i.1]
      have hF_nn : 0 ≤ F i τ (diffRep i τ) := (pos_of_mul_pos_right hpos hμi_pos.le).le
      have h1 : μmin * F i τ (diffRep i τ) ≤ diffRep i τ * deriv (F i τ) (diffRep i τ) :=
        (mul_le_mul_of_nonneg_right (hμmin_le hi) hF_nn).trans har
      have h2 : F i τ (diffRep i τ) ≤ θ * (diffRep i τ * deriv (F i τ) (diffRep i τ)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hθ_pos.le
        rwa [← mul_assoc, one_div_mul_cancel hμmin_pos.ne', one_mul] at hmul
      linarith [show deriv (F i τ) (diffRep i τ) * diffRep i τ =
        diffRep i τ * deriv (F i τ) (diffRep i τ) by ring]
  have hsum_nonlin_nn :
      0 ≤ ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
        (θ * (deriv (F i τ) (diffRep i τ) * diffRep i τ) - F i τ (diffRep i τ)) :=
    Finset.sum_nonneg fun i hi ↦ hnonlin_nn i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hid :
      I (u k) - θ * fderiv ℝ I (u k) (u k) =
        (1 / 2 - θ) * ‖u k‖ ^ 2 -
          (1 - θ) * (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) -
          (1 - θ) * (∑ i ∈ Finset.range (N + 1),
            ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ) +
          ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
            (θ * (deriv (F i τ) (diffRep i τ) * diffRep i τ) - F i τ (diffRep i τ)) := by
    have hsub_int :
        (∑ i ∈ Finset.range (N + 1),
            ∫ τ in Ioc (s i) (t (i + 1)),
              θ * (deriv (F i τ) (diffRep i τ) * diffRep i τ)) -
          (∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i (u k)) =
        ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
          (θ * (deriv (F i τ) (diffRep i τ) * diffRep i τ) - F i τ (diffRep i τ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hab := hpart.s_lt_t_succ hiN
      have hd_int : IntegrableOn (fun τ ↦ deriv (F i τ) (diffRep i τ))
          (Ioc (s i) (t (i + 1))) volume :=
        (integrableOn_deriv_caratheodory_comp hab
          (((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hiN).1
          (((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hiN).2
          (hH1.choose_spec.choose_spec.1)
          (hH1.choose_spec.choose_spec.2.2 i hiN).1
          ((hH1.choose_spec.choose_spec.2.2 i hiN).2.mono fun _ hτ x ↦ (hτ.2.2 x).2)
          (subintervalDiffCLM hpart i hiN (u k))).congr_fun
            (fun τ hτ ↦ by
              dsimp only
              rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)])
            measurableSet_Ioc
      have hF_int : IntegrableOn (fun τ ↦ F i τ (diffRep i τ))
          (Ioc (s i) (t (i + 1))) volume :=
        (integrableOn_caratheodory_comp hab
          (((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hiN).1
          (((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hiN).2
          (hH1.choose_spec.choose_spec.1)
          (hH1.choose_spec.choose_spec.2.2 i hiN).1
          ((hH1.choose_spec.choose_spec.2.2 i hiN).2.mono fun _ hτ x ↦ (hτ.2.2 x).1)
          (subintervalDiffCLM hpart i hiN (u k))).congr_fun
            (fun τ hτ ↦ by
              dsimp only
              rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)])
            measurableSet_Ioc
      have hdiff_cont : Continuous (diffRep i) :=
        ((TauCeti.D1p0.intervalRepresentativeL hT (u k)).continuous.comp continuous_projIcc).sub
          continuous_const
      rw [subintervalPotential_def, ← integral_sub
        ((integrableOn_Ioc_mul_continuous hd_int hdiff_cont).const_mul θ) hF_int]
    dsimp only [I]
    rw [energyFunctional_eq_half_norm_sq,
      fderiv_energyFunctional_apply hpart αImp hC1 hH1 p (u k) (u k),
      ← TauCeti.D1p0.inner_eq_intervalIntegral hT.le (u k) (u k), real_inner_self_eq_norm_sq]
    have hsplit :
        ∑ i ∈ Finset.range (N + 1),
          ∫ τ in Ioc (s i) (t (i + 1)), (deriv (F i τ) (diffRep i τ) + (p : ℝ → ℝ) τ) *
            diffRep i τ =
        (∑ i ∈ Finset.range (N + 1),
            ∫ τ in Ioc (s i) (t (i + 1)), deriv (F i τ) (diffRep i τ) * diffRep i τ) +
          ∑ i ∈ Finset.range (N + 1),
            ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hab := hpart.s_lt_t_succ hiN
      have hdiff_cont : Continuous (diffRep i) :=
        ((TauCeti.D1p0.intervalRepresentativeL hT (u k)).continuous.comp continuous_projIcc).sub
          continuous_const
      have h1 : IntegrableOn (fun τ ↦ deriv (F i τ) (diffRep i τ) * diffRep i τ)
          (Ioc (s i) (t (i + 1))) volume := by
        obtain ⟨α, b, hα_c, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
        obtain ⟨hb_i, hb_ae⟩ := hH1_i i hiN
        have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hiN
        exact integrableOn_Ioc_mul_continuous
          ((integrableOn_deriv_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_c hb_i
            (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2) (subintervalDiffCLM hpart i hiN (u k))).congr_fun
              (fun τ hτ ↦ by
                dsimp only
                rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)])
              measurableSet_Ioc) hdiff_cont
      have h2 : IntegrableOn (fun τ ↦ (p : ℝ → ℝ) τ * diffRep i τ)
          (Ioc (s i) (t (i + 1))) volume := by
        have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
          Real.isFiniteMeasure_restrict_Ioo 0 T
        have hp_int : IntegrableOn (p : ℝ → ℝ) (Ioc (s i) (t (i + 1))) volume := by
          have hp0 : IntegrableOn (p : ℝ → ℝ) (Ioc 0 T) volume := by
            rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact (Lp.memLp p).integrable one_le_two
          exact hp0.mono_set (Ioc_subset_Ioc (hpart.s_nonneg hiN) (hpart.t_succ_le_horizon hiN))
        exact integrableOn_Ioc_mul_continuous hp_int hdiff_cont
      rw [← integral_add h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by ring
    rw [hsplit, ← hsub_int]
    simp_rw [integral_const_mul]
    dsimp only [diffRep]
    have himp_id :
        -(∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) +
        (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) * θ =
        -∑ i ∈ Finset.Icc 1 N, (-(θ * αImp (i - 1) *
          TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) +
          θ * αImp i *
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i)) +
          αImp (i - 1) *
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i)) -
          αImp i *
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpert_id :
        -(∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1))))) +
        (∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1))))) * θ =
        -∑ i ∈ Finset.range (N + 1), (-(θ * ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1))))) +
          ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
            (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1))))) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnonlin_id :
        θ * (∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
          deriv (F i τ) (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1)))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1))))) =
        ∑ i ∈ Finset.range (N + 1), θ * ∫ τ in Ioc (s i) (t (i + 1)),
          deriv (F i τ) (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1)))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t (i + 1)))) :=
      Finset.mul_sum _ _ _
    linarith [himp_id, hpert_id, hnonlin_id]
  have h1_sub_θ : 0 ≤ 1 - θ := by linarith
  have himp_le :
      (1 - θ) * (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
        TauCeti.D1p0.intervalRepresentativeL hT (u k) (projIcc 0 T hT.le (t i))) ≤
      (1 - θ) * (J_imp * embeddingConst T) * ‖u k‖ := by
    have h := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_sum_impulse_jump_le N hT t αImp (u k))) h1_sub_θ
    dsimp only [J_imp]; linarith
  have hpert_le :
      (1 - θ) * (∑ i ∈ Finset.range (N + 1),
        ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ) ≤
      (1 - θ) * (2 * embeddingConst T * J_pert) * ‖u k‖ := by
    have hsum :
        (∑ i ∈ Finset.range (N + 1),
          ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ) ≤
        2 * embeddingConst T * J_pert * ‖u k‖ := by
      calc (∑ i ∈ Finset.range (N + 1),
              ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ)
          ≤ ∑ i ∈ Finset.range (N + 1),
              |∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ * diffRep i τ| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ i ∈ Finset.range (N + 1),
              2 * embeddingConst T * ‖u k‖ * Real.sqrt (t (i + 1) - s i) * ‖p‖ :=
            Finset.sum_le_sum fun i hi ↦
              abs_subinterval_perturbation_integral_le hpart p (u k)
                (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        _ = 2 * embeddingConst T * J_pert * ‖u k‖ := by
            dsimp only [J_pert]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h := mul_le_mul_of_nonneg_left hsum h1_sub_θ
    linarith
  have hfd_eval : |fderiv ℝ I (u k) (u k)| ≤ C₁ * ‖u k‖ :=
    ((fderiv ℝ I (u k)).le_opNorm (u k)).trans
      (mul_le_mul_of_nonneg_right (hf_le k) (norm_nonneg _))
  have hlhs_le : I (u k) - θ * fderiv ℝ I (u k) (u k) ≤ C₁ + θ * C₁ * ‖u k‖ := by
    have h1 := (le_abs_self (I (u k))).trans (hI_le k)
    have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hfd_eval) hθ_pos.le
    linarith
  have hquad : (1 / 2 - θ) * ‖u k‖ ^ 2 ≤ C₁ + B * ‖u k‖ := by
    dsimp only [B]
    linarith [hid, hsum_nonlin_nn, himp_le, hpert_le, hlhs_le]
  exact quadratic_coercive_bound hc₀ hC₁_pos.le hquad

/-- **Lemma 2.5 (`main.tex`, lines 369–446)**: under standing Carathéodory-$C^1$ regularity,
`(H1)`, and `(H2)`, the variational energy functional `energyFunctional` satisfies the Palais–Smale
compactness condition `IsBoundedPalaisSmale` on $D_0^{1,2}(0, T)$. -/
theorem palais_smale_energyFunctional {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    IsBoundedPalaisSmale (energyFunctional N hpart.horizon_pos s t αImp F p) := by
  rw [isBoundedPalaisSmale_iff]
  intro u hbdd hfd
  have hT := hpart.horizon_pos
  let I := energyFunctional N hT s t αImp F p
  have hu_bdd := isBounded_range_of_palaisSmale_seq hpart αImp hC1 hH1 hH2 p hbdd hfd
  obtain ⟨u_star, σ, hσ, hweak, hunif⟩ :=
    TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace_and_intervalRepresentativeL hT hu_bdd
  refine ⟨u_star, σ, hσ, ?_⟩
  let w : ℕ → TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := fun k ↦ u (σ k) - u_star
  obtain ⟨R_u, hR_u⟩ := hu_bdd.subset_closedBall 0
  let M_w : ℝ := max R_u 0 + ‖u_star‖ + 1
  have hM_w_pos : 0 < M_w := by positivity
  have hw_le (k : ℕ) : ‖w k‖ ≤ M_w := by
    have hk : ‖u (σ k)‖ ≤ R_u := by simpa using hR_u (mem_range_self (σ k))
    linarith [norm_sub_le (u (σ k)) u_star, le_max_left R_u 0]
  have hfd_w : Tendsto (fun k ↦ fderiv ℝ I (u (σ k)) (w k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ((fderiv ℝ I (u (σ k))).le_opNorm (w k)).trans
        (mul_le_mul_of_nonneg_left (hw_le k) (norm_nonneg _))) ?_)
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_zero_iff_norm_tendsto_zero.mp hfd).comp hσ.tendsto_atTop).mul_const M_w
  have hfd_star : Tendsto (fun k ↦ fderiv ℝ I u_star (w k)) atTop (𝓝 0) := by
    let ℓ : StrongDual ℝ (TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) := fderiv ℝ I u_star
    have hℓ : Tendsto (fun k ↦ ℓ (u (σ k))) atTop (𝓝 (ℓ u_star)) :=
      (((WeakBilin.eval_continuous
        (topDualPairing ℝ (TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)).flip ℓ).tendsto _).comp
          hweak).congr fun _ ↦ rfl
    simpa only [w, map_sub, sub_self] using hℓ.sub_const (ℓ u_star)
  have hfd_diff : Tendsto (fun k ↦ (fderiv ℝ I (u (σ k)) - fderiv ℝ I u_star) (w k))
      atTop (𝓝 0) := by
    simpa only [sub_apply, sub_self] using hfd_w.sub hfd_star
  obtain ⟨α, b, hα_c, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  have hnonlin_tend (i : ℕ) (hi : i ≤ N) :
      Tendsto
        (fun k ↦ ∫ τ in Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le (t (i + 1)))) -
            deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le (t (i + 1))))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1)))))
        atTop (𝓝 0) := by
    have hab := hpart.s_lt_t_succ hi
    obtain ⟨hb_i, hb_ae⟩ := hH1_i i hi
    have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
    let y_k (k : ℕ) : C(Icc (s i) (t (i + 1)), ℝ) := subintervalDiffCLM hpart i hi (u (σ k))
    let y_star : C(Icc (s i) (t (i + 1)), ℝ) := subintervalDiffCLM hpart i hi u_star
    let diffOnSub : C(Icc 0 T, ℝ) →L[ℝ] C(Icc (s i) (t (i + 1)), ℝ) :=
      (ContinuousMap.compCLM ℝ ℝ
          (⟨fun x : Icc (s i) (t (i + 1)) ↦
              ⟨x.1, (hpart.s_nonneg hi).trans x.2.1, x.2.2.trans (hpart.t_succ_le_horizon hi)⟩,
            continuous_subtype_val.subtype_mk _⟩ : C(Icc (s i) (t (i + 1)), Icc 0 T))) -
        (ContinuousLinearMap.const ℝ (Icc (s i) (t (i + 1)))).comp
          (ContinuousMap.evalCLM ℝ (⟨t (i + 1), hpart.t_succ_mem_Icc hi⟩ : Icc 0 T))
    have hy_eq (v : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) :
        subintervalDiffCLM hpart i hi v =
          diffOnSub (TauCeti.D1p0.intervalRepresentativeL hT v) := by
      ext x
      simp only [subintervalDiffCLM_apply, diffOnSub, sub_apply, ContinuousMap.coe_sub,
        Pi.sub_apply, ContinuousMap.compCLM_apply, ContinuousLinearMap.comp_apply,
        projIcc_of_mem hT.le ((hpart.s_nonneg hi).trans x.2.1 |> fun h1 ↦
          ⟨h1, x.2.2.trans (hpart.t_succ_le_horizon hi)⟩),
        projIcc_of_mem hT.le (hpart.t_succ_mem_Icc hi)]
      rfl
    have hy_tend : Tendsto y_k atTop (𝓝 y_star) := by
      have h1 : Tendsto (fun k ↦ diffOnSub (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k))))
          atTop (𝓝 (diffOnSub (TauCeti.D1p0.intervalRepresentativeL hT u_star))) :=
        (diffOnSub.continuous.tendsto _).comp hunif
      simpa only [y_k, y_star, hy_eq] using h1
    have hL1 := tendsto_integral_abs_deriv_sub_zero hab hc1_i.1 hc1_i.2 hα_c hb_i
      (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2) hy_tend
    let C_osc : ℝ := 2 * embeddingConst T * M_w
    have hC_osc_nn : 0 ≤ C_osc := by
      have := (embeddingConst_pos hT).le; positivity
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hL1.const_mul C_osc))
    have hcongr :
        (∫ τ in Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le (t (i + 1)))) -
            deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le (t (i + 1))))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1))))) =
        ∫ τ in Ioc (s i) (t (i + 1)),
          (deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
            deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1)))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp only [y_k, y_star]
      rw [subintervalDiffCLM_apply, subintervalDiffCLM_apply,
        projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)]
    rw [hcongr]
    have hdom : IntegrableOn
        (fun τ ↦ |deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
          deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))| * C_osc)
        (Ioc (s i) (t (i + 1))) volume :=
      ((integrableOn_deriv_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_c hb_i
        (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2) (y_k k)).sub
        (integrableOn_deriv_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_c hb_i
          (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2) y_star)).norm.mul_const C_osc
    calc ‖∫ τ in Ioc (s i) (t (i + 1)),
            (deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
              deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))) *
            (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1))))‖
        ≤ ∫ τ in Ioc (s i) (t (i + 1)),
            ‖(deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
              deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))) *
            (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1))))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioc (s i) (t (i + 1)),
            |deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
              deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))| * C_osc := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
            (Eventually.of_forall fun τ ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_sub_intervalRepresentativeL_le_two_embeddingConst hT (w k) _ _).trans
            (mul_le_mul_of_nonneg_left (hw_le k)
              (by have := (embeddingConst_pos hT).le; positivity))
      _ = C_osc * ∫ τ in Ioc (s i) (t (i + 1)),
            |deriv (F i τ) (y_k k (projIcc (s i) (t (i + 1)) hab.le τ)) -
              deriv (F i τ) (y_star (projIcc (s i) (t (i + 1)) hab.le τ))| := by
          rw [integral_mul_const, mul_comm]
  have hsum_tend : Tendsto
      (fun k ↦ ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
        (deriv (F i τ)
            (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le (t (i + 1)))) -
          deriv (F i τ)
            (TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le (t (i + 1))))) *
        (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1)))))
      atTop (𝓝 0) := by
    have hfin : ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ N) →
        Tendsto (fun k ↦ ∑ i ∈ S, ∫ τ in Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le (t (i + 1)))) -
            deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le (t (i + 1))))) *
          (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1)))))
          atTop (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S' ha ih =>
        intro hS
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using
          (hnonlin_tend a (hS a (Finset.mem_insert_self a S'))).add
            (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
    exact hfin (Finset.range (N + 1)) fun i hi ↦ Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hnorm_sq_tend : Tendsto (fun k ↦ ‖w k‖ ^ 2) atTop (𝓝 0) := by
    have heq (k : ℕ) : ‖w k‖ ^ 2 =
        (fderiv ℝ I (u (σ k)) - fderiv ℝ I u_star) (w k) +
          ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
            (deriv (F i τ)
                (TauCeti.D1p0.intervalRepresentativeL hT (u (σ k)) (projIcc 0 T hT.le τ) -
                  TauCeti.D1p0.intervalRepresentativeL hT (u (σ k))
                    (projIcc 0 T hT.le (t (i + 1)))) -
              deriv (F i τ)
                (TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le τ) -
                  TauCeti.D1p0.intervalRepresentativeL hT u_star (projIcc 0 T hT.le (t (i + 1))))) *
            (TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT (w k) (projIcc 0 T hT.le (t (i + 1)))) := by
      have hd := fderiv_energyFunctional_sub_apply hpart αImp hC1 hH1 p (u (σ k)) u_star (w k)
      change (fderiv ℝ I (u (σ k)) - fderiv ℝ I u_star) (w k) = inner ℝ (w k) (w k) - _ at hd
      rw [real_inner_self_eq_norm_sq] at hd
      linarith
    simpa only [heq, add_zero] using hfd_diff.add hsum_tend
  have hnorm_tend : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_sq_tend.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_tend

/-- Global levelwise Palais–Smale compactness `TauCeti.IsPalaisSmale` of `energyFunctional` on
$D_0^{1,2}(0, T)$. -/
theorem isPalaisSmale_energyFunctional {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    TauCeti.IsPalaisSmale (energyFunctional N hpart.horizon_pos s t αImp F p) :=
  isBoundedPalaisSmale_iff_isPalaisSmale.mp
    (palais_smale_energyFunctional hpart αImp hC1 hH1 hH2 p)

/-- Palais–Smale compactness on $W_0^{1,2}(0, T)$ via the isometric weak-gradient equivalence
`TauCeti.W1p0.intervalGradientCLE`. -/
theorem palais_smale_energyFunctional_w1p0 {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    IsBoundedPalaisSmale
      ((energyFunctional N hpart.horizon_pos s t αImp F p) ∘
        (TauCeti.W1p0.intervalGradientCLE (by norm_num) hpart.horizon_pos)) := by
  let e := TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hpart.horizon_pos
  let I := energyFunctional N hpart.horizon_pos s t αImp F p
  rw [isBoundedPalaisSmale_iff]
  intro v hbdd hfd
  have hI_c1 : ContDiff ℝ 1 I := contDiff_energyFunctional hpart αImp hC1 hH1 p
  have hfd_e : Tendsto (fun k ↦ fderiv ℝ I (e (v k))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa only [zero_mul] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hfd).mul_const ‖e.symm.toContinuousLinearMap‖))
    have hcomp : fderiv ℝ I (e (v k)) =
        (fderiv ℝ (I ∘ e) (v k)).comp e.symm.toContinuousLinearMap := by
      have hd1 : HasFDerivAt (I ∘ e) (fderiv ℝ (I ∘ e) (v k)) (e.symm (e (v k))) := by
        simpa only [e.symm_apply_apply] using
          ((hI_c1.comp e.contDiff).differentiable one_ne_zero (v k)).hasFDerivAt
      have hd2 := hd1.comp (e (v k)) (e.symm.hasFDerivAt (x := e (v k)))
      have hfn : (I ∘ e) ∘ e.symm = I := by ext g; simp
      rw [hfn] at hd2
      simpa only [e.symm_apply_apply] using hd2.fderiv
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  obtain ⟨g_star, σ, hσ, hlim⟩ :=
    (isBoundedPalaisSmale_iff.mp (palais_smale_energyFunctional hpart αImp hC1 hH1 hH2 p))
      (fun k ↦ e (v k)) hbdd hfd_e
  refine ⟨e.symm g_star, σ, hσ, ?_⟩
  have hlim' : Tendsto (fun k ↦ e.symm (e (v (σ k)))) atTop (𝓝 (e.symm g_star)) :=
    (e.symm.continuous.tendsto g_star).comp hlim
  exact hlim'.congr fun k ↦ e.symm_apply_apply (v (σ k))

end PalaisSmale

/-! ### 2. Mountain pass geometry and Theorem 1.2 (`main.tex`, lines 234–236, 448–505) -/

/-- Mountain pass sphere radius $\rho = (2 \beta)^{-1}$ in $D_0^{1,2}(0, T)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mountainPassRadius (T : ℝ) : ℝ :=
  1 / (2 * embeddingConst T)

/-- Definitional unfolding of `mountainPassRadius`. -/
theorem mountainPassRadius_def (T : ℝ) :
    mountainPassRadius T = 1 / (2 * embeddingConst T) := rfl

/-- Strict positivity of `mountainPassRadius T` for $T > 0$. -/
theorem mountainPassRadius_pos {T : ℝ} (hT : 0 < T) : 0 < mountainPassRadius T :=
  one_div_pos.mpr (mul_pos zero_lt_two (embeddingConst_pos hT))

/-- Mountain pass barrier height
$\alpha = M - \sum_{i=0}^N \sqrt{t_{i+1} - s_i}\,\|p\|_{L^2(0, T)}$ on the sphere of radius
$(2\beta)^{-1}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mountainPassAlpha (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) : ℝ :=
  perturbationThreshold N T s t αImp F -
    ∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖

/-- Definitional unfolding of `mountainPassAlpha`. -/
theorem mountainPassAlpha_def (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    mountainPassAlpha N T s t αImp F p =
      perturbationThreshold N T s t αImp F -
        ∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖ := rfl

/-- Under assumption `(H3)`, the mountain pass barrier height `mountainPassAlpha` is strictly
positive. -/
theorem mountainPassAlpha_pos {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ} {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hH3 : AssumptionH3 N T s t αImp F p) :
    0 < mountainPassAlpha N T s t αImp F p :=
  sub_pos.mpr ((assumptionH3_iff.mp hH3))

/-- **Mountain pass sphere lower bound (`(3.1)`)**: on the sphere
$\|u\| = (2\beta)^{-1}$ in $D_0^{1,2}(0, T)$, the variational energy functional satisfies
$I(u) \ge \alpha$. -/
theorem energyFunctional_ge_on_sphere {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2}
    (hu : u ∈ Metric.sphere (0 : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
      (mountainPassRadius T)) :
    mountainPassAlpha N T s t αImp F p ≤
      energyFunctional N hpart.horizon_pos s t αImp F p u := by
  have hT := hpart.horizon_pos
  have hβ_pos := embeddingConst_pos hT
  have hnorm : ‖u‖ = 1 / (2 * embeddingConst T) := by
    simpa [mountainPassRadius_def] using hu
  have hosc_one (i : ℕ) (τ : ℝ) :
      |TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
        TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1)))| ≤ 1 := by
    refine (abs_sub_intervalRepresentativeL_le_two_embeddingConst hT u _ _).trans_eq ?_
    rw [hnorm]; field_simp [hβ_pos.ne']
  obtain ⟨μ, hH2μ⟩ := (assumptionH2_iff _ _ _ _).mp hH2
  obtain ⟨α, b, hα_c, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  have hpot_le (i : ℕ) (hi : i ≤ N) :
      subintervalPotential hT s t F i u ≤
        ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMax (F i) τ := by
    obtain ⟨hint_max, _, _, _, hae_pos, hupper, _⟩ := lemma_2_3_growth_bounds hC1 hH1 hH2μ hi
    obtain ⟨hb_i, hb_ae⟩ := hH1_i i hi
    have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
    have hab := hpart.s_lt_t_succ hi
    have hint_lhs : IntegrableOn
        (fun τ ↦ F i τ (TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1)))))
        (Ioc (s i) (t (i + 1))) volume :=
      (integrableOn_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_c hb_i
        (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).1) (subintervalDiffCLM hpart i hi u)).congr_fun
        (fun τ hτ ↦ by
          dsimp only
          rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)])
        measurableSet_Ioc
    rw [subintervalPotential_def]
    refine integral_mono_ae hint_lhs hint_max ?_
    filter_upwards [hae_pos, hupper] with τ hτ_pos hτ
    have hx := hosc_one i τ
    have hμ_pos : 0 < μ i := by linarith [(((assumptionH2With_iff _ _ _ _ _).mp hH2μ) i hi).1]
    have hpow_le : |TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
        TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1)))| ^ (μ i) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hx hμ_pos.le
    calc F i τ (TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1))))
        ≤ unitSphereMax (F i) τ *
            |TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1)))| ^ (μ i) :=
          hτ _ hx
      _ ≤ unitSphereMax (F i) τ * 1 := mul_le_mul_of_nonneg_left hpow_le hτ_pos.1.le
      _ = unitSphereMax (F i) τ := mul_one _
  have himp_bound :
      (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
        TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t i))) ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i| := by
    calc (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
            TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t i)))
        ≤ |∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
            TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t i))| := le_abs_self _
      _ ≤ (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ‖u‖ :=
          abs_sum_impulse_jump_le N hT t αImp u
      _ = (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i| := by
          rw [hnorm]; field_simp [hβ_pos.ne']
  have hpert_bound :
      (∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
        (TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1))))) ≤
      ∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    calc (∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
            (TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1)))))
        ≤ |∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
            (TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hT u (projIcc 0 T hT.le (t (i + 1))))| :=
          le_abs_self _
      _ ≤ 2 * embeddingConst T * ‖u‖ * Real.sqrt (t (i + 1) - s i) * ‖p‖ :=
          abs_subinterval_perturbation_integral_le hpart p u hiN
      _ = Real.sqrt (t (i + 1) - s i) * ‖p‖ := by
          rw [hnorm]; field_simp [hβ_pos.ne']
  have hquad_eq : (1 / 2 : ℝ) * ‖u‖ ^ 2 = (1 : ℝ) / (8 * (embeddingConst T) ^ 2) := by
    rw [hnorm]; field_simp [hβ_pos.ne']; ring
  rw [mountainPassAlpha_def, perturbationThreshold_def, energyFunctional_eq_half_norm_sq, hquad_eq]
  have hpot_sum : (∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i u) ≤
      ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMax (F i) τ :=
    Finset.sum_le_sum fun i hi ↦ hpot_le i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  linarith

private lemma pos_setIntegral_Ioc_of_ae_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioc a b) volume)
    (hf_pos : ∀ᵐ τ ∂volume.restrict (Ioc a b), 0 < f τ) :
    0 < ∫ τ in Ioc a b, f τ := by
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioc a b))] f := hf_pos.mono fun _ h ↦ h.le
  have hge : 0 ≤ ∫ τ in Ioc a b, f τ := integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hae0 : f =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp heq.symm
  have hempty : volume (Ioc a b) = 0 := by
    have hsub : ∀ᵐ τ ∂volume.restrict (Ioc a b), False := by
      filter_upwards [hf_pos, hae0] with τ h1 h2
      simp [h2] at h1
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hsub
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hempty
  linarith [sub_pos.mpr hab]

/-- **Mountain pass valley point (Theorem 1.2 / Theorem 2.2(2))**: along the localized unit-norm
tent mode $w$ supported on $(s_0, t_1)$, $I(\xi w) \to -\infty$ as $\xi \to +\infty$, yielding
$e \in D_0^{1,2}(0, T)$ outside the closed ball of radius $\rho = (2\beta)^{-1}$ with
$I(e) \le 0$. -/
theorem exists_energyFunctional_valley_le_zero {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    ∃ e : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      e ∈ (Metric.ball (0 : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
        (mountainPassRadius T))ᶜ ∧
      energyFunctional N hpart.horizon_pos s t αImp F p e ≤ 0 := by
  have hT := hpart.horizon_pos
  let w := TauCeti.D1p0.subintervalUnitMode hT (hpart.s_nonneg (Nat.zero_le N))
    (hpart.s_lt_t_succ (Nat.zero_le N)) (hpart.t_succ_le_horizon (Nat.zero_le N))
  have hw_norm : ‖w‖ = 1 := TauCeti.D1p0.norm_subintervalUnitMode hT _ _ _
  obtain ⟨μ, hH2μ⟩ := (assumptionH2_iff _ _ _ _).mp hH2
  obtain ⟨α, b, hα_c, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  let W (i : ℕ) : ℝ := ∫ τ in Ioc (s i) (t (i + 1)),
    unitSphereMin (F i) τ *
      |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
        TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t (i + 1)))| ^ (μ i)
  have hW_int (i : ℕ) (hi : i ≤ N) :
      IntegrableOn (fun τ ↦ unitSphereMin (F i) τ *
        |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t (i + 1)))| ^ (μ i))
        (Ioc (s i) (t (i + 1))) volume := by
    obtain ⟨_, hint_min, _, _, _, _, _⟩ := lemma_2_3_growth_bounds hC1 hH1 hH2μ hi
    have hμ_pos : 0 < μ i := by linarith [(((assumptionH2With_iff _ _ _ _ _).mp hH2μ) i hi).1]
    have hcont : Continuous (fun τ : ℝ ↦
        |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t (i + 1)))| ^ (μ i)) :=
      (((TauCeti.D1p0.intervalRepresentativeL hT w).continuous.comp continuous_projIcc).sub
        continuous_const).abs.rpow_const fun _ ↦ Or.inr hμ_pos.le
    exact integrableOn_Ioc_mul_continuous hint_min hcont
  have hW_nn (i : ℕ) (hi : i ≤ N) : 0 ≤ W i := by
    obtain ⟨_, _, _, _, hae_pos, _, _⟩ := lemma_2_3_growth_bounds hC1 hH1 hH2μ hi
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_pos] with τ hτ
    exact mul_nonneg hτ.2.1.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hW0_pos : 0 < W 0 := by
    obtain ⟨_, _, _, _, hae_pos0, _, _⟩ := lemma_2_3_growth_bounds hC1 hH1 hH2μ (Nat.zero_le N)
    have hμ0_pos : 0 < μ 0 := by
      linarith [(((assumptionH2With_iff _ _ _ _ _).mp hH2μ) 0 (Nat.zero_le N)).1]
    have ht1_zero :
        TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t 1)) = 0 := by
      rw [projIcc_of_mem hT.le (hpart.t_succ_mem_Icc (Nat.zero_le N))]
      exact TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem
        hT _ _ _ _ (by simp)
    obtain ⟨τ₀, hτ₀_mem, hτ₀_pos⟩ :=
      TauCeti.D1p0.exists_mem_Ioo_pos_intervalRepresentativeL_subintervalUnitMode hT
        (hpart.s_nonneg (Nat.zero_le N)) (hpart.s_lt_t_succ (Nat.zero_le N))
        (hpart.t_succ_le_horizon (Nat.zero_le N))
    let g₀ : ℝ → ℝ := fun τ ↦ unitSphereMin (F 0) τ *
      |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
        TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t 1))| ^ (μ 0)
    have hg₀_int : IntegrableOn g₀ (Ioc (s 0) (t 1)) volume := hW_int 0 (Nat.zero_le N)
    have hg₀_nn : ∀ᵐ τ ∂volume.restrict (Ioc (s 0) (t 1)), 0 ≤ g₀ τ := by
      filter_upwards [hae_pos0] with τ hτ
      exact mul_nonneg hτ.2.1.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hsub_int : ∫ τ in Ioc (τ₀.1) (t 1), g₀ τ ≤ ∫ τ in Ioc (s 0) (t 1), g₀ τ :=
      setIntegral_mono_set hg₀_int hg₀_nn
        (Ioc_subset_Ioc hτ₀_mem.1.le le_rfl).eventuallySubset
    have hcont_w : Continuous (fun τ : ℝ ↦
        TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ)) :=
      (TauCeti.D1p0.intervalRepresentativeL hT w).continuous.comp continuous_projIcc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (hcont_w.tendsto τ₀.1))
        (TauCeti.D1p0.intervalRepresentativeL hT w τ₀ / 2) (half_pos hτ₀_pos))
    let r₁ : ℝ := min (t 1) (τ₀.1 + δ / 2)
    have hr₁_gt : τ₀.1 < r₁ := lt_min hτ₀_mem.2 (by linarith)
    have hr₁_le : r₁ ≤ t 1 := min_le_left _ _
    have hsub2 : ∫ τ in Ioc (τ₀.1) r₁, g₀ τ ≤ ∫ τ in Ioc (τ₀.1) (t 1), g₀ τ :=
      setIntegral_mono_set (hg₀_int.mono_set (Ioc_subset_Ioc hτ₀_mem.1.le le_rfl))
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hτ₀_mem.1.le le_rfl) hg₀_nn)
        (Ioc_subset_Ioc le_rfl hr₁_le).eventuallySubset
    have hae_sub : ∀ᵐ τ ∂volume.restrict (Ioc (τ₀.1) r₁), 0 < g₀ τ := by
      have hae_m : ∀ᵐ τ ∂volume.restrict (Ioc (τ₀.1) r₁), 0 < unitSphereMin (F 0) τ := by
        have hsub_s : Ioc (τ₀.1) r₁ ⊆ Ioc (s 0) (t 1) :=
          Ioc_subset_Ioc hτ₀_mem.1.le hr₁_le
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_s hae_pos0] with τ hτ
        exact hτ.2.1
      filter_upwards [hae_m, ae_restrict_mem measurableSet_Ioc] with τ hm hτ
      have hdist : dist τ τ₀.1 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
        linarith [hτ.2, min_le_right (t 1) (τ₀.1 + δ / 2)]
      have hnear := hδ hdist
      rw [Real.dist_eq, projIcc_of_mem hT.le τ₀.2] at hnear
      have hw_pos : 0 < TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) := by
        linarith [(abs_lt.mp hnear).1]
      dsimp only [g₀]
      rw [ht1_zero, sub_zero, abs_of_pos hw_pos]
      exact mul_pos hm (Real.rpow_pos_of_pos hw_pos _)
    have hpos_small : 0 < ∫ τ in Ioc (τ₀.1) r₁, g₀ τ :=
      pos_setIntegral_Ioc_of_ae_pos hr₁_gt
        (hg₀_int.mono_set (Ioc_subset_Ioc hτ₀_mem.1.le hr₁_le)) hae_sub
    exact hpos_small.trans_le (hsub2.trans hsub_int)
  -- Upper bound on `I (ξ • w)` for `ξ ≥ 1`
  let B_const : ℝ := ∑ i ∈ Finset.range (N + 1),
    ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMin (F i) τ
  let C_lin : ℝ := (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T +
    2 * embeddingConst T * ∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖
  have hray_le (ξ : ℝ) (hξ : 1 ≤ ξ) :
      energyFunctional N hT s t αImp F p (ξ • w) ≤
        (1 / 2 : ℝ) * ξ ^ 2 + C_lin * ξ + B_const - W 0 * ξ ^ (μ 0) := by
    have hξ_pos : 0 < ξ := zero_lt_one.trans_le hξ
    have hnorm_ξw : ‖ξ • w‖ = ξ := by
      rw [norm_smul, Real.norm_of_nonneg hξ_pos.le, hw_norm, mul_one]
    have hpot_ge (i : ℕ) (hi : i ≤ N) :
        W i * ξ ^ (μ i) - ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMin (F i) τ ≤
          subintervalPotential hT s t F i (ξ • w) := by
      obtain ⟨_, hint_min, _, _, _, _, _⟩ := lemma_2_3_growth_bounds hC1 hH1 hH2μ hi
      have hlower := ambrosetti_rabinowitz_pointwise_bounds hC1 hH2μ hi
      obtain ⟨hb_i, hb_ae⟩ := hH1_i i hi
      have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
      have hab := hpart.s_lt_t_succ hi
      have hμ_pos : 0 < μ i := by linarith [(((assumptionH2With_iff _ _ _ _ _).mp hH2μ) i hi).1]
      have hint_rhs : IntegrableOn
          (fun τ ↦ F i τ (TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1)))))
          (Ioc (s i) (t (i + 1))) volume :=
        (integrableOn_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_c hb_i
          (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).1) (subintervalDiffCLM hpart i hi (ξ • w))).congr_fun
          (fun τ hτ ↦ by
            dsimp only
            rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)])
          measurableSet_Ioc
      have heq_lhs :
          W i * ξ ^ (μ i) - ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMin (F i) τ =
          ∫ τ in Ioc (s i) (t (i + 1)),
            (unitSphereMin (F i) τ *
              |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t (i + 1)))| ^
                (μ i) * ξ ^ (μ i) - unitSphereMin (F i) τ) := by
        rw [integral_sub ((hW_int i hi).mul_const _) hint_min, integral_mul_const]
      rw [heq_lhs, subintervalPotential_def]
      refine integral_mono_ae (((hW_int i hi).mul_const _).sub hint_min) hint_rhs ?_
      filter_upwards [hlower] with τ hτ
      have hscale :
          |TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1)))| ^
              (μ i) =
          |TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT w (projIcc 0 T hT.le (t (i + 1)))| ^
              (μ i) * ξ ^ (μ i) := by
        rw [map_smul (TauCeti.D1p0.intervalRepresentativeL hT) ξ w, ContinuousMap.smul_apply,
          ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
          abs_of_pos hξ_pos, Real.mul_rpow hξ_pos.le (abs_nonneg _), mul_comm]
      have hspec := hτ.2.2.2.2
        (TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1))))
      rw [hscale, ← mul_assoc] at hspec
      exact hspec
    have hpot_sum :
        W 0 * ξ ^ (μ 0) - B_const ≤
          ∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i (ξ • w) := by
      have h1 : (∑ i ∈ Finset.range (N + 1),
          (W i * ξ ^ (μ i) - ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMin (F i) τ)) ≤
          ∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i (ξ • w) :=
        Finset.sum_le_sum fun i hi ↦ hpot_ge i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      rw [Finset.sum_sub_distrib] at h1
      have hW0_le : W 0 * ξ ^ (μ 0) ≤ ∑ i ∈ Finset.range (N + 1), W i * ξ ^ (μ i) :=
        Finset.single_le_sum (fun i hi ↦ mul_nonneg
          (hW_nn i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (Real.rpow_nonneg hξ_pos.le _)) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
      dsimp only [B_const]
      linarith
    have himp_le :
        -(∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t i))) ≤
        (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ξ := by
      calc -(∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
              TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t i)))
          ≤ |∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
              TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t i))| :=
            neg_le_abs _
        _ ≤ (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ‖ξ • w‖ :=
            abs_sum_impulse_jump_le N hT t αImp (ξ • w)
        _ = (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ξ := by
            rw [hnorm_ξw]
    have hpert_le :
        -(∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1))))) ≤
        2 * embeddingConst T * (∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) *
          ξ := by
      calc -(∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
              (TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1)))))
          ≤ ∑ i ∈ Finset.range (N + 1), |∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
              (TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hT (ξ • w) (projIcc 0 T hT.le (t (i + 1))))| :=
            (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i ∈ Finset.range (N + 1),
              2 * embeddingConst T * ‖ξ • w‖ * Real.sqrt (t (i + 1) - s i) * ‖p‖ :=
            Finset.sum_le_sum fun i hi ↦
              abs_subinterval_perturbation_integral_le hpart p (ξ • w)
                (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        _ = 2 * embeddingConst T *
              (∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) * ξ := by
            rw [hnorm_ξw, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [energyFunctional_eq_half_norm_sq, hnorm_ξw]
    dsimp only [C_lin]
    linarith
  have hμ0_gt : 2 < μ 0 := (((assumptionH2With_iff _ _ _ _ _).mp hH2μ) 0 (Nat.zero_le N)).1
  have hexp_tend : Tendsto (fun ξ : ℝ ↦ ξ ^ (μ 0 - 2)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hμ0_gt)
  let K : ℝ := (1 / 2 + |C_lin| + |B_const| + 1) / W 0
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atTop.mp (hexp_tend.eventually_ge_atTop K)
  let ξ : ℝ := max (max ξ₀ 1) (mountainPassRadius T + 1)
  have hξ_ge1 : 1 ≤ ξ := (le_max_right ξ₀ 1).trans (le_max_left _ _)
  have hξ_pos : 0 < ξ := zero_lt_one.trans_le hξ_ge1
  have hξ_gt_rad : mountainPassRadius T < ξ := by
    linarith [le_max_right (max ξ₀ 1) (mountainPassRadius T + 1)]
  have hW0_ge : 1 / 2 + |C_lin| + |B_const| + 1 ≤ W 0 * ξ ^ (μ 0 - 2) := by
    have hk := hξ₀ ξ ((le_max_left ξ₀ 1).trans (le_max_left _ _))
    exact (div_le_iff₀' hW0_pos).mp hk
  have hrpow_split : ξ ^ (μ 0) = ξ ^ 2 * ξ ^ (μ 0 - 2) := by
    conv_lhs => rw [show μ 0 = (2 : ℝ) + (μ 0 - 2) by ring, Real.rpow_add hξ_pos, Real.rpow_two]
  have hW0_pow : (1 / 2 + |C_lin| + |B_const| + 1) * ξ ^ 2 ≤ W 0 * ξ ^ (μ 0) := by
    rw [hrpow_split, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right hW0_ge (sq_nonneg ξ) using 1
    ring
  have hξ_le_sq : ξ ≤ ξ ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ ξ ^ 2 := by nlinarith
  refine ⟨ξ • w, ?_, ?_⟩
  · rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hξ_pos.le, hw_norm, mul_one]
    exact not_lt_of_ge hξ_gt_rad.le
  · refine (hray_le ξ hξ_ge1).trans ?_
    have hClin : C_lin * ξ ≤ |C_lin| * ξ ^ 2 :=
      mul_le_mul (le_abs_self _) hξ_le_sq hξ_pos.le (abs_nonneg _)
    have hBconst : B_const ≤ |B_const| * ξ ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1_le_sq)
    nlinarith

/-- Existence of a nontrivial mountain-pass critical point $g \in D_0^{1,2}(0, T)$ of
`energyFunctional` with critical value $I(g) \ge \alpha > 0$. -/
theorem exists_nontrivial_critical_point_energyFunctional {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (hH3 : AssumptionH3 N T s t αImp F p) :
    ∃ g : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      g ≠ 0 ∧
      mountainPassAlpha N T s t αImp F p ≤
        energyFunctional N hpart.horizon_pos s t αImp F p g ∧
      fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) g = 0 := by
  have hT := hpart.horizon_pos
  obtain ⟨e, he_out, he_le⟩ := exists_energyFunctional_valley_le_zero hpart αImp hC1 hH1 hH2 p
  obtain ⟨hc_ge, g, hg_ne, _, hg_eq, hg_crit⟩ :=
    mountain_pass_theorem (contDiff_energyFunctional hpart αImp hC1 hH1 p)
      (palais_smale_energyFunctional hpart αImp hC1 hH1 hH2 p)
      (energyFunctional_zero hpart αImp hH1 p)
      (mountainPassRadius_pos hT) (mountainPassAlpha_pos hH3)
      (fun u hu ↦ energyFunctional_ge_on_sphere hpart αImp hC1 hH1 hH2 p hu) he_out he_le
  exact ⟨g, hg_ne, hg_eq ▸ hc_ge, hg_crit⟩

/-- **Theorem 1.2 (`main.tex`, lines 234–236)**: suppose that `(H1)`–`(H3)` hold in addition to the
standing Carathéodory-$C^1$ regularity on the impulsive partition
$0 = s_0 < t_1 < s_1 < \dots < t_N < s_N < t_{N+1} = T$. Then the perturbed non-instantaneous
impulsive Dirichlet problem `(1.1)` admits at least one nontrivial weak solution
$u \in W_0^{1,2}(0, T)$. -/
theorem theorem_1_2_exists_weak_solution {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) (hH2 : AssumptionH2 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (hH3 : AssumptionH3 N T s t αImp F p) :
    ∃ u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      u ≠ 0 ∧ IsWeakSolution N hpart.horizon_pos s t αImp F p u := by
  obtain ⟨g, hg_ne, _, hg_crit⟩ :=
    exists_nontrivial_critical_point_energyFunctional hpart αImp hC1 hH1 hH2 p hH3
  let e := TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hpart.horizon_pos
  refine ⟨e.symm g, fun h0 ↦ hg_ne (e.symm.injective (h0.trans (map_zero e.symm).symm)), ?_⟩
  exact (isWeakSolution_intervalGradientCLE_symm_iff hpart αImp hC1 hH1 p g).mpr hg_crit

/-! ### 3. Joint intended-domain non-vacuity witness -/

/-- **Joint non-vacuity witness on a non-degenerate perturbed impulsive problem.** On $[0, 1]$
with $N = 1$ impulse ($s_0 = 0 < t_1 = 1/4 < s_1 = 1/2 < t_2 = 1$), distinct impulse derivatives
$\alpha_0 = 1/100 \ne -1/100 = \alpha_1$, super-quadratic/sub-quadratic potential
$F_i(\tau, x) = \frac{1}{100} x^4$ ($\mu_i = 3 > 2$), and nonzero perturbation
$p(\tau) = \frac{1}{100} \ne 0$, all standing assumptions and `(H1)`–`(H3)` hold jointly, $u = 0$
is not a weak solution, and `theorem_1_2_exists_weak_solution` yields a nontrivial weak solution. -/
theorem exists_joint_H1_H2_H3_nontrivial_witness :
    let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    let t : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 / 4 else 1
    let αImp : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 100 else -(1 / 100)
    let F : ℕ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 100 : ℝ) * x ^ 4
    let p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (memLp_const (1 / 100 : ℝ)).toLp (fun _ ↦ (1 / 100 : ℝ))
    IsImpulsivePartition 1 1 s t ∧
      IsCaratheodoryC1 1 s t F ∧
      AssumptionH1 1 s t F ∧
      AssumptionH2 1 s t F ∧
      AssumptionH3 1 1 s t αImp F p ∧
      ¬ IsWeakSolution 1 (zero_lt_one' ℝ) s t αImp F p 0 ∧
      ∃ u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        u ≠ 0 ∧ IsWeakSolution 1 (zero_lt_one' ℝ) s t αImp F p u := by
  intro s t αImp F p
  have hpart : IsImpulsivePartition 1 1 s t := by
    refine ⟨by simp [s], by simp [t], ?_, ?_⟩
    · intro i hi; interval_cases i <;> norm_num [s, t]
    · intro i hi
      obtain rfl : i = 1 := by rw [Finset.mem_Icc] at hi; omega
      norm_num [s, t]
  have hC1 : IsCaratheodoryC1 1 s t F := fun _ _ ↦
    ⟨fun _ ↦ aestronglyMeasurable_const,
      Eventually.of_forall fun _ ↦ contDiff_const.mul (contDiff_id.pow 4)⟩
  have hH1 : AssumptionH1 1 s t F := by
    refine ⟨fun r ↦ (1 / 100 : ℝ) * (r ^ 4 + 4 * r ^ 3), fun _ ↦ 1,
      by fun_prop, fun r hr ↦ by positivity, fun _ _ ↦ ?_⟩
    refine ⟨integrableOn_const (by simp), Eventually.of_forall fun _ ↦ ?_⟩
    refine ⟨zero_le_one, by simp [F], fun x ↦ ?_⟩
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 100 : ℝ) * z ^ 4) ((1 / 100 : ℝ) * (4 * x ^ 3)) x := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
        ((hasDerivAt_pow 4 x).const_mul (1 / 100 : ℝ))
    have hx4 : |x ^ 4| = |x| ^ 4 := abs_pow x 4
    have hx3 : |x ^ 3| = |x| ^ 3 := abs_pow x 3
    have hx4_nn : 0 ≤ |x| ^ 4 := pow_nonneg (abs_nonneg x) 4
    have hx3_nn : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
    refine ⟨?_, ?_⟩
    · dsimp only [F]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), hx4, mul_one]
      nlinarith
    · rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), hx3, mul_one]
      nlinarith
  have hH2 : AssumptionH2 1 s t F := by
    refine ⟨fun _ ↦ 3, fun _ _ ↦ ⟨by norm_num, Eventually.of_forall fun _ x hx ↦ ?_⟩⟩
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 100 : ℝ) * z ^ 4) ((1 / 100 : ℝ) * (4 * x ^ 3)) x := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
        ((hasDerivAt_pow 4 x).const_mul (1 / 100 : ℝ))
    have hx4_pos : 0 < x ^ 4 := by have := sq_pos_of_ne_zero hx; nlinarith
    rw [hd.deriv]
    dsimp only [F]
    exact ⟨by nlinarith, by nlinarith⟩
  have hH3 : AssumptionH3 1 1 s t αImp F p := by
    rw [assumptionH3_iff, perturbationThreshold_def]
    have hβ_eq : embeddingConst 1 = Real.pi⁻¹ + 1 := by
      rw [embeddingConst_eq_sqrt_mul (zero_lt_one' ℝ), Real.sqrt_one, one_mul]
    have hβ_pos : 0 < embeddingConst 1 := embeddingConst_pos (zero_lt_one' ℝ)
    have hβ_lt : embeddingConst 1 < 3 / 2 := by
      rw [hβ_eq]
      have : Real.pi⁻¹ < 1 / 2 := by
        simpa using one_div_lt_one_div_of_lt (zero_lt_two (α := ℝ))
          (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)
      linarith
    have hβ_sq_lt : (embeddingConst 1) ^ 2 < 9 / 4 := by nlinarith
    have h1_8 : (1 : ℝ) / 18 < 1 / (8 * (embeddingConst 1) ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have himp_sum : (∑ i ∈ Finset.Icc 1 1, |αImp (i - 1) - αImp i|) = 1 / 50 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, αImp, ↓reduceIte,
        one_ne_zero]
      norm_num
    have hmax_sum :
        (∑ i ∈ Finset.range 2, ∫ τ in Ioc (s i) (t (i + 1)), unitSphereMax (F i) τ) =
          3 / 400 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hM : ∀ i τ, unitSphereMax (F i) τ = 1 / 100 := fun i τ ↦ by
        rw [unitSphereMax_eq_max]; norm_num [F]
      simp only [hM, integral_const, Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioc,
        smul_eq_mul]
      norm_num [s, t]
    have hp_norm : ‖p‖ ≤ 1 / 100 := by
      dsimp only [p]
      rw [Lp.norm_toLp]
      have hmeas : volume.restrict (Ioo (0 : ℝ) 1) univ = 1 := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
      rw [eLpNorm_const (1 / 100 : ℝ) (by norm_num) (by simp), hmeas,
        ENNReal.one_rpow, mul_one, toReal_eNorm]
      norm_num [Real.norm_eq_abs]
    have hpert_le :
        (∑ i ∈ Finset.range 2, Real.sqrt (t (i + 1) - s i) * ‖p‖) ≤ 2 * (1 / 100) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hs0 : Real.sqrt (t 1 - s 0) ≤ 1 := by
        rw [Real.sqrt_le_one]; norm_num [s, t]
      have hs1 : Real.sqrt (t 2 - s 1) ≤ 1 := by
        rw [Real.sqrt_le_one]; norm_num [s, t]
      nlinarith [norm_nonneg p]
    linarith
  have hnot_zero : ¬ IsWeakSolution 1 (zero_lt_one' ℝ) s t αImp F p 0 := by
    intro h0
    let w := TauCeti.D1p0.subintervalUnitMode (zero_lt_one' ℝ) (le_rfl : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    let e := TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (zero_lt_one' ℝ)
    let v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := e.symm w
    have hweak := h0 v
    have hgrad0 :
        TauCeti.W1p.gradient
          ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
            TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 := by
      rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
    have hint0 :
        (∫ τ in (0 : ℝ)..1,
          TauCeti.W1p.gradient
            ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
              TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) τ *
            TauCeti.W1p.gradient
              (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) τ) = 0 := by
      rw [hgrad0, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine (setIntegral_congr_ae measurableSet_Ioo ?_).trans (integral_zero _ _)
      exact (ae_restrict_iff' measurableSet_Ioo).mp
        ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).mono fun τ hτ ↦ by
          rw [hτ, Pi.zero_apply, zero_mul])
    rw [hint0, neg_zero, zero_add] at hweak
    have hv_rep : ∀ x : Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
            (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x =
          TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w x := fun x ↦
      intervalRepresentativeL_intervalGradientCLE_symm (zero_lt_one' ℝ) w ▸ rfl
    have hvt1 : TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
        (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
        (projIcc 0 1 zero_le_one (t 1)) = 0 := by
      rw [hv_rep, projIcc_of_mem zero_le_one (by norm_num [t] : t 1 ∈ Icc (0 : ℝ) 1)]
      exact TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem
        (zero_lt_one' ℝ) le_rfl (by norm_num) (by norm_num) _ (by norm_num [t])
    have hvt2 : TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
        (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
        (projIcc 0 1 zero_le_one (t 2)) = 0 := by
      rw [hv_rep, projIcc_of_mem zero_le_one (by norm_num [t] : t 2 ∈ Icc (0 : ℝ) 1)]
      exact TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem
        (zero_lt_one' ℝ) le_rfl (by norm_num) (by norm_num) _ (by norm_num [t])
    simp only [Finset.Icc_self, Finset.sum_singleton, hvt1, mul_zero] at hweak
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hweak
    have hF0 : ∀ i τ, deriv (F i τ) 0 = 0 := fun i τ ↦ by
      have hd : HasDerivAt (F i τ) ((1 / 100 : ℝ) * (4 * (0 : ℝ) ^ 3)) 0 := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
          ((hasDerivAt_pow 4 (0 : ℝ)).const_mul (1 / 100 : ℝ))
      rw [hd.deriv]; norm_num
    have hseg1 : (∫ τ in Ioc (s 1) (t 2),
        (deriv (F 1 τ)
            (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                  TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (projIcc 0 1 zero_le_one τ) -
              TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                  TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                (projIcc 0 1 zero_le_one (t 2))) + (p : ℝ → ℝ) τ) *
          (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
              (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (projIcc 0 1 zero_le_one τ) -
            TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
              (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
              (projIcc 0 1 zero_le_one (t 2)))) =
        0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      rw [hvt2, sub_zero, hv_rep, projIcc_of_mem zero_le_one (by simp [s, t] at hτ; constructor <;>
        linarith [hτ.1, hτ.2])]
      have hout : τ ∉ Ioo (0 : ℝ) (1 / 4) := fun h ↦ by simp [s] at hτ; linarith [hτ.1, h.2]
      rw [TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem
        (zero_lt_one' ℝ) le_rfl (by norm_num) (by norm_num) _ hout, mul_zero]
    rw [hseg1, add_zero, eq_comm, neg_eq_zero] at hweak
    have hseg0_pos : 0 < ∫ τ in Ioc (s 0) (t 1),
        (deriv (F 0 τ)
            (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                  TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (projIcc 0 1 zero_le_one τ) -
              TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                  TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                (projIcc 0 1 zero_le_one (t 1))) +
          (p : ℝ → ℝ) τ) *
        (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
            (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (projIcc 0 1 zero_le_one τ) -
          TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
            (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
            (projIcc 0 1 zero_le_one (t 1))) := by
      have hp_ae : (p : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (s 0) (t 1))] fun _ ↦ 1 / 100 := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by simp [s]) (by norm_num [t]))
          ((memLp_const (1 / 100 : ℝ)).coeFn_toLp)
      have hcongr :
          (∫ τ in Ioc (s 0) (t 1),
            (deriv (F 0 τ)
                (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                    ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                    (projIcc 0 1 zero_le_one τ) -
                  TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                    ((0 : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
                      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                    (projIcc 0 1 zero_le_one (t 1))) + (p : ℝ → ℝ) τ) *
              (TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                  (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                  (projIcc 0 1 zero_le_one τ) -
                TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ)
                  (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
                  (projIcc 0 1 zero_le_one (t 1)))) =
          ∫ τ in Ioc (s 0) (t 1),
            (1 / 100 : ℝ) *
              TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w
                (projIcc 0 1 zero_le_one τ) := by
        refine integral_congr_ae ?_
        filter_upwards [hp_ae] with τ hpτ
        simp only [ZeroMemClass.coe_zero, map_zero, ContinuousMap.zero_apply, sub_zero, hF0,
          zero_add, hpτ, hvt1, hv_rep]
      rw [hcongr]
      have hcont_w : Continuous (fun τ : ℝ ↦
          TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w (projIcc 0 1 zero_le_one τ)) :=
        (TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w).continuous.comp continuous_projIcc
      have hint_w : IntegrableOn
          (fun τ : ℝ ↦ (1 / 100 : ℝ) *
            TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w (projIcc 0 1 zero_le_one τ))
          (Ioc (s 0) (t 1)) volume :=
        (continuous_const.mul hcont_w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      let m : Icc (0 : ℝ) 1 := ⟨1 / 8, by norm_num⟩
      have hm_pos : 0 < TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w m := by
        have hmid := TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_midpoint
          (zero_lt_one' ℝ) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
        have hm_eq : (⟨((0 : ℝ) + 1 / 4) / 2, ⟨by norm_num, by norm_num⟩⟩ : Icc (0 : ℝ) 1) = m := by
          ext; norm_num [m]
        rw [hm_eq] at hmid
        rw [hmid]
        positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((Metric.tendsto_nhds.mp (hcont_w.tendsto m.1))
          (TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w m / 2) (half_pos hm_pos))
      let c : ℝ := max (s 0) (m.1 - δ / 2)
      let d : ℝ := min (t 1) (m.1 + δ / 2)
      have hsc : s 0 ≤ c := le_max_left _ _
      have hdt1 : d ≤ t 1 := min_le_left _ _
      have hc_ge : m.1 - δ / 2 ≤ c := le_max_right _ _
      have hd_le : d ≤ m.1 + δ / 2 := min_le_right _ _
      have hm_val : m.1 = 1 / 8 := rfl
      have hδ_pos' : 0 < δ := hδ_pos
      have hcd : c < d := by
        dsimp only [c, d, s, t]
        simp only [hm_val, ↓reduceIte, le_rfl]
        have hhalf : 0 < δ / 2 := half_pos hδ_pos'
        exact lt_min
          (max_lt (by norm_num) (sub_lt_iff_lt_add.mpr (by linarith)))
          (max_lt (add_pos (by norm_num : (0 : ℝ) < 1 / 8) hhalf)
            (sub_lt_iff_lt_add.mpr (by linarith)))
      have hae_cd : ∀ᵐ τ ∂volume.restrict (Ioc c d),
          0 < (1 / 100 : ℝ) *
            TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w
              (projIcc 0 1 zero_le_one τ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [mem_Ioc] at hτ
        have hdist : dist τ m.1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have hlo : m.1 - δ < τ :=
            (sub_lt_sub_left (half_lt_self hδ_pos') m.1).trans (hc_ge.trans_lt hτ.1)
          exact ⟨neg_lt_sub_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp hlo),
            (sub_le_iff_le_add'.mpr (hτ.2.trans hd_le)).trans_lt (half_lt_self hδ_pos')⟩
        have hnear := hδ hdist
        rw [Real.dist_eq, projIcc_of_mem zero_le_one m.2] at hnear
        have hw_p : 0 < TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w
            (projIcc 0 1 zero_le_one τ) := by linarith [(abs_lt.mp hnear).1]
        positivity
      have hw_ae :
          ((w : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ)
            =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
              fun r ↦ (Real.sqrt ((1 / 4 : ℝ) - 0))⁻¹ *
                ((Ioo (0 : ℝ) (((0 : ℝ) + 1 / 4) / 2)).indicator 1 r -
                  (Ioo (((0 : ℝ) + 1 / 4) / 2) (1 / 4)).indicator 1 r) := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact TauCeti.D1p0.coe_subintervalUnitMode_ae (zero_lt_one' ℝ) (le_rfl : (0 : ℝ) ≤ 0)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hsub_le : ∫ τ in Ioc c d,
          (1 / 100 : ℝ) *
            TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w (projIcc 0 1 zero_le_one τ) ≤
          ∫ τ in Ioc (s 0) (t 1),
            (1 / 100 : ℝ) *
              TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) w
                (projIcc 0 1 zero_le_one τ) := by
        refine setIntegral_mono_set hint_w ?_ (Ioc_subset_Ioc hsc hdt1).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        dsimp only [Pi.zero_apply]
        have hτ01 : τ ∈ Icc (0 : ℝ) 1 := by
          simp [s, t] at hτ; constructor <;> linarith [hτ.1, hτ.2]
        rw [projIcc_of_mem zero_le_one hτ01]
        refine mul_nonneg (by norm_num) ?_
        rcases le_or_gt τ (1 / 8) with hτ_le | hτ_gt
        · rw [TauCeti.D1p0.intervalRepresentativeL_apply, intervalIntegral.integral_of_le hτ01.1]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hτ01.2) hw_ae,
            ae_restrict_mem measurableSet_Ioc] with r hr hrmem
          dsimp only [Pi.zero_apply]
          rw [hr]
          have hnot2 : r ∉ Ioo (((0 : ℝ) + 1 / 4) / 2) (1 / 4) := fun h ↦ by
            linarith [h.1, hrmem.2, hτ_le]
          rw [indicator_of_notMem hnot2, sub_zero]
          by_cases h1 : r ∈ Ioo (0 : ℝ) (((0 : ℝ) + 1 / 4) / 2)
          · rw [indicator_of_mem h1, Pi.one_apply, sub_zero]
            exact mul_nonneg (by positivity) zero_le_one
          · rw [indicator_of_notMem h1, sub_self, mul_zero]
        · have hsub_eq := TauCeti.D1p0.intervalRepresentativeL_sub_eq (zero_lt_one' ℝ) w
            ⟨τ, hτ01⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
          rw [TauCeti.D1p0.intervalRepresentativeL_right, zero_sub, neg_eq_iff_eq_neg] at hsub_eq
          rw [hsub_eq, intervalIntegral.integral_of_le hτ01.2, ← integral_neg]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hτ01.1) hw_ae,
            ae_restrict_mem measurableSet_Ioc] with r hr hrmem
          dsimp only [Pi.zero_apply, Pi.neg_apply]
          rw [hr]
          have hnot1 : r ∉ Ioo (0 : ℝ) (((0 : ℝ) + 1 / 4) / 2) := fun h ↦ by
            linarith [h.2, hrmem.1, hτ_gt]
          rw [indicator_of_notMem hnot1, zero_sub, mul_neg, neg_neg]
          by_cases h2 : r ∈ Ioo (((0 : ℝ) + 1 / 4) / 2) (1 / 4)
          · rw [indicator_of_mem h2, Pi.one_apply]
            exact mul_nonneg (by positivity) zero_le_one
          · rw [indicator_of_notMem h2, mul_zero]
      exact (pos_setIntegral_Ioc_of_ae_pos hcd (hint_w.mono_set (Ioc_subset_Ioc hsc hdt1))
        hae_cd).trans_le hsub_le
    linarith
  exact ⟨hpart, hC1, hH1, hH2, hH3, hnot_zero,
    theorem_1_2_exists_weak_solution hpart αImp hC1 hH1 hH2 p hH3⟩

end Papers.arxiv_2103_16114

end
