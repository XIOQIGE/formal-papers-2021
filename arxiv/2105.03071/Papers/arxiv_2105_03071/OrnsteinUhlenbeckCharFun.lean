module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.OrnsteinUhlenbeckPathwise

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic Functions and Independence for Lévy-Driven OU Processes (`arXiv:2105.03071`)

Lean 4 formalization of the distributional and characteristic-function theory for Lévy-driven
Ornstein–Uhlenbeck processes in Section 2.3 of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>):
1. **Measurability, increment stationarity, and independence**: measurability of
   `ouIncrement`, `ouIntegralProcess`, and `ouProcess`, stationary innovation law
   `identDistrib_ouIncrement`, and state-innovation independence `indepFun_ouProcess_ouIncrement`.
2. **Log-characteristic function of Lévy-driven OU processes**: summation-by-parts discretization
   (`ouDiscCoeff`, `ouRightApprox_eq_sum_ouDiscCoeff`), cumulant formula
   $\mathbb{E}[e^{i u X(t)}] = \exp(i u x_0 e^{-bt} + \int_0^t \psi_L(u e^{-br})\,dr)$, and
   independent-initial-condition factorization (`charFun_ouIntegralProcess`,
   `charFun_ouProcess_given_init`, `charFun_ouProcess_map_of_indep`, `charFun_ouProcess_of_indep`).

## Main declarations

* `Papers.arxiv_2105_03071.measurable_ouIncrement`,
  `Papers.arxiv_2105_03071.measurable_ouIntegralProcess`,
  `Papers.arxiv_2105_03071.measurable_ouProcess`,
  `Papers.arxiv_2105_03071.identDistrib_ouIncrement`,
  `Papers.arxiv_2105_03071.indepFun_ouProcess_ouIncrement`.
* `Papers.arxiv_2105_03071.ouDiscCoeff`, `Papers.arxiv_2105_03071.ouDiscCoeff_def`,
  `Papers.arxiv_2105_03071.ouRightApprox_eq_sum_ouDiscCoeff`,
  `Papers.arxiv_2105_03071.tendsto_ou_charExp_riemannSum`,
  `Papers.arxiv_2105_03071.charFun_ouIntegralProcess`,
  `Papers.arxiv_2105_03071.charFun_ouProcess_given_init`,
  `Papers.arxiv_2105_03071.charFun_ouProcess_map_of_indep`,
  `Papers.arxiv_2105_03071.charFun_ouProcess_of_indep`.

## Source correspondence

`arXiv:2105.03071v1` (`Sabino_NCTS.tex`, Section 2.3 `\label{sub:sec:ou:ts}`, lines 363–420):
`\label{eq:sol:OU}`, and `\label{eq:lch:ou}`.

## Formalization Notes

None (see `Papers/arxiv_2105_03071/OrnsteinUhlenbeck.lean` and
`Papers/arxiv_2105_03071/README.md` (`## Formalization Notes`) for the erratum in Section 2.3).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Measurability, Increment Stationarity, and Independence -/

section StochasticOU

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Measurability of `ouIncrement b L s t` for `0 ≤ s ≤ t` when `L` is a Lévy process. -/
theorem measurable_ouIncrement (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable (ouIncrement b L s t) := by
  have hjoint : Measurable (fun p : Ω × ℝ ↦
      Real.exp (-b * (t - p.2)) * (L (max p.2 0) p.1 - L s p.1)) :=
    (by fun_prop : Measurable fun p : Ω × ℝ ↦ Real.exp (-b * (t - p.2))).mul
      (hL.measurable_uncurry.sub ((hL.measurable_eval hs).comp measurable_fst))
  have hint_meas := (hjoint.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc s t))).measurable
  have heq : (fun ω : Ω ↦ ∫ r in s..t, Real.exp (-b * (t - r)) * (L r ω - L s ω)) =
      fun ω : Ω ↦ ∫ r in Ioc s t, Real.exp (-b * (t - r)) * (L (max r 0) ω - L s ω) := by
    ext ω; rw [intervalIntegral.integral_of_le hst]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [max_eq_left (hs.trans hr.1.le)]
  rw [show ouIncrement b L s t = fun ω ↦
      (L t ω - L s ω) - b * ∫ r in Ioc s t, Real.exp (-b * (t - r)) * (L (max r 0) ω - L s ω) from
    funext fun ω ↦ by rw [ouIncrement_def]; congr 1; congr 1; exact congr_fun heq ω]
  exact ((hL.measurable_eval (hs.trans hst)).sub (hL.measurable_eval hs)).sub
    (measurable_const.mul hint_meas)

/-- Measurability of `ouIntegralProcess b L t` for `0 ≤ t` when `L` is a Lévy process. -/
theorem measurable_ouIntegralProcess (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (ouIntegralProcess b L t) := by
  rw [show ouIntegralProcess b L t = ouIncrement b L 0 t from
    funext fun ω ↦ (ouIncrement_zero_left b (hL.zero_apply ω) t).symm]
  exact measurable_ouIncrement b hL le_rfl ht

/-- Measurability of `ouProcess b X₀ L t` for `0 ≤ t` when `X₀` is measurable and `L` is a Lévy
process. -/
theorem measurable_ouProcess (b : ℝ) {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) {L : ℝ → Ω → ℝ}
    (hL : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (ouProcess b X₀ L t) :=
  (hX₀.mul_const _).add (measurable_ouIntegralProcess b hL ht)

private lemma measurable_cexp_I_mul {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (u : ℝ) :
    Measurable (fun x : α ↦ Complex.exp (Complex.I * (u : ℂ) * (f x : ℂ))) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

private lemma charFun_map_eq_integral_cexp {X : Ω → ℝ} (hXm : Measurable X) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂P := by
  rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp (by ring))

private lemma tendsto_integral_exp_I_mul [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZm : ∀ n, Measurable (Z n)) (hZlim : ∀ ω, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z₀ ω)))
    (u : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Z n ω : ℂ)) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Z₀ ω : ℂ)) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_cexp_I_mul (hZm n) u).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [show Complex.I * (u : ℂ) * (Z n ω : ℂ) = ((u * Z n ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    (ae_of_all _ fun ω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hZlim ω))))

private lemma identDistrib_of_tendsto {X Y : ℕ → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
    [IsProbabilityMeasure P] (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX₀m : Measurable X₀) (hY₀m : Measurable Y₀) (hid : ∀ n, IdentDistrib (X n) (Y n) P P)
    (hXlim : ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)))
    (hYlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) : IdentDistrib X₀ Y₀ P P := by
  refine ⟨hX₀m.aemeasurable, hY₀m.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have h1 := (tendsto_integral_exp_I_mul hXm hXlim u).congr
    fun n ↦ (charFun_map_eq_integral_cexp (P := P) (hXm n) u).symm
  have h2 := (tendsto_integral_exp_I_mul hYm hYlim u).congr
    fun n ↦ (charFun_map_eq_integral_cexp (P := P) (hYm n) u).symm
  rw [show (fun n ↦ charFun (P.map (X n)) u) = fun n ↦ charFun (P.map (Y n)) u from
    funext fun n ↦ by rw [(hid n).map_eq]] at h1
  rw [charFun_map_eq_integral_cexp (P := P) hX₀m u, charFun_map_eq_integral_cexp (P := P) hY₀m u]
  exact tendsto_nhds_unique h1 h2

private lemma indepFun_of_tendsto {X Y : ℕ → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
    [IsProbabilityMeasure P] (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX₀m : Measurable X₀) (hY₀m : Measurable Y₀) (hind : ∀ n, IndepFun (X n) (Y n) P)
    (hXlim : ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)))
    (hYlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) : IndepFun X₀ Y₀ P := by
  rw [indepFun_iff_charFun_prod hX₀m.aemeasurable hY₀m.aemeasurable]
  intro t
  let u : ℝ := t.ofLp.1; let v : ℝ := t.ofLp.2
  have hjoint (A B : Ω → ℝ) (hAm : Measurable A) (hBm : Measurable B) :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (A ω, B ω))) t =
        ∫ ω, Complex.exp (Complex.I * (1 : ℝ) * ((u * A ω + v * B ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp ?_)
    have hinner : inner ℝ (WithLp.toLp 2 (A ω, B ω)) t = A ω * u + B ω * v := by
      simp [WithLp.prod_inner_apply, u, v, mul_comm]
    rw [hinner]; push_cast; ring
  have hlim_joint := (tendsto_integral_exp_I_mul
    (fun n ↦ (hXm n).const_mul u |>.add ((hYm n).const_mul v))
    (fun ω ↦ ((hXlim ω).const_mul u).add ((hYlim ω).const_mul v)) 1).congr
    fun n ↦ (hjoint (X n) (Y n) (hXm n) (hYm n)).symm
  rw [show (fun n ↦ charFun (P.map (fun ω ↦ WithLp.toLp 2 (X n ω, Y n ω))) t) =
      fun n ↦ charFun (P.map (X n)) u * charFun (P.map (Y n)) v from
    funext fun n ↦ (indepFun_iff_charFun_prod (hXm n).aemeasurable (hYm n).aemeasurable).mp
      (hind n) t] at hlim_joint
  rw [hjoint X₀ Y₀ hX₀m hY₀m, charFun_map_eq_integral_cexp (P := P) hX₀m u,
    charFun_map_eq_integral_cexp (P := P) hY₀m v]
  exact tendsto_nhds_unique hlim_joint
    (((tendsto_integral_exp_I_mul hXm hXlim u).congr
        fun n ↦ (charFun_map_eq_integral_cexp (P := P) (hXm n) u).symm).mul
      ((tendsto_integral_exp_I_mul hYm hYlim v).congr
        fun n ↦ (charFun_map_eq_integral_cexp (P := P) (hYm n) v).symm))

/-- Stationary distribution of Ornstein–Uhlenbeck innovations: for `0 ≤ s ≤ t` and any Lévy
process `L`, `ouIncrement b L s t` has the same distribution as `ouIntegralProcess b L (t - s)`. -/
theorem identDistrib_ouIncrement (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (ouIncrement b L s t) (ouIntegralProcess b L (t - s)) P P := by
  have hP := hL.isProbabilityMeasure
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [sub_self]
    refine ⟨(measurable_ouIncrement b hL hs le_rfl).aemeasurable,
      (measurable_ouIntegralProcess b hL le_rfl).aemeasurable,
      Measure.map_congr (ae_of_all _ fun ω ↦ by simp [ouIntegralProcess_zero b (hL.zero_apply ω)])⟩
  · let T : ℝ := t - s
    have hT : 0 < T := sub_pos.mpr hlt
    let gS (n : ℕ) := linGrid s T hs hT.le n
    let g0 (n : ℕ) := linGrid 0 T le_rfl hT.le n
    let ΔS (n : ℕ) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
      L (gS n ((i : ℕ) + 1) : ℝ) ω - L (gS n (i : ℕ) : ℝ) ω
    let Δ0 (n : ℕ) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
      L (g0 n ((i : ℕ) + 1) : ℝ) ω - L (g0 n (i : ℕ) : ℝ) ω
    let Ψ (n : ℕ) (v : Fin (n + 1) → ℝ) : ℝ :=
      ouRightApprox b T n (fun k ↦ ∑ j ∈ Finset.univ.filter (· ≤ k), v j)
    have hΨ_meas (n : ℕ) : Measurable (Ψ n) := (measurable_ouRightApprox b T n).comp
      (Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hid_n (n : ℕ) :
        IdentDistrib (Ψ n ∘ fun ω i ↦ ΔS n i ω) (Ψ n ∘ fun ω i ↦ Δ0 n i ω) P P := by
      have hindS := hL.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ gS n k)
        (fun _ _ hij ↦ monotone_linGrid s T hs hT.le n hij)
      have hind0 := hL.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g0 n k)
        (fun _ _ hij ↦ monotone_linGrid 0 T le_rfl hT.le n hij)
      have hstep_eq (i : Fin (n + 1)) :
          (gS n ((i : ℕ) + 1) : ℝ) - (gS n (i : ℕ) : ℝ) =
            (g0 n ((i : ℕ) + 1) : ℝ) - (g0 n (i : ℕ) : ℝ) := by
        dsimp only [gS, g0]
        rw [coe_linGrid, coe_linGrid, coe_linGrid, coe_linGrid]; push_cast; ring
      have hlaw (i : Fin (n + 1)) : HasLaw (ΔS n i) (P.map (Δ0 n i)) P := by
        refine ⟨((hL.measurable_eval (gS n _).2).sub
          (hL.measurable_eval (gS n _).2)).aemeasurable, ?_⟩
        have hidS : P.map (fun ω ↦ L (gS n ((i : ℕ) + 1) : ℝ) ω - L (gS n (i : ℕ) : ℝ) ω) =
            P.map (L ((gS n ((i : ℕ) + 1) : ℝ) - (gS n (i : ℕ) : ℝ))) :=
          (hL.identDistrib_sub (gS n (i : ℕ)).2
            (NNReal.coe_le_coe.mpr (monotone_linGrid s T hs hT.le n (Nat.le_succ i)))).map_eq
        have hid0 : P.map (fun ω ↦ L (g0 n ((i : ℕ) + 1) : ℝ) ω - L (g0 n (i : ℕ) : ℝ) ω) =
            P.map (L ((g0 n ((i : ℕ) + 1) : ℝ) - (g0 n (i : ℕ) : ℝ))) :=
          (hL.identDistrib_sub (g0 n (i : ℕ)).2
            (NNReal.coe_le_coe.mpr (monotone_linGrid 0 T le_rfl hT.le n (Nat.le_succ i)))).map_eq
        change P.map (fun ω ↦ L (gS n ((i : ℕ) + 1) : ℝ) ω - L (gS n (i : ℕ) : ℝ) ω) =
          P.map (fun ω ↦ L (g0 n ((i : ℕ) + 1) : ℝ) ω - L (g0 n (i : ℕ) : ℝ) ω)
        rw [hidS, hid0, hstep_eq i]
      exact ((hindS.hasLaw_pi hlaw).identDistrib
        (hind0.hasLaw_pi fun i ↦ ⟨((hL.measurable_eval (g0 n _).2).sub
          (hL.measurable_eval (g0 n _).2)).aemeasurable, rfl⟩)).comp (hΨ_meas n)
    refine identDistrib_of_tendsto (fun n ↦ (hΨ_meas n).comp
        (Measurable.of_eval fun i ↦ (hL.measurable_eval (gS n _).2).sub
          (hL.measurable_eval (gS n _).2)))
      (fun n ↦ (hΨ_meas n).comp
        (Measurable.of_eval fun i ↦ (hL.measurable_eval (g0 n _).2).sub
          (hL.measurable_eval (g0 n _).2)))
      (measurable_ouIncrement b hL hs hlt.le) (measurable_ouIntegralProcess b hL hT.le) hid_n
      (fun ω ↦ (tendsto_ouRightApprox_ouIncrement b (hL.isCadlag ω) hs hlt).congr fun n ↦ ?_)
      (fun ω ↦ (tendsto_ouRightApprox_ouIntegralProcess b (hL.isCadlag ω) hT).congr fun n ↦ ?_)
    · dsimp only [Function.comp_apply, Ψ]
      change _ = ouRightApprox b T n (fun k ↦ ∑ j ∈ Finset.univ.filter (· ≤ k), ΔS n j ω)
      dsimp only [ΔS]; simp_rw [sum_filter_le_sub (gS n) L ω n]
      congr 1; ext k; dsimp only [gS, T]; rw [coe_linGrid, coe_linGrid]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
    · dsimp only [Function.comp_apply, Ψ]
      change _ = ouRightApprox b T n (fun k ↦ ∑ j ∈ Finset.univ.filter (· ≤ k), Δ0 n j ω)
      dsimp only [Δ0]; simp_rw [sum_filter_le_sub (g0 n) L ω n]
      congr 1; ext k
      have h0 : L (g0 n 0 : ℝ) ω = 0 := by
        have hg0 : (g0 n 0 : ℝ) = 0 := by dsimp only [g0]; rw [coe_linGrid]; ring
        rw [hg0, hL.zero_apply ω]
      rw [h0, sub_zero]; dsimp only [g0, T]; rw [coe_linGrid, zero_add]; push_cast; rfl

private lemma indepFun_add_left_of_indepFun_prod {X U V : Ω → ℝ} [IsProbabilityMeasure P]
    (hXm : Measurable X) (hUm : Measurable U) (hVm : Measurable V)
    (hX_UV : IndepFun X (fun ω ↦ (U ω, V ω)) P) (hUV : IndepFun U V P) :
    IndepFun (fun ω ↦ X ω + U ω) V P := by
  have hadd_m : Measurable (fun ω ↦ X ω + U ω) := hXm.add hUm
  rw [indepFun_iff_charFun_prod hadd_m.aemeasurable hVm.aemeasurable]
  intro t
  let u : ℝ := t.ofLp.1; let v : ℝ := t.ofLp.2
  have hXU : IndepFun X U P := hX_UV.comp measurable_id measurable_fst
  have hf_meas : Measurable (fun x : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) := by
    fun_prop
  have hv_meas : Measurable (fun y : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) := by
    fun_prop
  have hg_meas : Measurable (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((u : ℂ) * (p.1 : ℂ) + (v : ℂ) * (p.2 : ℂ)))) := by fun_prop
  have h1 : charFun (P.map (fun ω ↦ WithLp.toLp 2 (X ω + U ω, V ω))) t =
      ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) *
        Complex.exp (Complex.I * ((u : ℂ) * (U ω : ℂ) + (v : ℂ) * (V ω : ℂ))) ∂P := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [WithLp.prod_inner_apply, Real.inner_apply, ← Complex.exp_add]
    congr 1; dsimp only [u, v]; push_cast; ring
  have h2 : (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) *
        Complex.exp (Complex.I * ((u : ℂ) * (U ω : ℂ) + (v : ℂ) * (V ω : ℂ))) ∂P) =
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂P) *
        ∫ ω, Complex.exp (Complex.I * ((u : ℂ) * (U ω : ℂ) + (v : ℂ) * (V ω : ℂ))) ∂P :=
    (hX_UV.comp hf_meas hg_meas).integral_fun_mul_eq_mul_integral
      (hf_meas.comp hXm).aestronglyMeasurable (hg_meas.comp (hUm.prodMk hVm)).aestronglyMeasurable
  have h3 : (∫ ω, Complex.exp (Complex.I * ((u : ℂ) * (U ω : ℂ) + (v : ℂ) * (V ω : ℂ))) ∂P) =
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (U ω : ℂ)) ∂P) *
        ∫ ω, Complex.exp (Complex.I * (v : ℂ) * (V ω : ℂ)) ∂P := by
    simpa only [Function.comp_apply, ← Complex.exp_add, mul_add, mul_assoc] using
      (hUV.comp hf_meas hv_meas).integral_fun_mul_eq_mul_integral
        (hf_meas.comp hUm).aestronglyMeasurable (hv_meas.comp hVm).aestronglyMeasurable
  have h4 : (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂P) *
        (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (U ω : ℂ)) ∂P) =
      charFun (P.map (fun ω ↦ X ω + U ω)) u := by
    rw [charFun_map_eq_integral_cexp (P := P) hadd_m u]
    simpa only [Function.comp_apply, ← Complex.exp_add, mul_add, mul_assoc,
      Complex.ofReal_add] using
      ((hXU.comp hf_meas hf_meas).integral_fun_mul_eq_mul_integral
        (hf_meas.comp hXm).aestronglyMeasurable (hf_meas.comp hUm).aestronglyMeasurable).symm
  rw [h1, h2, h3, ← mul_assoc, h4, charFun_map_eq_integral_cexp (P := P) hVm v]

private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (f (m + 1) - f m)) = f b - f a := by
  induction hab with
  | refl => simp
  | step h ih => rw [Finset.sum_Ico_succ_top h, ih]; ring

private lemma sum_attach_filter_Ico {M a b : ℕ} (hb : b ≤ M) (hab : a ≤ b)
    (S : Finset (Fin M)) (hS_lo : ∀ i ∈ S, a ≤ (i : ℕ))
    (hS_mem : ∀ m (hm : m < M), a ≤ m → m < b → (⟨m, hm⟩ : Fin M) ∈ S)
    (f : ℕ → ℝ) :
    (∑ j ∈ S.attach.filter (fun j ↦ (j.1 : ℕ) < b), (f ((j.1 : ℕ) + 1) - f (j.1 : ℕ))) =
      f b - f a := by
  have hsum : (∑ j ∈ S.attach.filter (fun j ↦ (j.1 : ℕ) < b), (f ((j.1 : ℕ) + 1) - f (j.1 : ℕ))) =
      ∑ m ∈ Finset.Ico a b, (f (m + 1) - f m) := by
    refine Finset.sum_bij (fun j _ ↦ (j.1 : ℕ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨hS_lo j.1 j.2, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨⟨m, hm'.2.trans_le hb⟩, hS_mem m (hm'.2.trans_le hb) hm'.1 hm'.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm'.2⟩, rfl⟩
  rw [hsum, sum_Ico_sub f hab]

/-- Independence of the current OU state `ouProcess b X₀ L s` and the future OU innovation
`ouIncrement b L s t` for `0 ≤ s ≤ t` when `X₀` is independent of the driving Lévy process `L`.
-/
theorem indepFun_ouProcess_ouIncrement (b : ℝ) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (ouProcess b X₀ L s) (ouIncrement b L s t) P := by
  have hP := hL.isProbabilityMeasure
  rcases hst.eq_or_lt with rfl | hlt
  · rw [show ouIncrement b L s s = fun _ ↦ 0 from funext (ouIncrement_self b L s)]
    exact indepFun_const_right _ 0
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [show ouProcess b X₀ L 0 = X₀ from funext fun ω ↦ ouProcess_zero b X₀ (hL.zero_apply ω),
      show ouIncrement b L 0 t = ouIntegralProcess b L t from
        funext fun ω ↦ ouIncrement_zero_left b (hL.zero_apply ω) t]
    let φ (n : ℕ) (w : ℝ≥0 → ℝ) : ℝ :=
      ouRightApprox b t n (fun k ↦ w ⟨((k : ℝ) + 1) * t / ((n : ℝ) + 1), by positivity⟩)
    have hφ_meas (n : ℕ) : Measurable (φ n) :=
      (measurable_ouRightApprox b t n).comp (Measurable.of_eval fun k ↦ measurable_pi_apply _)
    refine indepFun_of_tendsto (fun _ ↦ hX₀) (fun n ↦ (hφ_meas n).comp
        (Measurable.of_eval fun u ↦ hL.measurable_eval u.2))
      hX₀ (measurable_ouIntegralProcess b hL hlt.le)
      (fun n ↦ hind₀.comp measurable_id (hφ_meas n)) (fun _ ↦ tendsto_const_nhds)
      (fun ω ↦ tendsto_ouRightApprox_ouIntegralProcess b (hL.isCadlag ω) hlt)
  · let T₂ : ℝ := t - s
    have hT₂ : 0 < T₂ := sub_pos.mpr hlt
    let τ (n m : ℕ) : ℝ≥0 :=
      if m ≤ n + 1 then linGrid 0 s le_rfl hs_pos.le n m
      else linGrid s T₂ hs hT₂.le n (m - (n + 1))
    have hτ_le (n m : ℕ) (hm : m ≤ n + 1) : (τ n m : ℝ) ≤ s := by
      dsimp only [τ]; split_ifs
      rw [coe_linGrid, zero_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hcast : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm
      push_cast at hcast; exact (mul_le_mul_of_nonneg_right hcast hs_pos.le).trans_eq (mul_comm _ _)
    have hτ_mono (n : ℕ) : Monotone (τ n) := fun i j hij ↦ by
      by_cases hi : i ≤ n + 1 <;> by_cases hj : j ≤ n + 1
      · simp only [τ, hi, hj, ↓reduceIte]; exact monotone_linGrid 0 s le_rfl hs_pos.le n hij
      · rw [← NNReal.coe_le_coe]; refine (hτ_le n i hi).trans ?_
        dsimp only [τ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, coe_linGrid]
        exact le_add_of_nonneg_right (by positivity)
      · exfalso; omega
      · simp only [τ, hi, hj, ↓reduceIte]
        exact monotone_linGrid s T₂ hs hT₂.le n (Nat.sub_le_sub_right hij (n + 1))
    let S (n : ℕ) : Finset (Fin (2 * (n + 1))) := Finset.univ.filter (fun i ↦ (i : ℕ) < n + 1)
    let Tset (n : ℕ) : Finset (Fin (2 * (n + 1))) := Finset.univ.filter (fun i ↦ n + 1 ≤ (i : ℕ))
    let Δ (n : ℕ) (i : Fin (2 * (n + 1))) (ω : Ω) : ℝ :=
      L (τ n ((i : ℕ) + 1) : ℝ) ω - L (τ n (i : ℕ) : ℝ) ω
    let Φ₁ (n : ℕ) (v : S n → ℝ) : ℝ :=
      ouRightApprox b s n (fun k ↦
        ∑ j ∈ (S n).attach.filter (fun j ↦ (j.1 : ℕ) < (k : ℕ) + 1), v j)
    let Φ₂ (n : ℕ) (v : Tset n → ℝ) : ℝ :=
      ouRightApprox b T₂ n (fun k ↦
        ∑ j ∈ (Tset n).attach.filter (fun j ↦ (j.1 : ℕ) < (n + 1) + (k : ℕ) + 1), v j)
    have hΦ₁_meas (n : ℕ) : Measurable (Φ₁ n) := (measurable_ouRightApprox b s n).comp
      (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hΦ₂_meas (n : ℕ) : Measurable (Φ₂ n) := (measurable_ouRightApprox b T₂ n).comp
      (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    let U (n : ℕ) (ω : Ω) : ℝ := Φ₁ n (fun j ↦ Δ n j.1 ω)
    let V (n : ℕ) (ω : Ω) : ℝ := Φ₂ n (fun j ↦ Δ n j.1 ω)
    have hU_eq (n : ℕ) (ω : Ω) :
        U n ω = ouRightApprox b s n (fun k ↦ L (((k : ℝ) + 1) * s / ((n : ℝ) + 1)) ω) := by
      dsimp only [U, Φ₁]; congr 1; ext k
      have hk1 : (k : ℕ) + 1 ≤ n + 1 := Nat.succ_le_of_lt k.2
      rw [sum_attach_filter_Ico (by omega) (Nat.zero_le _) (S n) (fun _ _ ↦ Nat.zero_le _)
        (fun m _ _ hmb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmb.trans_le hk1⟩)
        (fun m ↦ L (τ n m : ℝ) ω)]
      have h0 : L (τ n 0 : ℝ) ω = 0 := by
        have hτ0 : (τ n 0 : ℝ) = 0 := by
          dsimp only [τ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h, coe_linGrid]; ring
        rw [hτ0, hL.zero_apply ω]
      have hk_val : (τ n ((k : ℕ) + 1) : ℝ) = ((k : ℝ) + 1) * s / ((n : ℝ) + 1) := by
        dsimp only [τ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h, coe_linGrid, zero_add]
        push_cast; rfl
      rw [h0, sub_zero, hk_val]
    have hV_eq (n : ℕ) (ω : Ω) :
        V n ω = ouRightApprox b (t - s) n
          (fun k ↦ L (s + ((k : ℝ) + 1) * (t - s) / ((n : ℝ) + 1)) ω - L s ω) := by
      dsimp only [V, Φ₂, T₂]; congr 1; ext k
      have hk2 : (n + 1) + (k : ℕ) + 1 ≤ 2 * (n + 1) := by have := k.2; omega
      rw [sum_attach_filter_Ico hk2 ((Nat.le_add_right (n + 1) k).trans (Nat.le_succ _)) (Tset n)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun m _ ham _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham⟩)
        (fun m ↦ L (τ n m : ℝ) ω)]
      have hs_val : (τ n (n + 1) : ℝ) = s := by
        dsimp only [τ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, coe_linGrid, zero_add]
        push_cast; field_simp
      have hk_val : (τ n ((n + 1) + (k : ℕ) + 1) : ℝ) =
          s + ((k : ℝ) + 1) * (t - s) / ((n : ℝ) + 1) := by
        have hnot : ¬ ((n + 1) + (k : ℕ) + 1 ≤ n + 1) := by omega
        have hsub : (n + 1) + (k : ℕ) + 1 - (n + 1) = (k : ℕ) + 1 := by omega
        dsimp only [τ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hsub, coe_linGrid]
        dsimp only [T₂]; push_cast; rfl
      rw [hs_val, hk_val]
    have hUV_n (n : ℕ) : IndepFun (U n) (V n) P :=
      ((hL.hasIndepIncrements (2 * (n + 1)) (fun i : Fin (2 * (n + 1) + 1) ↦ τ n i)
        (fun _ _ hij ↦ hτ_mono n hij)).indepFun_finset (S n) (Tset n)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1)
        (fun _ ↦ (hL.measurable_eval (τ n _).2).sub (hL.measurable_eval (τ n _).2))).comp
        (hΦ₁_meas n) (hΦ₂_meas n)
    have hX_UV_n (n : ℕ) : IndepFun (fun ω ↦ X₀ ω * Real.exp (-b * s))
        (fun ω ↦ (U n ω, V n ω)) P := by
      let ψ₁ (w : ℝ≥0 → ℝ) : ℝ :=
        ouRightApprox b s n (fun k ↦ w ⟨((k : ℝ) + 1) * s / ((n : ℝ) + 1), by positivity⟩)
      let ψ₂ (w : ℝ≥0 → ℝ) : ℝ :=
        ouRightApprox b (t - s) n (fun k ↦
          w ⟨s + ((k : ℝ) + 1) * (t - s) / ((n : ℝ) + 1), by positivity⟩ - w ⟨s, hs⟩)
      rw [show (fun ω ↦ (U n ω, V n ω)) = (fun w ↦ (ψ₁ w, ψ₂ w)) ∘ (fun ω (u : ℝ≥0) ↦ L u ω) from
        by ext ω <;> [exact hU_eq n ω; exact hV_eq n ω]]
      exact hind₀.comp (measurable_id.mul_const _)
        (((measurable_ouRightApprox b s n).comp
            (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
          ((measurable_ouRightApprox b (t - s) n).comp
            (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))))
    have hU_meas (n : ℕ) : Measurable (U n) := by
      rw [funext (hU_eq n)]; exact (measurable_ouRightApprox b s n).comp
        (Measurable.of_eval fun _ ↦ hL.measurable_eval (by positivity))
    have hV_meas (n : ℕ) : Measurable (V n) := by
      rw [funext (hV_eq n)]; exact (measurable_ouRightApprox b (t - s) n).comp (Measurable.of_eval
        fun _ ↦ (hL.measurable_eval (by positivity)).sub (hL.measurable_eval hs))
    refine indepFun_of_tendsto (fun n ↦ (hX₀.mul_const _).add (hU_meas n)) hV_meas
      (measurable_ouProcess b hX₀ hL hs) (measurable_ouIncrement b hL hs hlt.le)
      (fun n ↦ indepFun_add_left_of_indepFun_prod (hX₀.mul_const _) (hU_meas n) (hV_meas n)
        (hX_UV_n n) (hUV_n n))
      (fun ω ↦ ?_) (fun ω ↦ (tendsto_ouRightApprox_ouIncrement b (hL.isCadlag ω) hs hlt).congr
        (fun n ↦ (hV_eq n ω).symm))
    simp_rw [ouProcess_def]
    exact tendsto_const_nhds.add ((tendsto_ouRightApprox_ouIntegralProcess b (hL.isCadlag ω)
      hs_pos).congr (fun n ↦ (hU_eq n ω).symm))

end StochasticOU

/-! ### 2. Log-Characteristic Function of Lévy-Driven OU Processes -/

section CharFunOU

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private noncomputable def riemannIdx (t : ℝ) (n : ℕ) (r : ℝ) : Fin (n + 1) :=
  ⟨min (Nat.floor (r * ((n : ℝ) + 1) / t)) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Riemann-sum discretization weight for an Ornstein–Uhlenbeck stochastic convolution
on `[0, t]`. -/
@[expose] def ouDiscCoeff (b t : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
    (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))

/-- Defining equation for `Papers.arxiv_2105_03071.ouDiscCoeff`. -/
theorem ouDiscCoeff_def (b t : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    ouDiscCoeff b t n j = 1 - b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
      (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))) := rfl

omit [MeasurableSpace Ω] in
/-- Summation-by-parts (Abel summation) identity expressing the right-endpoint Riemann
approximation of `ouIntegralProcess b L t` as a weighted sum of increments with weights
`ouDiscCoeff b t n j`. -/
theorem ouRightApprox_eq_sum_ouDiscCoeff (b : ℝ) {L : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 < t) (n : ℕ)
    {ω : Ω} (hL0 : L 0 ω = 0) :
    ouRightApprox b t n (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω) =
      ∑ j : Fin (n + 1), ouDiscCoeff b t n j *
        (L (linGrid 0 t le_rfl ht.le n ((j : ℕ) + 1) : ℝ) ω -
          L (linGrid 0 t le_rfl ht.le n (j : ℕ) : ℝ) ω) := by
  let g := linGrid 0 t le_rfl ht.le n
  let Δ (j : Fin (n + 1)) : ℝ := L (g ((j : ℕ) + 1) : ℝ) ω - L (g (j : ℕ) : ℝ) ω
  let w (k : Fin (n + 1)) : ℝ :=
    (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))
  have h0 : L (g 0 : ℝ) ω = 0 := by
    have hg0 : (g 0 : ℝ) = 0 := by dsimp only [g]; rw [coe_linGrid]; ring
    rw [hg0, hL0]
  have hlast : L (((n : ℝ) + 1) * t / ((n : ℝ) + 1)) ω = ∑ j : Fin (n + 1), Δ j := by
    have h1 := sum_filter_le_sub g L ω n (Fin.last n)
    rw [show Finset.univ.filter (· ≤ Fin.last n) = (Finset.univ : Finset (Fin (n + 1))) by
      ext j; simp [Fin.le_last], h0, sub_zero] at h1
    rw [h1]; congr 1; dsimp only [g]; rw [coe_linGrid, Fin.val_last, zero_add]; push_cast; rfl
  have hk_eq (k : Fin (n + 1)) :
      L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω = ∑ j ∈ Finset.univ.filter (· ≤ k), Δ j := by
    have h1 := sum_filter_le_sub g L ω n k
    rw [h0, sub_zero] at h1; rw [h1]; congr 1; dsimp only [g]
    rw [coe_linGrid, zero_add]; push_cast; rfl
  rw [ouRightApprox_def, Fin.val_last, hlast]
  simp_rw [ouDiscCoeff_def]
  have hswap : (∑ k : Fin (n + 1), w k * ∑ j ∈ Finset.univ.filter (· ≤ k), Δ j) =
      ∑ j : Fin (n + 1), (∑ k ∈ Finset.univ.filter (j ≤ ·), w k) * Δ j := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  simp_rw [hk_eq]; rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_ouDiscCoeff_le (b : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) (j : Fin (n + 1)) :
    |ouDiscCoeff b t n j| ≤ 1 + |b| * t * Real.exp (|b| * t) := by
  rw [ouDiscCoeff_def]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm (k : Fin (n + 1)) :
      |(t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))| ≤
        (t / ((n : ℝ) + 1)) * Real.exp (|b| * t) := by
    have hk_le : ((k : ℝ) + 1) * t / ((n : ℝ) + 1) ≤ t := by
      rw [div_le_iff₀ hn1]; nlinarith [show (k : ℝ) + 1 ≤ n + 1 by exact_mod_cast k.2]
    have hk_ge : 0 ≤ ((k : ℝ) + 1) * t / ((n : ℝ) + 1) := by positivity
    rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_mul_sub_le_abs_mul b t _ t
      (abs_le.mpr ⟨by linarith, by linarith⟩))) (by positivity)
  have hcard : ((Finset.univ.filter (fun k : Fin (n + 1) ↦ j ≤ k)).card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
  calc |1 - b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
          (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))|
      ≤ |1| + |b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
          (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le 1 0
          (b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
            (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))))
    _ ≤ 1 + |b| * ∑ _ ∈ Finset.univ.filter (j ≤ ·),
          ((t / ((n : ℝ) + 1)) * Real.exp (|b| * t)) := by
        rw [abs_one, abs_mul]; gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
    _ ≤ 1 + |b| * (((n : ℝ) + 1) * ((t / ((n : ℝ) + 1)) * Real.exp (|b| * t))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = 1 + |b| * t * Real.exp (|b| * t) := by field_simp [hn1.ne']

private lemma tendsto_ou_coeff_riemannSum (b : ℝ) {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ioo 0 t) :
    Tendsto (fun n : ℕ ↦ ouDiscCoeff b t n (riemannIdx t n r)) atTop
      (𝓝 (Real.exp (-b * (t - r)))) := by
  have hn1 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hidx_eq (n : ℕ) : (riemannIdx t n r : ℕ) = Nat.floor (r * ((n : ℝ) + 1) / t) := by
    dsimp [riemannIdx]; apply Nat.min_eq_left
    rw [← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg (mul_nonneg hr.1.le (hn1 n).le) ht.le)]
    push_cast; exact (div_lt_iff₀ ht).mpr (by nlinarith [hr.2])
  let h (n : ℕ) (w : ℝ) : ℝ :=
    if (riemannIdx t n r : ℕ) ≤ Nat.floor (w * ((n : ℝ) + 1) / t) then
      Real.exp (-b * (t - ((Nat.floor (w * ((n : ℝ) + 1) / t) : ℕ) + 1 : ℝ) * t / ((n : ℝ) + 1)))
    else 0
  have hc_eq (n : ℕ) : ouDiscCoeff b t n (riemannIdx t n r) = 1 - b * ∫ w in Ioc 0 t, h n w := by
    rw [ouDiscCoeff_def]; congr 2
    rw [integral_Ioc_step_partition ht n (fun k ↦ if (riemannIdx t n r : ℕ) ≤ k then
      Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))) else 0)]
    simp_rw [smul_eq_mul, mul_ite, mul_zero]; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  have hh_meas (n : ℕ) : AEStronglyMeasurable (h n) (volume.restrict (Ioc 0 t)) :=
    ((measurable_of_countable (fun k : ℕ ↦ if (riemannIdx t n r : ℕ) ≤ k then
      Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))) else 0)).comp
      (Measurable.nat_floor (by fun_prop))).aestronglyMeasurable
  have hh_bd (n : ℕ) : ∀ᵐ w ∂(volume.restrict (Ioc 0 t)), ‖h n w‖ ≤ Real.exp (|b| * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    dsimp only [h]; split_ifs
    · have hpt := floor_grid_mem_Icc ht hw n
      have hpt_ge : w ≤ ((Nat.floor (w * ((n : ℝ) + 1) / t) : ℕ) + 1 : ℝ) * t / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ (hn1 n)]
        have hlt := Nat.lt_floor_add_one (w * ((n : ℝ) + 1) / t)
        rw [div_lt_iff₀ ht] at hlt; linarith
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_mul_sub_le_abs_mul b t _ t
        (abs_le.mpr ⟨by linarith [hpt.2, ht], by linarith [hpt_ge, hw.1]⟩))
    · simp only [norm_zero]; positivity
  have hh_lim : ∀ᵐ w ∂(volume.restrict (Ioc 0 t)),
      Tendsto (fun n ↦ h n w) atTop
        (𝓝 ((Ioc r t).indicator (fun w ↦ Real.exp (-b * (t - w))) w)) := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) (le_antisymm ((measure_union_le {r} {t}).trans_eq
      (by rw [measure_singleton, measure_singleton, add_zero])) bot_le)
    rw [mem_union, mem_singleton_iff, mem_singleton_iff]; by_contra hne2; push Not at hne2
    exact hw fun ⟨hw0, hwt⟩ ↦ by
      rcases lt_or_gt_of_ne hne2.1 with hwr | hrw
      · rw [indicator_of_notMem (a := w) (s := Ioc r t) (fun hm ↦ lt_asymm hm.1 hwr)]
        obtain ⟨N, hN⟩ := exists_nat_gt (t / (r - w))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hlt_fl : Nat.floor (w * ((n : ℝ) + 1) / t) < (riemannIdx t n r : ℕ) := by
          rw [hidx_eq n, Nat.floor_lt (div_nonneg (mul_nonneg hw0.le (hn1 n).le) ht.le)]
          have h2 := (div_lt_iff₀ (sub_pos.mpr hwr)).mp
            (lt_of_lt_of_le hN (Nat.cast_le.mpr (hn.trans (Nat.le_succ n))))
          push_cast at h2
          have h1 : (w * ((n : ℝ) + 1) + t) / t ≤ r * ((n : ℝ) + 1) / t :=
            div_le_div_of_nonneg_right (by nlinarith) ht.le
          rw [add_div, div_self ht.ne'] at h1
          have hlt_r := Nat.lt_floor_add_one (r * ((n : ℝ) + 1) / t)
          linarith
        dsimp only [h]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt_fl)
      · rw [indicator_of_mem (⟨hrw, hwt⟩ : w ∈ Ioc r t)]
        refine (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_ceilGrid ht hw0.le)))).congr'
          (Eventually.of_forall fun n ↦ (ite_eq_left_iff.mpr fun hnot ↦ absurd ?_ hnot).symm)
        rw [hidx_eq n]; exact Nat.floor_mono (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrw.le (hn1 n).le) ht.le)
  have hint_lim := tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.exp (|b| * t)) hh_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hh_bd hh_lim
  have hint_ind : (∫ w in Ioc 0 t, (Ioc r t).indicator (fun w ↦ Real.exp (-b * (t - w))) w) =
      ∫ w in r..t, Real.exp (-b * (t - w)) := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hr.1.le),
      ← intervalIntegral.integral_of_le hr.2.le]
  rw [hint_ind] at hint_lim
  have hexp_eq : 1 - b * ∫ w in r..t, Real.exp (-b * (t - w)) = Real.exp (-b * (t - r)) := by
    have h1 := integral_mul_exp_neg_mul_sub b r t
    rw [intervalIntegral.integral_const_mul] at h1; linarith
  simp_rw [hc_eq]; rw [← hexp_eq]; exact tendsto_const_nhds.sub (hint_lim.const_mul b)

/-- Convergence of the Riemann-sum characteristic-exponent approximation on `[0, t]` to
`∫_0^t ψ(u e^{-b r}) dr` for any continuous function `ψ : ℝ → ℂ`. -/
theorem tendsto_ou_charExp_riemannSum (b u : ℝ) {t : ℝ} (ht : 0 < t)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin (n + 1),
      ((t / ((n : ℝ) + 1) : ℝ) : ℂ) * ψ (u * ouDiscCoeff b t n j))
      atTop (𝓝 (∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * r)))) := by
  let M : ℝ := |u| * (1 + |b| * t * Real.exp (|b| * t))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hψ.continuousOn
  let g (n : ℕ) (r : ℝ) : ℂ := ψ (u * ouDiscCoeff b t n (riemannIdx t n r))
  have hsum_eq (n : ℕ) : (∑ j : Fin (n + 1),
      ((t / ((n : ℝ) + 1) : ℝ) : ℂ) * ψ (u * ouDiscCoeff b t n j)) = ∫ r in Ioc 0 t, g n r := by
    dsimp only [g, riemannIdx]
    rw [integral_Ioc_step_partition ht n (fun k ↦
      ψ (u * ouDiscCoeff b t n ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.real_smul, show (⟨min (j : ℕ) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
      Fin (n + 1)) = j from Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp j.2))]
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Ioc 0 t)) :=
    ((measurable_of_countable (fun k : ℕ ↦ ψ (u * ouDiscCoeff b t n
      ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))).comp
      (Measurable.nat_floor (by fun_prop))).aestronglyMeasurable
  have hg_lim : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)),
      Tendsto (fun n ↦ g n r) atTop (𝓝 (ψ (u * Real.exp (-b * (t - r))))) := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton t)
    rw [mem_singleton_iff]; by_contra hne
    exact hr fun ⟨hr0, hrt⟩ ↦ hψ.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_ou_coeff_riemannSum b ht ⟨hr0, lt_of_le_of_ne hrt hne⟩))
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hg_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ ae_of_all _ fun r ↦ hB (u * ouDiscCoeff b t n (riemannIdx t n r))
      (mem_Icc.mpr (abs_le.mp ((abs_mul u _).trans_le
        (mul_le_mul_of_nonneg_left (abs_ouDiscCoeff_le b ht n _) (abs_nonneg u)))))) hg_lim
  have hint_sub : (∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * (t - r)))) =
      ∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * r)) := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun r ↦ ψ (u * Real.exp (-b * r))) t
        (a := 0) (b := t)
  rw [← intervalIntegral.integral_of_le ht.le, hint_sub] at hdct
  exact hdct.congr (fun n ↦ (hsum_eq n).symm)

/-- Log-characteristic function formula for the stochastic convolution `ouIntegralProcess b L t`:
if `L` has continuous characteristic exponent `ψ`, then
`E[exp(i u Z_L(t))] = exp(∫_0^t ψ(u e^{-b r}) dr)`. -/
theorem charFun_ouIntegralProcess (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (hL_cf : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
      ∫ ω, Complex.exp (Complex.I * u * L t ω) ∂P = Complex.exp (t * ψ u))
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * ouIntegralProcess b L t ω) ∂P =
      Complex.exp (∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * r))) := by
  have hP := hL.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp_rw [ouIntegralProcess_zero b (hL.zero_apply _)]; simp
  · let g (n : ℕ) := linGrid 0 t le_rfl ht_pos.le n
    let Δ (n : ℕ) (j : Fin (n + 1)) (ω : Ω) : ℝ :=
      L (g n ((j : ℕ) + 1) : ℝ) ω - L (g n (j : ℕ) : ℝ) ω
    let Z (n : ℕ) (ω : Ω) : ℝ :=
      ouRightApprox b t n (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω)
    have hZ_cf (n : ℕ) : (∫ ω, Complex.exp (Complex.I * u * Z n ω) ∂P) =
        Complex.exp (∑ j : Fin (n + 1),
          ((t / ((n : ℝ) + 1) : ℝ) : ℂ) * ψ (u * ouDiscCoeff b t n j)) := by
      have hind := hL.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g n k)
        (fun _ _ hij ↦ monotone_linGrid 0 t le_rfl ht_pos.le n hij)
      have hΔ_meas (j : Fin (n + 1)) : Measurable (Δ n j) :=
        (hL.measurable_eval (g n _).2).sub (hL.measurable_eval (g n _).2)
      have hexp_eq (ω : Ω) : Complex.exp (Complex.I * (u : ℂ) * (Z n ω : ℂ)) =
          ∏ j : Fin (n + 1),
            Complex.exp (Complex.I * ((u * ouDiscCoeff b t n j : ℝ) : ℂ) * (Δ n j ω : ℂ)) := by
        dsimp only [Z]
        rw [ouRightApprox_eq_sum_ouDiscCoeff b ht_pos n (hL.zero_apply ω), Complex.ofReal_sum,
          Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun j _ ↦ congr_arg Complex.exp ?_
        dsimp only [Δ, g]; push_cast; ring
      have hprod := hind.integral_fun_prod_comp
        (f := fun j (x : ℝ) ↦
          Complex.exp (Complex.I * ((u * ouDiscCoeff b t n j : ℝ) : ℂ) * (x : ℂ)))
        (fun j ↦ (hΔ_meas j).aemeasurable)
        (fun j ↦ (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      have hprod' : (∫ ω, ∏ j : Fin (n + 1),
            Complex.exp (Complex.I * ((u * ouDiscCoeff b t n j : ℝ) : ℂ) * (Δ n j ω : ℂ)) ∂P) =
          ∏ j : Fin (n + 1), ∫ ω,
            Complex.exp (Complex.I * ((u * ouDiscCoeff b t n j : ℝ) : ℂ) * (Δ n j ω : ℂ)) ∂P := by
        simpa [Function.comp_apply, Δ] using hprod
      simp_rw [hexp_eq]; rw [hprod', Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hid := hL.identDistrib_sub (g n (j : ℕ)).2
        (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
      have hstep : (g n ((j : ℕ) + 1) : ℝ) - (g n (j : ℕ) : ℝ) = t / ((n : ℝ) + 1) := by
        dsimp only [g]; rw [coe_linGrid, coe_linGrid]; push_cast; ring
      have hg_aem (μ : Measure ℝ) :
          AEStronglyMeasurable (fun x : ℝ ↦
            Complex.exp (Complex.I * ((u * ouDiscCoeff b t n j : ℝ) : ℂ) * (x : ℂ))) μ :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      have hid_map : P.map (Δ n j) = P.map (L (t / ((n : ℝ) + 1))) := by
        rw [← hstep]; exact hid.map_eq
      rw [← integral_map (hΔ_meas j).aemeasurable (hg_aem _), hid_map,
        integral_map (hL.measurable_eval (by positivity)).aemeasurable (hg_aem _),
        hL_cf (t / ((n : ℝ) + 1)) (by positivity) (u * ouDiscCoeff b t n j)]
    have hlhs := tendsto_integral_exp_I_mul (P := P) (Z := Z)
      (fun n ↦ (measurable_ouRightApprox b t n).comp
        (Measurable.of_eval fun _ ↦ hL.measurable_eval (by positivity)))
      (fun ω ↦ tendsto_ouRightApprox_ouIntegralProcess b (hL.isCadlag ω) ht_pos) u
    rw [funext hZ_cf] at hlhs
    exact tendsto_nhds_unique hlhs (Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_ou_charExp_riemannSum b u ht_pos hψ))

/-- Log-characteristic function of `ouProcess` with deterministic initial value `x₀`:
`E[exp(i u X(t))] = exp(i u x₀ e^{-bt} + ∫_0^t ψ_L(u e^{-br}) dr)`. -/
theorem charFun_ouProcess_given_init (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (hL_cf : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
      ∫ ω, Complex.exp (Complex.I * u * L t ω) ∂P = Complex.exp (t * ψ u))
    (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * ouProcess b (fun _ ↦ x₀) L t ω) ∂P =
      Complex.exp (Complex.I * u * x₀ * Real.exp (-b * t) +
        ∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * r))) := by
  have heq : (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (ouProcess b (fun _ ↦ x₀) L t ω : ℂ))) =
      fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (x₀ : ℂ) * (Real.exp (-b * t) : ℂ)) *
        Complex.exp (Complex.I * (u : ℂ) * (ouIntegralProcess b L t ω : ℂ)) := by
    ext ω; rw [ouProcess_def, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, integral_const_mul, charFun_ouIntegralProcess b hL hψ hL_cf ht u, ← Complex.exp_add]

/-- Characteristic-function factorization for `ouProcess b X₀ L t` when `X₀` is independent of
the driving Lévy process `L` (without assuming an explicit characteristic exponent `ψ`). -/
theorem charFun_ouProcess_map_of_indep (b : ℝ) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun (Measure.map (ouProcess b X₀ L t) P) u =
      charFun (Measure.map X₀ P) (u * Real.exp (-b * t)) *
        charFun (Measure.map (ouIntegralProcess b L t) P) u := by
  have hP := hL.isProbabilityMeasure
  have hind_0 := indepFun_ouProcess_ouIncrement b hL hX₀ hind₀ le_rfl ht
  rw [show ouProcess b X₀ L 0 = X₀ from funext fun ω ↦ ouProcess_zero b X₀ (hL.zero_apply ω),
    show ouIncrement b L 0 t = ouIntegralProcess b L t from
      funext fun ω ↦ ouIncrement_zero_left b (hL.zero_apply ω) t] at hind_0
  have hind_scaled : IndepFun (fun ω ↦ X₀ ω * Real.exp (-b * t)) (ouIntegralProcess b L t) P :=
    hind_0.comp (measurable_id.mul_const _) measurable_id
  rw [show ouProcess b X₀ L t = fun ω ↦ X₀ ω * Real.exp (-b * t) + ouIntegralProcess b L t ω
      from rfl,
    hind_scaled.charFun_map_fun_add_eq_mul (hX₀.mul_const _).aemeasurable
      (measurable_ouIntegralProcess b hL ht).aemeasurable, Pi.mul_apply]
  congr 1
  rw [show (fun ω ↦ X₀ ω * Real.exp (-b * t)) = fun ω ↦ Real.exp (-b * t) * X₀ ω from
      funext fun ω ↦ mul_comm _ _,
    charFun_map_mul_comp hX₀.aemeasurable (Real.exp (-b * t)) u, mul_comm]

/-- Characteristic function factorization for `ouProcess b X₀ L t` when `X₀` is independent of
the driving Lévy process `L` and `L` has continuous characteristic exponent `ψ`. -/
theorem charFun_ouProcess_of_indep (b : ℝ) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (hL_cf : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
      ∫ ω, Complex.exp (Complex.I * u * L t ω) ∂P = Complex.exp (t * ψ u))
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun (Measure.map (ouProcess b X₀ L t) P) u =
      charFun (Measure.map X₀ P) (u * Real.exp (-b * t)) *
        Complex.exp (∫ r in (0 : ℝ)..t, ψ (u * Real.exp (-b * r))) := by
  rw [charFun_ouProcess_map_of_indep b hL hX₀ hind₀ ht u,
    charFun_map_eq_integral_cexp (P := P) (measurable_ouIntegralProcess b hL ht) u,
    charFun_ouIntegralProcess b hL hψ hL_cf ht u]

end CharFunOU

end Papers.arxiv_2105_03071
