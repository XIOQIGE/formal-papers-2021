module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.ParisiDuality
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parisi KKT Optimality, Strong Duality, and Uniqueness

First-order KKT optimality conditions at a minimizer of `parisiFunctional`, strong duality
(`f^T(\phi) = \min_{m \in \Delta} P^T(m) - \log 2`), generalized Gibbs optimality
(`G^T(m*) \in \bigcap_k C_{A_k^T}`), and uniqueness of both the Parisi minimizer `m*` and the
maximizing generalized Gibbs measure `G^T(m*)`.

## Main declarations

- `continuous_toReal_stepKL`, `hasDerivAt_parisiFunctional_line`,
  `toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL`: directional derivatives and cumulative KL.
- `stepKL_prefix_sum_le_of_isMinOn`, `gibbsMeasure_mem_chainFeasibleSet_of_isMinOn`,
  `stepKL_prefix_sum_eq_of_lt_succ`, `stepKL_sum_eq_of_last_lt_one`,
  `stepKL_ge_of_right_endpoint`, `stepKL_le_of_left_endpoint`: first-order KKT conditions.
- `gibbsObjective_gibbsMeasure_eq_of_isMinOn`,
  `chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn`,
  `chainGibbsValue_eq_sInf_normalizedParisiFunctional`,
  `isMaxOn_gibbsObjective_gibbsMeasure_of_isMinOn`,
  `eq_gibbsMeasure_of_isMaxOn_chainFeasibleSet`,
  `unique_isMinOn_parisiFunctional`: strong duality and uniqueness of the Parisi minimizer.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 4: Parisi variational principle `\label{P_T}`, generalized Gibbs optimality
  `\label{sidecon}`, and uniqueness of the Parisi minimizer (Bolthausen-Kistler 2012,
  Theorem 2.5 and Proposition 3.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. First-order KKT optimality conditions at a minimizer -/

section KKTConditions

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
  [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

/-- Joint continuity of `m ↦ (stepKL μ T m hm φ j).toReal` on the positive orthant. -/
theorem continuous_toReal_stepKL (φ : (PSet n → S) →ᵇ ℝ) (j : Fin n) :
    Continuous (fun m : { m : Fin n → ℝ // ∀ i, 0 < m i } ↦
      (stepKL μ T m.1 m.2 φ j).toReal) := by
  let P : Measure (PSet n → S) := (productPSet μ : Measure _)
  have hrewrite (m : { m : Fin n → ℝ // ∀ i, 0 < m i }) :
      (stepKL μ T m.1 m.2 φ j).toReal = m.1 j * ∫ x,
        Real.exp (∑ k : Fin n, m.1 k *
          (parisiPhi μ T m.1 φ k.succ x - parisiPhi μ T m.1 φ k.castSucc x)) *
        (parisiPhi μ T m.1 φ j.succ x - parisiPhi μ T m.1 φ j.castSucc x) ∂P := by
    rw [toReal_stepKL, toMeasure_gibbsMeasure, gibbsRawMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (f := gibbsDensity μ T m.1 φ)
        (by rw [show gibbsDensity μ T m.1 φ = gibbsPrefixDensity μ T m.1 φ (Fin.last n) from
              funext fun x ↦ (gibbsPrefixDensity_last μ T m.1 φ x).symm]
            exact measurable_gibbsPrefixDensity μ T m.2 φ _)
        (Filter.Eventually.of_forall fun x ↦ by rw [gibbsDensity_def]; exact ENNReal.ofReal_lt_top)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [smul_eq_mul, gibbsDensity_def, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp_rw [hrewrite]
  refine ((continuous_apply j).comp continuous_subtype_val).mul (continuous_iff_continuousAt.2
    fun m₀ ↦ ?_)
  let s : Set { m : Fin n → ℝ // ∀ i, 0 < m i } := { m | ∀ k : Fin n, m.1 k < m₀.1 k + 1 }
  have hs_open : IsOpen s := by
    rw [show s = ⋂ k : Fin n, { m : { m : Fin n → ℝ // ∀ i, 0 < m i } |
      ((fun p : Fin n → ℝ ↦ p k) ∘ Subtype.val) m < m₀.1 k + 1 } by ext m; simp [s]]
    exact isOpen_iInter_of_finite fun k : Fin n ↦
      isOpen_lt ((continuous_apply k).comp continuous_subtype_val) continuous_const
  let F (m : { m : Fin n → ℝ // ∀ i, 0 < m i }) (x : PSet n → S) : ℝ :=
    Real.exp (∑ k : Fin n, m.1 k *
      (parisiPhi μ T m.1 φ k.succ x - parisiPhi μ T m.1 φ k.castSucc x)) *
    (parisiPhi μ T m.1 φ j.succ x - parisiPhi μ T m.1 φ j.castSucc x)
  have hF_cont : Continuous (Function.uncurry F) :=
    (Real.continuous_exp.comp (continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_parisiPhi_joint μ T φ k.succ).sub
          (continuous_parisiPhi_joint μ T φ k.castSucc)))).mul
    ((continuous_parisiPhi_joint μ T φ j.succ).sub (continuous_parisiPhi_joint μ T φ j.castSucc))
  have hF_int_cont : ContinuousOn (fun m ↦ ∫ x, F m x ∂P) s :=
    continuousOn_of_dominated
      (bound := fun _ ↦ Real.exp (∑ k : Fin n, (m₀.1 k + 1) * (2 * ‖φ‖)) * (2 * ‖φ‖))
      (fun m _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun m hm ↦ Filter.Eventually.of_forall fun x ↦ by
        simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
        refine mul_le_mul (Real.exp_le_exp.2 (Finset.sum_le_sum fun k _ ↦ ?_))
          (abs_sub_parisiPhi_le μ T m.2 φ j x x) (abs_nonneg _) (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (abs_sub_parisiPhi_le μ T m.2 φ k x x)) (m.2 k).le).trans
          (mul_le_mul_of_nonneg_right (hm k).le (mul_nonneg (by norm_num) (norm_nonneg _))))
      (integrable_const _) (Filter.Eventually.of_forall fun x ↦
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  exact hF_int_cont.continuousAt (hs_open.mem_nhds fun k ↦ by linarith)

/-- Directional derivative of `parisiFunctional` along any vector `v : Fin n → ℝ` at `m > 0`. -/
theorem hasDerivAt_parisiFunctional_line {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (v : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) :
    HasDerivAt (fun t ↦ parisiFunctional n μ T (fun i ↦ m i + t * v i) φ)
      (∑ k : Fin n, v k * ((m k) ^ 2)⁻¹ *
        ((stepKL μ T m hm φ k).toReal - Real.log 2 / (n : ℝ))) 0 := by
  let w (l : Fin (n + 1)) (t : ℝ) : Fin n → ℝ :=
    fun i ↦ if i.1 < l.1 then m i + t * v i else m i
  have hw_step (k : Fin n) (t : ℝ) :
      w k.succ t = Function.update (w k.castSucc t) k (m k + t * v k) := by
    ext i; by_cases hi : i = k
    · subst hi; simp [w]
    · have hne : i.1 ≠ k.1 := fun h ↦ hi (Fin.ext h)
      simp only [w, Function.update_of_ne hi, Fin.val_succ, Fin.val_castSucc,
        show i.1 < k.1 + 1 ↔ i.1 < k.1 by omega]
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i : Fin n, 0 < m i + t * v i := by
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · refine ⟨Finset.univ.inf' hne fun i : Fin n ↦ m i / (2 * (|v i| + 1)),
        (Finset.lt_inf'_iff hne).2 fun i _ ↦ div_pos (hm i) (by linarith [abs_nonneg (v i)]),
        fun t ht i ↦ ?_⟩
      have hi := ht.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
      have hmul : |t * v i| ≤ |t| * (|v i| + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      have hlt : |t| * (|v i| + 1) < m i / 2 := by
        linarith [(lt_div_iff₀ (show 0 < 2 * (|v i| + 1) by linarith [abs_nonneg (v i)])).1 hi]
      linarith [(abs_le.1 (hmul.trans hlt.le)).1, hm i]
    · exact ⟨1, one_pos, fun _ _ i ↦ absurd ⟨i, Finset.mem_univ i⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_pos_m⟩ := hδ
  have hw_pos (l : Fin (n + 1)) {t : ℝ} (ht : |t| < δ) (i : Fin n) : 0 < w l t i := by
    dsimp only [w]; split_ifs; exacts [hδ_pos_m t ht i, hm i]
  have hstep_deriv (k : Fin n) :
      HasDerivAt (fun t ↦ parisiFunctional n μ T (w k.succ t) φ -
          parisiFunctional n μ T (w k.castSucc t) φ)
        (v k * ((m k) ^ 2)⁻¹ * ((stepKL μ T m hm φ k).toReal - Real.log 2 / (n : ℝ))) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hD_cont : Continuous (fun p : { m' : Fin n → ℝ // ∀ i, 0 < m' i } ↦
        v k * ((p.1 k) ^ 2)⁻¹ * ((stepKL μ T p.1 p.2 φ k).toReal - Real.log 2 / (n : ℝ))) :=
      (continuous_const.mul (((continuous_apply k).comp continuous_subtype_val).pow 2 |>.inv₀
        fun p ↦ pow_ne_zero 2 (p.2 k).ne')).mul
        ((continuous_toReal_stepKL μ T φ k).sub continuous_const)
    have h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        ∃ (hp : ∀ i, 0 < Function.update (w k.castSucc t) k (m k + s * (t * v k)) i),
        t⁻¹ • ((parisiFunctional n μ T (w k.succ t) φ -
          parisiFunctional n μ T (w k.castSucc t) φ) -
          (parisiFunctional n μ T (w k.succ 0) φ -
          parisiFunctional n μ T (w k.castSucc 0) φ)) =
        v k * ((Function.update (w k.castSucc t) k (m k + s * (t * v k)) k) ^ 2)⁻¹ *
          ((stepKL μ T _ hp φ k).toReal - Real.log 2 / (n : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
        self_mem_nhdsWithin] with t ht ht0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [show w k.succ 0 = w k.castSucc 0 by ext i; simp [w], sub_self, sub_zero]
      let g (s : ℝ) : ℝ := parisiFunctional n μ T
        (Function.update (w k.castSucc t) k (m k + s * (t * v k))) φ
      have hpos_s (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
          0 < Function.update (w k.castSucc t) k (m k + s * (t * v k)) i := by
        by_cases hi : i = k
        · rw [hi, Function.update_self,
            show m k + s * (t * v k) = (1 - s) * m k + s * (m k + t * v k) by ring]
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa using hm k
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hm k).le)
              (mul_pos hs0 (hδ_pos_m t ht k))
        · rw [Function.update_of_ne hi]; exact hw_pos k.castSucc ht i
      have hderiv_s (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
          HasDerivAt g ((t * v k) *
            ((Function.update (w k.castSucc t) k (m k + s * (t * v k)) k) ^ 2)⁻¹ *
              ((stepKL μ T _ (hpos_s s hs) φ k).toReal - Real.log 2 / (n : ℝ))) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ m k + r * (t * v k)) (t * v k) s := by
          simpa using ((hasDerivAt_id s).mul_const (t * v k)).const_add (m k)
        have hup : HasDerivAt (fun u ↦ parisiFunctional n μ T
            (Function.update (Function.update (w k.castSucc t) k (m k + s * (t * v k))) k u) φ)
            (((Function.update (w k.castSucc t) k (m k + s * (t * v k)) k) ^ 2)⁻¹ *
              ((stepKL μ T _ (hpos_s s hs) φ k).toReal - Real.log 2 / (n : ℝ)))
            (m k + s * (t * v k)) := by
          simpa [Function.update_self] using
            hasDerivAt_parisiFunctional_update μ T (hpos_s s hs) k φ
        have hcomp := hup.comp s hlin
        rw [show ((fun u ↦ parisiFunctional n μ T (Function.update (Function.update
            (w k.castSucc t) k (m k + s * (t * v k))) k u) φ) ∘
            fun r ↦ m k + r * (t * v k)) = g by ext r; simp [g]] at hcomp
        convert hcomp using 1; ring
      obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ if hs' : s ∈ Set.Icc (0 : ℝ) 1 then (t * v k) *
          ((Function.update (w k.castSucc t) k (m k + s * (t * v k)) k) ^ 2)⁻¹ *
            ((stepKL μ T _ (hpos_s s hs') φ k).toReal - Real.log 2 / (n : ℝ)) else 0)
        zero_lt_one (fun s hs ↦ (hderiv_s s hs).continuousAt.continuousWithinAt) fun s hs ↦ by
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
          simp only [hs', ↓reduceDIte]; exact hderiv_s s hs'
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      simp only [hs', ↓reduceDIte, sub_zero, div_one] at hslope
      have hg0 : g 0 = parisiFunctional n μ T (w k.castSucc t) φ := by
        dsimp only [g]
        rw [show Function.update (w k.castSucc t) k (m k + 0 * (t * v k)) = w k.castSucc t from by
          ext i; by_cases hi : i = k
          · rw [hi]; simp [w]
          · simp [Function.update_of_ne hi]]
      have hg1 : g 1 = parisiFunctional n μ T (w k.succ t) φ := by simp [g, hw_step]
      refine ⟨s, hs, hpos_s s hs', ?_⟩
      rw [smul_eq_mul, ← hg0, ← hg1, ← hslope]
      have htne : t ≠ 0 := ht0; field_simp
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.1 hD_cont ⟨m, hm⟩ ε hε
    let Bv : ℝ := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ (fun i : Fin n ↦ |v i| + 1)
    have hBv_pos : 0 < Bv := lt_of_lt_of_le (by linarith [abs_nonneg (v k)])
      (Finset.le_sup' (fun i : Fin n ↦ |v i| + 1) (Finset.mem_univ k))
    filter_upwards [h_ev,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hη_pos hBv_pos))]
      with t ⟨s, hs, hp, hslope⟩ ht_small
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_small
    simp only [zero_add]; rw [hslope]
    refine hη ⟨Function.update (w k.castSucc t) k (m k + s * (t * v k)), hp⟩ ?_
    rw [Subtype.dist_eq, dist_pi_lt_iff hη_pos]; intro i; rw [Real.dist_eq]
    have hvi : |v i| + 1 ≤ Bv := Finset.le_sup' (fun j : Fin n ↦ |v j| + 1) (Finset.mem_univ i)
    by_cases hi : i = k
    · dsimp only
      rw [hi, Function.update_self, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hs.1]
      have hvk : |v k| + 1 ≤ Bv := Finset.le_sup' (fun j : Fin n ↦ |v j| + 1) (Finset.mem_univ k)
      calc s * (|t| * |v k|) ≤ 1 * (|t| * (|v k| + 1)) :=
            mul_le_mul hs.2.le (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t))
              (mul_nonneg (abs_nonneg t) (abs_nonneg _)) zero_le_one
        _ = |t| * (|v k| + 1) := one_mul _
        _ ≤ |t| * Bv := mul_le_mul_of_nonneg_left hvk (abs_nonneg t)
        _ < η := (lt_div_iff₀ hBv_pos).1 ht_small
    · dsimp only; rw [Function.update_of_ne hi]; dsimp only [w]; split_ifs
      · rw [add_sub_cancel_left, abs_mul]
        calc |t| * |v i| ≤ |t| * (|v i| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ ≤ |t| * Bv := mul_le_mul_of_nonneg_left hvi (abs_nonneg t)
          _ < η := (lt_div_iff₀ hBv_pos).1 ht_small
      · rwa [sub_self, abs_zero]
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hstep_deriv k
  rw [show (fun t ↦ ∑ k : Fin n, (parisiFunctional n μ T (w k.succ t) φ -
      parisiFunctional n μ T (w k.castSucc t) φ)) =
      fun t ↦ parisiFunctional n μ T (fun i ↦ m i + t * v i) φ -
        parisiFunctional n μ T m φ from funext fun t ↦ by
      rw [fin_sum_sub (fun l : Fin (n + 1) ↦ parisiFunctional n μ T (w l t) φ),
        show w (Fin.last n) t = fun i ↦ m i + t * v i by ext i; simp [w, i.isLt],
        show w 0 t = m by ext i; simp [w]]] at hsum_deriv
  simpa using hsum_deriv.add_const (parisiFunctional n μ T m φ)

private theorem deriv_nonneg_of_feasible_right {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    (v : Fin n → ℝ)
    (hfeas : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) δ, (fun i ↦ m i + t * v i) ∈ parisiSimplex n) :
    0 ≤ ∑ k : Fin n, v k * ((m k) ^ 2)⁻¹ *
      ((stepKL μ T m (mem_parisiSimplex.1 hm).1 φ k).toReal - Real.log 2 / (n : ℝ)) := by
  obtain ⟨δ, hδ, hmem⟩ := hfeas
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_parisiFunctional_line μ T (mem_parisiSimplex.1 hm).1 v φ)).mono_left
    (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  simp only [zero_add, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.2 ht.1.le) ?_
  rw [show (fun i ↦ m i + 0 * v i) = m by ext i; simp]
  exact sub_nonneg.2 (hmin (hmem t ⟨ht.1.le, ht.2.le⟩))

/-- Prefix sum of `stepKL` equals the prefix marginal KL divergence of `gibbsMeasure`. -/
theorem toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    (klDiv (gibbsPrefixMarginal μ T m hm φ k.succ : Measure (prefixPSet T k.succ → S))
        (marginal (productPSet μ) (prefixPSet T k.succ) :
          Measure (prefixPSet T k.succ → S))).toReal
      = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), (stepKL μ T m hm φ i).toReal := by
  have hkl_eq : ∀ l : Fin (n + 1),
      klDiv (gibbsPrefixMarginal μ T m hm φ l : Measure (prefixPSet T l → S))
        (marginal (productPSet μ) (prefixPSet T l) : Measure (prefixPSet T l → S)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < l.1), stepKL μ T m hm φ i := by
    intro l
    induction l using Fin.induction with
    | zero =>
      simpa [gibbsPrefixMarginal_def] using
        klDiv_prefixZero_eq_zero μ T (gibbsMeasure μ T m hm φ)
    | succ j ih =>
      have hch := klDiv_prefixSucc_eq_add_stepRef μ T (gibbsMeasure μ T m hm φ) j
      rw [← toMeasure_marginalProd_prefixSucc_eq_stepRef,
        ← gibbsPrefixMarginal_def μ T m hm φ j.succ,
        ← gibbsPrefixMarginal_def μ T m hm φ j.castSucc, ← stepKL_def] at hch
      rw [hch, ih]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < j.succ.1) =
          insert j (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.castSucc.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc]
        refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | hlt <;> omega⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  rw [hkl_eq k.succ, ENNReal.toReal_sum fun i _ ↦ stepKL_ne_top μ T hm φ i]
  rw [show (Finset.univ.filter fun i : Fin n ↦ i.1 < k.succ.1) =
      Finset.univ.filter (fun i : Fin n ↦ i ≤ k) from by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.le_def]
    exact Nat.lt_succ_iff]

/-- **KKT condition 1**: For every `k : Fin n`, the prefix sum of `d_i = H_i - log 2 / n` is
`≤ 0`. -/
theorem stepKL_prefix_sum_le_of_isMinOn {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m) (k : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
      ((stepKL μ T m (mem_parisiSimplex.1 hm).1 φ i).toReal - Real.log 2 / (n : ℝ)) ≤ 0 := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  let v : Fin n → ℝ := fun i ↦ if i ≤ k then -((m i) ^ 2) else 0
  have hfeas : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) δ,
      (fun i ↦ m i + t * v i) ∈ parisiSimplex n := by
    refine ⟨1 / 2, by norm_num, fun t ht ↦ mem_parisiSimplex.2 ⟨fun i ↦ ?_, fun a b hab ↦ ?_,
      fun i ↦ ?_⟩⟩
    · dsimp only [v]; split_ifs
      · rw [show m i + t * -((m i) ^ 2) = m i * (1 - t * m i) by ring]
        exact mul_pos (hm_pos i) (by nlinarith [ht.2, hm_le1 i, hm_pos i])
      · rw [mul_zero, add_zero]; exact hm_pos i
    · dsimp only [v]; split_ifs with ha hb hb
      · have hdiff : (m b + t * -(m b ^ 2)) - (m a + t * -(m a ^ 2)) =
            (m b - m a) * (1 - t * (m b + m a)) := by ring
        have hsum2 : m b + m a ≤ 2 := by linarith [hm_le1 a, hm_le1 b]
        have hpos2 : 0 ≤ 1 - t * (m b + m a) := by nlinarith [ht.1, ht.2, hm_pos a, hm_pos b]
        linarith [mul_nonneg (sub_nonneg.2 (hm_mono hab)) hpos2]
      · have : m a + t * -(m a ^ 2) ≤ m a := by nlinarith [ht.1, sq_nonneg (m a)]
        linarith [hm_mono hab]
      · exact absurd (hab.trans hb) ha
      · simpa using hm_mono hab
    · dsimp only [v]; split_ifs
      · nlinarith [ht.1, sq_nonneg (m i), hm_le1 i]
      · simpa using hm_le1 i
  have hge := deriv_nonneg_of_feasible_right μ T hm φ hmin v hfeas
  have hsum : (∑ i : Fin n, v i * ((m i) ^ 2)⁻¹ *
      ((stepKL μ T m hm_pos φ i).toReal - Real.log 2 / (n : ℝ))) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
        ((stepKL μ T m hm_pos φ i).toReal - Real.log 2 / (n : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [v]; split_ifs
    · rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 (hm_pos i).ne')]; ring
    · simp
  linarith

/-- **KKT condition 2**: The generalized Gibbs measure at any minimizer `m*` is chain-feasible. -/
theorem gibbsMeasure_mem_chainFeasibleSet_of_isMinOn {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m) :
    gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ ∈ chainFeasibleSet n μ T := by
  have hm_pos := (mem_parisiSimplex.1 hm).1
  rw [mem_chainFeasibleSet]; intro k; rw [mem_constraintSet]
  have hsum := stepKL_prefix_sum_le_of_isMinOn μ T hm φ hmin k
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_le_fin,
    ← toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL μ T hm_pos φ k] at hsum
  have hne : klDiv (gibbsPrefixMarginal μ T m hm_pos φ k.succ : Measure (prefixPSet T k.succ → S))
      (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) ≠ ∞ := by
    rw [gibbsPrefixMarginal_def]
    exact ne_top_of_le_ne_top (klDiv_gibbs_ne_top μ T hm_pos φ)
      (klDiv_marginal_le_klDiv (gibbsMeasure μ T m hm_pos φ) (productPSet μ) (prefixPSet T k.succ))
  have hle : (klDiv (gibbsPrefixMarginal μ T m hm_pos φ k.succ : Measure (prefixPSet T k.succ → S))
      (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))).toReal ≤
      ((T.level k.succ).card : ℝ) / (n : ℝ) * Real.log 2 := by
    rw [T.card_level, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have : ((k.1 + 1 : ℕ) : ℝ) * (Real.log 2 / (n : ℝ)) =
        ((k.1 : ℝ) + 1) / (n : ℝ) * Real.log 2 := by push_cast; ring
    linarith
  have h1 := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_toReal hne, gibbsPrefixMarginal_def] at h1
  rwa [psetMarginal_def, psetMarginal_def, ← prefixPSet_def]

private theorem stepKL_prefix_sum_eq_zero_of_gap {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {k : Fin n} {δ : ℝ} (hδ : 0 < δ) (hδ1 : m k + δ ≤ 1)
    (hδgt : ∀ b : Fin n, k < b → m k + δ ≤ m b) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
      ((stepKL μ T m (mem_parisiSimplex.1 hm).1 φ i).toReal - Real.log 2 / (n : ℝ)) = 0 := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  refine le_antisymm (stepKL_prefix_sum_le_of_isMinOn μ T hm φ hmin k) ?_
  let v : Fin n → ℝ := fun i ↦ if i ≤ k then (m i) ^ 2 else 0
  have hfeas : ∃ δ' : ℝ, 0 < δ' ∧ ∀ t ∈ Set.Icc (0 : ℝ) δ',
      (fun i ↦ m i + t * v i) ∈ parisiSimplex n := by
    refine ⟨δ, hδ, fun t ht ↦ mem_parisiSimplex.2 ⟨fun i ↦ ?_, fun a b hab ↦ ?_, fun i ↦ ?_⟩⟩
    · dsimp only [v]; split_ifs
      · nlinarith [hm_pos i, ht.1, sq_nonneg (m i)]
      · rw [mul_zero, add_zero]; exact hm_pos i
    · dsimp only [v]; split_ifs with ha hb hb
      · have hdiff : (m b + t * m b ^ 2) - (m a + t * m a ^ 2) =
            (m b - m a) * (1 + t * (m b + m a)) := by ring
        linarith [mul_nonneg (sub_nonneg.2 (hm_mono hab))
          (show 0 ≤ 1 + t * (m b + m a) by nlinarith [ht.1, hm_pos a, hm_pos b])]
      · have hsq : (m a) ^ 2 ≤ 1 := by nlinarith [hm_pos a, hm_le1 a]
        rw [mul_zero, add_zero]
        nlinarith [hm_mono ha, hδgt b (not_le.1 hb), ht.1, ht.2]
      · exact absurd (hab.trans hb) ha
      · simpa using hm_mono hab
    · dsimp only [v]; split_ifs with hi
      · have hsq : (m i) ^ 2 ≤ 1 := by nlinarith [hm_pos i, hm_le1 i]
        nlinarith [hm_mono hi, hδ1, ht.1, ht.2]
      · simpa using hm_le1 i
  have hge := deriv_nonneg_of_feasible_right μ T hm φ hmin v hfeas
  have hsum : (∑ i : Fin n, v i * ((m i) ^ 2)⁻¹ *
      ((stepKL μ T m hm_pos φ i).toReal - Real.log 2 / (n : ℝ))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
        ((stepKL μ T m hm_pos φ i).toReal - Real.log 2 / (n : ℝ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [v]; split_ifs
    · rw [mul_inv_cancel₀ (pow_ne_zero 2 (hm_pos i).ne'), one_mul]
    · simp
  linarith

/-- **KKT condition 3**: At a strict jump `m* k < m* (k + 1)`, the prefix sum of `d_i` is `0`. -/
theorem stepKL_prefix_sum_eq_of_lt_succ {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {k : Fin n} (hk : k.1 + 1 < n) (hlt : m k < m ⟨k.1 + 1, hk⟩) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
      ((stepKL μ T m (mem_parisiSimplex.1 hm).1 φ i).toReal - Real.log 2 / (n : ℝ)) = 0 := by
  obtain ⟨_, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  exact stepKL_prefix_sum_eq_zero_of_gap μ T hm φ hmin (sub_pos.2 hlt)
    (by linarith [hm_le1 ⟨k.1 + 1, hk⟩]) fun b hkb ↦ by
      linarith [hm_mono (Fin.le_def.2 (Nat.succ_le_of_lt hkb) : (⟨k.1 + 1, hk⟩ : Fin n) ≤ b)]

/-- **KKT condition 4**: If `m*_{n-1} < 1`, the total sum of `d_i` is `0` (`H(G | μ) = log 2`). -/
theorem stepKL_sum_eq_of_last_lt_one (hn : 0 < n) {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    (hlt : m ⟨n - 1, Nat.sub_lt hn one_pos⟩ < 1) :
    ∑ i : Fin n, ((stepKL μ T m (mem_parisiSimplex.1 hm).1 φ i).toReal - Real.log 2 / (n : ℝ)) =
      0 := by
  have h := stepKL_prefix_sum_eq_zero_of_gap μ T hm φ hmin (k := ⟨n - 1, Nat.sub_lt hn one_pos⟩)
    (sub_pos.2 hlt) (by linarith) fun b hb ↦ by
      have : n - 1 < b.1 := hb; omega
  rwa [Finset.filter_eq_self.2 fun i _ ↦ Fin.le_def.2 (by simp; omega)] at h

/-- **KKT condition 5**: At a right endpoint `k` (`m* k < m* j` for `j > k` and `m* k < 1`),
`log 2 / n ≤ (stepKL m* k).toReal`. -/
theorem stepKL_ge_of_right_endpoint {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {k : Fin n} (hgt : ∀ j : Fin n, k < j → m k < m j) (hlt1 : m k < 1) :
    Real.log 2 / (n : ℝ) ≤ (stepKL μ T m (mem_parisiSimplex.1 hm).1 φ k).toReal := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  have hδ : ∃ δ : ℝ, 0 < δ ∧ m k + δ ≤ 1 ∧ ∀ j : Fin n, k < j → m k + δ ≤ m j := by
    by_cases hk : k.1 + 1 < n
    · refine ⟨m ⟨k.1 + 1, hk⟩ - m k, sub_pos.2 (hgt _ (Fin.lt_def.2 (Nat.lt_succ_self k.1))),
        by linarith [hm_le1 ⟨k.1 + 1, hk⟩], fun j hkj ↦ ?_⟩
      linarith [hm_mono (Fin.le_def.2 (Nat.succ_le_of_lt hkj) : (⟨k.1 + 1, hk⟩ : Fin n) ≤ j)]
    · exact ⟨1 - m k, sub_pos.2 hlt1, by linarith,
        fun j hkj ↦ absurd ((Nat.succ_le_of_lt hkj).trans_lt j.isLt) hk⟩
  obtain ⟨δ, hδ_pos, hδ1, hδj⟩ := hδ
  have hd := (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_parisiFunctional_update μ T hm_pos k φ)).mono_left
    (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
  have hge : 0 ≤ ((m k) ^ 2)⁻¹ * ((stepKL μ T m hm_pos φ k).toReal - Real.log 2 / (n : ℝ)) := by
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    rw [smul_eq_mul, Function.update_eq_self]
    refine mul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 (hmin (mem_parisiSimplex.2
      ⟨fun i ↦ by
         by_cases hi : i = k
         · rw [hi, Function.update_self]; linarith [hm_pos k, ht.1]
         · rw [Function.update_of_ne hi]; exact hm_pos i,
       fun a b hab ↦ by
         by_cases ha : a = k <;> by_cases hb : b = k
         · rw [ha, hb, Function.update_self]
         · rw [ha, Function.update_self, Function.update_of_ne hb]
           linarith [hδj b (lt_of_le_of_ne (ha ▸ hab) (Ne.symm hb)), ht.2]
         · rw [Function.update_of_ne ha, hb, Function.update_self]
           linarith [hm_mono (hb ▸ hab), ht.1]
         · rw [Function.update_of_ne ha, Function.update_of_ne hb]
           exact hm_mono hab,
       fun i ↦ by
         by_cases hi : i = k
         · rw [hi, Function.update_self]; linarith [hδ1, ht.2]
         · rw [Function.update_of_ne hi]; exact hm_le1 i⟩)))
  linarith [nonneg_of_mul_nonneg_right hge (inv_pos.2 (sq_pos_of_pos (hm_pos k)))]

/-- **KKT condition 6**: At a left endpoint `k` (`m* j < m* k` for all `j < k`),
`(stepKL m* k).toReal ≤ log 2 / n`. -/
theorem stepKL_le_of_left_endpoint {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {k : Fin n} (hlt : ∀ j : Fin n, j < k → m j < m k) :
    (stepKL μ T m (mem_parisiSimplex.1 hm).1 φ k).toReal ≤ Real.log 2 / (n : ℝ) := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ < m k ∧ ∀ j : Fin n, j < k → m j ≤ m k - δ := by
    by_cases hk0 : 0 < k.1
    · let k1 : Fin n := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hk1_lt : k1 < k := Fin.lt_def.2 (by dsimp [k1]; omega)
      refine ⟨(m k - m k1) / 2, by linarith [hlt k1 hk1_lt],
        by linarith [hm_pos k1, hlt k1 hk1_lt], fun j hjk ↦ ?_⟩
      have hjle : j ≤ k1 := Fin.le_def.2 (by dsimp [k1]; have : j.1 < k.1 := hjk; omega)
      linarith [hm_mono hjle, hlt k1 hk1_lt]
    · exact ⟨m k / 2, half_pos (hm_pos k), half_lt_self (hm_pos k),
        fun j hjk ↦ by have : j.1 < k.1 := hjk; omega⟩
  obtain ⟨δ, hδ_pos, hδ_lt, hδj⟩ := hδ
  have hd := (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_parisiFunctional_update μ T hm_pos k φ)).mono_left
    (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Set.Iio (0 : ℝ)) ↦ hx.ne)
  have hle : ((m k) ^ 2)⁻¹ * ((stepKL μ T m hm_pos φ k).toReal - Real.log 2 / (n : ℝ)) ≤ 0 := by
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ_pos)] with t ht
    rw [smul_eq_mul, Function.update_eq_self]
    refine mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) (sub_nonneg.2 (hmin
      (mem_parisiSimplex.2
        ⟨fun i ↦ by
           by_cases hi : i = k
           · rw [hi, Function.update_self]; linarith [hδ_lt, ht.1]
           · rw [Function.update_of_ne hi]; exact hm_pos i,
         fun a b hab ↦ by
           by_cases ha : a = k <;> by_cases hb : b = k
           · rw [ha, hb, Function.update_self]
           · rw [ha, Function.update_self, Function.update_of_ne hb]
             linarith [hm_mono (ha ▸ hab), ht.2]
           · rw [Function.update_of_ne ha, hb, Function.update_self]
             linarith [hδj a (lt_of_le_of_ne (hb ▸ hab) ha), ht.1]
           · rw [Function.update_of_ne ha, Function.update_of_ne hb]
             exact hm_mono hab,
         fun i ↦ by
           by_cases hi : i = k
           · rw [hi, Function.update_self]; linarith [hm_le1 k, ht.2]
           · rw [Function.update_of_ne hi]; exact hm_le1 i⟩)))
  have hsub : 0 ≤ -((stepKL μ T m hm_pos φ k).toReal - Real.log 2 / (n : ℝ)) :=
    nonneg_of_mul_nonneg_right (by linarith) (inv_pos.2 (sq_pos_of_pos (hm_pos k)))
  linarith

end KKTConditions

/-! ### 2. Strong duality and uniqueness of the Parisi minimizer -/

section StrongDualityAndUniqueness

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
  [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

omit [PolishSpace S] [BorelSpace S] in
private theorem isMinOn_parisiFunctional_iff {m : Fin n → ℝ} (φ : (PSet n → S) →ᵇ ℝ) :
    IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m ↔
      IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m := by
  constructor <;> intro h m' hm'
  · have h1 : normalizedParisiFunctional n μ T m φ ≤
        normalizedParisiFunctional n μ T m' φ := h hm'
    simp only [normalizedParisiFunctional_def] at h1
    change parisiFunctional n μ T m φ ≤ parisiFunctional n μ T m' φ
    linarith
  · have h1 : parisiFunctional n μ T m φ ≤ parisiFunctional n μ T m' φ := h hm'
    change normalizedParisiFunctional n μ T m φ ≤ normalizedParisiFunctional n μ T m' φ
    simp only [normalizedParisiFunctional_def]
    linarith

/-- **Strong duality value identity**: At any minimizer `m*` of `normalizedParisiFunctional`,
`gibbsObjective μ φ (gibbsMeasure m*) = normalizedParisiFunctional n μ T m* φ`. -/
theorem gibbsObjective_gibbsMeasure_eq_of_isMinOn (hn : 0 < n) {m : Fin n → ℝ}
    (hm : m ∈ parisiSimplex n) (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m) :
    gibbsObjective μ φ (gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ) =
      normalizedParisiFunctional n μ T m φ := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  have hminP := (isMinOn_parisiFunctional_iff μ T φ).1 hmin
  let G := gibbsMeasure μ T m hm_pos φ
  have heq := gibbsObjective_add_tilt_eq μ T hn (klDiv_gibbs_ne_top μ T hm_pos φ) hm_pos φ
  have htilt0 : ∑ k : Fin n, (m k)⁻¹ *
      (klDiv (marginal G (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T G m φ k)).toReal = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [stepTilt_gibbsMeasure_eq μ T m hm_pos φ k, ← gibbsPrefixMarginal_def,
        klDiv_self, ENNReal.toReal_zero, mul_zero]
  have hmid :
      (∑ k : Fin n, if h : k.1 + 1 < n then
        ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) *
          (klDiv (marginal G (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
            (marginal (productPSet μ) (prefixPSet T k.succ) :
              Measure (prefixPSet T k.succ → S))).toReal
      else 0) =
      ∑ k : Fin n, if h : k.1 + 1 < n then
        ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) * (((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rcases eq_or_lt_of_le (hm_mono (Fin.le_def.2 (Nat.le_succ k.1) :
        k ≤ ⟨k.1 + 1, hk⟩)) with heqm | hltm
      · simp [heqm]
      · congr 1
        have hsum0 := stepKL_prefix_sum_eq_of_lt_succ μ T hm φ hminP hk hltm
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_le_fin,
          ← toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL μ T hm_pos φ k] at hsum0
        rw [← gibbsPrefixMarginal_def]
        have : ((k.1 + 1 : ℕ) : ℝ) * (Real.log 2 / (n : ℝ)) =
            ((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2 := by push_cast; ring
        linarith
    · rfl
  have hlast :
      ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) *
        (klDiv (G : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal =
      ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) * Real.log 2 := by
    rcases eq_or_lt_of_le (hm_le1 ⟨n - 1, Nat.sub_lt hn one_pos⟩) with heq1 | hlt1
    · simp [heq1]
    · congr 1
      have hsum0 := stepKL_sum_eq_of_last_lt_one μ T hn hm φ hminP hlt1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← toReal_klDiv_gibbs_eq_sum μ T hm_pos φ] at hsum0
      have : (n : ℝ) * (Real.log 2 / (n : ℝ)) = Real.log 2 := mul_div_cancel₀ _ hn0
      linarith
  rw [htilt0, add_zero, hmid, hlast] at heq
  rw [heq, normalizedParisiFunctional_def, parisiFunctional_def]
  linarith [sum_inv_sub_mul_linear hn m]

/-- **Strong Duality (Bolthausen-Kistler 2012, Theorem 2.5)**:
At any minimizer `m*` of `normalizedParisiFunctional`,
`chainGibbsValue n μ T φ = normalizedParisiFunctional n μ T m* φ`. -/
theorem chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn (hn : 0 < n) {m : Fin n → ℝ}
    (hm : m ∈ parisiSimplex n) (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m) :
    chainGibbsValue n μ T φ = normalizedParisiFunctional n μ T m φ := by
  refine le_antisymm (chainGibbsValue_le_normalizedParisiFunctional μ T hn hm φ) ?_
  have hG_mem := gibbsMeasure_mem_chainFeasibleSet_of_isMinOn μ T hm φ
    ((isMinOn_parisiFunctional_iff μ T φ).1 hmin)
  rw [← gibbsObjective_gibbsMeasure_eq_of_isMinOn μ T hn hm φ hmin, chainGibbsValue_def]
  refine le_csSup ⟨normalizedParisiFunctional n μ T m φ, ?_⟩ ⟨_, hG_mem, rfl⟩
  rintro _ ⟨ν, hν, rfl⟩; exact gibbsObjective_le_normalizedParisiFunctional μ T hn hm hν φ

/-- **Parisi Variational Principle for a Chain**:
`chainGibbsValue n μ T φ = sInf ((fun m ↦ normalizedParisiFunctional n μ T m φ) '' Δ)`. -/
theorem chainGibbsValue_eq_sInf_normalizedParisiFunctional (hn : 0 < n)
    (φ : (PSet n → S) →ᵇ ℝ) :
    chainGibbsValue n μ T φ =
      sInf ((fun m ↦ normalizedParisiFunctional n μ T m φ) '' parisiSimplex n) := by
  obtain ⟨m, hm, hmin⟩ := exists_isMinOn_normalizedParisiFunctional μ T hn φ
  rw [chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn μ T hn hm φ hmin]
  refine le_antisymm ?_ (csInf_le ⟨normalizedParisiFunctional n μ T m φ, ?_⟩ ⟨m, hm, rfl⟩)
  · refine le_csInf ⟨_, ⟨m, hm, rfl⟩⟩ ?_; rintro _ ⟨m', hm', rfl⟩; exact hmin hm'
  · rintro _ ⟨m', hm', rfl⟩; exact hmin hm'

/-- `gibbsMeasure m*` maximizes `gibbsObjective μ φ` on `chainFeasibleSet n μ T`. -/
theorem isMaxOn_gibbsObjective_gibbsMeasure_of_isMinOn (hn : 0 < n) {m : Fin n → ℝ}
    (hm : m ∈ parisiSimplex n) (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m) :
    IsMaxOn (gibbsObjective μ φ) (chainFeasibleSet n μ T)
      (gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ) := by
  intro ν hν
  rw [gibbsObjective_gibbsMeasure_eq_of_isMinOn μ T hn hm φ hmin]
  exact gibbsObjective_le_normalizedParisiFunctional μ T hn hm hν φ

/-- Uniqueness of the maximizer of `gibbsObjective μ φ` on `chainFeasibleSet n μ T`. -/
theorem eq_gibbsMeasure_of_isMaxOn_chainFeasibleSet (hn : 0 < n) {m : Fin n → ℝ}
    (hm : m ∈ parisiSimplex n) (φ : (PSet n → S) →ᵇ ℝ)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ chainFeasibleSet n μ T)
    (hmax : IsMaxOn (gibbsObjective μ φ) (chainFeasibleSet n μ T) ν) :
    ν = gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ := by
  have hG_mem := gibbsMeasure_mem_chainFeasibleSet_of_isMinOn μ T hm φ
    ((isMinOn_parisiFunctional_iff μ T φ).1 hmin)
  have hG_val := gibbsObjective_gibbsMeasure_eq_of_isMinOn μ T hn hm φ hmin
  have heq : gibbsObjective μ φ ν = normalizedParisiFunctional n μ T m φ :=
    le_antisymm (gibbsObjective_le_normalizedParisiFunctional μ T hn hm hν φ)
      (hG_val ▸ hmax hG_mem)
  exact eq_gibbsMeasure_of_gibbsObjective_eq_normalizedParisiFunctional μ T hn hm hν φ heq

omit [PolishSpace S] [BorelSpace S] in
private theorem gibbsPrefixDensity_ne_zero (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (l : Fin (n + 1)) (x : PSet n → S) : gibbsPrefixDensity μ T m φ l x ≠ 0 := by
  rw [gibbsPrefixDensity_def]
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
  split_ifs
  · rw [gibbsStepDensity_def]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · exact one_ne_zero

omit [PolishSpace S] [BorelSpace S] in
private theorem gibbsPrefixDensity_ne_top (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (l : Fin (n + 1)) (x : PSet n → S) : gibbsPrefixDensity μ T m φ l x ≠ ∞ := by
  rw [gibbsPrefixDensity_def]
  refine ENNReal.prod_ne_top fun j _ ↦ ?_
  split_ifs
  · rw [gibbsStepDensity_def]; exact ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top

omit [PolishSpace S] [BorelSpace S] in
private theorem parisiPhi_eq_of_eq_gt (m' m'' : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) (hgt : ∀ j : Fin n, k < j → m' j = m'' j) :
    ∀ (r : ℕ) (l : Fin (n + 1)), n - l.1 = r → k.1 < l.1 →
      ∀ x : PSet n → S, parisiPhi μ T m' φ l x = parisiPhi μ T m'' φ l x
  | 0, l, hl, _, x => by
    have hle : l = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); subst hle
    simp [parisiPhi_last]
  | r + 1, l, hl, hkl, x => by
    have hln : l.1 < n := by omega
    let j : Fin n := ⟨l.1, hln⟩
    have hj : j.castSucc = l := Fin.ext rfl
    rw [← hj, parisiPhi_castSucc, parisiPhi_castSucc, hgt j (Fin.lt_def.2 hkl)]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [parisiPhi_eq_of_eq_gt m' m'' φ k hgt r j.succ (by simp [j]; omega) (by simp [j]; omega)]

private theorem ae_eq_gibbsPrefixDensity_of_gibbsMeasure_eq {m' m'' : Fin n → ℝ}
    (hm' : ∀ i, 0 < m' i) (hm'' : ∀ i, 0 < m'' i) (φ : (PSet n → S) →ᵇ ℝ)
    (hG : gibbsMeasure μ T m' hm' φ = gibbsMeasure μ T m'' hm'' φ) (l : Fin (n + 1)) :
    gibbsPrefixDensity μ T m' φ l =ᵐ[(productPSet μ : Measure (PSet n → S))]
      gibbsPrefixDensity μ T m'' φ l := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (productPSet μ : Measure (PSet n → S))
  let ρ : Measure (prefixPSet T l → S) := (marginal (productPSet μ) (prefixPSet T l) : Measure _)
  let f' (u : prefixPSet T l → S) :=
    gibbsPrefixDensity μ T m' φ l (patchCoord (prefixPSet T l) x₀ u)
  let f'' (u : prefixPSet T l → S) :=
    gibbsPrefixDensity μ T m'' φ l (patchCoord (prefixPSet T l) x₀ u)
  have hf'_m : Measurable f' := (measurable_gibbsPrefixDensity μ T hm' φ l).comp
    (continuous_patchCoord_snd (prefixPSet T l) x₀).measurable
  have hf''_m : Measurable f'' := (measurable_gibbsPrefixDensity μ T hm'' φ l).comp
    (continuous_patchCoord_snd (prefixPSet T l) x₀).measurable
  have hwd : ρ.withDensity f' = ρ.withDensity f'' := by
    rw [← toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm' φ l x₀,
      ← toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm'' φ l x₀,
      toMeasure_gibbsPrefixMarginal, toMeasure_gibbsPrefixMarginal, hG]
  have hae_ρ : f' =ᵐ[ρ] f'' := by
    have h1 := Measure.rnDeriv_withDensity ρ hf'_m
    rw [hwd] at h1; exact h1.symm.trans (Measure.rnDeriv_withDensity ρ hf''_m)
  have hmp : MeasurePreserving (coordProj (S := S) (prefixPSet T l))
      (productPSet μ : Measure (PSet n → S)) ρ :=
    ⟨measurable_coordProj _, (toMeasure_marginal (productPSet μ) _).symm⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hae_ρ] with x hx
  have hx' : f' (coordProj (prefixPSet T l) x) = f'' (coordProj (prefixPSet T l) x) := hx
  dsimp only [f', f''] at hx'
  rwa [gibbsPrefixDensity_eq_of_coordProj μ T m' φ l
      (coordProj_patchCoord_eq_self x₀ (coordProj (prefixPSet T l) x)),
    gibbsPrefixDensity_eq_of_coordProj μ T m'' φ l
      (coordProj_patchCoord_eq_self x₀ (coordProj (prefixPSet T l) x))] at hx'

private theorem stepKL_eq_zero_of_gibbsMeasure_eq_of_lt {m' m'' : Fin n → ℝ}
    (hm' : ∀ i, 0 < m' i) (hm'' : ∀ i, 0 < m'' i) (φ : (PSet n → S) →ᵇ ℝ)
    (hG : gibbsMeasure μ T m' hm' φ = gibbsMeasure μ T m'' hm'' φ)
    {k : Fin n} (hlt : m' k < m'' k) (hgt : ∀ j : Fin n, k < j → m' j = m'' j) :
    (stepKL μ T m' hm' φ k).toReal = 0 := by
  let P : Measure (PSet n → S) := (productPSet μ : Measure _)
  let μk : Measure (levelSet T k → S) := (marginal (productPSet μ) (levelSet T k) : Measure _)
  have hae_s := ae_eq_gibbsPrefixDensity_of_gibbsMeasure_eq μ T hm' hm'' φ hG k.succ
  have hae_c := ae_eq_gibbsPrefixDensity_of_gibbsMeasure_eq μ T hm' hm'' φ hG k.castSucc
  have hphi_s (x : PSet n → S) :
      parisiPhi μ T m' φ k.succ x = parisiPhi μ T m'' φ k.succ x :=
    parisiPhi_eq_of_eq_gt μ T m' m'' φ k hgt (n - k.succ.1) k.succ rfl (by simp) x
  let h (x : PSet n → S) : ℝ :=
    (m'' k - m' k)⁻¹ * (m'' k * parisiPhi μ T m'' φ k.castSucc x -
      m' k * parisiPhi μ T m' φ k.castSucc x)
  have hae_h : ∀ᵐ x ∂P, parisiPhi μ T m' φ k.succ x = h x := by
    filter_upwards [hae_s, hae_c] with x hxs hxc
    rw [gibbsPrefixDensity_succ, gibbsPrefixDensity_succ, hxc] at hxs
    have hstep_eq : gibbsStepDensity μ T m' φ k x = gibbsStepDensity μ T m'' φ k x :=
      (ENNReal.mul_right_inj (gibbsPrefixDensity_ne_zero μ T m'' φ k.castSucc x)
        (gibbsPrefixDensity_ne_top μ T m'' φ k.castSucc x)).1 hxs
    rw [gibbsStepDensity_def, gibbsStepDensity_def,
      ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
      Real.exp_eq_exp, ← hphi_s x] at hstep_eq
    have hdiff_ne : m'' k - m' k ≠ 0 := sub_ne_zero.2 hlt.ne'
    dsimp only [h]; field_simp; linarith
  have hprod_ae : ∀ᵐ x ∂P, ∀ᵐ y ∂μk,
      parisiPhi μ T m' φ k.succ (patchCoord (levelSet T k) x y) =
        h (patchCoord (levelSet T k) x y) :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_patchCoord μ (levelSet T k)).quasiMeasurePreserving.ae hae_h)
  have hphi_eq_ae : ∀ᵐ x ∂P,
      parisiPhi μ T m' φ k.succ x - parisiPhi μ T m' φ k.castSucc x = 0 := by
    filter_upwards [hae_h, hprod_ae] with x hxh hxy
    have hcast : parisiPhi μ T m' φ k.castSucc x = h x := by
      rw [parisiPhi_castSucc]
      have hint_eq : (∫ y : levelSet T k → S,
          Real.exp (m' k * parisiPhi μ T m' φ k.succ (patchCoord (levelSet T k) x y)) ∂μk) =
          ∫ _ : levelSet T k → S, Real.exp (m' k * h x) ∂μk := by
        refine integral_congr_ae ?_
        filter_upwards [hxy] with y hy
        have hhy : h (patchCoord (levelSet T k) x y) = h x := by
          dsimp only [h]
          have hd := coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet T k) x y
          rw [parisiPhi_eq_of_coordProj μ T m'' φ k.castSucc hd,
            parisiPhi_eq_of_coordProj μ T m' φ k.castSucc hd]
        rw [hy, hhy]
      rw [hint_eq, integral_const, smul_eq_mul]
      simp [Real.log_exp, ← mul_assoc, inv_mul_cancel₀ (hm' k).ne']
    linarith
  have hG_ac : (gibbsMeasure μ T m' hm' φ : Measure (PSet n → S)) ≪ P := by
    rw [toMeasure_gibbsMeasure, gibbsRawMeasure_def]; exact withDensity_absolutelyContinuous _ _
  rw [toReal_stepKL, integral_congr_ae (hG_ac.ae_le hphi_eq_ae), integral_zero, mul_zero]

/-- **Uniqueness of the Parisi minimizer (Bolthausen-Kistler 2012, Proposition 3.6)**:
Any two minimizers of `parisiFunctional n μ T · φ` on `parisiSimplex n` are equal. -/
theorem unique_isMinOn_parisiFunctional (hn : 0 < n) (φ : (PSet n → S) →ᵇ ℝ)
    {m' m'' : Fin n → ℝ} (hm' : m' ∈ parisiSimplex n) (hm'' : m'' ∈ parisiSimplex n)
    (hmin' : IsMinOn (fun m ↦ parisiFunctional n μ T m φ) (parisiSimplex n) m')
    (hmin'' : IsMinOn (fun m ↦ parisiFunctional n μ T m φ) (parisiSimplex n) m'') :
    m' = m'' := by
  have hminN' := (isMinOn_parisiFunctional_iff μ T φ).2 hmin'
  have hminN'' := (isMinOn_parisiFunctional_iff μ T φ).2 hmin''
  have hG : gibbsMeasure μ T m' (mem_parisiSimplex.1 hm').1 φ =
      gibbsMeasure μ T m'' (mem_parisiSimplex.1 hm'').1 φ :=
    eq_gibbsMeasure_of_isMaxOn_chainFeasibleSet μ T hn hm'' φ hminN''
      (gibbsMeasure_mem_chainFeasibleSet_of_isMinOn μ T hm' φ hmin')
      (isMaxOn_gibbsObjective_gibbsMeasure_of_isMinOn μ T hn hm' φ hminN')
  have hcontra : ∀ (a b : Fin n → ℝ) (ha : a ∈ parisiSimplex n) (hb : b ∈ parisiSimplex n),
      IsMinOn (fun m ↦ parisiFunctional n μ T m φ) (parisiSimplex n) a →
      gibbsMeasure μ T a (mem_parisiSimplex.1 ha).1 φ =
        gibbsMeasure μ T b (mem_parisiSimplex.1 hb).1 φ →
      ∀ k : Fin n, a k < b k → (∀ j : Fin n, k < j → a j = b j) → False := by
    intro a b ha hb hmina hGab k hakb hgt
    obtain ⟨_, hb_mono, hb_le1⟩ := mem_parisiSimplex.1 hb
    have hge := stepKL_ge_of_right_endpoint μ T ha φ hmina
      (fun j hkj ↦ by rw [hgt j hkj]; exact hakb.trans_le (hb_mono hkj.le))
      (hakb.trans_le (hb_le1 k))
    have hzero := stepKL_eq_zero_of_gibbsMeasure_eq_of_lt μ T (mem_parisiSimplex.1 ha).1
      (mem_parisiSimplex.1 hb).1 φ hGab hakb hgt
    have hpos : 0 < Real.log 2 / (n : ℝ) := div_pos (Real.log_pos (by norm_num)) (Nat.cast_pos.2 hn)
    linarith
  by_contra hne
  have hne_set : (Finset.univ.filter fun k : Fin n ↦ m' k ≠ m'' k).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne; ext k; by_contra hk
    have : k ∈ Finset.univ.filter fun i : Fin n ↦ m' i ≠ m'' i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    rw [hempty] at this; exact Finset.notMem_empty k this
  let k := (Finset.univ.filter fun i : Fin n ↦ m' i ≠ m'' i).max' hne_set
  have hk_ne : m' k ≠ m'' k := (Finset.mem_filter.1 (Finset.max'_mem _ hne_set)).2
  have hk_gt (j : Fin n) (hkj : k < j) : m' j = m'' j := by
    by_contra hjne
    exact (not_le_of_gt hkj)
      (Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne⟩))
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact hcontra m' m'' hm' hm'' hmin' hG k hlt hk_gt
  · exact hcontra m'' m' hm'' hm' hmin'' hG.symm k hgt fun j hkj ↦ (hk_gt j hkj).symm

end StrongDualityAndUniqueness

end Papers.arxiv_2106_07279
