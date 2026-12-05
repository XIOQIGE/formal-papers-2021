module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.ActionAnglePoincare
public import Papers.arxiv_2103_06699.AsymmetricFourier
public import Papers.arxiv_2103_06699.DiscreteMapInvariance
public import Papers.arxiv_2103_06699.ImplicitResonanceZero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Main Unboundedness Theorem, Time-Reversal Duality, and Semi-Perturbative Corollary

This module formalizes in Lean under standard Lean axioms the main theorem and first group of
corollaries from Section 4 (`\label{sec-4}`) of A. Boscaggin, W. Dambrosio, and D. Papini,
*Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
(`arXiv:2103.06699v1`).

## Main declarations

- `Papers.«arxiv-2103.06699».unbounded_solutions_of_resonance_isDPlus` (Theorem 4.1,
  `\label{teo-main}`, `\label{eq-tesi1}`): if `L ω = 0` and `planarJacobian L ω` is a `𝒟⁺`-matrix,
  then there exists a measurable set `E ⊆ ℝ² × ℝ²` of infinite Lebesgue measure such that every
  solution starting in `E` satisfies `|x_i(t)|² + |x_i'(t)|² → +∞` as `t → +∞` (`i = 0, 1`).
- `Papers.«arxiv-2103.06699».unbounded_solutions_of_resonance_isDMinus` (Remark 4.2,
  `\label{rem-solmenoinfinito}`): dual `𝒟⁻` theorem producing an infinite-measure set `E` of initial
  data with `|x_i(t)|² + |x_i'(t)|² → +∞` as `t → -∞` (`i = 0, 1`).
- `Papers.«arxiv-2103.06699».small_coupling_unbounded_solutions_of_simple_zeros` (Corollary 4.3,
  `\label{cor-piccolo}`): when each uncoupled resonance function `Φ_i` has a simple zero with
  `Φ_i'(ω*_i) < 0`, all sufficiently small asymptotic couplings `|φ_i(+∞)| < φ*` yield future
  unbounded solutions on an infinite-measure set.
- `Papers.«arxiv-2103.06699».dual_small_coupling_of_simple_zeros_deriv_pos` (Remark 4.4): dual past
  unboundedness result when `Φ_i'(ω*_i) > 0`.
- `Papers.«arxiv-2103.06699».symmetric_small_coupling_of_fourierMode_ne_zero` (Remark 4.5,
  `\label{rem-lineare}`): symmetric linear specialization `a_i = b_i = n²` when
  `fourierMode n p_i ≠ 0`.

## Source correspondence

- Theorem 4.1 (`\label{teo-main}`, `\label{eq-tesi1}`): `unbounded_solutions_of_resonance_isDPlus`.
- Remark 4.2 (`\label{rem-solmenoinfinito}`): `unbounded_solutions_of_resonance_isDMinus`.
- Corollary 4.3 (`\label{cor-piccolo}`): `small_coupling_unbounded_solutions_of_simple_zeros`.
- Remark 4.4 (following `\label{cor-piccolo}`): `dual_small_coupling_of_simple_zeros_deriv_pos`.
- Remark 4.5 (`\label{rem-lineare}`): `symmetric_small_coupling_of_fourierMode_ne_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Main Theorem 4.1 (`\label{teo-main}`) and Remark 4.2 (`\label{rem-solmenoinfinito}`) -/

private lemma tendsto_norm_sq_mul_const_atTop {c : ℝ} (hc : 0 < c) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop) {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, (r k) ^ 2 ≤ c * g k) :
    Filter.Tendsto g Filter.atTop Filter.atTop := by
  have hr_sq : Filter.Tendsto (fun k : ℕ ↦ (r k) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hr ⊢
    intro B
    filter_upwards [hr (max 1 B)] with k hk
    have h1 : 1 ≤ r k := (le_max_left 1 B).trans hk
    have hB : B ≤ r k := (le_max_right 1 B).trans hk
    nlinarith
  have hcg : Filter.Tendsto (fun k : ℕ ↦ c * g k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hg hr_sq
  simpa [inv_mul_cancel_left₀ hc.ne'] using hcg.const_mul_atTop (inv_pos.mpr hc)

/-- **Theorem 4.1** (`\label{teo-main}`, `\label{eq-tesi1}`): Assume `IsResonantPair n (a i) (b i)`
for `i = 0, 1`, `p i` continuous and `2π`-periodic, `φ i` locally Lipschitz and bounded with
`φ i (±∞) = ±φ_inf i`. If `resonanceFun n a b φ_inf p ω = 0` and
`IsDPlus (planarJacobian (resonanceFun n a b φ_inf p) ω)`, then there exists a measurable set
`E ⊆ ℝ² × ℝ²` of infinite Lebesgue measure such that every solution `x` with `(x 0, deriv x 0) ∈ E`
satisfies `|x t i|² + |deriv x t i|² → +∞` as `t → +∞` for `i = 0, 1`. -/
theorem unbounded_solutions_of_resonance_isDPlus
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hω_zero : resonanceFun n a b φ_inf p ω = 0)
    (hω_dplus : IsDPlus (planarJacobian (resonanceFun n a b φ_inf p) ω)) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
      ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
        ∀ i : Fin 2,
          Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
            Filter.atTop Filter.atTop := by
  obtain ⟨R_aa, hR_aa_ge, hflow⟩ :=
    exists_actionAngleFlow2Pi_threshold h hφ_lip hφ_bdd hp_cont hp_per
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := resonanceFun n a b φ_inf p
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    poincareRemainderG n a b φ φ_inf p R_aa
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    poincareRemainderF n a b φ φ_inf p R_aa
  have hL_c1 : ContDiff ℝ 1 L := contDiff_resonanceFun h φ_inf hp_cont
  have hL_per : IsPlanarTwoPiPeriodic L := isPlanarTwoPiPeriodic_resonanceFun h φ_inf p
  have hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r) :=
    isPlanarTwoPiPeriodic_poincareRemainderG h φ_inf hφ_lip hφ_bdd hp_cont hp_per R_aa
  have hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r) :=
    isPlanarTwoPiPeriodic_poincareRemainderF h φ_inf hφ_lip hφ_bdd hp_cont hp_per R_aa
  have hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε :=
    tendsto_poincareRemainderG h hφ_lip hφ_bdd hp_cont hp_per hφ_lim R_aa
  have hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε :=
    tendsto_poincareRemainderF h hφ_lip hφ_bdd hp_cont hp_per hφ_lim R_aa
  obtain ⟨R₀, hR₀_pos, Θ, hΘ_mem, lam, hlam_pos, η, hη_mem, _, _, hAll⟩ :=
    exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus
      hL_c1 hL_per hG_per hF_per hω_zero hω_dplus hG_lim hF_lim
  let R : ℝ := max R₀ R_aa
  have hR_ge_R0 : R₀ ≤ R := le_max_left R₀ R_aa
  have hR_ge_Raa : R_aa ≤ R := le_max_right R₀ R_aa
  have hR_pos : 0 < R := hR₀_pos.trans_le hR_ge_R0
  obtain ⟨hMaps, _, hTendsto⟩ := hAll R hR_ge_R0
  let E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    actionAngleToPhase n a b '' coveringWedge ω R Θ lam η
  have hE_meas : MeasurableSet E :=
    measurableSet_image_coveringWedge h ω hR_pos hΘ_mem.2
  have hE_vol : MeasureTheory.volume E = ⊤ :=
    volume_image_coveringWedge_eq_top h ω hR_pos hΘ_mem.1 hΘ_mem.2 hlam_pos hη_mem.1 hη_mem.2
  refine ⟨E, hE_meas, hE_vol, fun z₀ hz₀ x hx_sol hx0 i ↦ ?_⟩
  rcases hz₀ with ⟨⟨θ₀, r₀⟩, hp₀_mem, rfl⟩
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ (asymptoticDiscreteLift (fun _ ↦ (n : ℤ)) L G F)^[k] (θ₀, r₀)
  have hz_tor_mem :
      (toTwoTorus θ₀, r₀) ∈ torusWedge (toTwoTorus ω) R Θ lam η := by
    rw [← image_coveringWedge_eq_torusWedge ω R Θ lam η]
    exact ⟨(θ₀, r₀), hp₀_mem, rfl⟩
  have hconj : ∀ k : ℕ,
      (toTwoTorus (seq k).1, (seq k).2) =
        (asymptoticDiscreteMap L G F)^[k] (toTwoTorus θ₀, r₀) ∧
      R ≤ (seq k).2 0 ∧ R ≤ (seq k).2 1 ∧
      (x (2 * (k : ℝ) * Real.pi), deriv x (2 * (k : ℝ) * Real.pi)) =
        actionAngleToPhase n a b (seq k) := by
    intro k
    induction k with
    | zero =>
      rw [mem_coveringWedge_iff] at hp₀_mem
      refine ⟨rfl, hp₀_mem.1, hp₀_mem.2.1, ?_⟩
      simpa [seq] using hx0
    | succ k ih =>
      obtain ⟨htor_k, hr0_k, hr1_k, hx_k⟩ := ih
      have hseq_succ : seq (k + 1) =
          asymptoticDiscreteLift (fun _ ↦ (n : ℤ)) L G F (seq k) :=
        Function.iterate_succ_apply' (asymptoticDiscreteLift (fun _ ↦ (n : ℤ)) L G F) k (θ₀, r₀)
      have htor_succ :
          (toTwoTorus (seq (k + 1)).1, (seq (k + 1)).2) =
            (asymptoticDiscreteMap L G F)^[k + 1] (toTwoTorus θ₀, r₀) := by
        rw [hseq_succ, ← Prod.eta (seq k),
          ← asymptoticDiscreteMap_toTwoTorus hL_per hG_per hF_per (fun _ ↦ (n : ℤ))
            (seq k).1 (seq k).2,
          htor_k, ← Function.iterate_succ_apply' (asymptoticDiscreteMap L G F) k]
      have hmem_succ :
          (toTwoTorus (seq (k + 1)).1, (seq (k + 1)).2) ∈
            torusWedge (toTwoTorus ω) R Θ lam η := by
        rw [htor_succ]
        exact hMaps.iterate (k + 1) hz_tor_mem
      rw [mem_torusWedge_iff] at hmem_succ
      have hflow_k := hflow (seq k).1 (seq k).2 (hR_ge_Raa.trans hr0_k) (hR_ge_Raa.trans hr1_k)
      have hpos_k : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          0 < (actionAngleFlow2Pi n a b φ p (seq k) t).2 0 ∧
          0 < (actionAngleFlow2Pi n a b φ p (seq k) t).2 1 := fun t ht ↦
        ⟨by linarith [hflow_k.2.2 t ht 0], by linarith [hflow_k.2.2 t ht 1]⟩
      have hpoinc_lift := poincareFlowMap_actionAngleToPhase_eq_lift h φ_inf
        hφ_lip hφ_bdd hp_cont hp_per (by linarith : 0 < R_aa)
        (hR_ge_Raa.trans hr0_k) (hR_ge_Raa.trans hr1_k)
        (by simpa only [Prod.eta] using ⟨hflow_k.1, hflow_k.2.1, hpos_k⟩)
      have hx_succ :
          (x (2 * ((k + 1 : ℕ) : ℝ) * Real.pi), deriv x (2 * ((k + 1 : ℕ) : ℝ) * Real.pi)) =
            actionAngleToPhase n a b (seq (k + 1)) := by
        calc
          (x (2 * ((k + 1 : ℕ) : ℝ) * Real.pi), deriv x (2 * ((k + 1 : ℕ) : ℝ) * Real.pi))
              = (poincareFlowMap a b φ p)^[k + 1] (x 0, deriv x 0) :=
            (poincareFlowMap_iterate hφ_lip hp_per hx_sol (k + 1)).symm
          _ = poincareFlowMap a b φ p ((poincareFlowMap a b φ p)^[k] (x 0, deriv x 0)) :=
            Function.iterate_succ_apply' _ _ _
          _ = poincareFlowMap a b φ p
                (x (2 * (k : ℝ) * Real.pi), deriv x (2 * (k : ℝ) * Real.pi)) := by
            rw [poincareFlowMap_iterate hφ_lip hp_per hx_sol k]
          _ = poincareFlowMap a b φ p (actionAngleToPhase n a b (seq k)) := by rw [hx_k]
          _ = actionAngleToPhase n a b (seq (k + 1)) := by
            rw [hseq_succ]; simpa only [Prod.eta] using hpoinc_lift
      exact ⟨htor_succ, hmem_succ.1, hmem_succ.2.1, hx_succ⟩
  have hr_atTop : Filter.Tendsto (fun k : ℕ ↦ (seq k).2 i) Filter.atTop Filter.atTop := by
    have ht_eq : (fun k : ℕ ↦ (seq k).2 i) =
        fun k : ℕ ↦ (((asymptoticDiscreteMap L G F)^[k] (toTwoTorus θ₀, r₀)).2) i := by
      ext k
      exact congrArg (fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦ z.2 i) (hconj k).1
    rw [ht_eq]
    exact hTendsto (toTwoTorus θ₀, r₀) hz_tor_mem i
  have hsample_atTop :
      Filter.Tendsto
        (fun k : ℕ ↦ |x (2 * (k : ℝ) * Real.pi) i| ^ 2 +
          |deriv x (2 * (k : ℝ) * Real.pi) i| ^ 2)
        Filter.atTop Filter.atTop := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h i).n_pos
    let C : ℝ := max 1 (max (a i) (b i)) / 2
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hc_pos : 0 < C / (n : ℝ) := div_pos hC_pos hn_pos
    refine tendsto_norm_sq_mul_const_atTop hc_pos hr_atTop fun k ↦ ?_
    obtain ⟨_, hr0_k, hr1_k, hx_k⟩ := hconj k
    have hr_nn : 0 ≤ (seq k).2 i := by
      fin_cases i
      · exact hR_pos.le.trans hr0_k
      · exact hR_pos.le.trans hr1_k
    have hE_eq := oscillatorEnergy_actionAngleToPhase (h i) (θ := (seq k).1) (r := (seq k).2) hr_nn
    have hx_fst : x (2 * (k : ℝ) * Real.pi) i = (actionAngleToPhase n a b (seq k)).1 i :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 i) hx_k
    have hx_snd : deriv x (2 * (k : ℝ) * Real.pi) i = (actionAngleToPhase n a b (seq k)).2 i :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.2 i) hx_k
    rw [← hx_fst, ← hx_snd] at hE_eq
    have hE_le := oscillatorEnergy_le_mul_norm_sq (a i) (b i)
      (x (2 * (k : ℝ) * Real.pi) i) (deriv x (2 * (k : ℝ) * Real.pi) i)
    rw [hE_eq] at hE_le
    calc
      ((seq k).2 i) ^ 2
          = ((n : ℝ) * ((seq k).2 i) ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (C * (|x (2 * (k : ℝ) * Real.pi) i| ^ 2 +
            |deriv x (2 * (k : ℝ) * Real.pi) i| ^ 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hE_le hn_pos.le
      _ = (C / (n : ℝ)) * (|x (2 * (k : ℝ) * Real.pi) i| ^ 2 +
            |deriv x (2 * (k : ℝ) * Real.pi) i| ^ 2) := by ring
  obtain ⟨M_φ, hM_φ⟩ := hφ_bdd i
  obtain ⟨M_p, _, hM_p⟩ := exists_bound_of_continuous_periodic (hp_cont i) (hp_per i)
  exact tendsto_norm_sq_atTop_of_tendsto_samples hx_sol (h i).a_pos (h i).b_pos
    hM_φ hM_p hsample_atTop

private def timeRevPhaseEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun := Prod.map id Neg.neg
  invFun := Prod.map id Neg.neg
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z₁ z₂ := by
    ext i
    · simp
    · simp; abel
  map_smul' c z := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

private lemma volume_timeRevPhaseEquiv_image
    (s : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume (timeRevPhaseEquiv '' s) = MeasureTheory.volume s := by
  have hhaar : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  rw [MeasureTheory.Measure.addHaar_image_continuousLinearEquiv MeasureTheory.volume
    timeRevPhaseEquiv s]
  have hlin : (timeRevPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) := by
    ext z
    · simp [timeRevPhaseEquiv]
    · simp [timeRevPhaseEquiv]
    · simp [timeRevPhaseEquiv]
    · simp [timeRevPhaseEquiv]
  have hdet : LinearMap.det (timeRevPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [hlin, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num
  change ENNReal.ofReal |LinearMap.det (timeRevPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))| * MeasureTheory.volume s =
    MeasureTheory.volume s
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]

/-- **Remark 4.2** (`\label{rem-solmenoinfinito}`): Dual past unboundedness theorem. If
`resonanceFun n a b φ_inf p ω = 0` and `IsDMinus (planarJacobian (resonanceFun n a b φ_inf p) ω)`,
then there exists a measurable set `E ⊆ ℝ² × ℝ²` of infinite Lebesgue measure such that every
solution `x` with `(x 0, deriv x 0) ∈ E` satisfies `|x t i|² + |deriv x t i|² → +∞` as `t → -∞`
for `i = 0, 1`. -/
theorem unbounded_solutions_of_resonance_isDMinus
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hω_zero : resonanceFun n a b φ_inf p ω = 0)
    (hω_dminus : IsDMinus (planarJacobian (resonanceFun n a b φ_inf p) ω)) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
      ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
        ∀ i : Fin 2,
          Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
            Filter.atBot Filter.atTop := by
  let p_rev : Fin 2 → ℝ → ℝ := fun i t ↦ p i (-t)
  have hp_rev_cont : ∀ i, Continuous (p_rev i) := fun i ↦ (hp_cont i).comp continuous_neg
  have hp_rev_per : ∀ i, Function.Periodic (p_rev i) (2 * Real.pi) := fun i t ↦ by
    dsimp [p_rev]
    have h1 := hp_per i (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    exact h1.symm
  have hL_rev_eq :
      resonanceFun n a b φ_inf p_rev = fun θ ↦ resonanceFun n a b φ_inf p (-θ) :=
    funext (resonanceFun_timeRev (h 0).n_pos a b φ_inf hp_per)
  have hω_rev_zero : resonanceFun n a b φ_inf p_rev (-ω) = 0 := by
    rw [hL_rev_eq]
    dsimp only
    rw [neg_neg]
    exact hω_zero
  have hω_rev_dplus :
      IsDPlus (planarJacobian (resonanceFun n a b φ_inf p_rev) (-ω)) := by
    have hdiff : DifferentiableAt ℝ (resonanceFun n a b φ_inf p) (-(-ω)) := by
      rw [neg_neg]
      exact (contDiff_resonanceFun h φ_inf hp_cont).differentiable one_ne_zero ω
    rw [hL_rev_eq, planarJacobian_comp_neg hdiff, neg_neg, isDPlus_neg_iff]
    exact hω_dminus
  obtain ⟨E_rev, hErev_meas, hErev_vol, hErev_blow⟩ :=
    unbounded_solutions_of_resonance_isDPlus h hφ_lip hφ_bdd hφ_lim hp_rev_cont hp_rev_per
      hω_rev_zero hω_rev_dplus
  let E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    timeRevPhaseEquiv '' E_rev
  have hE_meas : MeasurableSet E :=
    timeRevPhaseEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hErev_meas
  have hE_vol : MeasureTheory.volume E = ⊤ :=
    (volume_timeRevPhaseEquiv_image E_rev).trans hErev_vol
  refine ⟨E, hE_meas, hE_vol, fun z₀ hz₀ x hx_sol hx0 i ↦ ?_⟩
  rcases hz₀ with ⟨z_rev, hz_rev_mem, rfl⟩
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (-t)
  have hy_sol : IsCoupledAsymmetricOscillatorSol a b φ p_rev y :=
    isCoupledAsymmetricOscillatorSol_neg hx_sol
  have hy_deriv : ∀ t : ℝ, deriv y t = -deriv x (-t) := fun t ↦ by
    simpa [y] using deriv_comp_neg (f := x) (x := t)
  have hy0 : (y 0, deriv y 0) = z_rev := by
    have hx_fst : x 0 = z_rev.1 := congrArg Prod.fst hx0
    have hx_snd : deriv x 0 = -z_rev.2 := congrArg Prod.snd hx0
    refine Prod.ext ?_ ?_
    · simpa [y] using hx_fst
    · rw [hy_deriv 0, neg_zero, hx_snd, neg_neg]
  have hy_atTop := hErev_blow z_rev hz_rev_mem y hy_sol hy0 i
  have hneg_tend : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atBot.mpr ⟨-B, fun _ ht ↦ by linarith⟩
  have hcomp := hy_atTop.comp hneg_tend
  refine hcomp.congr fun t ↦ ?_
  dsimp [Function.comp_def, y]
  rw [hy_deriv (-t), neg_neg, PiLp.neg_apply, abs_neg]

/-! ### 2. Corollary 4.3 (`\label{cor-piccolo}`), Remark 4.4, and Remark 4.5 -/

private theorem contDiff_resonanceFun_bivariate
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) :
    ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        resonanceFun n a b q.1 p q.2) := by
  have heq :
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          resonanceFun n a b q.1 p q.2) =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘ fun q i ↦
          scalarResonanceFun n (a i) (b i) (p i) (q.2 i) +
            asymmetricGamma n (a i) * (n : ℝ) * q.1 i *
              (asymmetricLambda n (a i) (b i) (a (i + 1)) (q.2 i - q.2 (i + 1)) -
                asymmetricAlpha (a i) (b i)) := by
    ext q i
    simp [resonanceFun_apply]
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hq1 : ∀ j : Fin 2,
      ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 j) :=
    fun j ↦ ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).contDiff
  have hq2 : ∀ j : Fin 2,
      ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 j) :=
    fun j ↦ ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).contDiff
  have hPhi : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      scalarResonanceFun n (a i) (b i) (p i) (q.2 i)) :=
    (contDiff_scalarResonanceFun (h i) (hp i)).comp (hq2 i)
  have hLam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      asymmetricLambda n (a i) (b i) (a (i + 1)) (q.2 i - q.2 (i + 1))) :=
    ((contDiff_asymmetricLambda (h i) (a (i + 1))).of_le (m := 1) (by norm_num)).comp
      ((hq2 i).sub (hq2 (i + 1)))
  have hCoup : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      asymmetricGamma n (a i) * (n : ℝ) * q.1 i *
        (asymmetricLambda n (a i) (b i) (a (i + 1)) (q.2 i - q.2 (i + 1)) -
          asymmetricAlpha (a i) (b i))) :=
    (contDiff_const.mul (hq1 i)).mul (hLam.sub contDiff_const)
  exact hPhi.add hCoup

private lemma planarJacobian_resonanceFun_zero_eq_diagonal
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (ω_star : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian (fun θ ↦ resonanceFun n a b 0 p θ) ω_star =
      Matrix.diagonal fun i ↦ deriv (scalarResonanceFun n (a i) (b i) (p i)) (ω_star i) := by
  rw [show (fun θ ↦ resonanceFun n a b 0 p θ) = resonanceFun n a b 0 p from rfl]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (planarJacobian_resonanceFun_diag h 0 hp ω_star 0).trans (by simp [Matrix.diagonal])
  · have h01 := planarJacobian_resonanceFun_offDiag h 0 hp ω_star 0
    rw [show (0 : Fin 2) + 1 = 1 by decide] at h01
    exact h01.trans (by simp [Matrix.diagonal])
  · have h10 := planarJacobian_resonanceFun_offDiag h 0 hp ω_star 1
    rw [show (1 : Fin 2) + 1 = 0 by decide] at h10
    exact h10.trans (by simp [Matrix.diagonal])
  · exact (planarJacobian_resonanceFun_diag h 0 hp ω_star 1).trans (by simp [Matrix.diagonal])

/-- **Corollary 4.3** (`\label{cor-piccolo}`): Assume `IsResonantPair n (a i) (b i)`, `p i`
continuous and `2π`-periodic, and that each scalar resonance function `Φ_i` admits a simple zero
`ω_star i` with `deriv Φ_i (ω_star i) < 0`. Then there exists `φ_star > 0` such that for every
locally Lipschitz bounded `φ_i` satisfying `φ_i(±∞) = ±φ_inf i` and `|φ_inf i| < φ_star`, there
exists an infinite-measure set `E ⊆ ℝ² × ℝ²` of future unbounded solutions (`t → +∞`). -/
theorem small_coupling_unbounded_solutions_of_simple_zeros
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {p : Fin 2 → ℝ → ℝ}
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (ω_star : EuclideanSpace ℝ (Fin 2))
    (hΦ_zero : ∀ i : Fin 2, scalarResonanceFun n (a i) (b i) (p i) (ω_star i) = 0)
    (hΦ_deriv : ∀ i : Fin 2, deriv (scalarResonanceFun n (a i) (b i) (p i)) (ω_star i) < 0) :
    ∃ φ_star > 0,
      ∀ (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ),
        (∀ i, LocallyLipschitz (φ i)) →
        (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) →
        (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
          Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) →
        (∀ i, |φ_inf i| < φ_star) →
        ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
          ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
            ∀ i : Fin 2,
              Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                Filter.atTop Filter.atTop := by
  let H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ resonanceFun n a b q.1 p q.2
  have hH_c1 : ContDiff ℝ 1 H := contDiff_resonanceFun_bivariate h hp_cont
  have hH_zero : H (0, ω_star) = 0 := by
    ext i
    simp [H, hΦ_zero i]
  have hH_jac :
      planarJacobian (fun θ ↦ H (0, θ)) ω_star =
        Matrix.diagonal fun i ↦ deriv (scalarResonanceFun n (a i) (b i) (p i)) (ω_star i) :=
    planarJacobian_resonanceFun_zero_eq_diagonal h hp_cont ω_star
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_zero_and_isDPlus_of_contDiff_diag_neg
    hH_c1 hH_zero hH_jac (hΦ_deriv 0) (hΦ_deriv 1)
  refine ⟨δ, hδ_pos, fun φ φ_inf hφ_lip hφ_bdd hφ_lim hφ_small ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 φ_inf
  have hv0 : |v 0| < δ := hφ_small 0
  have hv1 : |v 1| < δ := hφ_small 1
  obtain ⟨ω, hω_zero, hω_dplus⟩ := hδ v hv0 hv1
  have hL_eq : (fun θ ↦ H (v, θ)) = resonanceFun n a b φ_inf p := by
    ext θ i
    simp [H, v]
  rw [hL_eq] at hω_dplus
  have hω_zero' : resonanceFun n a b φ_inf p ω = 0 := by
    simpa [H, v] using hω_zero
  exact unbounded_solutions_of_resonance_isDPlus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
    hω_zero' hω_dplus

/-- **Remark 4.4**: Dual semi-perturbative past unboundedness corollary. When each uncoupled
resonance function `Φ_i` has a simple zero `ω_star i` with `0 < deriv Φ_i (ω_star i)`, all
sufficiently small asymptotic couplings `|φ_inf i| < φ_star` yield past unbounded solutions
(`t → -∞`) on an infinite-measure set `E ⊆ ℝ² × ℝ²`. -/
theorem dual_small_coupling_of_simple_zeros_deriv_pos
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {p : Fin 2 → ℝ → ℝ}
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (ω_star : EuclideanSpace ℝ (Fin 2))
    (hΦ_zero : ∀ i : Fin 2, scalarResonanceFun n (a i) (b i) (p i) (ω_star i) = 0)
    (hΦ_deriv : ∀ i : Fin 2, 0 < deriv (scalarResonanceFun n (a i) (b i) (p i)) (ω_star i)) :
    ∃ φ_star > 0,
      ∀ (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ),
        (∀ i, LocallyLipschitz (φ i)) →
        (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) →
        (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
          Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) →
        (∀ i, |φ_inf i| < φ_star) →
        ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
          ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
            ∀ i : Fin 2,
              Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                Filter.atBot Filter.atTop := by
  let H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ resonanceFun n a b q.1 p q.2
  have hH_c1 : ContDiff ℝ 1 H := contDiff_resonanceFun_bivariate h hp_cont
  have hH_zero : H (0, ω_star) = 0 := by
    ext i
    simp [H, hΦ_zero i]
  have hH_jac :
      planarJacobian (fun θ ↦ H (0, θ)) ω_star =
        Matrix.diagonal fun i ↦ deriv (scalarResonanceFun n (a i) (b i) (p i)) (ω_star i) :=
    planarJacobian_resonanceFun_zero_eq_diagonal h hp_cont ω_star
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_zero_and_isDMinus_of_contDiff_diag_pos
    hH_c1 hH_zero hH_jac (hΦ_deriv 0) (hΦ_deriv 1)
  refine ⟨δ, hδ_pos, fun φ φ_inf hφ_lip hφ_bdd hφ_lim hφ_small ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 φ_inf
  have hv0 : |v 0| < δ := hφ_small 0
  have hv1 : |v 1| < δ := hφ_small 1
  obtain ⟨ω, hω_zero, hω_dminus⟩ := hδ v hv0 hv1
  have hL_eq : (fun θ ↦ H (v, θ)) = resonanceFun n a b φ_inf p := by
    ext θ i
    simp [H, v]
  rw [hL_eq] at hω_dminus
  have hω_zero' : resonanceFun n a b φ_inf p ω = 0 := by
    simpa [H, v] using hω_zero
  exact unbounded_solutions_of_resonance_isDMinus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
    hω_zero' hω_dminus

/-- **Remark 4.5** (`\label{rem-lineare}`): In the symmetric linear case `a_i = b_i = n²`
(`i = 0, 1`), nonvanishing `n`-th Fourier modes `fourierMode n (p i) ≠ 0` yield both simple zeros
with negative derivative and simple zeros with positive derivative for `Φ_i`. Hence both
Corollary 4.3 and Remark 4.4 apply, giving `φ_star > 0` below which unbounded solutions exist in
both future and past on infinite-measure sets `E_pos, E_neg ⊆ ℝ² × ℝ²`. -/
theorem symmetric_small_coupling_of_fourierMode_ne_zero
    {n : ℕ} (hn : 0 < n) {p : Fin 2 → ℝ → ℝ}
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (hp_mode : ∀ i, fourierMode n (p i) ≠ 0) :
    let a : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
    let b : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
    ∃ φ_star > 0,
      ∀ (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ),
        (∀ i, LocallyLipschitz (φ i)) →
        (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) →
        (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
          Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) →
        (∀ i, |φ_inf i| < φ_star) →
        (∃ E_pos : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          MeasurableSet E_pos ∧ MeasureTheory.volume E_pos = ⊤ ∧
          ∀ z₀ ∈ E_pos, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
            ∀ i : Fin 2,
              Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                Filter.atTop Filter.atTop) ∧
        (∃ E_neg : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          MeasurableSet E_neg ∧ MeasureTheory.volume E_neg = ⊤ ∧
          ∀ z₀ ∈ E_neg, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
            ∀ i : Fin 2,
              Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                Filter.atBot Filter.atTop) := by
  intro a b
  have h : ∀ i, IsResonantPair n (a i) (b i) := fun _ ↦ isResonantPair_sq_self hn
  have hneg_ex : ∀ i : Fin 2, ∃ θ : ℝ,
      scalarResonanceFun n (a i) (b i) (p i) θ = 0 ∧
      deriv (scalarResonanceFun n (a i) (b i) (p i)) θ < 0 := fun i ↦
    (exists_simple_zero_scalarResonanceFun_symm_iff hn (hp_cont i)).mpr (hp_mode i)
  choose ω_neg hω_neg_z hω_neg_d using hneg_ex
  have hpos_ex : ∀ i : Fin 2, ∃ θ : ℝ,
      scalarResonanceFun n (a i) (b i) (p i) θ = 0 ∧
      0 < deriv (scalarResonanceFun n (a i) (b i) (p i)) θ := fun i ↦ by
    obtain ⟨ψ, hψ⟩ := exists_phase_scalarResonanceFun_symm hn (hp_cont i)
    let c : ℝ := -(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n (p i)‖
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_neg : c < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (by positivity)) (norm_pos_iff.mpr (hp_mode i))
    refine ⟨Real.pi / 2 - ψ, ?_, ?_⟩
    · rw [hψ, show Real.pi / 2 - ψ + ψ = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
    · have hfun : scalarResonanceFun n (a i) (b i) (p i) =
          fun θ ↦ c * Real.cos (θ + ψ) := funext hψ
      have harg : HasDerivAt (fun θ : ℝ ↦ θ + ψ) 1 (Real.pi / 2 - ψ) :=
        (hasDerivAt_id (Real.pi / 2 - ψ)).add_const ψ
      have hd : HasDerivAt (fun θ : ℝ ↦ c * Real.cos (θ + ψ))
          (c * (-Real.sin (Real.pi / 2 - ψ + ψ) * 1)) (Real.pi / 2 - ψ) :=
        harg.cos.const_mul c
      rw [hfun, hd.deriv, show Real.pi / 2 - ψ + ψ = Real.pi / 2 by ring, Real.sin_pi_div_two]
      linarith
  choose ω_pos hω_pos_z hω_pos_d using hpos_ex
  obtain ⟨φ₁, hφ₁, hcor⟩ := small_coupling_unbounded_solutions_of_simple_zeros h hp_cont hp_per
    (WithLp.toLp 2 ω_neg) hω_neg_z hω_neg_d
  obtain ⟨φ₂, hφ₂, hdual⟩ := dual_small_coupling_of_simple_zeros_deriv_pos h hp_cont hp_per
    (WithLp.toLp 2 ω_pos) hω_pos_z hω_pos_d
  refine ⟨min φ₁ φ₂, lt_min hφ₁ hφ₂, fun φ φ_inf hφ_lip hφ_bdd hφ_lim hφ_lt ↦ ⟨?_, ?_⟩⟩
  · exact hcor φ φ_inf hφ_lip hφ_bdd hφ_lim fun i ↦ lt_of_lt_of_le (hφ_lt i) (min_le_left _ _)
  · exact hdual φ φ_inf hφ_lip hφ_bdd hφ_lim fun i ↦ lt_of_lt_of_le (hφ_lt i) (min_le_right _ _)

end Papers.arxiv_2103_06699

end
