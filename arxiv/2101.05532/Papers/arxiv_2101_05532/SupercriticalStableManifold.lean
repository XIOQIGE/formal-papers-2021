module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalBasins
public import Papers.arxiv_2101_05532.SupercriticalFlow

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_05532.ChartStability
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalTraps
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Supercritical Stable Manifold Branches and Backward $\alpha$-Limits

Construction, classification, uniqueness up to time shift, and $\alpha$-limit behavior of the
two non-stationary components of the stable manifold $W^s(P_0)$ in the supercritical regime
($k_2 e_T < k_0$, `arXiv:2101.05532v1`, §6 Remark, lines 740--742):
1. `γ_ne` lies strictly inside $\{s > \widehat{s},\; c > \widehat{c}\}$ and converges to
   `equatorP2` as $t \to -\infty$ (`omegaLimit atBot ... {γ_ne 0} = {equatorP2}`).
2. `γ_sw` lies strictly inside $\{s < \widehat{s},\; e_T < c < \widehat{c}\}$ and converges to
   `-equatorP1` as $t \to -\infty$ (`omegaLimit atBot ... {γ_sw 0} = {-equatorP1} ⊆
   {-equatorP1, -equatorP2, equatorP3}`).

Also exports the reusable backward trapping and $P_2$-$\alpha$-limit theorem
`ReactionRates.tendsto_equatorP2_atBot_of_gt_stationaryPt` for trajectories entering
$\{s > \widehat{s},\; c > \widehat{c}\}$ disjoint from `basinNegP3`.

## Main declarations

* `Papers.arxiv_2101_05532.tendsto_liftUpperHemisphere_neg_equatorP1_of`.
* `Papers.arxiv_2101_05532.ReactionRates.omegaLimit_atBot_eq_singleton_of_tendsto`.
* `Papers.arxiv_2101_05532.ReactionRates.tendsto_equatorP2_atBot_of_gt_stationaryPt`.
* `Papers.arxiv_2101_05532.ReactionRates.exists_saddle_stable_branches_supercritical`.
* `Papers.arxiv_2101_05532.ReactionRates.stableManifoldP0_branches_eq`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): stable manifold $W^s(P_0)$ components and
  $\alpha$-limits.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal Topology

/-! ### 1. Planar $-P_1$ Criterion, $\alpha$-Limit Helpers, and Stable-Graph Setup -/

private noncomputable def e3NegXY (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  X - (2 * X 0) • equatorP1 - (2 * X 1) • equatorP2

private lemma continuous_e3NegXY : Continuous e3NegXY := by
  have hc (i : Fin 3) : Continuous (fun X : EuclideanSpace ℝ (Fin 3) ↦ X i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  exact (continuous_id.sub ((continuous_const.mul (hc 0)).smul continuous_const)).sub
    ((continuous_const.mul (hc 1)).smul continuous_const)

/-- Planar blowup criterion for convergence to $-P_1 = (-1, 0, 0)$ on `poincareSphere`. -/
theorem tendsto_liftUpperHemisphere_neg_equatorP1_of {ι : Type*} {l : Filter ι} {s c : ι → ℝ}
    (hs : Tendsto s l atBot) (hcs : Tendsto (fun t ↦ c t / s t) l (𝓝 0)) :
    Tendsto (fun t ↦ liftUpperHemisphere (s t, c t)) l (𝓝 (-equatorP1)) := by
  have h1 := tendsto_liftUpperHemisphere_equatorP1_of (s := fun t ↦ -s t) (c := fun t ↦ -c t)
    (tendsto_neg_atBot_atTop.comp hs) (by simpa only [neg_div_neg_eq] using hcs)
  have heq : e3NegXY equatorP1 = -equatorP1 := by
    (ext i; fin_cases i <;> simp [e3NegXY]); norm_num
  have h2 := (heq ▸ continuous_e3NegXY.tendsto equatorP1).comp h1
  refine h2.congr fun t ↦ ?_
  ext i; fin_cases i <;>
    simp [e3NegXY, liftUpperHemisphere_zero, liftUpperHemisphere_one,
      liftUpperHemisphere_two, neg_div] <;> ring

namespace ReactionRates

/-- If `r.sphereSol X` converges to `L` as $t \to -\infty$, then its `atBot` $\omega$-limit set
equals `{L}`. -/
theorem omegaLimit_atBot_eq_singleton_of_tendsto (r : ReactionRates)
    {X L : EuclideanSpace ℝ (Fin 3)} (hlim : Tendsto (r.sphereSol X) atBot (𝓝 L)) :
    omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {L} := by
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hlim.mapClusterPt⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hyU, hLV, hUV⟩ := t2_separation hne
  have h1 := hlim.eventually (hV.mem_nhds hLV)
  have h2 := (mapClusterPt_iff_frequently.mp hy) U (hU.mem_nhds hyU)
  obtain ⟨t, ht1, ht2⟩ := (h2.and_eventually h1).exists
  exact Set.disjoint_left.mp hUV ht1 ht2

private lemma exp_smul_eig (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {v : ℝ × ℝ} {μ : ℝ}
    (hv : A v = μ • v) (t : ℝ) : NormedSpace.exp (t • A) v = Real.exp (t * μ) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = ((t * μ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show ((t • A) * (t • A) ^ k) v = (t • A) (((t • A) ^ k) v) from rfl,
        ih, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']; ring_nf
  have hsr : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t * μ) ^ k)) (Real.exp (t * μ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v)
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous).unique ?_
  convert hsr.smul_const v using 1; ext k <;> simp [hpow k, smul_smul]

private lemma eq_zero_of_exp_eig_smul {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {v : ℝ × ℝ} {μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 ≤ C) (hv : A v = μ • v)
    (h : ∀ T : ℝ, 0 ≤ T → ‖NormedSpace.exp (T • A) v‖ ≤ C) : v = 0 := by
  by_contra hne; have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let T : ℝ := (max 0 (Real.log (C / ‖v‖ + 1)) + 1) / μ
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlt : Real.log (C / ‖v‖ + 1) < T * μ := by
    dsimp [T]; rw [div_mul_cancel₀ _ hμ.ne']; linarith [le_max_right 0 (Real.log (C / ‖v‖ + 1))]
  have hexp : C / ‖v‖ + 1 < Real.exp (T * μ) := by
    rw [← Real.exp_log (by positivity : 0 < C / ‖v‖ + 1)]; exact Real.exp_lt_exp.mpr hlt
  have hmul := mul_lt_mul_of_pos_right hexp hnv; rw [add_mul, div_mul_cancel₀ _ hnv.ne'] at hmul
  have hbd := h T hT; rw [exp_smul_eig A hv T, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbd; linarith

private lemma isIntegralCurveOn_Ici_shift {V : ℝ × ℝ → ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsIntegralCurveOn (fun s ↦ y (s + t₀)) (fun _ w ↦ V w) (Ici 0) := fun s hs ↦ by
  have hst : s + t₀ ∈ Ici 0 := mem_Ici.mpr (by linarith [mem_Ici.mp hs])
  exact ((hy (s + t₀) hst).scomp s
    (((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt (s := Ici 0))
    fun τ hτ ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hτ])).congr_deriv (one_smul _ _)

private lemma shift_unique_atBot_of_equator {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {X : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < γ₀ 0 2) (hX : X 2 = 0)
    (htend : Tendsto γ₀ atBot (𝓝 X)) {τ₁ τ₂ : ℝ} (heq : ∀ t : ℝ, γ₀ (t + τ₁) = γ₀ (t + τ₂)) :
    τ₁ = τ₂ := by
  by_contra hne; let d : ℝ := |τ₁ - τ₂|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hstep : ∀ t : ℝ, γ₀ (t - d) = γ₀ t := fun t ↦ by
    rcases le_or_gt (τ₁ - τ₂) 0 with hle | hgt
    · have := heq (t - τ₂)
      rwa [sub_add_cancel, show t - τ₂ + τ₁ = t - -(τ₁ - τ₂) by ring, ← abs_of_nonpos hle] at this
    · have := (heq (t - τ₁)).symm
      rwa [sub_add_cancel, show t - τ₁ + τ₂ = t - (τ₁ - τ₂) by ring, ← abs_of_pos hgt] at this
  have hper : ∀ n : ℕ, γ₀ (-(d * (n : ℝ))) = γ₀ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, show -(d * (n : ℝ) + d) = -(d * (n : ℝ)) - d by ring,
        hstep, ih]
  have h0X : γ₀ 0 = X := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hper n).symm)
    (htend.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop)))
  linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) h0X]

private lemma supercritical_stable_manifold_data {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ (v : ℝ × ℝ) (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (rₛ ρₛ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ)),
      v.1 = 1 ∧ 0 < v.2 ∧ 0 < rₛ ∧ 0 < ρₛ ∧ g 0 = 0 ∧
      HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
      (∀ w : ℝ × ℝ, P w = (P w).1 • v) ∧ (∀ δ : ℝ, P (δ • v + g (δ • v)) = δ • v) ∧
      (∀ δ : ℝ, |δ| * ‖v‖ ≤ ρₛ → ∃ y : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y (fun _ w ↦ r.field (r.stationaryPt + w)) (Ici 0) ∧
        y 0 = δ • v + g (δ • v) ∧ MapsTo y (Ici 0) (closedBall 0 rₛ) ∧ Tendsto y atTop (𝓝 0)) ∧
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field (r.stationaryPt + w)) (Ici 0) →
        MapsTo y (Ici 0) (closedBall 0 rₛ) → ∀ t₀ ≥ 0, ‖P (y t₀)‖ ≤ ρₛ →
          y t₀ = (P (y t₀)).1 • v + g ((P (y t₀)).1 • v) := by
  obtain ⟨hk1, hk2, _, _, _, hc_gt, hf0, hb2_le, hb1_le, _, _⟩ :=
    supercritical_saddle_data hr hgen hcap
  let P₀ := r.stationaryPt; let J := r.jacobianAt P₀.1 P₀.2; let A := ODE.prodMatrixCLM J
  have hdet : J.det < 0 := by
    dsimp [J]; rw [det_jacobianAt]; exact mul_neg_of_pos_of_neg (mul_pos hk1 hk2) (by linarith)
  have hdet_ent : J 0 0 * J 1 1 - J 0 1 * J 1 0 < 0 := by rwa [← Matrix.det_fin_two]
  have hdet_clm : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0 := by
    simpa [A, ODE.prodMatrixCLM_apply, Matrix.det_fin_two] using hdet
  have hcd : ContDiffAt ℝ 1 r.field P₀ := (r.contDiff_field.of_le (by simp)).contDiffAt
  obtain ⟨P, hP, hAP, _, _, ⟨K, α, _, hα, hs, hu⟩, _, _, _, _⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg (n := 1) le_rfl hcd hf0
      (r.hasFDerivAt_field_prodMatrixCLM P₀) hdet_clm
  obtain ⟨rₛ, hrₛ, ρₛ, hρₛ, g, _, _, hg0, hg_fderiv, _, hPg, _, hsetₛ, htendₛ⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt
      A P hs hu hα hP hAP le_rfl hcd hf0 (r.hasFDerivAt_field_prodMatrixCLM P₀)
  obtain ⟨μ_pos, hμ_pos, hroot_pos⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_ent
  obtain ⟨μ_neg, hμ_neg, hroot_neg⟩ := ODE.exists_neg_of_isPlanarCharRoot_of_det_neg hdet_ent
  have hpoly_pos : μ_pos ^ 2 - (J 0 0 + J 1 1) * μ_pos + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [ODE.isPlanarCharRoot_iff] at hroot_pos; exact_mod_cast hroot_pos
  have hpoly_neg : μ_neg ^ 2 - (J 0 0 + J 1 1) * μ_neg + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [ODE.isPlanarCharRoot_iff] at hroot_neg; exact_mod_cast hroot_neg
  have ha_pos : 0 < J 0 0 := by dsimp [J, P₀]; rw [jacobianAt_00]; nlinarith
  have hb_neg : J 0 1 < 0 := by dsimp [J, P₀]; rw [jacobianAt_01]; linarith
  have hd_nn : 0 ≤ J 1 1 := by dsimp [J, P₀]; rw [jacobianAt_11]; linarith
  let u_eig : ℝ × ℝ := (1, (μ_pos - J 0 0) / J 0 1)
  let v : ℝ × ℝ := (1, (μ_neg - J 0 0) / J 0 1)
  have hu2_neg : u_eig.2 < 0 := div_neg_of_pos_of_neg (by by_contra h; nlinarith) hb_neg
  have hv2_pos : 0 < v.2 := div_pos_of_neg_of_neg (by linarith) hb_neg
  have heig : ∀ μ : ℝ, μ ^ 2 - (J 0 0 + J 1 1) * μ + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 →
      A (1, (μ - J 0 0) / J 0 1) = μ • (1, (μ - J 0 0) / J 0 1) := fun μ hp ↦ by
    ext
    · simp [A, ODE.prodMatrixCLM_apply, mul_div_cancel₀ _ hb_neg.ne]
    · simp only [A, ODE.prodMatrixCLM_apply, Prod.smul_snd, smul_eq_mul]
      field_simp [hb_neg.ne]; linarith
  have hPu_eig : P u_eig = 0 := eq_zero_of_exp_eig_smul hμ_pos
    (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg u_eig))
    (by have h1 : A (P u_eig) = P (A u_eig) := congrArg (fun L ↦ L u_eig) hAP.eq
        rw [h1, heig μ_pos hpoly_pos, map_smul])
    fun T hT ↦ (hs T hT u_eig).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (NNReal.coe_nonneg K)
        (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α]))) (norm_nonneg u_eig))
  have hQv : v - P v = 0 := by
    have h1 : A (P v) = P (A v) := congrArg (fun L ↦ L v) hAP.eq
    have h2 : A v = μ_neg • v := heig μ_neg hpoly_neg
    have h3 : (-A) (v - P v) = (-μ_neg) • (v - P v) := by
      rw [neg_apply, map_sub, h1, h2, map_smul, smul_sub, neg_sub, neg_smul, neg_smul]
      abel
    exact eq_zero_of_exp_eig_smul (neg_pos.mpr hμ_neg)
      (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg v)) h3 fun T hT ↦ by
        rw [smul_neg, ← neg_smul]; exact (hu (-T) (neg_nonpos.mpr hT) v).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (NNReal.coe_nonneg K)
            (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α]))) (norm_nonneg v))
  have hPv : P v = v := (sub_eq_zero.mp hQv).symm
  have hPw : ∀ w : ℝ × ℝ, P w = (P w).1 • v := fun w ↦ by
    have hdiff : v.2 - u_eig.2 ≠ 0 := (sub_pos.mpr (hu2_neg.trans hv2_pos)).ne'
    let cv := (w.2 - u_eig.2 * w.1) / (v.2 - u_eig.2)
    let cu := (v.2 * w.1 - w.2) / (v.2 - u_eig.2)
    have hw : w = cv • v + cu • u_eig := by
      have hv1 : v.1 = 1 := rfl; have hu1 : u_eig.1 = 1 := rfl
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hv1, hu1, cv, cu] <;> field_simp [hdiff] <;> ring
    have h1 : P w = cv • v := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, hPv, hPu_eig, smul_zero, add_zero]
    rw [h1]; simp [v]
  refine ⟨v, P, rₛ, ρₛ, g, rfl, hv2_pos, hrₛ, hρₛ, hg0, hg_fderiv, hPw,
    fun δ ↦ by rw [map_add, map_smul, hPv, hPg, add_zero], fun δ hδ ↦ ?_,
    fun y hy_ic hy_maps t₀ ht₀ hPt₀ ↦ ?_⟩
  · have hmem : δ • v + g (δ • v) ∈ (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρₛ) :=
      ⟨δ • v, ⟨⟨δ • v, by rw [map_smul, hPv]⟩,
        by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; exact hδ⟩, rfl⟩
    rw [← hsetₛ] at hmem; obtain ⟨⟨y, hy_ic, hy0, hy_maps⟩, _⟩ := hmem
    exact ⟨y, hy_ic, hy0, hy_maps, htendₛ y hy_ic hy_maps⟩
  · have hmem : y t₀ ∈ {z : ℝ × ℝ | (∃ y₁ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y₁ (fun _ w ↦ r.field (P₀ + w)) (Ici 0) ∧
        y₁ 0 = z ∧ MapsTo y₁ (Ici 0) (closedBall 0 rₛ)) ∧ ‖P z‖ ≤ ρₛ} :=
      ⟨⟨fun s ↦ y (s + t₀), isIntegralCurveOn_Ici_shift hy_ic ht₀, by simp,
        fun s hs ↦ hy_maps (mem_Ici.mpr (by linarith [mem_Ici.mp hs]))⟩, hPt₀⟩
    rw [hsetₛ] at hmem; obtain ⟨_, ⟨⟨w, rfl⟩, _⟩, hz_eq⟩ := hmem
    change P w + g (P w) = y t₀ at hz_eq
    have hPyt : P (y t₀) = P w := by
      rw [← hz_eq, map_add, show P (P w) = P w by rw [hPw w, map_smul, hPv], hPg, add_zero]
    rw [← hPyt, hPw (y t₀)] at hz_eq; exact hz_eq.symm

private lemma forward_sphere_of_stable_curve (r : ReactionRates) {x₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ r.field (x₀ + w)) (Ici 0))
    (htend : Tendsto y atTop (𝓝 0)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ0 : γ 0 = liftUpperHemisphere (x₀ + y 0))
    (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) :
    Tendsto γ atTop (𝓝 (liftUpperHemisphere x₀)) ∧
      ∀ t₀ ≥ 0, ∃ σ₀ ≥ 0, γ σ₀ = liftUpperHemisphere (x₀ + y t₀) := by
  let q : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (x₀ + y (max u 0)).1 ^ 2 + (x₀ + y (max u 0)).2 ^ 2)
  have hy_cont : Continuous (fun u ↦ x₀ + y (max u 0)) :=
    continuous_const.add <| ContinuousOn.comp_continuous
      (fun t ht ↦ (hy t ht).continuousWithinAt)
      (continuous_id.max continuous_const) fun u ↦ mem_Ici.mpr (le_max_right u 0)
  have hq_cont : Continuous q := Real.continuous_sqrt.comp <|
    (continuous_const.add (hy_cont.fst.pow 2)).add (hy_cont.snd.pow 2)
  have hq_ge : ∀ u : ℝ, 1 ≤ q u := fun u ↦
    le_trans (by norm_num : (1 : ℝ) ≤ Real.sqrt 1)
      (Real.sqrt_le_sqrt
        (by linarith [sq_nonneg (x₀ + y (max u 0)).1, sq_nonneg (x₀ + y (max u 0)).2]))
  let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  have hφ' : ∀ t : ℝ, HasStrictDerivAt φ (q t) t := fun t ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hq_cont.intervalIntegrable 0 t)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
  have hφ_strict : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ' t).hasDerivAt.deriv]; exact zero_lt_one.trans_le (hq_ge t)
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop (f₁ := id) (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
      have hm := intervalIntegral.integral_mono_on ht
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
        (hq_cont.intervalIntegrable 0 t) fun s _ ↦ hq_ge s
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hm
      exact hm) tendsto_id
  have hφ_bot : Tendsto φ atBot atBot :=
    tendsto_atBot_mono' atBot (f₁ := id) (eventually_le_atBot 0 |>.mono fun t ht ↦ by
      have hm := intervalIntegral.integral_mono_on ht
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
        (hq_cont.intervalIntegrable t 0) fun s _ ↦ hq_ge s
      simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_one] at hm
      have hsym : φ t = -∫ s in t..0, q s := by
        dsimp [φ]; exact intervalIntegral.integral_symm t 0
      change φ t ≤ t; linarith) tendsto_id
  have hsurj : Surjective φ := fun σ ↦ by
    obtain ⟨a, ha⟩ := (hφ_bot.eventually_le_atBot σ).exists
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hφ_top.eventually_ge_atTop σ); let b' := max b (a + 1)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by dsimp [b']; linarith [le_max_right b (a + 1)])
      (Differentiable.continuous fun t ↦ (hφ' t).hasDerivAt.differentiableAt).continuousOn
      ⟨ha, hb b' (le_max_left _ _)⟩
    exact ⟨x, hx⟩
  let T : ℝ → ℝ := surjInv hsurj; have hφT : ∀ σ, φ (T σ) = σ := surjInv_eq hsurj
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hT0 : T 0 = 0 := hφ_strict.injective (by rw [hφT 0, hφ0])
  have hT_nn : ∀ σ ≥ 0, 0 ≤ T σ := fun σ hσ ↦ hφ_strict.le_iff_le.mp (by rwa [hφT, hφ0])
  have hT_top : Tendsto T atTop atTop := tendsto_atTop.mpr fun M ↦
    eventually_atTop.mpr ⟨φ M, fun σ hσ ↦ hφ_strict.le_iff_le.mp (by rwa [hφT])⟩
  have hTd : ∀ σ : ℝ, HasDerivAt T (q (T σ))⁻¹ σ := fun σ ↦ by
    have hne : q (T σ) ≠ 0 := (zero_lt_one.trans_le (hq_ge _)).ne'
    have hloc := (hφ' (T σ)).to_localInverse hne
    have hri := (hφ' (T σ)).eventually_right_inverse hne; rw [hφT σ] at hri hloc
    exact hloc.hasDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.mono hri fun s hs ↦ (hφ_strict.injective (hs.trans (hφT s).symm)).symm)
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ liftUpperHemisphere (x₀ + y (T σ))
  have hy_sh : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t ↦ x₀ + y t) (r.field (x₀ + y u)) (Ici 0) u := fun u hu ↦ by
    simpa using (hy u hu).const_add x₀
  have hδ_sol : ODE.IsGlobalForwardODESol r.sphereField univ
      (liftUpperHemisphere (x₀ + y 0)) δ := by
    refine ⟨by simp [δ, hT0], fun _ _ ↦ mem_univ _, fun σ hσ ↦ ?_⟩
    have h1 := r.hasDerivWithinAt_liftUpperHemisphere_of_field hy_sh (hT_nn σ hσ)
    refine (h1.scomp σ (hTd σ).hasDerivWithinAt
      (fun u hu ↦ mem_Ici.mpr (hT_nn u (mem_Ici.mp hu)))).congr_deriv ?_
    simp only [q, δ]; rw [max_eq_left (hT_nn σ hσ)]
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
  have hγ_eq : ∀ σ ≥ 0, γ σ = δ σ := fun σ hσ ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
    r.locallyLipschitzOn_sphereField ⟨hγ0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hγ s).hasDerivWithinAt⟩
    hδ_sol hσ
  refine ⟨((contDiff_liftUpperHemisphere.continuous.tendsto x₀).comp <|
    by simpa using tendsto_const_nhds.add (htend.comp hT_top)).congr'
    ((eventually_ge_atTop 0).mono fun σ hσ ↦ (hγ_eq σ hσ).symm), fun t₀ ht₀ ↦ ?_⟩
  have hφt₀ : 0 ≤ φ t₀ := by rw [← hφ0]; exact hφ_strict.le_iff_le.mpr ht₀
  refine ⟨φ t₀, hφt₀, ?_⟩
  rw [hγ_eq (φ t₀) hφt₀]
  dsimp [δ]
  rw [show T (φ t₀) = t₀ from hφ_strict.injective (hφT (φ t₀))]

private lemma planar_fwd_of_sphere_tendsto_atTop (r : ReactionRates) {x₀ : ℝ × ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ)
    (htend : Tendsto γ atTop (𝓝 (liftUpperHemisphere x₀))) :
    (∀ σ : ℝ, γ σ ∈ poincareSphere ∧ 0 < γ σ 2) ∧
      (Tendsto (fun σ ↦ centralProj (γ σ)) atTop (𝓝 x₀)) ∧
      ∀ T_in : ℝ, (∃ c₀ > 0, ∀ σ ≥ T_in, c₀ ≤ γ σ 2) →
        ∃ S : ℝ → ℝ, S 0 = T_in ∧ (∀ u ≥ 0, T_in ≤ S u) ∧ Tendsto S atTop atTop ∧
          IsIntegralCurveOn (fun u ↦ centralProj (γ (S u))) (fun _ w ↦ r.field w) (Ici 0) := by
  have hnorm_const : ∀ σ : ℝ, ‖γ σ‖ = ‖γ 0‖ := fun σ ↦
    r.norm_eq_of_hasDerivAt_sphereField convex_univ (mem_univ 0) (fun s _ ↦ hγ s) σ (mem_univ σ)
  have h1 : ‖liftUpperHemisphere x₀‖ = 1 := by
    simpa [poincareSphere_def, mem_sphere_zero_iff_norm] using
      liftUpperHemisphere_mem_poincareSphere x₀
  have hnorm0 : ‖γ 0‖ = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (.of_forall fun σ ↦ (hnorm_const σ).symm)) (h1 ▸ htend.norm)
  have hS_all : ∀ σ : ℝ, γ σ ∈ poincareSphere := fun σ ↦ by
    rw [poincareSphere_def, mem_sphere_zero_iff_norm, hnorm_const σ, hnorm0]
  have hγ2_lim : Tendsto (fun σ ↦ γ σ 2) atTop (𝓝 (liftUpperHemisphere x₀ 2)) :=
    ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp htend
  obtain ⟨σ₀, hσ₀⟩ := (hγ2_lim.eventually
    (Ioi_mem_nhds (half_lt_self (liftUpperHemisphere_two_pos x₀)))).exists
  have hpos_all : ∀ σ : ℝ, 0 < γ σ 2 := fun σ ↦
    (r.sphereField_sol_equator_sign ordConnected_univ (fun s _ ↦ (hγ s).hasDerivWithinAt)
      (mem_univ σ₀) (mem_univ σ)).2.1 ((half_pos (liftUpperHemisphere_two_pos x₀)).trans hσ₀)
  have hcp_lim : Tendsto (fun σ ↦ centralProj (γ σ)) atTop (𝓝 x₀) := by
    have hp (i : Fin 3) : Tendsto (fun σ ↦ γ σ i) atTop (𝓝 (liftUpperHemisphere x₀ i)) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp htend
    have hne : liftUpperHemisphere x₀ 2 ≠ 0 := (liftUpperHemisphere_two_pos x₀).ne'
    have hlim : Tendsto (fun σ ↦ (γ σ 0 / γ σ 2, γ σ 1 / γ σ 2)) atTop
        (𝓝 (centralProj (liftUpperHemisphere x₀))) := by
      rw [centralProj_def]; exact ((hp 0).div (hp 2) hne).prodMk_nhds ((hp 1).div (hp 2) hne)
    rw [centralProj_liftUpperHemisphere] at hlim
    exact hlim.congr fun σ ↦ (centralProj_def (γ σ)).symm
  refine ⟨fun σ ↦ ⟨hS_all σ, hpos_all σ⟩, hcp_lim, fun T_in ⟨c₀, hc₀, hlb⟩ ↦ ?_⟩
  let q : ℝ → ℝ := fun s ↦ γ (max s T_in) 2
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hq_cont : Continuous q := (EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (hγ_cont.comp (continuous_id.max continuous_const))
  have hq_lb : ∀ s : ℝ, c₀ ≤ q s := fun s ↦ hlb (max s T_in) (le_max_right s T_in)
  let φ : ℝ → ℝ := fun t ↦ ∫ s in T_in..t, q s
  have hφ' : ∀ t : ℝ, HasStrictDerivAt φ (q t) t := fun t ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hq_cont.intervalIntegrable T_in t)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
  have hφ_strict : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ' t).hasDerivAt.deriv]; exact hc₀.trans_le (hq_lb t)
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop (f₁ := fun t ↦ c₀ * (t + -T_in))
      (eventually_ge_atTop T_in |>.mono fun t ht ↦ by
        have hm := intervalIntegral.integral_mono_on ht
          (intervalIntegrable_const (μ := volume) (c := c₀))
          (hq_cont.intervalIntegrable T_in t) fun s _ ↦ hq_lb s
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
        dsimp [φ]; linarith)
      (Tendsto.const_mul_atTop hc₀ (tendsto_id.atTop_add tendsto_const_nhds))
  have hφ_bot : Tendsto φ atBot atBot :=
    tendsto_atBot_mono' atBot (f₁ := fun t ↦ c₀ * (t + -T_in))
      (eventually_le_atBot T_in |>.mono fun t ht ↦ by
        have hm := intervalIntegral.integral_mono_on ht
          (intervalIntegrable_const (μ := volume) (c := c₀))
          (hq_cont.intervalIntegrable t T_in) fun s _ ↦ hq_lb s
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hsym : φ t = -∫ s in t..T_in, q s := by
          dsimp [φ]; exact intervalIntegral.integral_symm t T_in
        dsimp; linarith)
      (Tendsto.const_mul_atBot hc₀ (tendsto_id.atBot_add tendsto_const_nhds))
  have hsurj : Surjective φ := fun u ↦ by
    obtain ⟨a, ha⟩ := (hφ_bot.eventually_le_atBot u).exists
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hφ_top.eventually_ge_atTop u); let b' := max b (a + 1)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by dsimp [b']; linarith [le_max_right b (a + 1)])
      (Differentiable.continuous fun t ↦ (hφ' t).hasDerivAt.differentiableAt).continuousOn
      ⟨ha, hb b' (le_max_left _ _)⟩
    exact ⟨x, hx⟩
  let S : ℝ → ℝ := surjInv hsurj; have hφS : ∀ u, φ (S u) = u := surjInv_eq hsurj
  have hφ0 : φ T_in = 0 := intervalIntegral.integral_same
  have hS0 : S 0 = T_in := hφ_strict.injective (by rw [hφS 0, hφ0])
  have hS_ge : ∀ u ≥ 0, T_in ≤ S u := fun u hu ↦ hφ_strict.le_iff_le.mp (by rwa [hφS, hφ0])
  have hS_top : Tendsto S atTop atTop := tendsto_atTop.mpr fun M ↦
    eventually_atTop.mpr ⟨φ M, fun u hu ↦ hφ_strict.le_iff_le.mp (by rwa [hφS])⟩
  have hSd : ∀ u : ℝ, HasDerivAt S (q (S u))⁻¹ u := fun u ↦ by
    have hne : q (S u) ≠ 0 := (hc₀.trans_le (hq_lb _)).ne'
    have hloc := (hφ' (S u)).to_localInverse hne
    have hri := (hφ' (S u)).eventually_right_inverse hne; rw [hφS u] at hri hloc
    exact hloc.hasDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.mono hri fun s hs ↦ (hφ_strict.injective (hs.trans (hφS s).symm)).symm)
  refine ⟨S, hS0, hS_ge, hS_top, fun u (hu : 0 ≤ u) ↦ ?_⟩
  have hcp := (r.hasDerivWithinAt_centralProj_of_sphereField (fun s _ ↦ hS_all s)
    (fun s _ ↦ (hpos_all s).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt)
    (mem_univ (S u))).hasDerivAt univ_mem
  refine ((hcp.scomp u (hSd u)).congr_deriv ?_).hasDerivWithinAt
  dsimp only [Function.comp_def, q]; rw [max_eq_left (hS_ge u hu)]
  rw [smul_smul, inv_mul_cancel₀ (hpos_all (S u)).ne', one_smul]

private lemma stable_hit_of_graph {r : ReactionRates} {P₀ v : ℝ × ℝ} {rₛ ρₛ : ℝ}
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {g : (ℝ × ℝ) → (ℝ × ℝ)}
    (hPw : ∀ w : ℝ × ℝ, P w = (P w).1 • v)
    (hgr_of : ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Ici 0) →
      MapsTo y (Ici 0) (closedBall 0 rₛ) → ∀ t₀ ≥ 0, ‖P (y t₀)‖ ≤ ρₛ →
        y t₀ = (P (y t₀)).1 • v + g ((P (y t₀)).1 • v))
    {y : ℝ → ℝ × ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy_ic : IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Ici 0))
    (hy_m : MapsTo y (Ici 0) (closedBall 0 rₛ)) (hy_t : Tendsto y atTop (𝓝 0))
    (hreach : ∀ t₀ ≥ 0, ∃ σ₀ : ℝ, γ σ₀ = liftUpperHemisphere (P₀ + y t₀))
    {δ : ℝ} (hδ_ρ : |δ| * ‖v‖ ≤ ρₛ)
    (hside : (0 < δ ∧ δ ≤ (P (y 0)).1) ∨ ((P (y 0)).1 ≤ δ ∧ δ < 0)) :
    ∃ σ₀ : ℝ, γ σ₀ = liftUpperHemisphere (P₀ + (δ • v + g (δ • v))) := by
  let αf : ℝ → ℝ := fun t ↦ (P (y t)).1
  have hα_c : ContinuousOn αf (Ici 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp P.continuous).comp_continuousOn
      fun t ht ↦ (hy_ic t ht).continuousWithinAt
  have hα_lim : Tendsto αf atTop (𝓝 0) := by
    simpa [αf, Function.comp_def] using
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp P.continuous).tendsto 0).comp hy_t
  obtain ⟨t₀, ht₀, hα0⟩ : ∃ t₀ ≥ 0, αf t₀ = δ := by
    rcases hside with ⟨hpos, hle⟩ | ⟨hge, hneg⟩
    · obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
        ((eventually_ge_atTop 0).and (hα_lim.eventually (Iio_mem_nhds hpos)))
      obtain ⟨t₀, ht₀, hα0⟩ := intermediate_value_Icc' (ht₁ t₁ le_rfl).1
        (hα_c.mono Icc_subset_Ici_self) ⟨(ht₁ t₁ le_rfl).2.le, hle⟩
      exact ⟨t₀, ht₀.1, hα0⟩
    · obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
        ((eventually_ge_atTop 0).and (hα_lim.eventually (Ioi_mem_nhds hneg)))
      obtain ⟨t₀, ht₀, hα0⟩ := intermediate_value_Icc (ht₁ t₁ le_rfl).1
        (hα_c.mono Icc_subset_Ici_self) ⟨hge, (ht₁ t₁ le_rfl).2.le⟩
      exact ⟨t₀, ht₀.1, hα0⟩
  have hPt₀ : ‖P (y t₀)‖ ≤ ρₛ := by
    rw [hPw (y t₀), show (P (y t₀)).1 = δ from hα0, norm_smul, Real.norm_eq_abs]; exact hδ_ρ
  obtain ⟨σ₀, hγσ⟩ := hreach t₀ ht₀
  exact ⟨σ₀, by rw [hγσ, hgr_of y hy_ic hy_m t₀ ht₀ hPt₀, show (P (y t₀)).1 = δ from hα0]⟩

/-! ### 2. Backward $P_2$-Trapping in $\{s > \widehat{s},\, c > \widehat{c}\}$ & Stable Branches -/

/-- **Backward trapping in $\{s > \widehat{s},\; c > \widehat{c}\}$ and $P_2$-$\alpha$-limit**:
under nonnegative generic supercritical parameters, any `sphereField` trajectory in
`upperHemisphere` disjoint from `basinNegP3` that enters $\{s > \widehat{s},\; c > \widehat{c}\}$
at time $t_0$ remains strictly inside $\{s > \widehat{s},\; c > \widehat{c}\}$ for all $t \le t_0$
and converges to `equatorP2` as $t \to -\infty$ with $c(t) \to +\infty$. -/
theorem tendsto_equatorP2_atBot_of_gt_stationaryPt {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ)
    (hU : ∀ σ : ℝ, γ σ ∈ upperHemisphere)
    (hnot3 : ∀ σ : ℝ, γ σ ∉ r.basinNegP3)
    {t₀ : ℝ} (hs₀ : r.stationaryPt.1 < (centralProj (γ t₀)).1)
    (hc₀ : r.stationaryPt.2 < (centralProj (γ t₀)).2) :
    (∀ t ≤ t₀, r.stationaryPt.1 < (centralProj (γ t)).1 ∧
      r.stationaryPt.2 < (centralProj (γ t)).2) ∧
    Tendsto γ atBot (𝓝 equatorP2) ∧
    Tendsto (fun t ↦ (centralProj (γ t)).2) atBot atTop ∧
    omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {γ 0} = {equatorP2} := by
  obtain ⟨hk1, hk2, _, _, hs_neg, hc_gt, hf0, _, _, _, hc_id⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, hkm1_nn⟩ := isNonneg_iff.mp hr
  let γ_rev : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ (t₀ - σ)
  have hrev_d : ∀ σ : ℝ, HasDerivAt γ_rev ((-1 : ℝ) • r.sphereField (γ_rev σ)) σ := fun σ ↦ by
    have hd := (hγ (t₀ - σ)).scomp σ ((hasDerivAt_const σ t₀).sub (hasDerivAt_id σ))
    exact hd.congr_deriv (by simp [γ_rev])
  have hrev_S : ∀ σ : ℝ, γ_rev σ ∈ poincareSphere := fun σ ↦
    (mem_upperHemisphere_iff.mp (hU (t₀ - σ))).1
  have hrev_2 : ∀ σ : ℝ, 0 < γ_rev σ 2 := fun σ ↦
    (mem_upperHemisphere_iff.mp (hU (t₀ - σ))).2
  let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ_rev σ)
  have hy0 : y 0 = centralProj (γ t₀) := by simp [y, γ_rev]
  have hy_d : ∀ σ : ℝ, HasDerivAt y ((-(γ_rev σ 2)) • r.field (y σ)) σ := fun σ ↦ by
    have hcp := (r.hasDerivWithinAt_centralProj_of_sphereField (γ := γ)
      (fun s _ ↦ (mem_upperHemisphere_iff.mp (hU s)).1)
      (fun s _ ↦ (mem_upperHemisphere_iff.mp (hU s)).2.ne')
      (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ (t₀ - σ))).hasDerivAt univ_mem
    have hcomp := hcp.scomp σ ((hasDerivAt_const σ t₀).sub (hasDerivAt_id σ))
    exact hcomp.congr_deriv (by simp [y, γ_rev])
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun σ ↦ (hy_d σ).continuousAt
  have h1d : ∀ σ : ℝ, HasDerivAt (fun u ↦ (y u).1)
      (-(γ_rev σ 2) * r.sDot (y σ).1 (y σ).2) σ := fun σ ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
    exact hd.congr_deriv (by simp [field_apply])
  have h2d : ∀ σ : ℝ, HasDerivAt (fun u ↦ (y u).2)
      (-(γ_rev σ 2) * r.cDot (y σ).1 (y σ).2) σ := fun σ ↦ by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
    exact hd.congr_deriv (by simp [field_apply])
  have hsum_d : ∀ σ : ℝ, HasDerivAt (fun u ↦ (y u).1 + (y u).2)
      (γ_rev σ 2 * (r.k2 * (y σ).2 - r.k0)) σ := fun σ ↦ by
    refine ((h1d σ).add (h2d σ)).congr_deriv ?_
    calc -(γ_rev σ 2) * r.sDot (y σ).1 (y σ).2 + -(γ_rev σ 2) * r.cDot (y σ).1 (y σ).2
        = -(γ_rev σ 2) * (r.sDot (y σ).1 (y σ).2 + r.cDot (y σ).1 (y σ).2) := by ring
      _ = _ := by rw [r.sDot_add_cDot]; ring
  have htrap : ∀ σ ≥ 0, r.stationaryPt.1 < (y σ).1 ∧ r.stationaryPt.2 < (y σ).2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨σ, hσ, hbad⟩ := hnot
    let B : Set ℝ := Icc 0 σ ∩ {u | (y u).1 ≤ r.stationaryPt.1 ∨ (y u).2 ≤ r.stationaryPt.2}
    have hB_cl : IsClosed B := isClosed_Icc.inter <|
      (isClosed_le (continuous_fst.comp hy_cont) continuous_const).union
      (isClosed_le (continuous_snd.comp hy_cont) continuous_const)
    obtain ⟨σ₁, hσ₁B, hσ₁_pos, hlt⟩ := first_hit_closed_Icc hB_cl inter_subset_left
      (fun h ↦ by rcases h.2 with h1 | h2 <;> [linarith [hy0 ▸ h1]; linarith [hy0 ▸ h2]])
      ⟨σ, ⟨hσ, le_rfl⟩, or_iff_not_imp_left.mpr fun h1 ↦ hbad (lt_of_not_ge h1)⟩
    have hstay_in : ∀ u ∈ Ico 0 σ₁,
        r.stationaryPt.1 < (y u).1 ∧ r.stationaryPt.2 < (y u).2 := fun u hu ↦ by
      by_contra hnot'
      refine hlt u hu ⟨⟨hu.1, hu.2.le.trans hσ₁B.1.2⟩, ?_⟩
      by_cases h1 : (y u).1 ≤ r.stationaryPt.1
      · exact Or.inl h1
      · exact Or.inr (le_of_not_gt fun h2 ↦ hnot' ⟨lt_of_not_ge h1, h2⟩)
    have hge_s : r.stationaryPt.1 ≤ (y σ₁).1 :=
      ge_of_tendsto ((continuous_fst.comp hy_cont).continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Iio σ₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
          fun u hu1 hu2 ↦ (hstay_in u ⟨hu1.le, hu2⟩).1.le)
    have hge_c : r.stationaryPt.2 ≤ (y σ₁).2 :=
      ge_of_tendsto ((continuous_snd.comp hy_cont).continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Iio σ₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
          fun u hu1 hu2 ↦ (hstay_in u ⟨hu1.le, hu2⟩).2.le)
    have hsum_mono : MonotoneOn (fun u ↦ (y u).1 + (y u).2) (Icc 0 σ₁) :=
      monotone_Icc_of_deriv_nonneg (fun u _ ↦ (hsum_d u).hasDerivWithinAt) fun u hu ↦ by
        have hc : r.stationaryPt.2 ≤ (y u).2 := (eq_or_lt_of_le hu.2).elim
          (fun h ↦ h ▸ hge_c) fun h ↦ (hstay_in u ⟨hu.1, h⟩).2.le
        rw [stationaryPt_snd, div_le_iff₀ hk2] at hc
        exact mul_nonneg (hrev_2 u).le (by linarith)
    have hsum_gt : r.stationaryPt.1 + r.stationaryPt.2 < (y σ₁).1 + (y σ₁).2 := by
      have h0 : r.stationaryPt.1 + r.stationaryPt.2 < (y 0).1 + (y 0).2 := by
        rw [hy0]; linarith
      exact h0.trans_le (hsum_mono ⟨le_rfl, hσ₁_pos.le⟩ ⟨hσ₁_pos.le, le_rfl⟩ hσ₁_pos.le)
    have hne_P0 : y σ₁ ≠ r.stationaryPt := fun heq ↦ by
      rw [heq] at hsum_gt; exact lt_irrefl _ hsum_gt
    rcases hσ₁B.2 with hs_le | hc_le
    · have hs_eq : (y σ₁).1 = r.stationaryPt.1 := le_antisymm hs_le hge_s
      have hc_gt1 : r.stationaryPt.2 < (y σ₁).2 :=
        lt_of_le_of_ne hge_c fun heq ↦ hne_P0 (Prod.ext hs_eq heq.symm)
      exact hnot3 (t₀ - σ₁) (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU (t₀ - σ₁))
        (Or.inr (Or.inl ⟨hs_eq, hc_gt1⟩)))
    · have hc_eq : (y σ₁).2 = r.stationaryPt.2 := le_antisymm hc_le hge_c
      have hs_gt1 : r.stationaryPt.1 < (y σ₁).1 :=
        lt_of_le_of_ne hge_s fun heq ↦ hne_P0 (Prod.ext heq.symm hc_eq)
      have hcd_neg : r.cDot (y σ₁).1 (y σ₁).2 < 0 := by
        rw [hc_id, hc_eq, sub_self, mul_zero, zero_sub, neg_lt_zero]
        exact mul_pos (mul_pos hk1 (sub_pos.mpr hc_gt)) (sub_pos.mpr hs_gt1)
      have h2_pos : 0 < -(γ_rev σ₁ 2) * r.cDot (y σ₁).1 (y σ₁).2 := by
        nlinarith [hrev_2 σ₁, hcd_neg]
      have hsl := ((hasDerivAt_iff_tendsto_slope.mp (h2d σ₁)).mono_left
        (nhdsWithin_mono σ₁ fun _ (hx : _ ∈ Iio σ₁) ↦ ne_of_lt hx)).eventually
        (Ioi_mem_nhds h2_pos)
      obtain ⟨u, hslope, hu0, hu1⟩ := (hsl.and (Ioo_mem_nhdsLT hσ₁_pos)).exists
      rw [slope_def_field, hc_eq] at hslope
      have hneg : u - σ₁ < 0 := sub_neg.mpr hu1
      have hlt : (y u).2 < r.stationaryPt.2 := by
        have hm := mul_neg_of_pos_of_neg hslope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_lt_zero] at hm
      linarith [(hstay_in u ⟨hu0.le, hu1⟩).2]
  have hs_ub : ∀ σ ≥ 0, (y σ).1 ≤ max (y 0).1 0 := fun σ hσ ↦ by
    have hge := ge_on_Icc_of_deriv_nonneg_below (T₀ := 0) (t := σ) (L := -(max (y 0).1 0))
      (f := fun u ↦ -(y u).1) (f' := fun u ↦ γ_rev u 2 * r.sDot (y u).1 (y u).2)
      (fun u _ ↦ ((h1d u).neg.congr_deriv (by ring)).hasDerivWithinAt)
      (by linarith [le_max_left (y 0).1 0])
      (fun u hu hle ↦ by
        have hs_nn : 0 ≤ (y u).1 := by linarith [le_max_right (y 0).1 0]
        have hc_gt_eT : r.eT < (y u).2 := hc_gt.trans (htrap u hu.1.le).2
        have hc_nn : 0 ≤ (y u).2 := heT_nn.trans hc_gt_eT.le
        have hsd_pos : 0 < r.sDot (y u).1 (y u).2 := by
          rw [sDot_apply]
          have h1 : 0 ≤ r.k1 * ((y u).2 - r.eT) * (y u).1 :=
            mul_nonneg (mul_nonneg hk1.le (sub_pos.mpr hc_gt_eT).le) hs_nn
          have h2 : 0 ≤ r.km1 * (y u).2 := mul_nonneg hkm1_nn hc_nn
          linarith [supercritical_saddle_data hr hgen hcap |>.2.2.1]
        exact mul_nonneg (hrev_2 u).le hsd_pos.le) hσ
    linarith
  have hsum_mono : MonotoneOn (fun σ ↦ (y σ).1 + (y σ).2) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun σ _ ↦ ((hsum_d σ).continuousAt.continuousWithinAt))
      (fun σ _ ↦ (hsum_d σ).hasDerivWithinAt.mono interior_subset) fun σ hσ ↦ by
        have hc := (htrap σ (interior_subset hσ)).2
        rw [stationaryPt_snd, div_lt_iff₀ hk2] at hc
        exact mul_nonneg (hrev_2 σ).le (by linarith)
  have hsum_top : Tendsto (fun σ ↦ (y σ).1 + (y σ).2) atTop atTop := by
    by_contra hnb
    have hbdd : ∃ B : ℝ, ∀ σ ≥ 0, (y σ).1 + (y σ).2 ≤ B := by
      by_contra hno; push Not at hno
      refine hnb (tendsto_atTop.mpr fun B ↦ ?_)
      obtain ⟨σ₁, hσ₁0, hσ₁B⟩ := hno B
      exact eventually_atTop.mpr ⟨σ₁, fun σ hσ ↦ hσ₁B.le.trans (hsum_mono hσ₁0 (hσ₁0.trans hσ) hσ)⟩
    obtain ⟨B, hB⟩ := hbdd
    let K : Set (ℝ × ℝ) := Icc r.stationaryPt.1 (max (y 0).1 0) ×ˢ
      Icc r.stationaryPt.2 (B - r.stationaryPt.1)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hyK : ∀ σ ≥ 0, y σ ∈ K := fun σ hσ ↦ ⟨⟨(htrap σ hσ).1.le, hs_ub σ hσ⟩,
      ⟨(htrap σ hσ).2.le, by linarith [hB σ hσ, (htrap σ hσ).1]⟩⟩
    have hm : Monotone (fun x : ℝ ↦ (y (max x 0)).1 + (y (max x 0)).2) := fun a b hab ↦
      hsum_mono (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hba : BddAbove (range (fun x : ℝ ↦ (y (max x 0)).1 + (y (max x 0)).2)) :=
      ⟨B, forall_mem_range.mpr fun x ↦ hB (max x 0) (le_max_right x 0)⟩
    have hsum_lim : Tendsto (fun σ ↦ (y σ).1 + (y σ).2) atTop
        (𝓝 (⨆ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2)) :=
      (tendsto_atTop_ciSup hm hba).congr'
        (eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [max_eq_left hx])
    have hP0_lim := r.tendsto_stationaryPt_of_compact_scaled_orbit hr hgen hcap (sgn := -1)
      (Or.inr rfl) hrev_d hrev_S hrev_2 hK hyK hsum_lim
    have hy_lim : Tendsto y atTop (𝓝 r.stationaryPt) := by
      have hcp (i : Fin 3) : Tendsto (fun σ ↦ γ_rev σ i) atTop
          (𝓝 (liftUpperHemisphere r.stationaryPt i)) :=
        ((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hP0_lim
      have hne := (liftUpperHemisphere_two_pos r.stationaryPt).ne'
      have hlim : Tendsto (fun σ ↦ (γ_rev σ 0 / γ_rev σ 2, γ_rev σ 1 / γ_rev σ 2)) atTop
          (𝓝 (centralProj (liftUpperHemisphere r.stationaryPt))) := by
        rw [centralProj_def]
        exact ((hcp 0).div (hcp 2) hne).prodMk_nhds ((hcp 1).div (hcp 2) hne)
      rw [centralProj_liftUpperHemisphere] at hlim
      exact hlim.congr fun σ ↦ (centralProj_def (γ_rev σ)).symm
    have h0_in : r.stationaryPt.1 + r.stationaryPt.2 =
        ⨆ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2 :=
      tendsto_nhds_unique ((continuous_fst.add continuous_snd).tendsto _ |>.comp hy_lim) hsum_lim
    have hgt0 : r.stationaryPt.1 + r.stationaryPt.2 < (y 0).1 + (y 0).2 := by
      rw [hy0]; linarith
    have hle0 : (y 0).1 + (y 0).2 ≤ ⨆ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2 := by
      simpa using le_ciSup hba 0
    linarith
  have hc_rev_top : Tendsto (fun σ ↦ (y σ).2) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun σ hσ ↦
      show (y σ).1 + (y σ).2 - max (y 0).1 0 ≤ (y σ).2 by linarith [hs_ub σ hσ])
      (hsum_top.atTop_add tendsto_const_nhds)
  have hsc_lim : Tendsto (fun σ ↦ (y σ).1 / (y σ).2) atTop (𝓝 0) := by
    let Ms : ℝ := max (|r.stationaryPt.1|) (|max (y 0).1 0|)
    have hbd : ∀ σ ≥ 0, |(y σ).1| ≤ Ms := fun σ hσ ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le r.stationaryPt.1, le_max_left (|r.stationaryPt.1|) (|max (y 0).1 0|),
        (htrap σ hσ).1],
       by linarith [le_abs_self (max (y 0).1 0),
        le_max_right (|r.stationaryPt.1|) (|max (y 0).1 0|), hs_ub σ hσ]⟩
    refine squeeze_zero_norm' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ ?_)
      ((tendsto_inv_atTop_zero.comp hc_rev_top).const_mul Ms |>.trans_eq (by rw [mul_zero]))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (heT_nn.trans_lt (hc_gt.trans (htrap σ hσ).2))]
    exact (div_le_div_of_nonneg_right (hbd σ hσ)
      (heT_nn.trans (hc_gt.trans (htrap σ hσ).2).le)).trans_eq (div_eq_mul_inv _ _)
  have hP2_rev : Tendsto γ_rev atTop (𝓝 equatorP2) :=
    (tendsto_liftUpperHemisphere_equatorP2_of hc_rev_top hsc_lim).congr'
      ((eventually_ge_atTop 0).mono fun σ _ ↦
        liftUpperHemisphere_centralProj (hrev_S σ) (hrev_2 σ))
  have hP2_bot : Tendsto γ atBot (𝓝 equatorP2) :=
    (hP2_rev.comp (tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := t₀)))).congr
      fun t ↦ by dsimp [γ_rev]; rw [show t₀ - (-t + t₀) = t by ring]
  have hc_bot : Tendsto (fun t ↦ (centralProj (γ t)).2) atBot atTop :=
    (hc_rev_top.comp (tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := t₀)))).congr
      fun t ↦ by dsimp [y, γ_rev]; rw [show t₀ - (-t + t₀) = t by ring]
  have hsol0 : r.sphereSol (γ 0) = γ :=
    funext fun t ↦ by simpa using (r.eq_sphereSol_of_hasDerivAt hγ (t₀ := 0) t).symm
  refine ⟨fun t ht ↦ ?_, hP2_bot, hc_bot,
    r.omegaLimit_atBot_eq_singleton_of_tendsto (hP2_bot.congr fun t ↦ congrFun hsol0.symm t)⟩
  simpa [y, γ_rev, sub_sub_cancel] using htrap (t₀ - t) (sub_nonneg.mpr ht)

/-- **§6 Remark — Stable manifold $W^s(P_0)$ branches and $\alpha$-limits**: under nonnegative
generic parameters in the supercritical regime ($k_2 e_T < k_0$), there exist global `sphereField`
trajectories `γ_ne` and `γ_sw` in `upperHemisphere` converging to
`liftUpperHemisphere r.stationaryPt` as $t \to +\infty$ such that:
1. `γ_ne` stays strictly in $\{s > \widehat{s},\; c > \widehat{c}\}$ and converges to `equatorP2`
   as $t \to -\infty$ (`omegaLimit atBot ... {γ_ne 0} = {equatorP2}`);
2. `γ_sw` stays strictly in $\{s < \widehat{s},\; e_T < c < \widehat{c}\}$ and converges to
   `-equatorP1` as $t \to -\infty$ (`omegaLimit atBot ... {γ_sw 0} = {-equatorP1} ⊆
   {-equatorP1, -equatorP2, equatorP3}`);
3. Every non-stationary `sphereField` trajectory converging to `liftUpperHemisphere r.stationaryPt`
   as $t \to +\infty$ is a unique time shift of `γ_ne` or `γ_sw`. -/
theorem exists_saddle_stable_branches_supercritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ γ_ne γ_sw : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, γ_ne t ∈ upperHemisphere ∧ r.stationaryPt.1 < (centralProj (γ_ne t)).1 ∧
        r.stationaryPt.2 < (centralProj (γ_ne t)).2) ∧
      (∀ t : ℝ, HasDerivAt γ_ne (r.sphereField (γ_ne t)) t) ∧
      Tendsto γ_ne atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_ne atBot (𝓝 equatorP2) ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {γ_ne 0} = {equatorP2} ∧
      (∀ t : ℝ, γ_sw t ∈ upperHemisphere ∧ (centralProj (γ_sw t)).1 < r.stationaryPt.1 ∧
        r.eT < (centralProj (γ_sw t)).2 ∧ (centralProj (γ_sw t)).2 < r.stationaryPt.2) ∧
      (∀ t : ℝ, HasDerivAt γ_sw (r.sphereField (γ_sw t)) t) ∧
      Tendsto γ_sw atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_sw atBot (𝓝 (-equatorP1)) ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {γ_sw 0} = {-equatorP1} ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {γ_sw 0} ⊆
        ({-equatorP1, -equatorP2, equatorP3} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
        Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) →
        (∃ t : ℝ, γ t ≠ liftUpperHemisphere r.stationaryPt) →
        (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_ne (t + τ)) ∨ (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_sw (t + τ)) := by
  obtain ⟨_, hk2, _, _, hs_neg, hc_gt, hf0, _, _, _, _⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, _⟩ := isNonneg_iff.mp hr
  let P₀ := r.stationaryPt
  obtain ⟨v, P, rₛ, ρₛ, g, hv1, hv2_pos, hrₛ, hρₛ, hg0, hg_fd, hPw, hP_gr, hex_fwd, hgr_of⟩ :=
    supercritical_stable_manifold_data hr hgen hcap
  have hnv : 0 < ‖v‖ := lt_of_lt_of_le one_pos (by rw [Prod.norm_def, hv1]; simp)
  let κ : ℝ := min 1 v.2 / (2 * ‖v‖)
  have hκ : 0 < κ := div_pos (lt_min one_pos hv2_pos) (mul_pos two_pos hnv)
  obtain ⟨δ_g, hδ_g, hg_small⟩ := Metric.mem_nhds_iff.mp (hg_fd.isLittleO.bound hκ)
  let ε₀ : ℝ := min (min (ρₛ / ‖v‖) (δ_g / (2 * ‖v‖)))
    (min (-P₀.1 / 2) ((P₀.2 - r.eT) / (2 * (v.2 + 1))))
  have h2v_pos : 0 < 2 * (v.2 + 1) := by linarith
  have hε₀ : 0 < ε₀ := lt_min (lt_min (div_pos hρₛ hnv) (div_pos hδ_g (mul_pos two_pos hnv)))
    (lt_min (half_pos (neg_pos.mpr hs_neg)) (div_pos (sub_pos.mpr hc_gt) h2v_pos))
  have hε₀_ρ : ε₀ * ‖v‖ ≤ ρₛ := (le_div_iff₀ hnv).mp ((min_le_left _ _).trans (min_le_left _ _))
  have hg_bd : ∀ δ : ℝ, |δ| ≤ ε₀ → |(g (δ • v)).1| ≤ |δ| / 2 ∧
      |(g (δ • v)).2| ≤ (v.2 / 2) * |δ| := fun δ hδ ↦ by
    have h1 : ε₀ ≤ δ_g / (2 * ‖v‖) := (min_le_left _ _).trans (min_le_right _ _)
    have hlt : ‖δ • v‖ < δ_g := by
      rw [norm_smul, Real.norm_eq_abs]; have h2 := mul_le_mul_of_nonneg_right (hδ.trans h1) hnv.le
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnv.ne'] at h2; linarith
    have hb : ‖g (δ • v)‖ ≤ κ * (|δ| * ‖v‖) := by
      have hsub := hg_small (by simpa [mem_ball_zero_iff] using hlt)
      simpa [hg0, norm_smul, Real.norm_eq_abs] using hsub
    have hb' : ‖g (δ • v)‖ ≤ min 1 v.2 / 2 * |δ| := hb.trans_eq (by
      dsimp [κ]; field_simp [hnv.ne'])
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hb'
    exact ⟨hb'.1.trans (by nlinarith [min_le_left 1 v.2, abs_nonneg δ]),
      hb'.2.trans (by nlinarith [min_le_right 1 v.2, abs_nonneg δ])⟩
  have hne_pt : ∀ δ : ℝ, 0 < δ → δ ≤ ε₀ →
      P₀.1 < (P₀ + (δ • v + g (δ • v))).1 ∧ P₀.2 < (P₀ + (δ • v + g (δ • v))).2 :=
    fun δ hpos hle ↦ by
      obtain ⟨hb1, hb2⟩ := hg_bd δ (by rw [abs_of_pos hpos]; exact hle)
      rw [abs_of_pos hpos] at hb1 hb2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hv1,
        mul_one]
      exact ⟨by linarith [(abs_le.mp hb1).1], by nlinarith [(abs_le.mp hb2).1]⟩
  have hsw_pt : ∀ δ : ℝ, -ε₀ ≤ δ → δ < 0 →
      (P₀ + (δ • v + g (δ • v))).1 < P₀.1 ∧
      r.eT < (P₀ + (δ • v + g (δ • v))).2 ∧ (P₀ + (δ • v + g (δ • v))).2 < P₀.2 :=
    fun δ hlo hlt ↦ by
      obtain ⟨hb1, hb2⟩ := hg_bd δ (by rw [abs_of_neg hlt]; linarith)
      rw [abs_of_neg hlt] at hb1 hb2
      have hε_ce : 2 * (v.2 * (-δ)) + 2 * (-δ) ≤ P₀.2 - r.eT := by
        have h1 := (le_div_iff₀ h2v_pos).mp ((min_le_right _ _).trans (min_le_right _ _) : ε₀ ≤ _)
        nlinarith [show (-δ) * (2 * (v.2 + 1)) = 2 * (v.2 * (-δ)) + 2 * (-δ) by ring]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hv1,
        mul_one]
      exact ⟨by linarith [(abs_le.mp hb1).2], by nlinarith [(abs_le.mp hb2).1],
        by nlinarith [(abs_le.mp hb2).2, mul_pos hv2_pos (neg_pos.mpr hlt)]⟩
  have branch_of : ∀ (δ : ℝ), |δ| ≤ ε₀ →
      ∃ (y : ℝ → ℝ × ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Ici 0) ∧ y 0 = δ • v + g (δ • v) ∧
        MapsTo y (Ici 0) (closedBall 0 rₛ) ∧ Tendsto y atTop (𝓝 0) ∧
        (∀ σ : ℝ, γ σ ∈ upperHemisphere) ∧
        γ 0 = liftUpperHemisphere (P₀ + y 0) ∧
        (∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) ∧
        Tendsto γ atTop (𝓝 (liftUpperHemisphere P₀)) ∧
        ∀ t₀ ≥ 0, ∃ σ₀ ≥ 0, γ σ₀ = liftUpperHemisphere (P₀ + y t₀) := fun δ hδ ↦ by
    obtain ⟨y, hy_ic, hy0, hy_m, hy_t⟩ :=
      hex_fwd δ ((mul_le_mul_of_nonneg_right hδ hnv.le).trans hε₀_ρ)
    let γ := r.sphereSol (liftUpperHemisphere (P₀ + y 0))
    have hγ0 : γ 0 = liftUpperHemisphere (P₀ + y 0) := r.sphereSol_zero _
    have hγ_d : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ := r.hasDerivAt_sphereSol _
    obtain ⟨hγ_top, hγ_reach⟩ := r.forward_sphere_of_stable_curve hy_ic hy_t hγ0 hγ_d
    exact ⟨y, γ, hy_ic, hy0, hy_m, hy_t,
      fun σ ↦ r.sphereSol_mem_upperHemisphere (liftUpperHemisphere_mem_upperHemisphere _) σ,
      hγ0, hγ_d, hγ_top, hγ_reach⟩
  have htrich_disj := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  obtain ⟨y_ne, γ_ne, hy_ne_ic, hy_ne0, hy_ne_m, hy_ne_t, hγ_ne_U, hγ_ne0, hγ_ne_d,
    hγ_ne_top, hγ_ne_reach⟩ := branch_of ε₀ (by rw [abs_of_pos hε₀])
  have hsh_ne : r.sphereSol (γ_ne 0) = γ_ne :=
    funext fun s ↦ by simpa using (r.eq_sphereSol_of_hasDerivAt hγ_ne_d (t₀ := 0) s).symm
  have hne_mem_s : ∀ t : ℝ, γ_ne t ∈ r.stableManifoldP0 := fun t ↦ by
    have h0 : γ_ne 0 ∈ r.stableManifoldP0 :=
      mem_stableManifoldP0_iff.mpr
        ⟨hγ_ne_U 0, hγ_ne_top.congr fun s ↦ congrFun hsh_ne.symm s⟩
    have hsolt : γ_ne t = r.sphereSol (γ_ne 0) t := by rw [hsh_ne]
    rw [hsolt, r.sphereSol_mem_stableManifoldP0_iff (hγ_ne_U 0) t]
    exact h0
  have hne_not1 : ∀ t : ℝ, γ_ne t ∉ r.basinP1 := fun t h1 ↦
    disjoint_left.mp htrich_disj.2.1 h1 (hne_mem_s t)
  have hne_not3 : ∀ t : ℝ, γ_ne t ∉ r.basinNegP3 := fun t h3 ↦
    disjoint_left.mp htrich_disj.2.2.2 (hne_mem_s t) h3
  have hne_0_box : P₀.1 < (centralProj (γ_ne 0)).1 ∧ P₀.2 < (centralProj (γ_ne 0)).2 := by
    rw [hγ_ne0, centralProj_liftUpperHemisphere, hy_ne0]
    exact hne_pt ε₀ hε₀ le_rfl
  obtain ⟨hne_le0, hγ_ne_bot, _, hγ_ne_alpha⟩ :=
    r.tendsto_equatorP2_atBot_of_gt_stationaryPt hr hgen hcap hγ_ne_d hγ_ne_U hne_not3
      hne_0_box.1 hne_0_box.2
  have hne_all_box : ∀ t : ℝ, P₀.1 < (centralProj (γ_ne t)).1 ∧
      P₀.2 < (centralProj (γ_ne t)).2 := fun t ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · exact hne_le0 t hle
    · by_contra hnot
      let y_sp : ℝ → ℝ × ℝ := fun s ↦ centralProj (γ_ne s)
      have hy_sp_c : Continuous y_sp := by
        have hcγ : Continuous γ_ne :=
          continuous_iff_continuousAt.mpr fun s ↦ (hγ_ne_d s).continuousAt
        have hc (i : Fin 3) : Continuous (fun s ↦ γ_ne s i) :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ
        have heq : y_sp = fun s ↦ (γ_ne s 0 / γ_ne s 2, γ_ne s 1 / γ_ne s 2) :=
          funext fun s ↦ centralProj_def _
        rw [heq]
        simpa only [Pi.div_apply] using
          ((hc 0).div (hc 2) fun s ↦ (mem_upperHemisphere_iff.mp (hγ_ne_U s)).2.ne').prodMk
            ((hc 1).div (hc 2) fun s ↦ (mem_upperHemisphere_iff.mp (hγ_ne_U s)).2.ne')
      let B : Set ℝ := Icc 0 t ∩ {u | (y_sp u).1 ≤ P₀.1 ∨ (y_sp u).2 ≤ P₀.2}
      have hB_cl : IsClosed B := isClosed_Icc.inter <|
        (isClosed_le (continuous_fst.comp hy_sp_c) continuous_const).union
        (isClosed_le (continuous_snd.comp hy_sp_c) continuous_const)
      obtain ⟨t₁, ht₁B, ht₁_pos, hlt⟩ := first_hit_closed_Icc hB_cl inter_subset_left
        (fun h ↦ by rcases h.2 with h1 | h2 <;> [linarith [hne_0_box.1]; linarith [hne_0_box.2]])
        ⟨t, ⟨hgt.le, le_rfl⟩, by
          by_cases h1 : (y_sp t).1 ≤ P₀.1
          · exact Or.inl h1
          · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨lt_of_not_ge h1, h2⟩)⟩
      have hstay : ∀ u ∈ Ico 0 t₁, P₀.1 < (y_sp u).1 ∧ P₀.2 < (y_sp u).2 := fun u hu ↦ by
        by_contra hnot'
        refine hlt u hu ⟨⟨hu.1, hu.2.le.trans ht₁B.1.2⟩, ?_⟩
        by_cases h1 : (y_sp u).1 ≤ P₀.1
        · exact Or.inl h1
        · exact Or.inr (le_of_not_gt fun h2 ↦ hnot' ⟨lt_of_not_ge h1, h2⟩)
      have hge_s : P₀.1 ≤ (y_sp t₁).1 :=
        ge_of_tendsto ((continuous_fst.comp hy_sp_c).continuousAt.mono_left
          (nhdsWithin_le_nhds (s := Iio t₁)))
          (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
            fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).1.le)
      have hge_c : P₀.2 ≤ (y_sp t₁).2 :=
        ge_of_tendsto ((continuous_snd.comp hy_sp_c).continuousAt.mono_left
          (nhdsWithin_le_nhds (s := Iio t₁)))
          (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
            fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).2.le)
      have hne_P0 : γ_ne t₁ ≠ liftUpperHemisphere P₀ := fun heq ↦ by
        have h0 := r.sphereField_eq_lift_of_hit hf0 hγ_ne_d heq 0
        have hc0 := congrArg centralProj h0
        rw [centralProj_liftUpperHemisphere] at hc0
        linarith [congrArg Prod.fst hc0, hne_0_box.1]
      have hy_ne_P0 : y_sp t₁ ≠ P₀ := fun heq ↦ hne_P0 <| by
        have hU1 := mem_upperHemisphere_iff.mp (hγ_ne_U t₁)
        rw [← liftUpperHemisphere_centralProj hU1.1 hU1.2]; exact congrArg liftUpperHemisphere heq
      rcases ht₁B.2 with hs_le | hc_le
      · have hs_eq : (y_sp t₁).1 = P₀.1 := le_antisymm hs_le hge_s
        have hc_gt1 : P₀.2 < (y_sp t₁).2 :=
          lt_of_le_of_ne hge_c fun heq ↦ hy_ne_P0 (Prod.ext hs_eq heq.symm)
        have h3 := r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hγ_ne_U t₁)
          (Or.inr (Or.inl ⟨hs_eq, hc_gt1⟩))
        exact hne_not3 t₁ h3
      · have hc_eq : (y_sp t₁).2 = P₀.2 := le_antisymm hc_le hge_c
        have hs_gt1 : P₀.1 < (y_sp t₁).1 :=
          lt_of_le_of_ne hge_s fun heq ↦ hy_ne_P0 (Prod.ext heq.symm hc_eq)
        have h1 := r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap (hγ_ne_U t₁)
          (Or.inr ⟨hs_gt1, hc_eq⟩)
        exact hne_not1 t₁ h1
  have hne_hit : ∀ δ ∈ Ioc 0 ε₀,
      ∃ σ₀ : ℝ, γ_ne σ₀ = liftUpperHemisphere (P₀ + (δ • v + g (δ • v))) := fun δ hδ ↦
    stable_hit_of_graph hPw hgr_of hy_ne_ic hy_ne_m hy_ne_t
      (fun t₀ ht₀ ↦ let ⟨s, _, hs⟩ := hγ_ne_reach t₀ ht₀; ⟨s, hs⟩)
      (by rw [abs_of_pos hδ.1]; exact (mul_le_mul_of_nonneg_right hδ.2 hnv.le).trans hε₀_ρ)
      (Or.inl ⟨hδ.1, by
        rw [hy_ne0, hP_gr, Prod.smul_fst, hv1, smul_eq_mul, mul_one]; exact hδ.2⟩)
  obtain ⟨y_sw, γ_sw, hy_sw_ic, hy_sw0, hy_sw_m, hy_sw_t, hγ_sw_U, hγ_sw0, hγ_sw_d,
    hγ_sw_top, hγ_sw_reach⟩ := branch_of (-ε₀) (by rw [abs_neg, abs_of_pos hε₀])
  have hsh_sw : r.sphereSol (γ_sw 0) = γ_sw :=
    funext fun s ↦ by simpa using (r.eq_sphereSol_of_hasDerivAt hγ_sw_d (t₀ := 0) s).symm
  have hsw_mem_s : ∀ t : ℝ, γ_sw t ∈ r.stableManifoldP0 := fun t ↦ by
    have h0 : γ_sw 0 ∈ r.stableManifoldP0 :=
      mem_stableManifoldP0_iff.mpr
        ⟨hγ_sw_U 0, hγ_sw_top.congr fun s ↦ congrFun hsh_sw.symm s⟩
    have hsolt : γ_sw t = r.sphereSol (γ_sw 0) t := by rw [hsh_sw]
    rw [hsolt, r.sphereSol_mem_stableManifoldP0_iff (hγ_sw_U 0) t]
    exact h0
  have hsw_not1 : ∀ t : ℝ, γ_sw t ∉ r.basinP1 := fun t h1 ↦
    disjoint_left.mp htrich_disj.2.1 h1 (hsw_mem_s t)
  have hsw_not3 : ∀ t : ℝ, γ_sw t ∉ r.basinNegP3 := fun t h3 ↦
    disjoint_left.mp htrich_disj.2.2.2 (hsw_mem_s t) h3
  have hsw_0_box : (centralProj (γ_sw 0)).1 < P₀.1 ∧
      r.eT < (centralProj (γ_sw 0)).2 ∧ (centralProj (γ_sw 0)).2 < P₀.2 := by
    rw [hγ_sw0, centralProj_liftUpperHemisphere, hy_sw0]
    exact hsw_pt (-ε₀) le_rfl (neg_lt_zero.mpr hε₀)
  have hsw_all_box : ∀ t : ℝ, (centralProj (γ_sw t)).1 < P₀.1 ∧
      r.eT < (centralProj (γ_sw t)).2 ∧ (centralProj (γ_sw t)).2 < P₀.2 := fun t ↦ by
    have hce_gt : r.eT < (centralProj (γ_sw t)).2 := by
      by_contra hle; push Not at hle
      exact hsw_not1 t (r.tendsto_sphereSol_equatorP1_of_le_eT hr hgen hcap (hγ_sw_U t) hle)
    have hne_P0 : γ_sw t ≠ liftUpperHemisphere P₀ := fun heq ↦ by
      have h0 := r.sphereField_eq_lift_of_hit hf0 hγ_sw_d heq 0
      have hc0 := congrArg centralProj h0
      rw [centralProj_liftUpperHemisphere] at hc0
      linarith [congrArg Prod.fst hc0, hsw_0_box.1]
    have hy_ne_P0 : centralProj (γ_sw t) ≠ P₀ := fun heq ↦ hne_P0 <| by
      have hUt := mem_upperHemisphere_iff.mp (hγ_sw_U t)
      rw [← liftUpperHemisphere_centralProj hUt.1 hUt.2]; exact congrArg liftUpperHemisphere heq
    by_cases hc_ge : P₀.2 ≤ (centralProj (γ_sw t)).2
    · exfalso
      rcases lt_trichotomy (centralProj (γ_sw t)).1 P₀.1 with hs_lt | hs_eq | hs_gt
      · rcases eq_or_lt_of_le hc_ge with hc_eq | hc_gt'
        · exact hsw_not3 t (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hγ_sw_U t)
            (Or.inr (Or.inr ⟨hs_lt, hc_eq.symm⟩)))
        · exact hsw_not3 t (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hγ_sw_U t)
            (Or.inl ⟨hs_lt, hc_gt'⟩))
      · have hc_gt' : P₀.2 < (centralProj (γ_sw t)).2 :=
          lt_of_le_of_ne hc_ge fun h ↦ hy_ne_P0 (Prod.ext hs_eq h.symm)
        exact hsw_not3 t (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hγ_sw_U t)
          (Or.inr (Or.inl ⟨hs_eq, hc_gt'⟩)))
      · rcases eq_or_lt_of_le hc_ge with hc_eq | hc_gt'
        · exact hsw_not1 t (r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap (hγ_sw_U t)
            (Or.inr ⟨hs_gt, hc_eq.symm⟩))
        · have ⟨hbot_gt, _, _, _⟩ :=
            r.tendsto_equatorP2_atBot_of_gt_stationaryPt hr hgen hcap hγ_sw_d hγ_sw_U hsw_not3
              hs_gt hc_gt'
          rcases le_or_gt 0 t with ht | ht
          · have := hbot_gt 0 ht; linarith [hsw_0_box.1]
          · have hcp_d := fun s ↦ (r.hasDerivWithinAt_centralProj_of_sphereField
              (fun u _ ↦ (mem_upperHemisphere_iff.mp (hγ_sw_U u)).1)
              (fun u _ ↦ (mem_upperHemisphere_iff.mp (hγ_sw_U u)).2.ne')
              (fun u _ ↦ (hγ_sw_d u).hasDerivWithinAt) (mem_univ s)).hasDerivAt univ_mem
            have hcp_c : Continuous (fun s ↦ centralProj (γ_sw s)) :=
              continuous_iff_continuousAt.mpr fun s ↦ (hcp_d s).continuousAt
            let B' : Set ℝ := Icc 0 (-t) ∩ {u | (centralProj (γ_sw (t + u))).1 ≤ P₀.1 ∨
              (centralProj (γ_sw (t + u))).2 ≤ P₀.2}
            have hB'_cl : IsClosed B' := isClosed_Icc.inter <|
              (isClosed_le (continuous_fst.comp (hcp_c.comp (continuous_const.add continuous_id)))
                continuous_const).union
              (isClosed_le (continuous_snd.comp (hcp_c.comp (continuous_const.add continuous_id)))
                continuous_const)
            obtain ⟨u₁, hu₁B, hu₁_pos, hlt'⟩ := first_hit_closed_Icc hB'_cl inter_subset_left
              (fun h ↦ by
                have h2 := h.2
                simp only [mem_ofPred_eq, add_zero] at h2
                rcases h2 with h1 | h2 <;> [linarith [hs_gt]; linarith [hc_gt']])
              ⟨-t, ⟨(neg_pos.mpr ht).le, le_rfl⟩, Or.inl (by
                simpa [add_neg_cancel] using hsw_0_box.1.le)⟩
            have hstay : ∀ u ∈ Ico 0 u₁, P₀.1 < (centralProj (γ_sw (t + u))).1 ∧
                P₀.2 < (centralProj (γ_sw (t + u))).2 := fun u hu ↦ by
              by_contra hnot'
              refine hlt' u hu ⟨⟨hu.1, hu.2.le.trans hu₁B.1.2⟩, ?_⟩
              by_cases h1 : (centralProj (γ_sw (t + u))).1 ≤ P₀.1
              · exact Or.inl h1
              · exact Or.inr (le_of_not_gt fun h2 ↦ hnot' ⟨lt_of_not_ge h1, h2⟩)
            have hge_s : P₀.1 ≤ (centralProj (γ_sw (t + u₁))).1 :=
              ge_of_tendsto ((continuous_fst.comp (hcp_c.comp
                (continuous_const.add continuous_id))).continuousAt.mono_left
                (nhdsWithin_le_nhds (s := Iio u₁)))
                (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hu₁_pos)
                  fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).1.le)
            have hge_c : P₀.2 ≤ (centralProj (γ_sw (t + u₁))).2 :=
              ge_of_tendsto ((continuous_snd.comp (hcp_c.comp
                (continuous_const.add continuous_id))).continuousAt.mono_left
                (nhdsWithin_le_nhds (s := Iio u₁)))
                (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hu₁_pos)
                  fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).2.le)
            have hne_u1 : γ_sw (t + u₁) ≠ liftUpperHemisphere P₀ := fun heq ↦ by
              have h0 := r.sphereField_eq_lift_of_hit hf0 hγ_sw_d heq 0
              have hc0 := congrArg centralProj h0
              rw [centralProj_liftUpperHemisphere] at hc0
              linarith [congrArg Prod.fst hc0, hsw_0_box.1]
            have hy_ne_u1 : centralProj (γ_sw (t + u₁)) ≠ P₀ := fun heq ↦ hne_u1 <| by
              have hU1 := mem_upperHemisphere_iff.mp (hγ_sw_U (t + u₁))
              rw [← liftUpperHemisphere_centralProj hU1.1 hU1.2]
              exact congrArg liftUpperHemisphere heq
            rcases hu₁B.2 with hs_le | hc_le
            · have hs_eq : (centralProj (γ_sw (t + u₁))).1 = P₀.1 := le_antisymm hs_le hge_s
              have hc_gt1 : P₀.2 < (centralProj (γ_sw (t + u₁))).2 :=
                lt_of_le_of_ne hge_c fun heq ↦ hy_ne_u1 (Prod.ext hs_eq heq.symm)
              exact hsw_not3 (t + u₁) (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap
                (hγ_sw_U (t + u₁)) (Or.inr (Or.inl ⟨hs_eq, hc_gt1⟩)))
            · have hc_eq : (centralProj (γ_sw (t + u₁))).2 = P₀.2 := le_antisymm hc_le hge_c
              have hs_gt1 : P₀.1 < (centralProj (γ_sw (t + u₁))).1 :=
                lt_of_le_of_ne hge_s fun heq ↦ hy_ne_u1 (Prod.ext heq.symm hc_eq)
              exact hsw_not1 (t + u₁) (r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap
                (hγ_sw_U (t + u₁)) (Or.inr ⟨hs_gt1, hc_eq⟩))
    · push Not at hc_ge
      by_cases hs_ge : P₀.1 ≤ (centralProj (γ_sw t)).1
      · exact absurd (r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap (hγ_sw_U t)
          (Or.inl ⟨hs_ge, hce_gt, hc_ge⟩)) (hsw_not1 t)
      · push Not at hs_ge
        exact ⟨hs_ge, hce_gt, hc_ge⟩
  have hγ_sw_bot : Tendsto γ_sw atBot (𝓝 (-equatorP1)) := by
    let γ_rev : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ_sw (-σ)
    have hrev_d : ∀ σ : ℝ, HasDerivAt γ_rev ((-1 : ℝ) • r.sphereField (γ_rev σ)) σ := fun σ ↦ by
      exact ((hγ_sw_d (-σ)).scomp σ (hasDerivAt_neg σ)).congr_deriv (by simp [γ_rev])
    have hrev_S : ∀ σ : ℝ, γ_rev σ ∈ poincareSphere := fun σ ↦
      (mem_upperHemisphere_iff.mp (hγ_sw_U (-σ))).1
    have hrev_2 : ∀ σ : ℝ, 0 < γ_rev σ 2 := fun σ ↦
      (mem_upperHemisphere_iff.mp (hγ_sw_U (-σ))).2
    let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ_rev σ)
    have hy_d : ∀ σ : ℝ, HasDerivAt y ((-(γ_rev σ 2)) • r.field (y σ)) σ := fun σ ↦ by
      have hcp := (r.hasDerivWithinAt_centralProj_of_sphereField (γ := γ_sw)
        (fun s _ ↦ (mem_upperHemisphere_iff.mp (hγ_sw_U s)).1)
        (fun s _ ↦ (mem_upperHemisphere_iff.mp (hγ_sw_U s)).2.ne')
        (fun s _ ↦ (hγ_sw_d s).hasDerivWithinAt) (mem_univ (-σ))).hasDerivAt univ_mem
      exact (hcp.scomp σ (hasDerivAt_neg σ)).congr_deriv (by simp [y, γ_rev])
    have hsum_d : ∀ σ : ℝ, HasDerivAt (fun u ↦ (y u).1 + (y u).2)
        (γ_rev σ 2 * (r.k2 * (y σ).2 - r.k0)) σ := fun σ ↦ by
      have h1 : HasDerivAt (fun u ↦ (y u).1) (-(γ_rev σ 2) * r.sDot (y σ).1 (y σ).2) σ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)).congr_deriv
          (by simp [field_apply])
      have h2 : HasDerivAt (fun u ↦ (y u).2) (-(γ_rev σ 2) * r.cDot (y σ).1 (y σ).2) σ :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)).congr_deriv
          (by simp [field_apply])
      refine (h1.add h2).congr_deriv ?_
      calc -(γ_rev σ 2) * r.sDot (y σ).1 (y σ).2 + -(γ_rev σ 2) * r.cDot (y σ).1 (y σ).2
          = -(γ_rev σ 2) * (r.sDot (y σ).1 (y σ).2 + r.cDot (y σ).1 (y σ).2) := by ring
        _ = _ := by rw [r.sDot_add_cDot]; ring
    have hsum_anti : AntitoneOn (fun σ ↦ (y σ).1 + (y σ).2) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun σ _ ↦ (hsum_d σ).continuousAt.continuousWithinAt)
        (fun σ _ ↦ (hsum_d σ).hasDerivWithinAt.mono interior_subset) fun σ hσ ↦ by
          have hc := (hsw_all_box (-σ)).2.2
          rw [stationaryPt_snd, lt_div_iff₀ hk2] at hc
          exact mul_nonpos_of_nonneg_of_nonpos (hrev_2 σ).le (by linarith)
    have hsum_bot : Tendsto (fun σ ↦ (y σ).1 + (y σ).2) atTop atBot := by
      by_contra hnb
      have hbdd : ∃ B : ℝ, ∀ σ ≥ 0, B ≤ (y σ).1 + (y σ).2 := by
        by_contra hno; push Not at hno
        refine hnb (tendsto_atBot.mpr fun B ↦ ?_)
        obtain ⟨σ₁, hσ₁0, hσ₁B⟩ := hno B
        exact eventually_atTop.mpr
          ⟨σ₁, fun σ hσ ↦ (hsum_anti hσ₁0 (hσ₁0.trans hσ) hσ).trans hσ₁B.le⟩
      obtain ⟨B, hB⟩ := hbdd
      let K : Set (ℝ × ℝ) := Icc (B - P₀.2) P₀.1 ×ˢ Icc r.eT P₀.2
      have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hyK : ∀ σ ≥ 0, y σ ∈ K := fun σ hσ ↦
        ⟨⟨by linarith [hB σ hσ, (hsw_all_box (-σ)).2.2], (hsw_all_box (-σ)).1.le⟩,
         ⟨(hsw_all_box (-σ)).2.1.le, (hsw_all_box (-σ)).2.2.le⟩⟩
      have ha : Antitone (fun x : ℝ ↦ (y (max x 0)).1 + (y (max x 0)).2) := fun a b hab ↦
        hsum_anti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
      have hbb : BddBelow (range (fun x : ℝ ↦ (y (max x 0)).1 + (y (max x 0)).2)) :=
        ⟨B, forall_mem_range.mpr fun x ↦ hB (max x 0) (le_max_right x 0)⟩
      have hsum_lim : Tendsto (fun σ ↦ (y σ).1 + (y σ).2) atTop
          (𝓝 (⨅ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2)) :=
        (tendsto_atTop_ciInf ha hbb).congr'
          (eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [max_eq_left hx])
      have hP0_lim := r.tendsto_stationaryPt_of_compact_scaled_orbit hr hgen hcap (sgn := -1)
        (Or.inr rfl) hrev_d hrev_S hrev_2 hK hyK hsum_lim
      have hy_lim : Tendsto y atTop (𝓝 P₀) := by
        have hcp (i : Fin 3) : Tendsto (fun σ ↦ γ_rev σ i) atTop
            (𝓝 (liftUpperHemisphere P₀ i)) :=
          ((EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hP0_lim
        have hne := (liftUpperHemisphere_two_pos P₀).ne'
        have hlim : Tendsto (fun σ ↦ (γ_rev σ 0 / γ_rev σ 2, γ_rev σ 1 / γ_rev σ 2)) atTop
            (𝓝 (centralProj (liftUpperHemisphere P₀))) := by
          rw [centralProj_def]
          exact ((hcp 0).div (hcp 2) hne).prodMk_nhds ((hcp 1).div (hcp 2) hne)
        rw [centralProj_liftUpperHemisphere] at hlim
        exact hlim.congr fun σ ↦ (centralProj_def (γ_rev σ)).symm
      have h0_in : P₀.1 + P₀.2 = ⨅ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2 :=
        tendsto_nhds_unique ((continuous_fst.add continuous_snd).tendsto _ |>.comp hy_lim) hsum_lim
      have hlt0 : (y 0).1 + (y 0).2 < P₀.1 + P₀.2 := by
        simp only [y, γ_rev, neg_zero]; linarith [hsw_0_box.1, hsw_0_box.2.2]
      have hge0 : ⨅ x : ℝ, (y (max x 0)).1 + (y (max x 0)).2 ≤ (y 0).1 + (y 0).2 := by
        simpa using ciInf_le hbb 0
      linarith
    have hs_rev_bot : Tendsto (fun σ ↦ (y σ).1) atTop atBot :=
      tendsto_atBot_mono' atTop (eventually_ge_atTop 0 |>.mono fun σ _ ↦
        show (y σ).1 ≤ (y σ).1 + (y σ).2 - r.eT by linarith [(hsw_all_box (-σ)).2.1])
        (hsum_bot.atBot_add tendsto_const_nhds)
    have hcs_lim : Tendsto (fun σ ↦ (y σ).2 / (y σ).1) atTop (𝓝 0) := by
      let Mc : ℝ := max (|r.eT|) (|P₀.2|)
      have hbd : ∀ σ : ℝ, |(y σ).2| ≤ Mc := fun σ ↦ abs_le.mpr
        ⟨by linarith [neg_abs_le r.eT, le_max_left (|r.eT|) (|P₀.2|), (hsw_all_box (-σ)).2.1],
         by linarith [le_abs_self P₀.2, le_max_right (|r.eT|) (|P₀.2|), (hsw_all_box (-σ)).2.2]⟩
      refine squeeze_zero_norm' ((hs_rev_bot.eventually_lt_atBot 0).mono fun σ hlt ↦ ?_)
        ((tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp hs_rev_bot)).const_mul Mc
          |>.trans_eq (by rw [mul_zero]))
      rw [Real.norm_eq_abs, abs_div, abs_of_neg hlt]
      exact (div_le_div_of_nonneg_right (hbd σ) (neg_pos.mpr hlt).le).trans_eq
        (div_eq_mul_inv _ _)
    have hP1_rev : Tendsto γ_rev atTop (𝓝 (-equatorP1)) :=
      (tendsto_liftUpperHemisphere_neg_equatorP1_of hs_rev_bot hcs_lim).congr'
        ((eventually_ge_atTop 0).mono fun σ _ ↦
          liftUpperHemisphere_centralProj (hrev_S σ) (hrev_2 σ))
    exact (hP1_rev.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp [γ_rev]
  have hsw_hit : ∀ δ ∈ Ico (-ε₀) 0,
      ∃ σ₀ : ℝ, γ_sw σ₀ = liftUpperHemisphere (P₀ + (δ • v + g (δ • v))) := fun δ hδ ↦
    stable_hit_of_graph hPw hgr_of hy_sw_ic hy_sw_m hy_sw_t
      (fun t₀ ht₀ ↦ let ⟨s, _, hs⟩ := hγ_sw_reach t₀ ht₀; ⟨s, hs⟩)
      (by rw [abs_of_neg hδ.2]
          exact (mul_le_mul_of_nonneg_right (neg_le.mp hδ.1) hnv.le).trans hε₀_ρ)
      (Or.inr ⟨by rw [hy_sw0, hP_gr, Prod.smul_fst, hv1, smul_eq_mul, mul_one]; exact hδ.1, hδ.2⟩)
  have hsw_sol0 : r.sphereSol (γ_sw 0) = γ_sw :=
    funext fun s ↦ by simpa using (r.eq_sphereSol_of_hasDerivAt hγ_sw_d (t₀ := 0) s).symm
  have hγ_sw_alpha := r.omegaLimit_atBot_eq_singleton_of_tendsto
    (hγ_sw_bot.congr fun t ↦ congrFun hsw_sol0.symm t)
  refine ⟨γ_ne, γ_sw, fun t ↦ ⟨hγ_ne_U t, hne_all_box t⟩, hγ_ne_d, hγ_ne_top, hγ_ne_bot,
    hγ_ne_alpha, fun t ↦ ⟨hγ_sw_U t, hsw_all_box t⟩, hγ_sw_d, hγ_sw_top, hγ_sw_bot, hγ_sw_alpha,
    by rw [hγ_sw_alpha]; simp, fun γ hγ htend hnonstat ↦ ?_⟩
  have h2_lim : Tendsto (fun σ ↦ γ σ 2) atTop (𝓝 (liftUpperHemisphere P₀ 2)) :=
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp
      htend
  let c₀ : ℝ := liftUpperHemisphere P₀ 2 / 2
  have hc₀ : 0 < c₀ := half_pos (liftUpperHemisphere_two_pos P₀)
  obtain ⟨_, hcp_lim, hex_S⟩ := r.planar_fwd_of_sphere_tendsto_atTop hγ htend
  have hz_top : Tendsto (fun σ ↦ centralProj (γ σ) - P₀) atTop (𝓝 0) := by
    simpa [P₀] using hcp_lim.sub_const P₀
  have hPz_top : Tendsto (fun σ ↦ P (centralProj (γ σ) - P₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (P.continuous.tendsto 0).comp hz_top
  obtain ⟨T_in, hT_in⟩ := eventually_atTop.mp <| (eventually_ge_atTop 0).and <|
    (h2_lim.eventually (Ici_mem_nhds (half_lt_self (liftUpperHemisphere_two_pos P₀)))).and <|
    (hz_top.eventually (closedBall_mem_nhds 0 hrₛ)).and <|
    (hPz_top.eventually (closedBall_mem_nhds 0 hρₛ)).and <|
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.tendsto 0).comp hPz_top).eventually
      (closedBall_mem_nhds 0 hε₀)
  obtain ⟨S, hS0, hS_ge, _, hy_ic⟩ := hex_S T_in ⟨c₀, hc₀, fun σ hσ ↦ (hT_in σ hσ).2.1⟩
  let z_sh : ℝ → ℝ × ℝ := fun u ↦ centralProj (γ (S u)) - P₀
  have hz_ic : IsIntegralCurveOn z_sh (fun _ w ↦ r.field (P₀ + w)) (Ici 0) := fun u hu ↦
    ((hy_ic u hu).sub_const P₀).congr_deriv (congrArg r.field (by dsimp [z_sh]; abel))
  have hz_m : MapsTo z_sh (Ici 0) (closedBall 0 rₛ) := fun u hu ↦ by
    simpa [z_sh] using (hT_in (S u) (hS_ge u hu)).2.2.1
  set δ := (P (centralProj (γ T_in) - P₀)).1
  have hδ_abs : |δ| ≤ ε₀ := by
    simpa [δ, mem_closedBall_zero_iff, Real.norm_eq_abs] using (hT_in T_in le_rfl).2.2.2.2
  have hz0_eq : centralProj (γ T_in) - P₀ = δ • v + g (δ • v) := by
    simpa [z_sh, hS0, δ] using hgr_of z_sh hz_ic hz_m 0 le_rfl
      (by simpa [z_sh, hS0, mem_closedBall_zero_iff] using (hT_in T_in le_rfl).2.2.2.1)
  have hy_T_eq : centralProj (γ T_in) = P₀ + (δ • v + g (δ • v)) := by rw [← hz0_eq, add_sub_cancel]
  have hS_in := (r.planar_fwd_of_sphere_tendsto_atTop hγ htend).1 T_in
  have hγ_T_eq : γ T_in = liftUpperHemisphere (P₀ + (δ • v + g (δ • v))) := by
    rw [← hy_T_eq, liftUpperHemisphere_centralProj hS_in.1 hS_in.2]
  rcases lt_trichotomy δ 0 with hlt | h0 | hgt
  · right; obtain ⟨σ₀, hγ_hit⟩ := hsw_hit δ ⟨by linarith [neg_abs_le δ], hlt⟩
    have hhit : γ T_in = γ_sw σ₀ := hγ_T_eq.trans hγ_hit.symm
    exact ⟨σ₀ - T_in, fun t ↦ r.sphereField_eq_shift hγ hγ_sw_d hhit t, fun τ' hτ' ↦
      shift_unique_atBot_of_equator (mem_upperHemisphere_iff.mp (hγ_sw_U 0)).2 (by simp)
        hγ_sw_bot fun t ↦ (hτ' t).symm.trans (r.sphereField_eq_shift hγ hγ_sw_d hhit t)⟩
  · exfalso; obtain ⟨σ_ne, hσ_ne⟩ := hnonstat
    rw [h0, zero_smul, hg0, add_zero, add_zero] at hγ_T_eq
    exact hσ_ne (r.sphereField_eq_lift_of_hit hf0 hγ hγ_T_eq σ_ne)
  · left; obtain ⟨σ₀, hγ_hit⟩ := hne_hit δ ⟨hgt, (le_abs_self δ).trans hδ_abs⟩
    have hhit : γ T_in = γ_ne σ₀ := hγ_T_eq.trans hγ_hit.symm
    exact ⟨σ₀ - T_in, fun t ↦ r.sphereField_eq_shift hγ hγ_ne_d hhit t, fun τ' hτ' ↦
      shift_unique_atBot_of_equator (mem_upperHemisphere_iff.mp (hγ_ne_U 0)).2 equatorP2_two
        hγ_ne_bot fun t ↦ (hτ' t).symm.trans (r.sphereField_eq_shift hγ hγ_ne_d hhit t)⟩

/-- Exact decomposition of $W^s(P_0) \setminus \{P_0\}$ into the disjoint ranges of `γ_ne`
(converging to `equatorP2` at $t \to -\infty$) and `γ_sw` (converging to `-equatorP1` at
$t \to -\infty$). -/
theorem stableManifoldP0_branches_eq {r : ReactionRates} (hgen : r.IsGeneric)
    {γ_ne γ_sw : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hne_U : ∀ t : ℝ, γ_ne t ∈ upperHemisphere)
    (hne_d : ∀ t : ℝ, HasDerivAt γ_ne (r.sphereField (γ_ne t)) t)
    (hne_top : Tendsto γ_ne atTop (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (hne_bot : Tendsto γ_ne atBot (𝓝 equatorP2))
    (hsw_U : ∀ t : ℝ, γ_sw t ∈ upperHemisphere)
    (hsw_d : ∀ t : ℝ, HasDerivAt γ_sw (r.sphereField (γ_sw t)) t)
    (hsw_top : Tendsto γ_sw atTop (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (hsw_bot : Tendsto γ_sw atBot (𝓝 (-equatorP1)))
    (hclass : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
      Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) →
      (∃ t : ℝ, γ t ≠ liftUpperHemisphere r.stationaryPt) →
      (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_ne (t + τ)) ∨ (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_sw (t + τ))) :
    r.stableManifoldP0 \ {liftUpperHemisphere r.stationaryPt} = Set.range γ_ne ∪ Set.range γ_sw ∧
      Disjoint (Set.range γ_ne) (Set.range γ_sw) := by
  have hf0 : r.field r.stationaryPt = 0 := by
    rw [← mem_stationarySet_iff_field, r.stationarySet_eq_singleton_of_isGeneric hgen]; simp
  have hdisj : Disjoint (Set.range γ_ne) (Set.range γ_sw) :=
    disjoint_left.mpr fun _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ by
      have heq : γ_ne t₁ = γ_sw t₂ := ht₁.trans ht₂.symm
      have hshift : ∀ s : ℝ, γ_ne s = γ_sw (s + (t₂ - t₁)) :=
        r.sphereField_eq_shift hne_d hsw_d heq
      have hlim2 : Tendsto (fun s ↦ γ_sw (s + (t₂ - t₁))) atBot (𝓝 (-equatorP1)) :=
        hsw_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
      have hP2_eq := tendsto_nhds_unique hne_bot (hlim2.congr fun s ↦ (hshift s).symm)
      have h0 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0) hP2_eq
      simp at h0
  refine ⟨Subset.antisymm ?_ ?_, hdisj⟩
  · rintro X ⟨hX, hX_ne⟩
    obtain ⟨_, hX_top⟩ := mem_stableManifoldP0_iff.mp hX
    rcases hclass (r.sphereSol X) (r.hasDerivAt_sphereSol X) hX_top
        ⟨0, by simpa [r.sphereSol_zero] using hX_ne⟩ with ⟨τ, hτ, _⟩ | ⟨τ, hτ, _⟩
    · exact Or.inl ⟨τ, by simpa [r.sphereSol_zero] using (hτ 0).symm⟩
    · exact Or.inr ⟨τ, by simpa [r.sphereSol_zero] using (hτ 0).symm⟩
  · rintro X (⟨τ, rfl⟩ | ⟨τ, rfl⟩)
    · have hsol : r.sphereSol (γ_ne τ) = fun s ↦ γ_ne (s + τ) :=
        funext fun s ↦ (r.eq_sphereSol_of_hasDerivAt hne_d s).symm
      refine ⟨mem_stableManifoldP0_iff.mpr ⟨hne_U τ,
          (hne_top.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
            fun s ↦ (congrFun hsol s).symm⟩,
        fun heq ↦ ?_⟩
      have hconst := r.sphereField_eq_lift_of_hit hf0 hne_d heq
      have hP2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s ↦ (hconst s).symm) hne_bot
      linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) hP2,
        liftUpperHemisphere_two_pos r.stationaryPt, equatorP2_two]
    · have hsol : r.sphereSol (γ_sw τ) = fun s ↦ γ_sw (s + τ) :=
        funext fun s ↦ (r.eq_sphereSol_of_hasDerivAt hsw_d s).symm
      refine ⟨mem_stableManifoldP0_iff.mpr ⟨hsw_U τ,
          (hsw_top.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
            fun s ↦ (congrFun hsol s).symm⟩,
        fun heq ↦ ?_⟩
      have hconst := r.sphereField_eq_lift_of_hit hf0 hsw_d heq
      have hP1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s ↦ (hconst s).symm) hsw_bot
      have h2 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) hP1
      simp only [PiLp.neg_apply, equatorP1_two, neg_zero] at h2
      linarith [liftUpperHemisphere_two_pos r.stationaryPt]

end ReactionRates

end Papers.arxiv_2101_05532
