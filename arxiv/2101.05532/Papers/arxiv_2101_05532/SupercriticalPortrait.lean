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

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Supercritical Phase Portrait on the Poincaré Sphere

Global supercritical dynamics for $k_2 e_T < k_0$ (`arXiv:2101.05532v1`, §6 & Appendix B):
unstable manifold branches of the hyperbolic saddle $P_0$ connecting to `equatorP1` and
`-equatorP3`, uniqueness of the distinguished trajectory $P_0 \to P_1$, and the full Poincaré
sphere portrait.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.exists_saddle_unstable_branches_supercritical`:
  local and global unstable manifold branches from $P_0$ to `equatorP1` and `-equatorP3`.
* `Papers.arxiv_2101_05532.ReactionRates.existsUnique_trajectory_stationaryPt_to_equatorP1`:
  uniqueness up to time translation of the $P_0 \to P_1$ orbit.
* `Papers.arxiv_2101_05532.ReactionRates.supercritical_poincare_portrait`: full summary of
  Proposition `` and the §6 Remark (lines 740--742).

## Source correspondence

* `openMM1.tex` §6, Proposition `` (lines 731--733), Remark (lines 740--742), and
  Appendix B proof (lines 1027--1031).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix Metric ODE Set Topology
open scoped NNReal Topology

namespace ReactionRates

/-! ### 4. Saddle Unstable Manifold Branches and Unique $P_0 \to P_1$ Heteroclinic Orbit -/

private lemma isIntegralCurveOn_Iic_shift {V : ℝ × ℝ → ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ V w) (Iic 0)) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    IsIntegralCurveOn (fun s ↦ y (s + t₀)) (fun _ w ↦ V w) (Iic 0) := fun s hs ↦ by
  have hst : s + t₀ ∈ Iic 0 := mem_Iic.mpr (by linarith [mem_Iic.mp hs])
  exact ((hy (s + t₀) hst).scomp s
    (((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt (s := Iic 0))
    fun τ hτ ↦ mem_Iic.mpr (by linarith [mem_Iic.mp hτ])).congr_deriv (one_smul _ _)

private lemma sphereField_eq_shift (r : ReactionRates) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ σ, HasDerivAt γ₁ (r.sphereField (γ₁ σ)) σ)
    (h₂ : ∀ σ, HasDerivAt γ₂ (r.sphereField (γ₂ σ)) σ)
    {σ₁ σ₂ : ℝ} (heq : γ₁ σ₁ = γ₂ σ₂) (σ : ℝ) : γ₁ σ = γ₂ (σ + (σ₂ - σ₁)) := by
  obtain ⟨γ₀, _, _, _, huniq⟩ := r.existsUnique_globalSolution_sphereField (γ₁ σ₁)
  have hd₁ : ∀ s, HasDerivAt (fun t ↦ γ₁ (t + σ₁)) (r.sphereField (γ₁ (s + σ₁))) s := fun s ↦
    ((h₁ (s + σ₁)).scomp s ((hasDerivAt_id' s).add_const σ₁)).congr_deriv (one_smul _ _)
  have hd₂ : ∀ s, HasDerivAt (fun t ↦ γ₂ (t + σ₂)) (r.sphereField (γ₂ (s + σ₂))) s := fun s ↦
    ((h₂ (s + σ₂)).scomp s ((hasDerivAt_id' s).add_const σ₂)).congr_deriv (one_smul _ _)
  have h12 :=
    congrFun ((huniq _ (by simp) hd₁).trans (huniq _ (by simp [heq]) hd₂).symm) (σ - σ₁)
  rwa [sub_add_cancel, show σ - σ₁ + σ₂ = σ + (σ₂ - σ₁) by ring] at h12

private lemma sphereField_eq_lift_of_hit (r : ReactionRates) {x₀ : ℝ × ℝ} (hf : r.field x₀ = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ σ, HasDerivAt γ (r.sphereField (γ σ)) σ)
    {σ₁ : ℝ} (h1 : γ σ₁ = liftUpperHemisphere x₀) (σ : ℝ) : γ σ = liftUpperHemisphere x₀ := by
  have hy : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun _ ↦ x₀) (r.field x₀) univ u :=
    fun u _ ↦ hf ▸ hasDerivWithinAt_const u univ x₀
  have hsm := ((r.hasDerivWithinAt_liftUpperHemisphere_of_field hy
    (mem_univ (0 : ℝ))).hasDerivAt univ_mem).unique (hasDerivAt_const 0 _)
  have hz := (smul_eq_zero.mp hsm).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  exact r.sphereField_eq_shift (σ₂ := 0) hγ (fun s ↦ hz.symm ▸ hasDerivAt_const s _) h1 σ

private lemma shift_unique_of_tendsto_equator {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {X : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < γ₀ 0 2) (hX : X 2 = 0)
    (htend : Tendsto γ₀ atTop (𝓝 X)) {τ₁ τ₂ : ℝ} (heq : ∀ t : ℝ, γ₀ (t + τ₁) = γ₀ (t + τ₂)) :
    τ₁ = τ₂ := by
  by_contra hne; let d : ℝ := |τ₁ - τ₂|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hstep : ∀ t : ℝ, γ₀ (t + d) = γ₀ t := fun t ↦ by
    rcases le_or_gt (τ₁ - τ₂) 0 with hle | hgt
    · have := (heq (t - τ₁)).symm
      rwa [sub_add_cancel, show t - τ₁ + τ₂ = t + -(τ₁ - τ₂) by ring, ← abs_of_nonpos hle] at this
    · have := heq (t - τ₂)
      rwa [sub_add_cancel, show t - τ₂ + τ₁ = t + (τ₁ - τ₂) by ring, ← abs_of_pos hgt] at this
  have hper : ∀ n : ℕ, γ₀ (d * (n : ℝ)) = γ₀ 0 := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, hstep, ih]
  have h0X : γ₀ 0 = X := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hper n).symm)
    (htend.comp (Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop))
  linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) h0X]

private lemma exp_smul_eigenvector (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {v : ℝ × ℝ} {μ : ℝ}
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

private lemma eq_zero_of_exp_eig {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {v : ℝ × ℝ} {μ C : ℝ}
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
  have hbd := h T hT; rw [exp_smul_eigenvector A hv T, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbd; linarith

private lemma supercritical_unstable_manifold_data {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ (u : ℝ × ℝ) (Q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (rᵤ ρᵤ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ)),
      u.1 = 1 ∧ u.2 < 0 ∧ 0 < rᵤ ∧ 0 < ρᵤ ∧ g 0 = 0 ∧
      HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
      (∀ w : ℝ × ℝ, Q w = (Q w).1 • u) ∧ (∀ δ : ℝ, Q (δ • u + g (δ • u)) = δ • u) ∧
      (∀ δ : ℝ, |δ| * ‖u‖ ≤ ρᵤ → ∃ y : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y (fun _ w ↦ r.field (r.stationaryPt + w)) (Iic 0) ∧
        y 0 = δ • u + g (δ • u) ∧ MapsTo y (Iic 0) (closedBall 0 rᵤ) ∧ Tendsto y atBot (𝓝 0)) ∧
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field (r.stationaryPt + w)) (Iic 0) →
        MapsTo y (Iic 0) (closedBall 0 rᵤ) → ∀ t₀ ≤ 0, ‖Q (y t₀)‖ ≤ ρᵤ →
          y t₀ = (Q (y t₀)).1 • u + g ((Q (y t₀)).1 • u) := by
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
  obtain ⟨rᵤ, hrᵤ, ρᵤ, hρᵤ, g, _, _, hg0, hg_fderiv, _, hQg, _, hsetᵤ, htendᵤ⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt
      A P hs hu hα hP hAP le_rfl hcd hf0 (r.hasFDerivAt_field_prodMatrixCLM P₀)
  let Q := ContinuousLinearMap.id ℝ (ℝ × ℝ) - P
  obtain ⟨μ_pos, hμ_pos, hroot_pos⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_ent
  obtain ⟨μ_neg, hμ_neg, hroot_neg⟩ := ODE.exists_neg_of_isPlanarCharRoot_of_det_neg hdet_ent
  have hpoly_pos : μ_pos ^ 2 - (J 0 0 + J 1 1) * μ_pos + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [ODE.isPlanarCharRoot_iff] at hroot_pos; exact_mod_cast hroot_pos
  have hpoly_neg : μ_neg ^ 2 - (J 0 0 + J 1 1) * μ_neg + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [ODE.isPlanarCharRoot_iff] at hroot_neg; exact_mod_cast hroot_neg
  have ha_pos : 0 < J 0 0 := by dsimp [J, P₀]; rw [jacobianAt_00]; nlinarith
  have hb_neg : J 0 1 < 0 := by dsimp [J, P₀]; rw [jacobianAt_01]; linarith
  have hd_nn : 0 ≤ J 1 1 := by dsimp [J, P₀]; rw [jacobianAt_11]; linarith
  let u : ℝ × ℝ := (1, (μ_pos - J 0 0) / J 0 1); let v_s : ℝ × ℝ := (1, (μ_neg - J 0 0) / J 0 1)
  have hu2_neg : u.2 < 0 := div_neg_of_pos_of_neg (by by_contra h; nlinarith) hb_neg
  have hvs2_pos : 0 < v_s.2 := div_pos_of_neg_of_neg (by linarith) hb_neg
  have heig : ∀ μ : ℝ, μ ^ 2 - (J 0 0 + J 1 1) * μ + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 →
      A (1, (μ - J 0 0) / J 0 1) = μ • (1, (μ - J 0 0) / J 0 1) := fun μ hp ↦ by
    ext
    · simp [A, ODE.prodMatrixCLM_apply, mul_div_cancel₀ _ hb_neg.ne]
    · simp only [A, ODE.prodMatrixCLM_apply, Prod.smul_snd, smul_eq_mul]
      field_simp [hb_neg.ne]; linarith
  have hPu : P u = 0 := eq_zero_of_exp_eig hμ_pos
    (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg u))
    (by have h1 : A (P u) = P (A u) := congrArg (fun L ↦ L u) hAP.eq
        rw [h1, heig μ_pos hpoly_pos, map_smul]) fun T hT ↦
      (hs T hT u).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (NNReal.coe_nonneg K)
        (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α]))) (norm_nonneg u))
  have hQvs : Q v_s = 0 := eq_zero_of_exp_eig (A := -A) (neg_pos.mpr hμ_neg)
    (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg v_s))
    (by have h1 : A (P v_s) = P (A v_s) := congrArg (fun L ↦ L v_s) hAP.eq
        have h2 : A v_s = μ_neg • v_s := heig μ_neg hpoly_neg
        have h3 : A (Q v_s) = μ_neg • Q v_s := by
          dsimp [Q]; rw [sub_apply, map_sub, ContinuousLinearMap.id_apply, h1, h2, map_smul,
            smul_sub]
        rw [neg_apply, h3, neg_smul]) fun T hT ↦ by
      rw [smul_neg, ← neg_smul]; exact (hu (-T) (neg_nonpos.mpr hT) v_s).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (NNReal.coe_nonneg K)
          (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α]))) (norm_nonneg v_s))
  have hQu : Q u = u := by simp [Q, hPu]
  have hQw : ∀ w : ℝ × ℝ, Q w = (Q w).1 • u := fun w ↦ by
    have hdiff : v_s.2 - u.2 ≠ 0 := (sub_pos.mpr (hu2_neg.trans hvs2_pos)).ne'
    let cu := (v_s.2 * w.1 - w.2) / (v_s.2 - u.2); let cs := (w.2 - u.2 * w.1) / (v_s.2 - u.2)
    have hw : w = cu • u + cs • v_s := by
      have hu1 : u.1 = 1 := rfl; have hvs1 : v_s.1 = 1 := rfl
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hu1, hvs1, cu, cs] <;> field_simp [hdiff] <;> ring
    have h1 : Q w = cu • u := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, hQu, hQvs, smul_zero, add_zero]
    rw [h1]; simp [u]
  refine ⟨u, Q, rᵤ, ρᵤ, g, rfl, hu2_neg, hrᵤ, hρᵤ, hg0, hg_fderiv, hQw,
    fun δ ↦ by rw [map_add, map_smul, hQu, hQg, add_zero], fun δ hδ ↦ ?_,
    fun y hy_ic hy_maps t₀ ht₀ hQt₀ ↦ ?_⟩
  · have hmem : δ • u + g (δ • u) ∈ (fun z ↦ z + g z) '' (Set.range Q ∩ closedBall 0 ρᵤ) :=
      ⟨δ • u, ⟨⟨δ • u, by rw [map_smul, hQu]⟩,
        by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; exact hδ⟩, rfl⟩
    rw [← hsetᵤ] at hmem; obtain ⟨⟨y, hy_ic, hy0, hy_maps⟩, _⟩ := hmem
    exact ⟨y, hy_ic, hy0, hy_maps, htendᵤ y hy_ic hy_maps⟩
  · have hmem : y t₀ ∈ {z : ℝ × ℝ | (∃ y₁ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y₁ (fun _ w ↦ r.field (P₀ + w)) (Iic 0) ∧
        y₁ 0 = z ∧ MapsTo y₁ (Iic 0) (closedBall 0 rᵤ)) ∧ ‖z - P z‖ ≤ ρᵤ} :=
      ⟨⟨fun s ↦ y (s + t₀), isIntegralCurveOn_Iic_shift hy_ic ht₀, by simp,
        fun s hs ↦ hy_maps (mem_Iic.mpr (by linarith [mem_Iic.mp hs]))⟩, hQt₀⟩
    rw [hsetᵤ] at hmem; obtain ⟨_, ⟨⟨w, rfl⟩, _⟩, hz_eq⟩ := hmem
    change Q w + g (Q w) = y t₀ at hz_eq
    have hQyt : Q (y t₀) = Q w := by
      rw [← hz_eq, map_add, show Q (Q w) = Q w by rw [hQw w, map_smul, hQu], hQg, add_zero]
    rw [← hQyt, hQw (y t₀)] at hz_eq; exact hz_eq.symm

private lemma backward_sphere_of_unstable_curve (r : ReactionRates) {x₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ r.field (x₀ + w)) (Iic 0))
    (htend : Tendsto y atBot (𝓝 0)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ0 : γ 0 = liftUpperHemisphere (x₀ + y 0))
    (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) :
    Tendsto γ atBot (𝓝 (liftUpperHemisphere x₀)) ∧
      ∀ t₀ ≤ 0, ∃ σ₀ ≤ 0, γ σ₀ = liftUpperHemisphere (x₀ + y t₀) ∧
        ∀ σ ≤ σ₀, ∃ t ≤ t₀, γ σ = liftUpperHemisphere (x₀ + y t) := by
  have hy_sh : ∀ t ∈ Iic 0, HasDerivWithinAt (fun u ↦ x₀ + y u) (r.field (x₀ + y t)) (Iic 0) t :=
    fun t ht ↦ by simpa using (hy t ht).const_add x₀
  obtain ⟨T, hT_cont, hT_mono, hT0, _, hT_top, hγ_eq⟩ := r.sphere_eq_lift_reparam_Iic hy_sh hγ0 hγ
  have hy_lim : Tendsto (fun σ ↦ x₀ + y (-T (-σ))) atBot (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add
      (htend.comp (tendsto_neg_atTop_atBot.comp (hT_top.comp tendsto_neg_atBot_atTop)))
  refine ⟨((contDiff_liftUpperHemisphere.continuous.tendsto x₀).comp hy_lim).congr'
    (eventually_le_atBot 0 |>.mono fun σ hσ ↦ (hγ_eq σ hσ).symm), fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hT_top.eventually_ge_atTop (-t₀))
  obtain ⟨s, hs, hTs⟩ := intermediate_value_Icc (le_max_right b 0) hT_cont.continuousOn
    ⟨by rw [hT0]; exact neg_nonneg.mpr ht₀, hb (max b 0) (le_max_left b 0)⟩
  exact ⟨-s, neg_nonpos.mpr hs.1,
    by rw [hγ_eq (-s) (neg_nonpos.mpr hs.1), neg_neg, hTs, neg_neg], fun σ hσ ↦
      ⟨-T (-σ), by linarith [hT_mono (show s ≤ -σ by linarith)],
        hγ_eq σ (hσ.trans (neg_nonpos.mpr hs.1))⟩⟩

private lemma unstable_hit_of_graph {r : ReactionRates} {P₀ u : ℝ × ℝ} {rᵤ ρᵤ : ℝ}
    {Q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {g : (ℝ × ℝ) → (ℝ × ℝ)}
    (hQw : ∀ w : ℝ × ℝ, Q w = (Q w).1 • u)
    (hgr_of : ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Iic 0) →
      MapsTo y (Iic 0) (closedBall 0 rᵤ) → ∀ t₀ ≤ 0, ‖Q (y t₀)‖ ≤ ρᵤ →
        y t₀ = (Q (y t₀)).1 • u + g ((Q (y t₀)).1 • u))
    {y : ℝ → ℝ × ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy_ic : IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Iic 0))
    (hy_m : MapsTo y (Iic 0) (closedBall 0 rᵤ)) (hy_t : Tendsto y atBot (𝓝 0))
    (hreach : ∀ t₀ ≤ 0, ∃ σ₀ : ℝ, γ σ₀ = liftUpperHemisphere (P₀ + y t₀))
    {δ : ℝ} (hδ_ρ : |δ| * ‖u‖ ≤ ρᵤ)
    (hside : (0 < δ ∧ δ ≤ (Q (y 0)).1) ∨ ((Q (y 0)).1 ≤ δ ∧ δ < 0)) :
    ∃ σ₀ : ℝ, γ σ₀ = liftUpperHemisphere (P₀ + (δ • u + g (δ • u))) := by
  let αf : ℝ → ℝ := fun t ↦ (Q (y t)).1
  have hα_c : ContinuousOn αf (Iic 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp Q.continuous).comp_continuousOn
      fun t ht ↦ (hy_ic t ht).continuousWithinAt
  have hα_lim : Tendsto αf atBot (𝓝 0) := by
    simpa [αf, Function.comp_def] using
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp Q.continuous).tendsto 0).comp hy_t
  obtain ⟨t₀, ht₀, hα0⟩ : ∃ t₀ ≤ 0, αf t₀ = δ := by
    rcases hside with ⟨hpos, hle⟩ | ⟨hge, hneg⟩
    · obtain ⟨t₁, ht₁⟩ := eventually_atBot.mp
        ((eventually_le_atBot 0).and (hα_lim.eventually (Iio_mem_nhds hpos)))
      obtain ⟨t₀, ht₀, hα0⟩ := intermediate_value_Icc (ht₁ t₁ le_rfl).1
        (hα_c.mono Icc_subset_Iic_self) ⟨(ht₁ t₁ le_rfl).2.le, hle⟩
      exact ⟨t₀, ht₀.2, hα0⟩
    · obtain ⟨t₁, ht₁⟩ := eventually_atBot.mp
        ((eventually_le_atBot 0).and (hα_lim.eventually (Ioi_mem_nhds hneg)))
      obtain ⟨t₀, ht₀, hα0⟩ := intermediate_value_Icc' (ht₁ t₁ le_rfl).1
        (hα_c.mono Icc_subset_Iic_self) ⟨hge, (ht₁ t₁ le_rfl).2.le⟩
      exact ⟨t₀, ht₀.2, hα0⟩
  have hQt₀ : ‖Q (y t₀)‖ ≤ ρᵤ := by
    rw [hQw (y t₀), show (Q (y t₀)).1 = δ from hα0, norm_smul, Real.norm_eq_abs]; exact hδ_ρ
  obtain ⟨σ₀, hγσ⟩ := hreach t₀ ht₀
  exact ⟨σ₀, by rw [hγσ, hgr_of y hy_ic hy_m t₀ ht₀ hQt₀, show (Q (y t₀)).1 = δ from hα0]⟩

/-- In the supercritical influx regime $k_2 e_T < k_0$ under nonnegative generic parameters,
there exist global `sphereField` trajectories `γ_pos` and `γ_neg` on `poincareSphere` tending to
`liftUpperHemisphere r.stationaryPt` as $t \to -\infty$ such that `γ_pos` stays in the open upper
hemisphere and converges to `equatorP1` with $s(t) \to +\infty$ and $c(t) \to e_T$, `γ_neg` stays
in $\{X \in S^2 \mid X_1 < 0,\; X_2 > 0,\; X_3 > 0\}$ and converges to `-equatorP3`, and every
non-stationary trajectory from `liftUpperHemisphere r.stationaryPt` is a unique shift of one. -/
theorem exists_saddle_unstable_branches_supercritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ γ_pos γ_neg : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, γ_pos t ∈ poincareSphere ∧ 0 < γ_pos t 2) ∧
      (∀ t : ℝ, HasDerivAt γ_pos (r.sphereField (γ_pos t)) t) ∧
      Tendsto γ_pos atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_pos atTop (𝓝 equatorP1) ∧
      Tendsto (fun t ↦ (centralProj (γ_pos t)).1) atTop atTop ∧
      Tendsto (fun t ↦ (centralProj (γ_pos t)).2) atTop (𝓝 r.eT) ∧
      (∀ t : ℝ, γ_neg t ∈ poincareSphere ∧ γ_neg t 0 < 0 ∧ 0 < γ_neg t 1 ∧ 0 < γ_neg t 2) ∧
      (∀ t : ℝ, HasDerivAt γ_neg (r.sphereField (γ_neg t)) t) ∧
      Tendsto γ_neg atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_neg atTop (𝓝 (-equatorP3)) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
        Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) →
        (∃ t : ℝ, γ t ≠ liftUpperHemisphere r.stationaryPt) →
        (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_pos (t + τ)) ∨ (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_neg (t + τ)) := by
  obtain ⟨_, _, _, _, hs_neg, hc_gt, hf0, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, _⟩ := isNonneg_iff.mp hr
  let P₀ := r.stationaryPt; have hc_pos : 0 < P₀.2 := heT_nn.trans_lt hc_gt
  obtain ⟨u, Q, rᵤ, ρᵤ, g, hu1, hu2_neg, hrᵤ, hρᵤ, hg0, hg_fd, hQw, hQ_gr, hex_bwd, hgr_of⟩ :=
    supercritical_unstable_manifold_data hr hgen hcap
  have hnu : 0 < ‖u‖ := lt_of_lt_of_le one_pos (by rw [Prod.norm_def, hu1]; simp)
  let κ : ℝ := min 1 (-u.2) / (2 * ‖u‖)
  have hκ : 0 < κ := div_pos (lt_min one_pos (neg_pos.mpr hu2_neg)) (mul_pos two_pos hnu)
  obtain ⟨δ_g, hδ_g, hg_small⟩ := Metric.mem_nhds_iff.mp (hg_fd.isLittleO.bound hκ)
  let ε₀ : ℝ := min (min (ρᵤ / ‖u‖) (δ_g / (2 * ‖u‖)))
    (min (-P₀.1 / 2) ((P₀.2 - r.eT) / (2 * (-u.2 + 1))))
  have h2u_pos : 0 < 2 * (-u.2 + 1) := by linarith
  have hε₀ : 0 < ε₀ := lt_min (lt_min (div_pos hρᵤ hnu) (div_pos hδ_g (mul_pos two_pos hnu)))
    (lt_min (half_pos (neg_pos.mpr hs_neg)) (div_pos (sub_pos.mpr hc_gt) h2u_pos))
  have hε₀_ρ : ε₀ * ‖u‖ ≤ ρᵤ := (le_div_iff₀ hnu).mp ((min_le_left _ _).trans (min_le_left _ _))
  have hg_bd : ∀ δ : ℝ, |δ| ≤ ε₀ → |(g (δ • u)).1| ≤ |δ| / 2 ∧
      |(g (δ • u)).2| ≤ (-u.2 / 2) * |δ| := fun δ hδ ↦ by
    have h1 : ε₀ ≤ δ_g / (2 * ‖u‖) := (min_le_left _ _).trans (min_le_right _ _)
    have hlt : ‖δ • u‖ < δ_g := by
      rw [norm_smul, Real.norm_eq_abs]; have h2 := mul_le_mul_of_nonneg_right (hδ.trans h1) hnu.le
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnu.ne'] at h2; linarith
    have hb : ‖g (δ • u)‖ ≤ κ * (|δ| * ‖u‖) := by
      have hsub := hg_small (by simpa [mem_ball_zero_iff] using hlt)
      simpa [hg0, norm_smul, Real.norm_eq_abs] using hsub
    have hb' : ‖g (δ • u)‖ ≤ min 1 (-u.2) / 2 * |δ| := hb.trans_eq (by
      dsimp [κ]; field_simp [hnu.ne'])
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hb'
    exact ⟨hb'.1.trans (by nlinarith [min_le_left 1 (-u.2), abs_nonneg δ]),
      hb'.2.trans (by nlinarith [min_le_right 1 (-u.2), abs_nonneg δ])⟩
  have hse_pt : P₀.1 < (P₀ + (ε₀ • u + g (ε₀ • u))).1 ∧
      r.eT < (P₀ + (ε₀ • u + g (ε₀ • u))).2 ∧ (P₀ + (ε₀ • u + g (ε₀ • u))).2 < P₀.2 := by
    obtain ⟨hb1, hb2⟩ := hg_bd ε₀ (by rw [abs_of_pos hε₀]); rw [abs_of_pos hε₀] at hb1 hb2
    have hε_ce : 2 * ((-u.2) * ε₀) + 2 * ε₀ ≤ P₀.2 - r.eT := by
      have := (le_div_iff₀ h2u_pos).mp ((min_le_right _ _).trans (min_le_right _ _) : ε₀ ≤ _)
      linarith [show ε₀ * (2 * (-u.2 + 1)) = 2 * ((-u.2) * ε₀) + 2 * ε₀ by ring]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu1,
      mul_one]
    exact ⟨by linarith [(abs_le.mp hb1).1], by nlinarith [(abs_le.mp hb2).1],
      by nlinarith [(abs_le.mp hb2).2, mul_pos (neg_pos.mpr hu2_neg) hε₀]⟩
  have hnw_pt : ∀ δ : ℝ, -ε₀ ≤ δ → δ < 0 →
      (P₀ + (δ • u + g (δ • u))).1 < P₀.1 ∧ P₀.2 < (P₀ + (δ • u + g (δ • u))).2 :=
    fun δ hlo hlt ↦ by
      obtain ⟨hb1, hb2⟩ := hg_bd δ (by rw [abs_of_neg hlt]; linarith)
      rw [abs_of_neg hlt] at hb1 hb2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu1,
        mul_one]
      exact ⟨by linarith [(abs_le.mp hb1).2], by nlinarith [(abs_le.mp hb2).1]⟩
  have branch_of : ∀ (δ : ℝ), |δ| ≤ ε₀ →
      ∃ (y : ℝ → ℝ × ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsIntegralCurveOn y (fun _ w ↦ r.field (P₀ + w)) (Iic 0) ∧ y 0 = δ • u + g (δ • u) ∧
        MapsTo y (Iic 0) (closedBall 0 rᵤ) ∧ Tendsto y atBot (𝓝 0) ∧
        (∀ σ : ℝ, γ σ ∈ poincareSphere ∧ 0 < γ σ 2) ∧
        γ 0 = liftUpperHemisphere (P₀ + y 0) ∧
        (∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) ∧
        Tendsto γ atBot (𝓝 (liftUpperHemisphere P₀)) ∧
        ∀ t₀ ≤ 0, ∃ σ₀ ≤ 0, γ σ₀ = liftUpperHemisphere (P₀ + y t₀) ∧
          ∀ σ ≤ σ₀, ∃ t ≤ t₀, γ σ = liftUpperHemisphere (P₀ + y t) := fun δ hδ ↦ by
    obtain ⟨y, hy_ic, hy0, hy_m, hy_t⟩ :=
      hex_bwd δ ((mul_le_mul_of_nonneg_right hδ hnu.le).trans hε₀_ρ)
    obtain ⟨γ, hγ0, hγ_d, _, _⟩ :=
      r.existsUnique_globalSolution_sphereField (liftUpperHemisphere (P₀ + y 0))
    obtain ⟨hγ_bot, hγ_reach⟩ := r.backward_sphere_of_unstable_curve hy_ic hy_t hγ0 hγ_d
    obtain ⟨hγ_sp, _⟩ := r.planar_bwd_of_sphere_tendsto_atBot hγ_d hγ_bot
    exact ⟨y, γ, hy_ic, hy0, hy_m, hy_t, hγ_sp, hγ0, hγ_d, hγ_bot, hγ_reach⟩
  obtain ⟨y_pos, γ_pos, hy_pos_ic, hy_pos0, hy_pos_m, hy_pos_t, hγ_pos_sp, hγ_pos0, hγ_pos_d,
    hγ_pos_bot, hγ_pos_reach⟩ := branch_of ε₀ (by rw [abs_of_pos hε₀])
  obtain ⟨x_pos, hx_pos, hs_pos_top, hc_pos_lim, hP1_pos_lift⟩ :=
    exists_globalForward_of_seTrap (x₀ := P₀ + y_pos 0) hr hgen hcap
      (hy_pos0 ▸ hse_pt.1.le) (hy_pos0 ▸ hse_pt.2.1) (hy_pos0 ▸ hse_pt.2.2)
  obtain ⟨Tf, _, _, hTf_top, hγ_pos_fwd⟩ := r.sphere_eq_lift_reparam_Ici hx_pos hγ_pos0
    fun σ _ ↦ (hγ_pos_d σ).hasDerivWithinAt
  have hγ_pos_top : Tendsto γ_pos atTop (𝓝 equatorP1) := (hP1_pos_lift.comp hTf_top).congr'
    (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ (hγ_pos_fwd σ hσ).symm)
  have hpos_hit : ∀ δ ∈ Ioc 0 ε₀,
      ∃ σ₀ : ℝ, γ_pos σ₀ = liftUpperHemisphere (P₀ + (δ • u + g (δ • u))) := fun δ hδ ↦
    unstable_hit_of_graph hQw hgr_of hy_pos_ic hy_pos_m hy_pos_t
      (fun t₀ ht₀ ↦ let ⟨s, _, hs, _⟩ := hγ_pos_reach t₀ ht₀; ⟨s, hs⟩)
      (by rw [abs_of_pos hδ.1]; exact (mul_le_mul_of_nonneg_right hδ.2 hnu.le).trans hε₀_ρ)
      (Or.inl ⟨hδ.1, by
        rw [hy_pos0, hQ_gr, Prod.smul_fst, hu1, smul_eq_mul, mul_one]; exact hδ.2⟩)
  obtain ⟨y_n0, γ_n0, hy_n0_ic, hy_n00, hy_n0_m, hy_n0_t, hγ_n0_sp, hγ_n00, hγ_n0_d,
    hγ_n0_bot, hγ_n0_reach⟩ := branch_of (-ε₀) (by rw [abs_neg, abs_of_pos hε₀])
  have hm_pos : 0 < min (-P₀.1) P₀.2 / 2 := half_pos (lt_min (neg_pos.mpr hs_neg) hc_pos)
  have hQ_lim0 : Tendsto (fun t ↦ Q (y_n0 t)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (Q.continuous.tendsto 0).comp hy_n0_t
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp <| (eventually_le_atBot 0).and <|
    (hy_n0_t.eventually (ball_mem_nhds 0 hm_pos)).and <|
    (hQ_lim0.eventually (closedBall_mem_nhds 0 hρᵤ)).and <|
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.tendsto 0).comp hQ_lim0).eventually
      (closedBall_mem_nhds 0 hε₀)
  have hT₁0 : T₁ ≤ 0 := (hT₁ T₁ le_rfl).1; set α₁ := (Q (y_n0 T₁)).1
  have hα₁_abs : |α₁| ≤ ε₀ := by
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using (hT₁ T₁ le_rfl).2.2.2
  have hQt₁ : ‖Q (y_n0 T₁)‖ ≤ ρᵤ := by simpa [mem_closedBall_zero_iff] using (hT₁ T₁ le_rfl).2.2.1
  have hα₁_neg : α₁ < 0 := by
    by_contra hge; push Not at hge
    have hαc : ContinuousOn (fun t ↦ (Q (y_n0 t)).1) (Icc T₁ 0) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp Q.continuous).comp_continuousOn
        fun t ht ↦ (hy_n0_ic t ht).continuousWithinAt).mono Icc_subset_Iic_self
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' hT₁0 hαc
      ⟨by rw [hy_n00, hQ_gr, Prod.smul_fst, hu1, smul_eq_mul, mul_one]; linarith, hge⟩
    dsimp only at ht₀_eq
    have hy0_t₀ : y_n0 t₀ = 0 := by
      simpa [ht₀_eq, hg0] using hgr_of y_n0 hy_n0_ic hy_n0_m t₀ ht₀.2
        (by rw [hQw (y_n0 t₀), ht₀_eq, zero_smul, norm_zero]; exact hρᵤ.le)
    obtain ⟨σ₀, _, hγ1, _⟩ := hγ_n0_reach t₀ ht₀.2; rw [hy0_t₀, add_zero] at hγ1
    have hp0 := congrArg centralProj
      (hγ_n00.symm.trans (r.sphereField_eq_lift_of_hit hf0 hγ_n0_d hγ1 0))
    rw [centralProj_liftUpperHemisphere, centralProj_liftUpperHemisphere, hy_n00] at hp0
    linarith [congrArg Prod.fst hp0, (hnw_pt (-ε₀) le_rfl (neg_lt_zero.mpr hε₀)).1]
  obtain ⟨σ₁, _, hγ1_eq, hγ1_past⟩ := hγ_n0_reach T₁ hT₁0
  let γ_neg : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ_n0 (σ + σ₁)
  have hγ_neg_d : ∀ σ : ℝ, HasDerivAt γ_neg (r.sphereField (γ_neg σ)) σ := fun σ ↦
    ((hγ_n0_d (σ + σ₁)).scomp σ ((hasDerivAt_id' σ).add_const σ₁)).congr_deriv (one_smul _ _)
  have hγ_neg_bot : Tendsto γ_neg atBot (𝓝 (liftUpperHemisphere P₀)) :=
    hγ_n0_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  have hnw_init : (centralProj (γ_neg 0)).1 < P₀.1 ∧ P₀.2 < (centralProj (γ_neg 0)).2 := by
    dsimp [γ_neg]; rw [zero_add, hγ1_eq, centralProj_liftUpperHemisphere,
      hgr_of y_n0 hy_n0_ic hy_n0_m T₁ hT₁0 hQt₁]
    exact hnw_pt α₁ (by rw [abs_of_neg hα₁_neg] at hα₁_abs; linarith) hα₁_neg
  obtain ⟨hγ_neg_sign_fwd, hγ_neg_top⟩ := tendsto_neg_equatorP3_of_nwTrap hr hgen hcap hγ_neg_d
    (fun s ↦ (hγ_n0_sp (s + σ₁)).1) (fun s ↦ (hγ_n0_sp (s + σ₁)).2) hnw_init.1 hnw_init.2
  have hγ_neg_oct : ∀ σ : ℝ, γ_neg σ ∈ poincareSphere ∧
      γ_neg σ 0 < 0 ∧ 0 < γ_neg σ 1 ∧ 0 < γ_neg σ 2 := fun σ ↦ by
    obtain ⟨hS_σ, h2_σ⟩ := hγ_n0_sp (σ + σ₁)
    rcases le_or_gt 0 σ with hσ | hσ
    · exact ⟨hS_σ, (hγ_neg_sign_fwd σ hσ).1, (hγ_neg_sign_fwd σ hσ).2, h2_σ⟩
    · obtain ⟨t, ht_le, hγ_eq⟩ := hγ1_past (σ + σ₁) (by linarith)
      have hnb : ‖y_n0 t‖ < min (-P₀.1) P₀.2 / 2 := by
        simpa [mem_ball_zero_iff] using (hT₁ t ht_le).2.1
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hnb
      have hs_lt : (P₀ + y_n0 t).1 < 0 := by
        rw [Prod.fst_add]; linarith [(abs_lt.mp hnb.1).2, min_le_left (-P₀.1) P₀.2]
      have hc_gt0 : 0 < (P₀ + y_n0 t).2 := by
        rw [Prod.snd_add]; linarith [(abs_lt.mp hnb.2).1, min_le_right (-P₀.1) P₀.2]
      exact ⟨hS_σ, by dsimp [γ_neg]; rw [hγ_eq, liftUpperHemisphere_zero]; exact
          div_neg_of_neg_of_pos hs_lt (Real.sqrt_pos.mpr (by positivity)),
        by dsimp [γ_neg]; rw [hγ_eq, liftUpperHemisphere_one]; exact
          div_pos hc_gt0 (Real.sqrt_pos.mpr (by positivity)), h2_σ⟩
  have hneg_hit : ∀ δ ∈ Ico (-ε₀) 0,
      ∃ σ₀ : ℝ, γ_neg σ₀ = liftUpperHemisphere (P₀ + (δ • u + g (δ • u))) := fun δ hδ ↦ by
    obtain ⟨σ₀, hγ0⟩ := unstable_hit_of_graph hQw hgr_of hy_n0_ic hy_n0_m hy_n0_t
      (fun t₀ ht₀ ↦ let ⟨s, _, hs, _⟩ := hγ_n0_reach t₀ ht₀; ⟨s, hs⟩)
      (by rw [abs_of_neg hδ.2]
          exact (mul_le_mul_of_nonneg_right (neg_le.mp hδ.1) hnu.le).trans hε₀_ρ)
      (Or.inr ⟨by rw [hy_n00, hQ_gr, Prod.smul_fst, hu1, smul_eq_mul, mul_one]; exact hδ.1, hδ.2⟩)
    exact ⟨σ₀ - σ₁, by dsimp [γ_neg]; rwa [sub_add_cancel]⟩
  refine ⟨γ_pos, γ_neg, hγ_pos_sp, hγ_pos_d, hγ_pos_bot, hγ_pos_top,
    (hs_pos_top.comp hTf_top).congr'
      ((eventually_ge_atTop 0).mono fun σ hσ ↦ by simp [hγ_pos_fwd σ hσ]),
    (hc_pos_lim.comp hTf_top).congr'
      ((eventually_ge_atTop 0).mono fun σ hσ ↦ by simp [hγ_pos_fwd σ hσ]),
    hγ_neg_oct, hγ_neg_d, hγ_neg_bot, hγ_neg_top, fun γ hγ htend hnonstat ↦ ?_⟩
  obtain ⟨_, S, y, hy_ic, hy_bot, hγS⟩ := r.planar_bwd_of_sphere_tendsto_atBot hγ htend
  have hz_bot : Tendsto (fun t ↦ y t - P₀) atBot (𝓝 0) := by simpa [P₀] using hy_bot.sub_const P₀
  have hQz_bot : Tendsto (fun t ↦ Q (y t - P₀)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (Q.continuous.tendsto 0).comp hz_bot
  obtain ⟨T_in, hT_in⟩ := eventually_atBot.mp <| (eventually_le_atBot 0).and <|
    (hz_bot.eventually (closedBall_mem_nhds 0 hrᵤ)).and <|
    (hQz_bot.eventually (closedBall_mem_nhds 0 hρᵤ)).and <|
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.tendsto 0).comp hQz_bot).eventually
      (closedBall_mem_nhds 0 hε₀)
  have hT_in0 : T_in ≤ 0 := (hT_in T_in le_rfl).1; let z_sh : ℝ → ℝ × ℝ := fun s ↦ y (s + T_in) - P₀
  have hz_ic : IsIntegralCurveOn z_sh (fun _ w ↦ r.field (P₀ + w)) (Iic 0) := fun s hs ↦
    ((isIntegralCurveOn_Iic_shift hy_ic hT_in0 s hs).sub_const P₀).congr_deriv
      (congrArg r.field (by dsimp [z_sh]; abel))
  have hz_m : MapsTo z_sh (Iic 0) (closedBall 0 rᵤ) := fun s hs ↦ by
    simpa [z_sh] using (hT_in (s + T_in) (by linarith [mem_Iic.mp hs])).2.1
  set δ := (Q (y T_in - P₀)).1
  have hδ_abs : |δ| ≤ ε₀ := by
    simpa [δ, mem_closedBall_zero_iff, Real.norm_eq_abs] using (hT_in T_in le_rfl).2.2.2
  have hz0_eq : y T_in - P₀ = δ • u + g (δ • u) := by
    simpa [z_sh, zero_add, δ] using hgr_of z_sh hz_ic hz_m 0 le_rfl
      (by simpa [z_sh, mem_closedBall_zero_iff] using (hT_in T_in le_rfl).2.2.1)
  have hy_T_eq : y T_in = P₀ + (δ • u + g (δ • u)) := by rw [← hz0_eq, add_sub_cancel]
  rcases lt_trichotomy δ 0 with hlt | h0 | hgt
  · right; obtain ⟨σ₀, hγ_hit⟩ := hneg_hit δ ⟨by linarith [neg_abs_le δ], hlt⟩
    have hhit : γ (S T_in) = γ_neg σ₀ := by rw [hγS T_in hT_in0, hy_T_eq, hγ_hit]
    exact ⟨σ₀ - S T_in, fun t ↦ r.sphereField_eq_shift hγ hγ_neg_d hhit t, fun τ' hτ' ↦
      shift_unique_of_tendsto_equator (hγ_neg_oct 0).2.2.2 (by simp) hγ_neg_top
        fun t ↦ (hτ' t).symm.trans (r.sphereField_eq_shift hγ hγ_neg_d hhit t)⟩
  · exfalso; obtain ⟨σ_ne, hσ_ne⟩ := hnonstat
    rw [h0, zero_smul, hg0, add_zero, add_zero] at hy_T_eq
    exact hσ_ne (r.sphereField_eq_lift_of_hit hf0 hγ (by rw [hγS T_in hT_in0, hy_T_eq]) σ_ne)
  · left; obtain ⟨σ₀, hγ_hit⟩ := hpos_hit δ ⟨hgt, (le_abs_self δ).trans hδ_abs⟩
    have hhit : γ (S T_in) = γ_pos σ₀ := by rw [hγS T_in hT_in0, hy_T_eq, hγ_hit]
    exact ⟨σ₀ - S T_in, fun t ↦ r.sphereField_eq_shift hγ hγ_pos_d hhit t, fun τ' hτ' ↦
      shift_unique_of_tendsto_equator (hγ_pos_sp 0).2 equatorP1_two hγ_pos_top
        fun t ↦ (hτ' t).symm.trans (r.sphereField_eq_shift hγ hγ_pos_d hhit t)⟩

private lemma unique_pos_of_tendsto_equatorP1 {r : ReactionRates}
    {γ_pos γ_neg γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hntop : Tendsto γ_neg atTop (𝓝 (-equatorP3)))
    (hclass : (∃ t : ℝ, γ t ≠ liftUpperHemisphere r.stationaryPt) →
      (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_pos (t + τ)) ∨ (∃! τ : ℝ, ∀ t : ℝ, γ t = γ_neg (t + τ)))
    (hγ_top : Tendsto γ atTop (𝓝 equatorP1)) : ∃! τ : ℝ, ∀ t : ℝ, γ t = γ_pos (t + τ) := by
  have hnonstat : ∃ t : ℝ, γ t ≠ liftUpperHemisphere r.stationaryPt := by
    by_contra hconst; push Not at hconst
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hγ_top
    linarith [congrArg (fun X : EuclideanSpace ℝ (Fin 3) ↦ X 2) heq,
      liftUpperHemisphere_two_pos r.stationaryPt, equatorP1_two]
  rcases hclass hnonstat with hpos | ⟨τ, hτ, _⟩
  · exact hpos
  · exfalso
    have heq := tendsto_nhds_unique
      ((hntop.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr fun t ↦ (hτ t).symm) hγ_top
    have h1 := congrArg (fun X : EuclideanSpace ℝ (Fin 3) ↦ X 1) heq
    simp only [PiLp.neg_apply, equatorP3_one, neg_neg, equatorP1_one] at h1
    linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

/-- In the supercritical influx regime $k_2 e_T < k_0$ under nonnegative generic parameters,
there exists a global `sphereField` trajectory `γ₀` on `poincareSphere` in the open upper
hemisphere connecting `liftUpperHemisphere r.stationaryPt` as $t \to -\infty$ to `equatorP1` as
$t \to +\infty$ with $s(t) \to +\infty$ and $c(t) \to e_T$, unique up to time translation. -/
theorem existsUnique_trajectory_stationaryPt_to_equatorP1 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ γ₀ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, γ₀ t ∈ poincareSphere ∧ 0 < γ₀ t 2) ∧
      (∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t) ∧
      Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ₀ atTop (𝓝 equatorP1) ∧
      Tendsto (fun t ↦ (centralProj (γ₀ t)).1) atTop atTop ∧
      Tendsto (fun t ↦ (centralProj (γ₀ t)).2) atTop (𝓝 r.eT) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
        Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) →
        Tendsto γ atTop (𝓝 equatorP1) → ∃! τ : ℝ, ∀ t : ℝ, γ t = γ₀ (t + τ) := by
  obtain ⟨γ_pos, _, hsp, hd, hbot, htop, hs, hc, _, _, _, hntop, hclass⟩ :=
    r.exists_saddle_unstable_branches_supercritical hr hgen hcap
  exact ⟨γ_pos, hsp, hd, hbot, htop, hs, hc, fun γ hγ hγ_bot hγ_top ↦
    unique_pos_of_tendsto_equatorP1 hntop (hclass γ hγ hγ_bot) hγ_top⟩

/-- Global phase portrait on `poincareSphere` in the supercritical regime $k_2 e_T < k_0$ under
nonnegative generic parameters: every trajectory starting in the nonnegative open upper octant
converges to `equatorP1` with $c(t) \to e_T$, and the two unstable branches of
`liftUpperHemisphere r.stationaryPt` connect to `equatorP1` (uniquely) and to `-equatorP3`. -/
theorem supercritical_poincare_portrait {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
      γ 0 ∈ poincareSphere → 0 ≤ γ 0 0 → 0 ≤ γ 0 1 → 0 < γ 0 2 →
      Tendsto γ atTop (𝓝 equatorP1) ∧ Tendsto (fun t ↦ (centralProj (γ t)).2) atTop (𝓝 r.eT)) ∧
    ∃ γ_pos γ_neg : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, γ_pos t ∈ poincareSphere ∧ 0 < γ_pos t 2) ∧
      (∀ t : ℝ, HasDerivAt γ_pos (r.sphereField (γ_pos t)) t) ∧
      Tendsto γ_pos atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_pos atTop (𝓝 equatorP1) ∧
      Tendsto (fun t ↦ (centralProj (γ_pos t)).1) atTop atTop ∧
      Tendsto (fun t ↦ (centralProj (γ_pos t)).2) atTop (𝓝 r.eT) ∧
      (∀ t : ℝ, γ_neg t ∈ poincareSphere ∧ γ_neg t 0 < 0 ∧ 0 < γ_neg t 1 ∧ 0 < γ_neg t 2) ∧
      (∀ t : ℝ, HasDerivAt γ_neg (r.sphereField (γ_neg t)) t) ∧
      Tendsto γ_neg atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ_neg atTop (𝓝 (-equatorP3)) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
        Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) →
        Tendsto γ atTop (𝓝 equatorP1) → ∃! τ : ℝ, ∀ t : ℝ, γ t = γ_pos (t + τ) := by
  refine ⟨fun γ hγ hS h0 h1 h2 ↦
    r.tendsto_sphereField_equatorP1_of_supercritical hr hgen hcap hγ hS h0 h1 h2, ?_⟩
  obtain ⟨γ_pos, γ_neg, hsp, hd, hbot, htop, hs, hc, hoct, hnd, hnbot, hntop, hclass⟩ :=
    r.exists_saddle_unstable_branches_supercritical hr hgen hcap
  exact ⟨γ_pos, γ_neg, hsp, hd, hbot, htop, hs, hc, hoct, hnd, hnbot, hntop,
    fun γ hγ hγ_bot hγ_top ↦ unique_pos_of_tendsto_equatorP1 hntop (hclass γ hγ hγ_bot) hγ_top⟩

end ReactionRates

end Papers.arxiv_2101_05532
