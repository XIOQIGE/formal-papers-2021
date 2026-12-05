module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: F.
   Bakharev, A. Enin, Yu. Petrova, N. Rastegaev, "Impact of dissipation ratio on vanishing viscosity
   solutions of the Riemann problem for chemical flooding model", arXiv:2111.15001,
   https://arxiv.org/abs/2111.15001, DOI: https://doi.org/10.1142/S0219891623500121. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2111_15001.ConnectingOrbits
public import Papers.arxiv_2111_15001.TrajectoryProperties
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
/-! # Hyperbolic Saddle Charts and Half-Trajectories (`\label{prop_half_trajectories}` A, B)
Formalizes Proposition 2 A and B (`04-Dyn-system.tex` §4.3, `06-Appendix.tex` lines 71--73,
`arXiv:2111.15001v1`): Lyapunov--Perron saddle charts at `u⁻₂(v)` and `u⁺₁(v)`, global separatrices
`sUnstable` and `sStable`, `hasSaddleConnection_iff_sStable_eq_sUnstable`, and borderline `Type 0-I`
sharpness at `v = 1 / (1 + d₁)` (`prop2_A_counterexample_type0_I`; see
`README.md#formalization-notes`). -/
open Filter Metric Set Topology
open scoped ContDiff NNReal
noncomputable section
namespace Papers.arxiv_2111_15001
section SpectralProjections
private def sProj (μ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - μ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
private abbrev cProj (μ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.id ℝ (ℝ × ℝ) - sProj μ
private lemma sProj_apply (μ : ℝ) (z : ℝ × ℝ) : sProj μ z = (z.1 - μ * z.2, 0) := rfl
private lemma cProj_apply (μ : ℝ) (z : ℝ × ℝ) : cProj μ z = (μ * z.2, z.2) :=
  Prod.ext (by simp [cProj, sProj]) (by simp [cProj, sProj])
private lemma sProj_idempotent (μ : ℝ) : IsIdempotentElem (sProj μ) :=
  ContinuousLinearMap.ext fun z ↦ Prod.ext (by simp [sProj_apply]) rfl
private lemma cProj_idempotent (μ : ℝ) : IsIdempotentElem (cProj μ) :=
  ContinuousLinearMap.ext fun z ↦ by change cProj μ (cProj μ z) = _; rw [cProj_apply, cProj_apply]
private lemma sProj_cProj (μ : ℝ) (z : ℝ × ℝ) : sProj μ (cProj μ z) = 0 := by
  rw [cProj_apply, sProj_apply]; ext <;> simp
private lemma cProj_eq_zero_iff (μ : ℝ) (w : ℝ × ℝ) : cProj μ w = 0 ↔ w.2 = 0 := by
  rw [cProj_apply, Prod.ext_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩
private def saddleMu (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) : ℝ :=
  let d₁ := adsorptionChordSlope a cMinus cPlus
  (partialC f s₀ c₀ / A (s₀, c₀)) /
    (κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀) -
      (partialS f s₀ c₀ - v) / A (s₀, c₀))
private lemma critLin_sProj (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ μ : ℝ) (z : ℝ × ℝ) :
    critLin sys f a A cMinus cPlus κ v s₀ c₀ (sProj μ z) =
      ((partialS f s₀ c₀ - v) / A (s₀, c₀)) • sProj μ z :=
  Prod.ext (by simp [critLin_apply, sProj_apply, smul_eq_mul]; ring)
    (by simp [critLin_apply, sProj_apply])
private lemma critLin_cProj (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) (hne : (partialS f s₀ c₀ - v) / A (s₀, c₀) ≠
      κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus - derivWithin a (Icc 0 1) c₀)) (z : ℝ × ℝ) :
    critLin sys f a A cMinus cPlus κ v s₀ c₀
        (cProj (saddleMu sys f a A cMinus cPlus κ v s₀ c₀) z) =
      (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus - derivWithin a (Icc 0 1) c₀)) •
        cProj (saddleMu sys f a A cMinus cPlus κ v s₀ c₀) z := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set b := partialC f s₀ c₀ / A (s₀, c₀)
  set eigS := (partialS f s₀ c₀ - v) / A (s₀, c₀)
  set eigC := κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀)
  let μ := saddleMu sys f a A cMinus cPlus κ v s₀ c₀
  rw [cProj_apply]; refine Prod.ext ?_ (by simp [critLin_apply, eigC, d₁, smul_eq_mul])
  simp only [critLin_apply, Prod.smul_fst, smul_eq_mul]
  have h1 : ((partialS f s₀ c₀ - v) * (μ * z.2) + partialC f s₀ c₀ * z.2) / A (s₀, c₀) =
      (eigS * μ + b) * z.2 := by dsimp only [eigS, b]; ring
  have h2 : eigS * μ + b = eigC * μ := by
    have hb := mul_div_cancel₀ b (sub_ne_zero.mpr hne.symm)
    change eigS * (b / (eigC - eigS)) + b = eigC * (b / (eigC - eigS)); linarith
  rw [h1, h2, mul_assoc]
private lemma critLin_commute_sProj (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) (hne : (partialS f s₀ c₀ - v) / A (s₀, c₀) ≠
      κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus - derivWithin a (Icc 0 1) c₀)) :
    Commute (critLin sys f a A cMinus cPlus κ v s₀ c₀)
      (sProj (saddleMu sys f a A cMinus cPlus κ v s₀ c₀)) := by
  let μ := saddleMu sys f a A cMinus cPlus κ v s₀ c₀; refine ContinuousLinearMap.ext fun z ↦ ?_
  change critLin sys f a A cMinus cPlus κ v s₀ c₀ (sProj μ z) =
    sProj μ (critLin sys f a A cMinus cPlus κ v s₀ c₀ z)
  have hz : z = sProj μ z + cProj μ z := by simp [cProj]
  conv_rhs => rw [hz, map_add, critLin_sProj, critLin_cProj sys f a A cMinus cPlus κ v s₀ c₀ hne,
    map_add, map_smul, map_smul]
  have hsP : sProj μ (sProj μ z) = sProj μ z := Prod.ext (by simp [sProj_apply]) rfl
  rw [hsP, sProj_cProj, smul_zero, add_zero, critLin_sProj]
private lemma critLin_commute_cProj (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) (hne : (partialS f s₀ c₀ - v) / A (s₀, c₀) ≠
      κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus - derivWithin a (Icc 0 1) c₀)) :
    Commute (critLin sys f a A cMinus cPlus κ v s₀ c₀)
      (cProj (saddleMu sys f a A cMinus cPlus κ v s₀ c₀)) :=
  (Commute.one_right _).sub_right (critLin_commute_sProj sys f a A cMinus cPlus κ v s₀ c₀ hne)
private lemma exp_eigen_bound {L P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ≥0} {t r ν : ℝ} {z : ℝ × ℝ}
    (heig : L (P z) = r • P z) (hK : ‖P‖ ≤ (K : ℝ)) (hν : t * r ≤ ν) :
    ‖NormedSpace.exp (t • L) (P z)‖ ≤ K * Real.exp ν * ‖z‖ := by
  have h : (t • L) (P z) = (t * r) • P z := by rw [smul_apply, heig, smul_smul]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • L) h, norm_smul,
    ← congrFun Real.exp_eq_exp_ℝ (t * r), Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (t * r) * ‖P z‖ ≤ Real.exp ν * ((K : ℝ) * ‖z‖) :=
        mul_le_mul (Real.exp_le_exp.mpr hν) ((P.le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
    _ = (K : ℝ) * Real.exp ν * ‖z‖ := by ring
private lemma smul_mem_cProj_range_ball {μ ρ σ : ℝ} (hρ : 0 < ρ)
    (hσ : |σ| ≤ ρ / (‖(μ, (1 : ℝ))‖ + 1)) :
    σ • (μ, (1 : ℝ)) ∈ Set.range (cProj μ) ∩ closedBall 0 ρ := by
  have hden : 0 < ‖(μ, (1 : ℝ))‖ + 1 := by positivity
  refine ⟨⟨(0, σ), by rw [cProj_apply]; exact Prod.ext (by simp [mul_comm]) (by simp)⟩, ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hσ (by linarith) (norm_nonneg _) (div_nonneg hρ.le hden.le)).trans_eq
    (div_mul_cancel₀ ρ hden.ne')
private lemma cProj_graph_eq {μ ρ : ℝ} {g : ℝ × ℝ → ℝ × ℝ} (hg : ∀ z, cProj μ (g z) = 0)
    {q x₀ : ℝ × ℝ} (hmem : q - x₀ ∈ (fun w ↦ w + g w) '' (Set.range (cProj μ) ∩ closedBall 0 ρ)) :
    q - x₀ = cProj μ (0, q.2 - x₀.2) + g (cProj μ (0, q.2 - x₀.2)) := by
  obtain ⟨w, ⟨⟨u, rfl⟩, _⟩, hw⟩ := hmem
  have hRu : cProj μ (q - x₀) = cProj μ u := by
    rw [← hw, map_add, hg, add_zero]; exact ContinuousLinearMap.ext_iff.mp (cProj_idempotent μ) u
  have hR0 : cProj μ (q - x₀) = cProj μ (0, q.2 - x₀.2) := by rw [cProj_apply, cProj_apply]; rfl
  rw [← hw, ← hRu, hR0]
end SpectralProjections
section ChartsAndSeparatrices
variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
private lemma isIntegralCurveOn_traj_sub (cMinus cPlus κ v : ℝ) (x₀ p : ℝ × ℝ) (s : Set ℝ) :
    IsIntegralCurveOn (fun t ↦ traj sys hf ha hA cMinus cPlus κ v p t - x₀)
      (fun _ w ↦ extVectorField sys f a A hA cMinus cPlus κ v (x₀ + w)) s := fun t _ ↦
  (((hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p t).sub_const x₀).congr_deriv
    (by dsimp only; rw [add_sub_cancel])).hasDerivWithinAt
include hf ha in
private lemma exists_lip_on_union_Icc (cMinus cPlus κ v a₀ b₀ : ℝ) (hab : a₀ ≤ b₀)
    {γ φ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc a₀ b₀)) (hφ : ContinuousOn φ (Icc a₀ b₀)) :
    ∃ R > 0, ∃ K : ℝ≥0,
      LipschitzOnWith K (extVectorField sys f a A hA cMinus cPlus κ v) (closedBall 0 R) ∧
      (∀ s ∈ Icc a₀ b₀, γ s ∈ closedBall 0 R) ∧ (∀ s ∈ Icc a₀ b₀, φ s ∈ closedBall 0 R) := by
  let V := extVectorField sys f a A hA cMinus cPlus κ v
  have hV_cd : ContDiff ℝ 1 V := contDiff_extVectorField sys hf ha hA cMinus cPlus κ v
  obtain ⟨pmax, _, hpmax⟩ := ((isCompact_Icc.image_of_continuousOn hγ).union
    (isCompact_Icc.image_of_continuousOn hφ)).exists_isMaxOn
    ⟨γ a₀, Or.inl (mem_image_of_mem _ (left_mem_Icc.mpr hab))⟩ continuous_norm.continuousOn
  set R := ‖pmax‖ + 1; have hR : 0 < R := by positivity
  obtain ⟨qmax, _, hqmax⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMaxOn
    ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hR.le)⟩
    (hV_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  exact ⟨R, hR, ‖fderiv ℝ V qmax‖₊, (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hV_cd.differentiable one_ne_zero x) fun _ hx ↦ hqmax hx,
    fun s hs ↦ mem_closedBall_zero_iff.mpr ((hpmax (Or.inl (mem_image_of_mem _ hs))).trans
      (le_add_of_nonneg_right zero_le_one)),
    fun s hs ↦ mem_closedBall_zero_iff.mpr ((hpmax (Or.inr (mem_image_of_mem _ hs))).trans
      (le_add_of_nonneg_right zero_le_one))⟩
private lemma eq_traj_of_isIntegralCurveOn_Iic (cMinus cPlus κ v : ℝ) (x₀ : ℝ × ℝ)
    {y : ℝ → ℝ × ℝ} (hy : IsIntegralCurveOn y
      (fun _ w ↦ extVectorField sys f a A hA cMinus cPlus κ v (x₀ + w)) (Iic 0))
    {t : ℝ} (ht : t ≤ 0) :
    x₀ + y t = traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt; · simp
  have hφ_d := hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0)
  have hγ_c : ContinuousOn (fun s ↦ x₀ + y s) (Icc t 0) :=
    continuousOn_const.add (hy.continuousOn.mono fun _ h ↦ h.2)
  have hφ_c : ContinuousOn (traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0)) (Icc t 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hφ_d s).continuousAt).continuousOn
  obtain ⟨R, _, _, hlip, hγR, hφR⟩ :=
    exists_lip_on_union_Icc sys hf ha hA cMinus cPlus κ v t 0 hlt.le hγ_c hφ_c
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ closedBall 0 R) (fun _ _ ↦ hlip) hγ_c
    (fun s hs ↦ (((hasDerivWithinAt_const s (Iic 0) x₀).add (hy s hs.2)).congr_deriv
      (zero_add _)).mono (Iic_subset_Iic.mpr hs.2))
    (fun s hs ↦ hγR s (Ioc_subset_Icc_self hs)) hφ_c (fun s _ ↦ (hφ_d s).hasDerivWithinAt)
    (fun s hs ↦ hφR s (Ioc_subset_Icc_self hs)) (by simp) (left_mem_Icc.mpr hlt.le)
private lemma eq_traj_of_isIntegralCurveOn_Ici (cMinus cPlus κ v : ℝ) (x₀ : ℝ × ℝ)
    {y : ℝ → ℝ × ℝ} (hy : IsIntegralCurveOn y
      (fun _ w ↦ extVectorField sys f a A hA cMinus cPlus κ v (x₀ + w)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    x₀ + y t = traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0) t := by
  rcases eq_or_lt_of_le ht with h0 | hgt; · subst h0; simp
  have hφ_d := hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0)
  have hγ_c : ContinuousOn (fun s ↦ x₀ + y s) (Icc 0 t) :=
    continuousOn_const.add (hy.continuousOn.mono fun _ h ↦ h.1)
  have hφ_c : ContinuousOn (traj sys hf ha hA cMinus cPlus κ v (x₀ + y 0)) (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hφ_d s).continuousAt).continuousOn
  obtain ⟨R, _, _, hlip, hγR, hφR⟩ :=
    exists_lip_on_union_Icc sys hf ha hA cMinus cPlus κ v 0 t hgt.le hγ_c hφ_c
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ closedBall 0 R) (fun _ _ ↦ hlip) hγ_c
    (fun s hs ↦ (((hasDerivWithinAt_const s (Ici 0) x₀).add (hy s hs.1)).congr_deriv
      (zero_add _)).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ hγR s (Ico_subset_Icc_self hs)) hφ_c (fun s _ ↦ (hφ_d s).hasDerivWithinAt)
    (fun s hs ↦ hφR s (Ico_subset_Icc_self hs)) (by simp) (right_mem_Icc.mpr hgt.le)
private lemma traj_cTimeScaled_eq_orbitS {cPlus cMinus κ v c : ℝ} {p : ℝ × ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hp : p.2 ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    traj sys hf ha hA cMinus cPlus κ v p (cTimeScaled sys a ha cMinus cPlus κ v p.2 c) =
      (orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 c, c) :=
  Prod.ext (by rw [orbitS_def, Prod.mk.eta])
    (by simpa only [Prod.mk.eta] using traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv p.1 hp hc)
private lemma eventually_traj_in_chart {l : Filter ℝ} {cMinus cPlus κ v r ρ μ : ℝ} {x₀ p : ℝ × ℝ}
    (hr : 0 < r) (hρ : 0 < ρ)
    (hlim : Tendsto (traj sys hf ha hA cMinus cPlus κ v p) l (𝓝 x₀)) :
    ∀ᶠ ξ in l, traj sys hf ha hA cMinus cPlus κ v p ξ - x₀ ∈ closedBall 0 r ∧
      ‖cProj μ (traj sys hf ha hA cMinus cPlus κ v p ξ - x₀)‖ ≤ ρ := by
  have hsub : Tendsto (fun ξ ↦ traj sys hf ha hA cMinus cPlus κ v p ξ - x₀) l (𝓝 0) := by
    simpa using hlim.sub_const x₀
  have hR : Tendsto (fun ξ ↦ cProj μ (traj sys hf ha hA cMinus cPlus κ v p ξ - x₀)) l (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using ((cProj μ).continuous.tendsto 0).comp hsub
  exact (hsub.eventually (closedBall_mem_nhds 0 hr)).and
    ((hR.eventually (closedBall_mem_nhds 0 hρ)).mono fun _ ↦ mem_closedBall_zero_iff.mp)
private lemma tendsto_traj_shift_atBot {cMinus cPlus κ v τ : ℝ} {p x₀ : ℝ × ℝ}
    (hlim : Tendsto (traj sys hf ha hA cMinus cPlus κ v p) atBot (𝓝 x₀)) :
    Tendsto (traj sys hf ha hA cMinus cPlus κ v (traj sys hf ha hA cMinus cPlus κ v p τ))
      atBot (𝓝 x₀) :=
  (hlim.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := τ)))).congr fun ξ ↦ by
    dsimp only [Function.comp_apply, id_eq]; rw [add_comm ξ τ, traj_add]
private lemma tendsto_traj_shift_atTop {cMinus cPlus κ v τ : ℝ} {p x₀ : ℝ × ℝ}
    (hlim : Tendsto (traj sys hf ha hA cMinus cPlus κ v p) atTop (𝓝 x₀)) :
    Tendsto (traj sys hf ha hA cMinus cPlus κ v (traj sys hf ha hA cMinus cPlus κ v p τ))
      atTop (𝓝 x₀) :=
  (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := τ)))).congr fun ξ ↦ by
    dsimp only [Function.comp_apply, id_eq]; rw [add_comm ξ τ, traj_add]
private lemma tendsto_cTimeScaled_ends {cPlus cMinus κ v c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    Tendsto (fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x) (𝓝[>] cPlus) atTop ∧
      Tendsto (fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x) (𝓝[<] cMinus) atBot := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 (hc₀.1.trans hc₀.2) hcM1).1
  have hpos := inv_pos.mpr (mul_pos (inv_pos.mpr hκ) (cFactor_pos sys hd1 hv))
  have hanti := (cFlow_strictAnti ha hcP0 hcM1 hc₀).antitone
  refine ⟨(Filter.tendsto_atTop.mpr fun B ↦ ?_).const_mul_atTop hpos |>.congr
      fun x ↦ (cTimeScaled_def sys a ha cMinus cPlus κ v c₀ x).symm,
    (Filter.tendsto_atBot.mpr fun B ↦ ?_).const_mul_atBot hpos |>.congr
      fun x ↦ (cTimeScaled_def sys a ha cMinus cPlus κ v c₀ x).symm⟩
  · have hyB := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ B
    filter_upwards [Ioo_mem_nhdsGT hyB.1] with x hx; exact le_of_not_gt fun hlt ↦ hx.2.not_ge
      ((cTime_spec ha hcP0 hcM1 hc₀ ⟨hx.1, hx.2.trans hyB.2⟩).1 ▸ hanti hlt.le)
  · have hyB := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ B
    filter_upwards [Ioo_mem_nhdsLT hyB.2] with x hx; exact le_of_not_gt fun hgt ↦ hx.1.not_ge
      ((cTime_spec ha hcP0 hcM1 hc₀ ⟨hyB.1.trans hx.1, hx.2⟩).1 ▸ hanti hgt.le)
private lemma exists_and_unique_at_cMinus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    let d₁ := adsorptionChordSlope a cMinus cPlus; let s₀ := sUpper f d₁ cMinus v
    (∃ θ : ℝ, Tendsto (traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2))
      atBot (𝓝 (s₀, cMinus))) ∧
    (∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ Ioo cPlus cMinus → p₂.2 ∈ Ioo cPlus cMinus →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₁) atBot (𝓝 (s₀, cMinus)) →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₂) atBot (𝓝 (s₀, cMinus)) →
      ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v p₁.1 p₁.2 c =
        orbitS sys hf ha hA cMinus cPlus κ v p₂.1 p₂.2 c) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  set s₀ := sUpper f d₁ cMinus v; have hsU := sUpper_spec hf hd1 hcM_01 hv1 hv_lt.le
  obtain ⟨hV0, hVF⟩ := hasFDerivAt_extVectorField_at_crit sys hf ha hA hcP0 hcPM hcM1 κ v
    ⟨(raySlope_unimodal hf hd1 hcM_01).1.1.le.trans hsU.1.1, hsU.1.2⟩ (Or.inr rfl) hsU.2.1
  have heig_all := critical_points_eigenvalues sys hf ha hA hcP0 hcPM hcM1 hκ hv
  set eigS := (partialS f s₀ cMinus - v) / A (s₀, cMinus)
  set eigC := κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) cMinus)
  have heigC_pos : 0 < eigC := heig_all.1.1; have heigS_neg : eigS < 0 := heig_all.2.2.1 hv1 hv_lt
  have hne : eigS ≠ eigC := (heigS_neg.trans heigC_pos).ne
  let μ := saddleMu sys f a A cMinus cPlus κ v s₀ cMinus
  let L := critLin sys f a A cMinus cPlus κ v s₀ cMinus; let P := sProj μ; let Q := cProj μ
  let α : ℝ≥0 := ⟨min (-eigS) eigC, le_min (neg_nonneg.mpr heigS_neg.le) heigC_pos.le⟩
  let K : ℝ≥0 := max ‖P‖₊ ‖Q‖₊
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • L) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖ := fun t ht z ↦
    exp_eigen_bound (critLin_sProj sys f a A cMinus cPlus κ v s₀ cMinus μ z)
      (by exact_mod_cast le_max_left ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ -eigS := min_le_left (-eigS) eigC; nlinarith)
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • L) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖ := fun t ht z ↦
    exp_eigen_bound (P := Q) (critLin_cProj sys f a A cMinus cPlus κ v s₀ cMinus hne z)
      (by exact_mod_cast le_max_right ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ eigC := min_le_right (-eigS) eigC; nlinarith)
  obtain ⟨r, hr, ρ, hρ, g, _, _, _, _, _, hQg, _, hset, htend⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt L P hs hu
      (NNReal.coe_pos.mp (lt_min (neg_pos.mpr heigS_neg) heigC_pos)) (sProj_idempotent μ)
      (critLin_commute_sProj sys f a A cMinus cPlus κ v s₀ cMinus hne) le_rfl
      (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v).contDiffAt hV0 hVF
  have hg_snd : ∀ z, (g z).2 = 0 := fun z ↦ (cProj_eq_zero_iff μ (g z)).mp (hQg z)
  constructor
  · set δ := min ((cMinus - cPlus) / 2) (ρ / (‖(μ, (1 : ℝ))‖ + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hcPM)) (div_pos hρ (by positivity))
    let zδ : ℝ × ℝ := (-δ) • (μ, 1)
    have hmem : zδ + g zδ ∈ (fun z ↦ z + g z) '' (Set.range Q ∩ closedBall 0 ρ) :=
      ⟨zδ, smul_mem_cProj_range_ball hρ
        (by rw [abs_neg, abs_of_pos hδ_pos]; exact min_le_right _ _), rfl⟩
    rw [← hset] at hmem; obtain ⟨⟨y, hy_int, hy0, hy_maps⟩, _⟩ := hmem
    let p : ℝ × ℝ := (s₀, cMinus) + (zδ + g zδ)
    have hp2 : p.2 ∈ Ioo cPlus cMinus := by
      have hp2_eq : p.2 = cMinus - δ := by simp [p, zδ, hg_snd]; ring
      rw [hp2_eq]; have := min_le_left ((cMinus - cPlus) / 2) (ρ / (‖(μ, (1 : ℝ))‖ + 1))
      exact ⟨by linarith, by linarith⟩
    have htraj_eq : (fun t ↦ (s₀, cMinus) + y t) =ᶠ[atBot]
        traj sys hf ha hA cMinus cPlus κ v p := by
      filter_upwards [Iic_mem_atBot 0] with t ht
      rw [eq_traj_of_isIntegralCurveOn_Iic sys hf ha hA cMinus cPlus κ v (s₀, cMinus) hy_int ht,
        hy0]
    have hlim_add : Tendsto (fun t ↦ (s₀, cMinus) + y t) atBot (𝓝 (s₀, cMinus)) := by
      simpa using tendsto_const_nhds.add (htend y hy_int hy_maps)
    have hcMid : (cPlus + cMinus) / 2 ∈ Ioo cPlus cMinus := ⟨by linarith, by linarith⟩
    refine ⟨orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 ((cPlus + cMinus) / 2), ?_⟩
    rw [← traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv hp2 hcMid]
    exact tendsto_traj_shift_atBot sys hf ha hA (hlim_add.congr' htraj_eq)
  · have hgraph (p : ℝ × ℝ) (hp : p.2 ∈ Ioo cPlus cMinus)
        (hlim : Tendsto (traj sys hf ha hA cMinus cPlus κ v p) atBot (𝓝 (s₀, cMinus))) :
        ∀ᶠ c in 𝓝[<] cMinus, (orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 c, c) - (s₀, cMinus) =
          Q (0, c - cMinus) + g (Q (0, c - cMinus)) := by
      obtain ⟨T, hT⟩ := eventually_atBot.mp
        (eventually_traj_in_chart sys hf ha hA (μ := μ) hr hρ hlim)
      filter_upwards [Ioo_mem_nhdsLT hcPM,
        ((tendsto_cTimeScaled_ends sys ha hcP0 hcM1 hκ hv hp).2).eventually (Iic_mem_atBot T)]
        with c hc hξT
      let qRef : ℝ × ℝ := (orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 c, c)
      have hpt : traj sys hf ha hA cMinus cPlus κ v p
          (cTimeScaled sys a ha cMinus cPlus κ v p.2 c) = qRef :=
        traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv hp hc
      refine cProj_graph_eq (ρ := ρ) hQg ?_; rw [← hset]
      refine ⟨⟨_, isIntegralCurveOn_traj_sub sys hf ha hA cMinus cPlus κ v (s₀, cMinus) qRef
        (Iic 0), by rw [traj_zero], fun t (ht : t ≤ 0) ↦ ?_⟩, ?_⟩
      · dsimp only; rw [← hpt, ← traj_add]; exact (hT _ (by linarith [hξT])).1
      · change ‖Q (qRef - (s₀, cMinus))‖ ≤ ρ; rw [← hpt]; exact (hT _ hξT).2
    intro p₁ p₂ hp₁ hp₂ hlim₁ hlim₂
    obtain ⟨cRef, ⟨heq1, heq2⟩, hcRef⟩ :=
      (((hgraph p₁ hp₁ hlim₁).and (hgraph p₂ hp₂ hlim₂)).and (Ioo_mem_nhdsLT hcPM)).exists
    have hRef_eq : orbitS sys hf ha hA cMinus cPlus κ v p₁.1 p₁.2 cRef =
        orbitS sys hf ha hA cMinus cPlus κ v p₂.1 p₂.2 cRef :=
      sub_left_inj.mp (congrArg Prod.fst (heq1.trans heq2.symm))
    intro c hc; rw [← orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv p₁.1 hp₁ hcRef hc, hRef_eq,
      orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv p₂.1 hp₂ hcRef hc]
public section
/-- Concentration-parameterized saturation profile `c ↦ sUnstable ... c` of the unique unstable
trajectory leaving `u⁻₂(v) = (sUpper f d₁ c⁻ v, c⁻)` inside `Ω` when `0 ≤ c⁺ < c⁻ ≤ 1`, `0 < κ`,
and `1 / (1 + d₁) < v < vTan f d₁ c⁻` (returning `0` outside that parameter domain). -/
def sUnstable (cMinus cPlus κ v c : ℝ) : ℝ :=
  if h : 0 ≤ cPlus ∧ cPlus < cMinus ∧ cMinus ≤ 1 ∧ 0 < κ ∧
      1 / (1 + adsorptionChordSlope a cMinus cPlus) < v ∧
      v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus then
    orbitS sys hf ha hA cMinus cPlus κ v
      (exists_and_unique_at_cMinus sys hf ha hA h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1.le h.2.2.2.2.2).1.choose ((cPlus + cMinus) / 2) c
  else 0
private lemma sUnstable_eq_orbitS {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    0 < v ∧ (cPlus + cMinus) / 2 ∈ Ioo cPlus cMinus ∧ ∃ θ : ℝ,
      Tendsto (traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2)) atBot
        (𝓝 (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v, cMinus)) ∧
      sUnstable sys hf ha hA cMinus cPlus κ v =
        orbitS sys hf ha hA cMinus cPlus κ v θ ((cPlus + cMinus) / 2) := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  exact ⟨lt_trans (by positivity) hv1, ⟨by linarith, by linarith⟩, _,
    (exists_and_unique_at_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1.le hv_lt).1.choose_spec,
    funext fun _ ↦ dite_eq_left_of_eq_true (eq_true ⟨hcP0, hcPM, hcM1, hκ, hv1, hv_lt⟩)⟩
/-- Semigroup invariance of `sUnstable` along `orbitS` over `(c⁺, c⁻)`. -/
theorem sUnstable_orbitS {cPlus cMinus κ v c₀ c : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    orbitS sys hf ha hA cMinus cPlus κ v (sUnstable sys hf ha hA cMinus cPlus κ v c₀) c₀ c =
      sUnstable sys hf ha hA cMinus cPlus κ v c := by
  obtain ⟨hv, hcMid, θ, _, heq⟩ := sUnstable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
  rw [heq]; exact orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv θ hcMid hc₀ hc
/-- As `c → (c⁻)⁻`, `sUnstable` converges to the upper saddle root `sUpper f d₁ c⁻ v`. -/
theorem tendsto_sUnstable_cMinus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    Tendsto (sUnstable sys hf ha hA cMinus cPlus κ v) (𝓝[<] cMinus)
      (𝓝 (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)) := by
  obtain ⟨hv, hcMid, _, hθ, heq⟩ := sUnstable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
  rw [heq]; exact ((continuous_fst.tendsto _).comp hθ).comp
    (tendsto_cTimeScaled_ends sys ha hcP0 hcM1 hκ hv hcMid).2
/-- Near `c⁻`, `sUnstable` remains strictly inside `(0, 1)`. -/
theorem exists_sUnstable_mem_Ioo_near_cMinus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    ∃ c₁ ∈ Ioo cPlus cMinus, ∀ c ∈ Ioo c₁ cMinus,
      sUnstable sys hf ha hA cMinus cPlus κ v c ∈ Ioo (0 : ℝ) 1 := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hsU := sUpper_spec hf hd1 hcM_01 hv1.le hv_lt.le
  have hsU_Ioo : sUpper f d₁ cMinus v ∈ Ioo (0 : ℝ) 1 :=
    ⟨(raySlope_unimodal hf hd1 hcM_01).1.1.trans_le hsU.1.1, hsU.2.2.2.2.1 hv1⟩
  obtain ⟨l, hl_lt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt).eventually
      (Ioo_mem_nhds hsU_Ioo.1 hsU_Ioo.2))
  exact ⟨max ((cPlus + cMinus) / 2) l,
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) hl_lt⟩,
    fun c hc ↦ hsub ⟨(le_max_right _ _).trans_lt hc.1, hc.2⟩⟩
/-- Every point of `sUnstable` over `(c⁺, c⁻)` stays strictly below `s = 1`. -/
theorem sUnstable_lt_one {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    ∀ c ∈ Ioo cPlus cMinus, sUnstable sys hf ha hA cMinus cPlus κ v c < 1 := by
  obtain ⟨hv, _, _, _, _⟩ := sUnstable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
  obtain ⟨c₁, hc₁, hIoo⟩ :=
    exists_sUnstable_mem_Ioo_near_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
  intro c hc; set c₂ := (max c c₁ + cMinus) / 2
  have hc₂_Ioo : c₂ ∈ Ioo c₁ cMinus := ⟨by dsimp [c₂]; linarith [le_max_right c c₁, hc.2, hc₁.2],
    by dsimp [c₂]; linarith [max_lt hc.2 hc₁.2]⟩
  have hc_lt2 : c < c₂ := by dsimp [c₂]; linarith [le_max_left c c₁, hc.2, hc₁.2]
  have hc₂ : c₂ ∈ Ioo cPlus cMinus := ⟨hc₁.1.trans hc₂_Ioo.1, hc₂_Ioo.2⟩
  rw [← sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₂ hc, orbitS_def]
  refine traj_fst_lt_one_of_nonneg sys hf ha hA hcP0 hcM1 hv1.le
    ⟨hIoo c₂ hc₂_Ioo, hc₂⟩ (not_lt.mp fun hneg ↦ ?_)
  have hgt := traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv
    (p₀ := (sUnstable sys hf ha hA cMinus cPlus κ v c₂, c₂)) hc₂ hneg
  dsimp only at hgt
  rw [traj_zero, traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv _ hc₂ hc] at hgt
  exact hgt.not_ge hc_lt2.le
/-- Existence and uniqueness of the unstable trajectory in `Ω` leaving `u⁻₂(v)` (Prop 2 A). -/
theorem prop2_A {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    (∃ p₀ ∈ omega cPlus cMinus,
      (∀ ξ ≤ 0, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∧
        Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atBot (𝓝 (sUpper f d₁ cMinus v, cMinus))) ∧
    (∀ p₀ : ℝ × ℝ, p₀.2 ∈ Ioo cPlus cMinus →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atBot (𝓝 (sUpper f d₁ cMinus v, cMinus)) →
      p₀.1 = sUnstable sys hf ha hA cMinus cPlus κ v p₀.2 ∧ ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ v p₀.1 p₀.2 c =
          sUnstable sys hf ha hA cMinus cPlus κ v c) := by
  obtain ⟨hv, hcMid, θ, hθ, heq⟩ := sUnstable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
  constructor
  · obtain ⟨c₁, hc₁, hIoo⟩ :=
      exists_sUnstable_mem_Ioo_near_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt
    set c₀ := (c₁ + cMinus) / 2
    have hc₀_Ioo : c₀ ∈ Ioo c₁ cMinus :=
      ⟨by dsimp [c₀]; linarith [hc₁.2], by dsimp [c₀]; linarith [hc₁.2]⟩
    have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨hc₁.1.trans hc₀_Ioo.1, hc₀_Ioo.2⟩
    let p₀ : ℝ × ℝ := (sUnstable sys hf ha hA cMinus cPlus κ v c₀, c₀)
    have hpt : p₀ = traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2)
        (cTimeScaled sys a ha cMinus cPlus κ v ((cPlus + cMinus) / 2) c₀) := by
      simpa only [p₀, heq] using
        (traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv (p := (θ, _)) hcMid hc₀).symm
    refine ⟨p₀, ⟨hIoo c₀ hc₀_Ioo, hc₀⟩, fun ξ hξ ↦ ?_,
      hpt ▸ tendsto_traj_shift_atBot sys hf ha hA hθ⟩
    have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v (p₀ := p₀) hc₀ ξ
    have hge : c₀ ≤ (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 := by
      simpa [p₀] using (traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv (p₀ := p₀) hc₀).antitone hξ
    refine ⟨by rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := p₀) hc₀ hcξ rfl,
      sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hv_lt hc₀ hcξ]
               exact hIoo _ ⟨hc₀_Ioo.1.trans_le hge, hcξ.2⟩, hcξ⟩
  · intro p₀ hp₀ hlim
    have huniq := (exists_and_unique_at_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1.le hv_lt).2
      p₀ (θ, (cPlus + cMinus) / 2) hp₀ hcMid hlim hθ
    have hall : ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v p₀.1 p₀.2 c =
        sUnstable sys hf ha hA cMinus cPlus κ v c := fun c hc ↦ by rw [heq]; exact huniq c hc
    exact ⟨(orbitS_self sys hf ha hA hcP0 hcM1 κ v p₀.1 hp₀).symm.trans (hall p₀.2 hp₀), hall⟩
end
private lemma exists_and_unique_at_cPlus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    let d₁ := adsorptionChordSlope a cMinus cPlus; let s₀ := sLower f d₁ cPlus v
    (∃ θ : ℝ, Tendsto (traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2))
      atTop (𝓝 (s₀, cPlus))) ∧
    (∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ Ioo cPlus cMinus → p₂.2 ∈ Ioo cPlus cMinus →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₁) atTop (𝓝 (s₀, cPlus)) →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₂) atTop (𝓝 (s₀, cPlus)) →
      ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v p₁.1 p₁.2 c =
        orbitS sys hf ha hA cMinus cPlus κ v p₂.1 p₂.2 c) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP_01 : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  set s₀ := sLower f d₁ cPlus v; have hsL := sLower_spec hf hd1 hcP_01 hv hv_lt.le
  obtain ⟨hV0, hVF⟩ := hasFDerivAt_extVectorField_at_crit sys hf ha hA hcP0 hcPM hcM1 κ v
    ⟨hsL.1.1.le, hsL.1.2.trans (raySlope_unimodal hf hd1 hcP_01).1.2.le⟩ (Or.inl rfl) hsL.2.1
  have heig_all := critical_points_eigenvalues sys hf ha hA hcP0 hcPM hcM1 hκ hv
  set eigS := (partialS f s₀ cPlus - v) / A (s₀, cPlus)
  set eigC := κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) cPlus)
  have heigC_neg : eigC < 0 := heig_all.1.2; have heigS_pos : 0 < eigS := heig_all.2.2.2.1 hv_lt
  have hne : eigS ≠ eigC := (heigC_neg.trans heigS_pos).ne'
  let μ := saddleMu sys f a A cMinus cPlus κ v s₀ cPlus
  let L := critLin sys f a A cMinus cPlus κ v s₀ cPlus; let P := cProj μ; let Q := sProj μ
  let α : ℝ≥0 := ⟨min (-eigC) eigS, le_min (neg_nonneg.mpr heigC_neg.le) heigS_pos.le⟩
  let K : ℝ≥0 := max ‖P‖₊ ‖Q‖₊
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • L) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖ := fun t ht z ↦
    exp_eigen_bound (critLin_cProj sys f a A cMinus cPlus κ v s₀ cPlus hne z)
      (by exact_mod_cast le_max_left ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ -eigC := min_le_left (-eigC) eigS; nlinarith)
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • L) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖ := fun t ht z ↦ by
    have hzP : z - P z = Q z := by simp [P, Q, cProj]
    rw [hzP]; exact exp_eigen_bound (critLin_sProj sys f a A cMinus cPlus κ v s₀ cPlus μ z)
      (by exact_mod_cast le_max_right ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ eigS := min_le_right (-eigC) eigS; nlinarith)
  obtain ⟨r, hr, ρ, hρ, g, _, _, _, _, _, hPg, _, hset, htend⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt L P hs hu
      (NNReal.coe_pos.mp (lt_min (neg_pos.mpr heigC_neg) heigS_pos)) (cProj_idempotent μ)
      (critLin_commute_cProj sys f a A cMinus cPlus κ v s₀ cPlus hne) le_rfl
      (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v).contDiffAt hV0 hVF
  have hg_snd : ∀ z, (g z).2 = 0 := fun z ↦ (cProj_eq_zero_iff μ (g z)).mp (hPg z)
  constructor
  · set δ := min ((cMinus - cPlus) / 2) (ρ / (‖(μ, (1 : ℝ))‖ + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hcPM)) (div_pos hρ (by positivity))
    let zδ : ℝ × ℝ := δ • (μ, 1)
    have hmem : zδ + g zδ ∈ (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) :=
      ⟨zδ, smul_mem_cProj_range_ball hρ (by rw [abs_of_pos hδ_pos]; exact min_le_right _ _), rfl⟩
    rw [← hset] at hmem; obtain ⟨⟨y, hy_int, hy0, hy_maps⟩, _⟩ := hmem
    let p : ℝ × ℝ := (s₀, cPlus) + (zδ + g zδ)
    have hp2 : p.2 ∈ Ioo cPlus cMinus := by
      have hp2_eq : p.2 = cPlus + δ := by simp [p, zδ, hg_snd]
      rw [hp2_eq]; have := min_le_left ((cMinus - cPlus) / 2) (ρ / (‖(μ, (1 : ℝ))‖ + 1))
      exact ⟨by linarith, by linarith⟩
    have htraj_eq : (fun t ↦ (s₀, cPlus) + y t) =ᶠ[atTop]
        traj sys hf ha hA cMinus cPlus κ v p := by
      filter_upwards [Ici_mem_atTop 0] with t ht
      rw [eq_traj_of_isIntegralCurveOn_Ici sys hf ha hA cMinus cPlus κ v (s₀, cPlus) hy_int ht,
        hy0]
    have hlim_add : Tendsto (fun t ↦ (s₀, cPlus) + y t) atTop (𝓝 (s₀, cPlus)) := by
      simpa using tendsto_const_nhds.add (htend y hy_int hy_maps)
    have hcMid : (cPlus + cMinus) / 2 ∈ Ioo cPlus cMinus := ⟨by linarith, by linarith⟩
    refine ⟨orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 ((cPlus + cMinus) / 2), ?_⟩
    rw [← traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv hp2 hcMid]
    exact tendsto_traj_shift_atTop sys hf ha hA (hlim_add.congr' htraj_eq)
  · have hgraph (p : ℝ × ℝ) (hp : p.2 ∈ Ioo cPlus cMinus)
        (hlim : Tendsto (traj sys hf ha hA cMinus cPlus κ v p) atTop (𝓝 (s₀, cPlus))) :
        ∀ᶠ c in 𝓝[>] cPlus, (orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 c, c) - (s₀, cPlus) =
          P (0, c - cPlus) + g (P (0, c - cPlus)) := by
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        (eventually_traj_in_chart sys hf ha hA (μ := μ) hr hρ hlim)
      filter_upwards [Ioo_mem_nhdsGT hcPM,
        ((tendsto_cTimeScaled_ends sys ha hcP0 hcM1 hκ hv hp).1).eventually (Ici_mem_atTop T)]
        with c hc hξT
      let qRef : ℝ × ℝ := (orbitS sys hf ha hA cMinus cPlus κ v p.1 p.2 c, c)
      have hpt : traj sys hf ha hA cMinus cPlus κ v p
          (cTimeScaled sys a ha cMinus cPlus κ v p.2 c) = qRef :=
        traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv hp hc
      refine cProj_graph_eq (ρ := ρ) hPg ?_; rw [← hset]
      refine ⟨⟨_, isIntegralCurveOn_traj_sub sys hf ha hA cMinus cPlus κ v (s₀, cPlus) qRef
        (Ici 0), by rw [traj_zero], fun t (ht : 0 ≤ t) ↦ ?_⟩, ?_⟩
      · dsimp only; rw [← hpt, ← traj_add]; exact (hT _ (by linarith [hξT])).1
      · change ‖P (qRef - (s₀, cPlus))‖ ≤ ρ; rw [← hpt]; exact (hT _ hξT).2
    intro p₁ p₂ hp₁ hp₂ hlim₁ hlim₂
    obtain ⟨cRef, ⟨heq1, heq2⟩, hcRef⟩ :=
      (((hgraph p₁ hp₁ hlim₁).and (hgraph p₂ hp₂ hlim₂)).and (Ioo_mem_nhdsGT hcPM)).exists
    have hRef_eq : orbitS sys hf ha hA cMinus cPlus κ v p₁.1 p₁.2 cRef =
        orbitS sys hf ha hA cMinus cPlus κ v p₂.1 p₂.2 cRef :=
      sub_left_inj.mp (congrArg Prod.fst (heq1.trans heq2.symm))
    intro c hc; rw [← orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv p₁.1 hp₁ hcRef hc, hRef_eq,
      orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv p₂.1 hp₂ hcRef hc]
public section
/-- Concentration-parameterized saturation profile `c ↦ sStable ... c` of the unique stable
trajectory entering `u⁺₁(v) = (sLower f d₁ c⁺ v, c⁺)` inside `Ω` when `0 ≤ c⁺ < c⁻ ≤ 1`,
`0 < κ`, and `0 < v < vTan f d₁ c⁺` (returning `0` outside that parameter domain). -/
def sStable (cMinus cPlus κ v c : ℝ) : ℝ :=
  if h : 0 ≤ cPlus ∧ cPlus < cMinus ∧ cMinus ≤ 1 ∧ 0 < κ ∧ 0 < v ∧
      v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus then
    orbitS sys hf ha hA cMinus cPlus κ v
      (exists_and_unique_at_cPlus sys hf ha hA h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2).1.choose ((cPlus + cMinus) / 2) c
  else 0
private lemma sStable_eq_orbitS {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    (cPlus + cMinus) / 2 ∈ Ioo cPlus cMinus ∧ ∃ θ : ℝ,
      Tendsto (traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2)) atTop
        (𝓝 (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v, cPlus)) ∧
      sStable sys hf ha hA cMinus cPlus κ v =
        orbitS sys hf ha hA cMinus cPlus κ v θ ((cPlus + cMinus) / 2) :=
  ⟨⟨by linarith, by linarith⟩, _,
    (exists_and_unique_at_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt).1.choose_spec,
    funext fun _ ↦ dite_eq_left_of_eq_true (eq_true ⟨hcP0, hcPM, hcM1, hκ, hv, hv_lt⟩)⟩
/-- Semigroup invariance of `sStable` along `orbitS` over `(c⁺, c⁻)`. -/
theorem sStable_orbitS {cPlus cMinus κ v c₀ c : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    orbitS sys hf ha hA cMinus cPlus κ v (sStable sys hf ha hA cMinus cPlus κ v c₀) c₀ c =
      sStable sys hf ha hA cMinus cPlus κ v c := by
  obtain ⟨hcMid, θ, _, heq⟩ := sStable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt
  rw [heq]; exact orbitS_semigroup sys hf ha hA hcP0 hcM1 hκ hv θ hcMid hc₀ hc
/-- As `c → (c⁺)⁺`, `sStable` converges to the lower saddle root `sLower f d₁ c⁺ v`. -/
theorem tendsto_sStable_cPlus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    Tendsto (sStable sys hf ha hA cMinus cPlus κ v) (𝓝[>] cPlus)
      (𝓝 (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v)) := by
  obtain ⟨hcMid, _, hθ, heq⟩ := sStable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt
  rw [heq]; exact ((continuous_fst.tendsto _).comp hθ).comp
    (tendsto_cTimeScaled_ends sys ha hcP0 hcM1 hκ hv hcMid).1
/-- Near `c⁺`, `sStable` remains strictly inside `(0, 1)`. -/
theorem exists_sStable_mem_Ioo_near_cPlus {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    ∃ c₁ ∈ Ioo cPlus cMinus, ∀ c ∈ Ioo cPlus c₁,
      sStable sys hf ha hA cMinus cPlus κ v c ∈ Ioo (0 : ℝ) 1 := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP_01 : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hsL := sLower_spec hf hd1 hcP_01 hv hv_lt.le
  have hsL_Ioo : sLower f d₁ cPlus v ∈ Ioo (0 : ℝ) 1 :=
    ⟨hsL.1.1, (hsL.2.2.2.2.1 hv_lt).1.trans (raySlope_unimodal hf hd1 hcP_01).1.2⟩
  obtain ⟨u, hu_gt, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt).eventually
      (Ioo_mem_nhds hsL_Ioo.1 hsL_Ioo.2))
  exact ⟨min ((cPlus + cMinus) / 2) u,
    ⟨lt_min (by linarith) hu_gt, (min_le_left _ _).trans_lt (by linarith)⟩,
    fun c hc ↦ hsub ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩⟩
/-- Rightward positivity of `orbitS` on `[c₀, c⁻)` when `0 < s₀`, `0 < κ`, and `0 < v`. -/
theorem orbitS_pos_of_pos_right {cPlus cMinus κ v s₀ c₀ c : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v) (hs₀ : 0 < s₀)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) (hc₀c : c₀ ≤ c) :
    0 < orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c := by
  rcases eq_or_lt_of_le hc₀c with rfl | hlt; · rwa [orbitS_self sys hf ha hA hcP0 hcM1 κ v s₀ hc₀]
  by_contra hle; push Not at hle; set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
  have hS_cont : ContinuousOn S (Icc c₀ c) := by
    have harg : ContinuousOn (fun x : ℝ ↦ ((κ, v), (s₀, c₀, x))) (Icc c₀ c) :=
      continuousOn_const.prodMk
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    exact (continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg fun x hx ↦
      ⟨⟨hκ, hv⟩, trivial, hc₀, hc₀.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
  let E : Set ℝ := Icc c₀ c ∩ S ⁻¹' Iic 0; let xStar := sInf E
  have hE_bdd : BddBelow E := bddBelow_Icc.mono inter_subset_left
  have hxStar : xStar ∈ E :=
    (hS_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨c, right_mem_Icc.mpr hlt.le, hle⟩ hE_bdd
  have hSc₀ : S c₀ = s₀ := orbitS_self sys hf ha hA hcP0 hcM1 κ v s₀ hc₀
  have hx_gt : c₀ < xStar := lt_of_le_of_ne hxStar.1.1 fun heq ↦ hs₀.not_ge (hSc₀ ▸ heq ▸ hxStar.2)
  have hpos_before : ∀ x ∈ Ico c₀ xStar, 0 < S x := fun x hx ↦
    not_le.mp fun hx_le ↦ hx.2.not_ge (csInf_le hE_bdd ⟨⟨hx.1, hx.2.le.trans hxStar.1.2⟩, hx_le⟩)
  have hSxStar : S xStar = 0 := le_antisymm hxStar.2 (le_of_not_gt fun hneg ↦ by
    obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc' hx_gt.le
      (hS_cont.mono (Icc_subset_Icc_right hxStar.1.2)) ⟨hneg.le, hSc₀ ▸ hs₀.le⟩
    exact (hpos_before y ⟨hy.1, lt_of_le_of_ne hy.2 fun h ↦ (h ▸ hy_eq).not_lt hneg⟩).ne' hy_eq)
  have hx_Ioo : xStar ∈ Ioo cPlus cMinus := ⟨hc₀.1.trans hx_gt, hxStar.1.2.trans_lt hc.2⟩
  have hd : HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S xStar, xStar)) xStar :=
    hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀ hx_Ioo
      (by change S xStar ∈ Icc (0 : ℝ) 1; rw [hSxStar]; exact ⟨le_rfl, zero_le_one⟩)
  have hd_nonpos : sSlope sys f a A cMinus cPlus κ v (S xStar, xStar) ≤ 0 := by
    refine le_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hx_gt)] with t ht
    rw [smul_eq_mul, hSxStar, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le)
      (hpos_before (xStar + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  have hx_01 : xStar ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hx_Ioo.1.le, hx_Ioo.2.le.trans hcM1⟩
  have hd_pos : 0 < sSlope sys f a A cMinus cPlus κ v (0, xStar) :=
    (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv (left_mem_Icc.mpr zero_le_one) hx_Ioo).mpr
      (by rw [(hf.2.1 xStar hx_01).1, zero_add]
          exact mul_pos hv (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1)
  rw [hSxStar] at hd_nonpos; exact hd_pos.not_ge hd_nonpos
/-- Every point of `sStable` over `(c⁺, c⁻)` stays strictly positive. -/
theorem sStable_pos {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    ∀ c ∈ Ioo cPlus cMinus, 0 < sStable sys hf ha hA cMinus cPlus κ v c := by
  obtain ⟨c₁, hc₁, hIoo⟩ :=
    exists_sStable_mem_Ioo_near_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt
  intro c hc; set c₂ := (cPlus + min c c₁) / 2
  have hc₂_Ioo : c₂ ∈ Ioo cPlus c₁ := ⟨by dsimp [c₂]; linarith [lt_min hc.1 hc₁.1],
    by dsimp [c₂]; linarith [min_le_right c c₁, hc₁.1]⟩
  have hc₂_ltc : c₂ < c := by dsimp [c₂]; linarith [min_le_left c c₁, hc.1]
  have hc₂ : c₂ ∈ Ioo cPlus cMinus := ⟨hc₂_Ioo.1, hc₂_Ioo.2.trans hc₁.2⟩
  rw [← sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₂ hc]
  exact orbitS_pos_of_pos_right sys hf ha hA hcP0 hcPM hcM1 hκ hv
    (hIoo c₂ hc₂_Ioo).1 hc₂ hc hc₂_ltc.le
/-- Existence and uniqueness of the stable trajectory in `Ω` entering `u⁺₁(v)` (Prop 2 B). -/
theorem prop2_B {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus)
    (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_lt : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    (∃ p₀ ∈ omega cPlus cMinus,
      (∀ ξ ≥ 0, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∧
        Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atTop (𝓝 (sLower f d₁ cPlus v, cPlus))) ∧
    (∀ p₀ : ℝ × ℝ, p₀.2 ∈ Ioo cPlus cMinus →
      Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atTop (𝓝 (sLower f d₁ cPlus v, cPlus)) →
      p₀.1 = sStable sys hf ha hA cMinus cPlus κ v p₀.2 ∧ ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ v p₀.1 p₀.2 c =
          sStable sys hf ha hA cMinus cPlus κ v c) := by
  obtain ⟨hcMid, θ, hθ, heq⟩ := sStable_eq_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt
  constructor
  · obtain ⟨c₁, hc₁, hIoo⟩ :=
      exists_sStable_mem_Ioo_near_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt
    set c₀ := (cPlus + c₁) / 2
    have hc₀_Ioo : c₀ ∈ Ioo cPlus c₁ :=
      ⟨by dsimp [c₀]; linarith [hc₁.1], by dsimp [c₀]; linarith [hc₁.1]⟩
    have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨hc₀_Ioo.1, hc₀_Ioo.2.trans hc₁.2⟩
    let p₀ : ℝ × ℝ := (sStable sys hf ha hA cMinus cPlus κ v c₀, c₀)
    have hpt : p₀ = traj sys hf ha hA cMinus cPlus κ v (θ, (cPlus + cMinus) / 2)
        (cTimeScaled sys a ha cMinus cPlus κ v ((cPlus + cMinus) / 2) c₀) := by
      simpa only [p₀, heq] using
        (traj_cTimeScaled_eq_orbitS sys hf ha hA hcP0 hcM1 hκ hv (p := (θ, _)) hcMid hc₀).symm
    refine ⟨p₀, ⟨hIoo c₀ hc₀_Ioo, hc₀⟩, fun ξ hξ ↦ ?_,
      hpt ▸ tendsto_traj_shift_atTop sys hf ha hA hθ⟩
    have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v (p₀ := p₀) hc₀ ξ
    have hle : (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 ≤ c₀ := by
      simpa [p₀] using (traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv (p₀ := p₀) hc₀).antitone hξ
    refine ⟨by rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := p₀) hc₀ hcξ rfl,
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt hc₀ hcξ]
               exact hIoo _ ⟨hcξ.1, hle.trans_lt hc₀_Ioo.2⟩, hcξ⟩
  · intro p₀ hp₀ hlim
    have huniq := (exists_and_unique_at_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hv_lt).2
      p₀ (θ, (cPlus + cMinus) / 2) hp₀ hcMid hlim hθ
    have hall : ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v p₀.1 p₀.2 c =
        sStable sys hf ha hA cMinus cPlus κ v c := fun c hc ↦ by rw [heq]; exact huniq c hc
    exact ⟨(orbitS_self sys hf ha hA hcP0 hcM1 κ v p₀.1 hp₀).symm.trans (hall p₀.2 hp₀), hall⟩
/-- Matching criterion: a saddle connection in `Ω` exists iff `sStable c₀ = sUnstable c₀`. -/
theorem hasSaddleConnection_iff_sStable_eq_sUnstable {cPlus cMinus κ v c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_lt : v < min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus))
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    HasSaddleConnection sys hf ha hA cMinus cPlus κ v ↔
      sStable sys hf ha hA cMinus cPlus κ v c₀ = sUnstable sys hf ha hA cMinus cPlus κ v c₀ := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_trans (by positivity) hv1; obtain ⟨hvP, hvM⟩ := lt_min_iff.mp hv_lt
  constructor
  · rintro ⟨s₁, c₁, hc₁, _, _, hPlus, hMinus⟩
    have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v (p₀ := (s₁, c₁)) hc₁
    have hcT := traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₁, c₁)) hc₁
    have hcB := traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₁, c₁)) hc₁
    have hsT := (hPlus.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcT, Eventually.of_forall fun ξ ↦ (hcξ ξ).1⟩)).congr fun ξ ↦
      (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₁, c₁)) hc₁ (hcξ ξ) rfl).symm
    have hsB := (hMinus.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcB, Eventually.of_forall fun ξ ↦ (hcξ ξ).2⟩)).congr fun ξ ↦
      (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₁, c₁)) hc₁ (hcξ ξ) rfl).symm
    have heqS := ((prop2_B sys hf ha hA hcP0 hcPM hcM1 hκ hv hvP).2 (s₁, c₁) hc₁
      (hsT.prodMk_nhds hcT)).2 c₀ hc₀
    have heqU := ((prop2_A sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hvM).2 (s₁, c₁) hc₁
      (hsB.prodMk_nhds hcB)).2 c₀ hc₀
    exact heqS.symm.trans heqU
  · intro heq₀; let s₀ := sStable sys hf ha hA cMinus cPlus κ v c₀
    have horb_S (c) (hc : c ∈ Ioo cPlus cMinus) :=
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv hvP hc₀ hc
    have horb_U (c) (hc : c ∈ Ioo cPlus cMinus) :
        orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c =
          sUnstable sys hf ha hA cMinus cPlus κ v c := by
      change orbitS sys hf ha hA cMinus cPlus κ v
        (sStable sys hf ha hA cMinus cPlus κ v c₀) c₀ c = _
      rw [heq₀, sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hvM hc₀ hc]
    have hIoo : ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦
      ⟨horb_S c hc ▸ sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hv hvP c hc,
        horb_U c hc ▸ sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hvM c hc⟩
    refine ⟨s₀, c₀, hc₀, (orbitS_self sys hf ha hA hcP0 hcM1 κ v s₀ hc₀) ▸ hIoo c₀ hc₀, hIoo,
      (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hv hvP).congr' ?_,
      (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hvM).congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hcPM] with c hc; exact (horb_S c hc).symm
    · filter_upwards [Ioo_mem_nhdsLT hcPM] with c hc; exact (horb_U c hc).symm
/-- Borderline `Type 0-I` sharpness at `v = 1 / (1 + d₁)`: `sLower f d₁ c⁻ v < sUpper f d₁ c⁻ v = 1`
holds so `u⁻₁(v) ≠ u⁻₂(v)`, yet no trajectory in `Ω` converges to `u⁻₂(v) = (1, c⁻)` as `ξ → -∞`. -/
theorem prop2_A_counterexample_type0_I {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv : v = 1 / (1 + adsorptionChordSlope a cMinus cPlus)) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    sLower f d₁ cMinus v < sUpper f d₁ cMinus v ∧ sUpper f d₁ cMinus v = 1 ∧
      ¬ ∃ p₀ ∈ omega cPlus cMinus,
        Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀)
          atBot (𝓝 (sUpper f d₁ cMinus v, cMinus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcM_01 : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hv0 : 0 < v := hv ▸ by positivity
  have hv_lt : v < vTan f d₁ cMinus := hv ▸ one_div_one_add_lt_vTan hf hd1 hcM_01
  have hsL := sLower_spec hf hd1 hcM_01 hv0 hv_lt.le
  have hsU := sUpper_spec hf hd1 hcM_01 hv.symm.le hv_lt.le
  have hsU_one : sUpper f d₁ cMinus v = 1 :=
    ((hsU.2.2.1 1 ⟨(raySlope_unimodal hf hd1 hcM_01).1.2.le, le_rfl⟩).mp (by
      rw [(hf.2.1 cMinus hcM_01).2, hv, one_div_mul_cancel (by linarith)])).symm
  refine ⟨(hsL.2.2.2.2.1 hv_lt).1.trans (hsU.2.2.2.2.2.1 hv_lt).1, hsU_one, ?_⟩
  rintro ⟨p₀, hp₀, hp₀_lim⟩
  have href_lim : Tendsto (traj sys hf ha hA cMinus cPlus κ v (1, p₀.2)) atBot
      (𝓝 (sUpper f d₁ cMinus v, cMinus)) :=
    ((tendsto_const_nhds (x := sUpper f d₁ cMinus v)).congr fun ξ ↦ by
      rw [hsU_one, traj_one_c_of_eq_one_div sys hf ha hA hcP0 hcM1 hp₀.2 hv ξ]).prodMk_nhds
      (traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv0 (p₀ := (1, p₀.2)) hp₀.2)
  have huniq := (exists_and_unique_at_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hv.symm.le hv_lt).2
    p₀ (1, p₀.2) hp₀.2 hp₀.2 hp₀_lim href_lim p₀.2 hp₀.2
  rw [orbitS_self sys hf ha hA hcP0 hcM1 κ v p₀.1 hp₀.2,
    orbitS_self sys hf ha hA hcP0 hcM1 κ v 1 hp₀.2] at huniq
  exact hp₀.1.2.ne huniq
end
end ChartsAndSeparatrices
end Papers.arxiv_2111_15001
end
