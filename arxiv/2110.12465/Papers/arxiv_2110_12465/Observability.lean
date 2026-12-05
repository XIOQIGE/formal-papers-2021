module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.Carleman
public import Papers.arxiv_2110_12465.EnergyEstimate

/-!
# Boundary Observability Inequality (Theorem 2, §3 Second Step)

Establishes Theorem 2 (`observability_inequality` and `observability_inequality_sq`) by choosing
the observability weight `φ(x, t) = η(x) - β t` with `β ∈ (0, δ₀ / M)` satisfying `(3.4)` under
`(1.6)`, `(1.7)`, `(1.8)`, combining `carleman_estimate` (Theorem 1) with
`energy_estimate_initial` (Lemma 1), and absorbing `‖u(·, T)‖²` for large Carleman parameter `s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section ObservabilityHelpers

private theorem h0Coercive_on_closure_obs {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH0_c1 : IsC1MatrixOnClosure (cylOpenSet Ω T) (H 0))
    {δ₁ M : ℝ} (hH0 : H0CoerciveCond Ω T H δ₁ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc 0 T)
    (v : EuclideanSpace ℝ (Fin N)) :
    δ₁ * ‖v‖ ^ 2 ≤ ⟪(H 0 (mkST x t)).toEuclideanLin v, v⟫_ℝ ∧
      ⟪(H 0 (mkST x t)).toEuclideanLin v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  let f : SpaceTime d → ℝ := fun z => ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ
  have hf_eq : f = fun z => ∑ i : Fin N, ∑ j : Fin N, H 0 z i j * v j * v i := by
    funext z
    dsimp only [f]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hf_cont : ContinuousOn f (closure (cylOpenSet Ω T)) := by
    rw [hf_eq]
    refine continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact ((isC1OnClosure_continuousOn ((isC1MatrixOnClosure_def _ _).mp hH0_c1 i j)).mul
      continuousOn_const).mul continuousOn_const
  have hz_cl : mkST x t ∈ closure (cylOpenSet Ω T) := mkST_mem_closure_cylOpenSet hT hx ht
  have : (𝓝[cylOpenSet Ω T] mkST x t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  have htend : ContinuousWithinAt f (cylOpenSet Ω T) (mkST x t) :=
    (hf_cont (mkST x t) hz_cl).mono subset_closure
  exact isClosed_Icc.mem_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun z hz => ((h0CoerciveCond_def _ _ _ _ _).mp hH0).2.2 z hz v)

private theorem isC1OnClosure_obsWeight {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (T : ℝ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsC1OnClosure Ω η) (β : ℝ) :
    IsC1OnClosure (cylOpenSet Ω T) (fun z => η z.fst - β * z.snd) := by
  obtain ⟨W₀, hW₀_open, hΩW₀, hcd₀⟩ := (isC1OnClosure_iff Ω η).mp hη
  let e : SpaceTime d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearMap
  let π₁ : SpaceTime d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp e
  let π₂ : SpaceTime d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp e
  rw [isC1OnClosure_iff]
  refine ⟨π₁ ⁻¹' W₀, hW₀_open.preimage π₁.continuous, fun z hz => ?_, ?_⟩
  · exact hΩW₀ (closure_cylOpenSet_subset Ω T hz).1
  · have h1 : ContDiffOn ℝ 1 (fun z : SpaceTime d => η (π₁ z)) (π₁ ⁻¹' W₀) :=
      hcd₀.comp π₁.contDiff.contDiffOn fun _ hz => hz
    have h2 : ContDiffOn ℝ 1 (fun z : SpaceTime d => β * π₂ z) (π₁ ⁻¹' W₀) :=
      contDiffOn_const.mul π₂.contDiff.contDiffOn
    exact h1.sub h2

private theorem stDeriv_obsWeight {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsC1OnClosure Ω η) (β : ℝ)
    {z : SpaceTime d} (hz : z ∈ closure (cylOpenSet Ω T)) :
    stDeriv 0 (fun w => η w.fst - β * w.snd) z = -β ∧
      ∀ k : Fin d, stDeriv k.succ (fun w => η w.fst - β * w.snd) z =
        fderiv ℝ η z.fst (EuclideanSpace.single k 1) := by
  obtain ⟨W₀, hW₀_open, hΩW₀, hcd₀⟩ := (isC1OnClosure_iff Ω η).mp hη
  have hzfst : z.fst ∈ closure Ω := (closure_cylOpenSet_subset Ω T hz).1
  have hdiff_η : DifferentiableAt ℝ η z.fst :=
    (hcd₀.differentiableOn one_ne_zero z.fst (hΩW₀ hzfst)).differentiableAt
      (hW₀_open.mem_nhds (hΩW₀ hzfst))
  let e : SpaceTime d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearMap
  let π₁ : SpaceTime d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp e
  let π₂ : SpaceTime d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp e
  have h1 : HasFDerivAt (fun w : SpaceTime d => η (π₁ w)) ((fderiv ℝ η z.fst).comp π₁) z :=
    hdiff_η.hasFDerivAt.comp z π₁.hasFDerivAt
  have h2 : HasFDerivAt (fun w : SpaceTime d => β * π₂ w) (β • π₂) z :=
    π₂.hasFDerivAt.const_mul β
  have hfd : fderiv ℝ (fun w : SpaceTime d => η w.fst - β * w.snd) z =
      (fderiv ℝ η z.fst).comp π₁ - β • π₂ :=
    (h1.sub h2).fderiv
  have hπ10 : π₁ (stDir 0) = 0 := by rw [stDir_zero, mkST_def]; rfl
  have hπ20 : π₂ (stDir 0) = 1 := by rw [stDir_zero, mkST_def]; rfl
  have hπ1s : ∀ k : Fin d, π₁ (stDir k.succ) = EuclideanSpace.single k 1 := fun k => by
    rw [stDir_succ, mkST_def]; rfl
  have hπ2s : ∀ k : Fin d, π₂ (stDir k.succ) = 0 := fun k => by
    rw [stDir_succ, mkST_def]; rfl
  refine ⟨?_, fun k => ?_⟩
  · rw [stDeriv_def, hfd]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, hπ10, hπ20, map_zero, mul_one, zero_sub]
  · rw [stDeriv_def, hfd]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, hπ1s, hπ2s, mul_zero, sub_zero]

private theorem carlemanWeightCond_of_obsEta {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsC1OnClosure Ω η)
    {δ₀ δ₁ M β : ℝ} (hEta : ObservabilityEtaCond Ω T H η δ₀)
    (hH0 : H0CoerciveCond Ω T H δ₁ M) (hβ_nn : 0 ≤ β) (hβ_lt : β * M < δ₀) :
    CarlemanWeightCond Ω T H (fun w => η w.fst - β * w.snd) (δ₀ - β * M) := by
  rw [carlemanWeightCond_def]
  refine ⟨by linarith only [hβ_lt], fun z hz v => ?_⟩
  obtain ⟨hd0, hds⟩ := stDeriv_obsWeight hη β (subset_closure hz)
  let φ : SpaceTime d → ℝ := fun w => η w.fst - β * w.snd
  have hA : carlemanMatrix H φ z =
      (-β) • H 0 z + ∑ k : Fin d, fderiv ℝ η z.fst (EuclideanSpace.single k 1) • H k.succ z := by
    rw [carlemanMatrix_def, Fin.sum_univ_succ, hd0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hds k]
  have hip : ⟪(carlemanMatrix H φ z).toEuclideanLin v, v⟫_ℝ =
      (-β) * ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ +
        ⟪(∑ k : Fin d, fderiv ℝ η z.fst (EuclideanSpace.single k 1) • H k.succ z).toEuclideanLin v,
          v⟫_ℝ := by
    rw [hA, add_toEuclideanLin, smul_toEuclideanLin, inner_add_left, real_inner_smul_left]
  have h0_up := (((h0CoerciveCond_def _ _ _ _ _).mp hH0).2.2 z hz v).2
  have heta_low := ((observabilityEtaCond_def _ _ _ _ _).mp hEta).2 z hz v
  have h0_neg : -(β * M * ‖v‖ ^ 2) ≤ (-β) * ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left h0_up hβ_nn
    linarith only [hmul]
  have hrew : (δ₀ - β * M) * ‖v‖ ^ 2 = -(β * M * ‖v‖ ^ 2) + δ₀ * ‖v‖ ^ 2 := by ring
  linarith only [hip, h0_neg, heta_low, hrew]

end ObservabilityHelpers

section ObservabilityTheorems

/-- Theorem 2 (`main.tex:347–363, 808–877`, squared form): observability `L²`-estimate recovering
the initial energy `‖u(·, 0)‖²_{L²(Ω)}` from the lateral boundary data `‖u‖²_{L²(∂Ω × (0, T))}`
for solutions to the homogeneous symmetric hyperbolic system `H⁰ ∂_t u + ∑ H^k ∂_k u + P u = 0`.
-/
theorem observability_inequality_sq {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsC1OnClosure Ω η)
    {δ₀ δ₁ M : ℝ} (hEta : ObservabilityEtaCond Ω T H η δ₀)
    (hH0 : H0CoerciveCond Ω T H δ₁ M)
    (hTime : ObservabilityTimeCond Ω η δ₀ M T) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1Cyl hΩ.isOpen T N,
      SatisfiesSystem hΩ.isOpen T H P 0 u →
      ∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2 ≤
        C * ∫ p, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T := by
  rcases eq_empty_or_nonempty Ω with rfl | hΩ_ne
  · refine ⟨1, one_pos, fun u _ => ?_⟩
    have hL : ∫ x in (∅ : Set (EuclideanSpace ℝ (Fin d))),
        ‖h1TimeTrace hΩ T 0 u x‖ ^ 2 = 0 := by simp
    have hR : 0 ≤ ∫ p, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure ∅ T :=
      integral_nonneg fun _ => sq_nonneg _
    linarith only [hL, hR]
  · have hδ₀ : 0 < δ₀ := ((observabilityEtaCond_def _ _ _ _ _).mp hEta).1
    have hδ₁ : 0 < δ₁ := ((h0CoerciveCond_def _ _ _ _ _).mp hH0).1
    have hM : 0 < M := ((h0CoerciveCond_def _ _ _ _ _).mp hH0).2.1
    have hcl_ne : (closure Ω).Nonempty := hΩ_ne.closure
    have hη_cont : ContinuousOn η (closure Ω) := isC1OnClosure_continuousOn hη
    have himg_cpt : IsCompact (η '' closure Ω) := hΩ.isCompact_closure.image_of_continuousOn hη_cont
    have himg_ne : (η '' closure Ω).Nonempty := hcl_ne.image η
    let η₀ : ℝ := sInf (η '' closure Ω)
    let η₁ : ℝ := sSup (η '' closure Ω)
    have hη₀_le_η₁ : η₀ ≤ η₁ := by
      obtain ⟨y₀, hy₀⟩ := himg_ne
      exact (csInf_le himg_cpt.bddBelow hy₀).trans (le_csSup himg_cpt.bddAbove hy₀)
    have hη_bounds : ∀ x ∈ closure Ω, η₀ ≤ η x ∧ η x ≤ η₁ := fun x hx =>
      ⟨csInf_le himg_cpt.bddBelow (mem_image_of_mem η hx),
        le_csSup himg_cpt.bddAbove (mem_image_of_mem η hx)⟩
    let D : ℝ := η₁ - η₀
    have hD_nn : 0 ≤ D := sub_nonneg.mpr hη₀_le_η₁
    have hTime' : (M / δ₀) * D < T := (observabilityTimeCond_def Ω η δ₀ M T).mp hTime
    have hDT_lt : D / T < δ₀ / M := by
      rw [div_lt_iff₀ hT]
      have h1 := (lt_div_iff₀ (div_pos hM hδ₀)).mpr (by rw [mul_comm]; exact hTime')
      have h2 : T / (M / δ₀) = (δ₀ / M) * T := by field_simp [hM.ne', hδ₀.ne']
      linarith only [h1, h2]
    let β : ℝ := (D / T + δ₀ / M) / 2
    have hβ_pos : 0 < β := by
      have h1 : 0 ≤ D / T := div_nonneg hD_nn hT.le
      have h2 : 0 < δ₀ / M := div_pos hδ₀ hM
      dsimp only [β]
      linarith only [h1, h2]
    have hβ_lt : β < δ₀ / M := by dsimp only [β]; linarith only [hDT_lt]
    have hβM_lt : β * M < δ₀ := (lt_div_iff₀ hM).mp hβ_lt
    have hD_lt_βT : D < β * T := by
      have h1 : D / T < β := by dsimp only [β]; linarith only [hDT_lt]
      exact (div_lt_iff₀ hT).mp h1
    let Δ_T : ℝ := β * T - D
    have hΔT_pos : 0 < Δ_T := sub_pos.mpr hD_lt_βT
    let φ : SpaceTime d → ℝ := fun z => η z.fst - β * z.snd
    have hφ : IsC1OnClosure (cylOpenSet Ω T) φ := isC1OnClosure_obsWeight T hη β
    have hCond : CarlemanWeightCond Ω T H φ (δ₀ - β * M) :=
      carlemanWeightCond_of_obsEta hη hEta hH0 hβ_pos.le hβM_lt
    obtain ⟨c_car, C_car, s₀, hc_car, hC_car, hs₀, hcar⟩ :=
      carleman_estimate hΩ hT hH hSymm hP hφ hCond
    obtain ⟨C_en, hC_en, hen⟩ := energy_estimate_initial hΩ hT hH hSymm hP hH0
    let A_abs : ℝ := (M / δ₁) * C_en
    have hA_abs : 0 < A_abs := by positivity
    let s : ℝ := max s₀ (max 1 (Real.log (2 * A_abs) / (2 * Δ_T)))
    have hs_s₀ : s₀ ≤ s := le_max_left _ _
    have hs_one : 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_one
    have hs_log : Real.log (2 * A_abs) / (2 * Δ_T) ≤ s :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hA_exp : A_abs * Real.exp (-2 * s * Δ_T) ≤ 1 / 2 := by
      have hlog_le : Real.log (2 * A_abs) ≤ 2 * s * Δ_T := by
        have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Δ_T)).mp hs_log
        linarith only [h1]
      have hexp_le := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity : 0 < 2 * A_abs)] at hexp_le
      have hpos_exp : 0 < Real.exp (2 * s * Δ_T) := Real.exp_pos _
      rw [show -2 * s * Δ_T = -(2 * s * Δ_T) by ring, Real.exp_neg]
      have hinv : (Real.exp (2 * s * Δ_T))⁻¹ ≤ (2 * A_abs)⁻¹ :=
        inv_anti₀ (by positivity) hexp_le
      have hmul := mul_le_mul_of_nonneg_left hinv hA_abs.le
      have heq : A_abs * (2 * A_abs)⁻¹ = 1 / 2 := by field_simp [hA_abs.ne']
      linarith only [hmul, heq]
    let C_sq : ℝ := 2 * ((C_car / δ₁) * Real.exp (2 * s * D) +
      (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en)
    have hC_sq_pos : 0 < C_sq := by positivity
    obtain ⟨KH, _, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
    obtain ⟨Mφ, _, _, _, hφ_bd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
    refine ⟨C_sq, hC_sq_pos, fun u hsys => ?_⟩
    let E0 : ℝ := ∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2
    let ET : ℝ := ∫ x in Ω, ‖h1TimeTrace hΩ T T u x‖ ^ 2
    let L_b : ℝ := ∫ p, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T
    have hc_u := hcar s hs_s₀ u 0 MemLp.zero hsys
    have hvol_nn : 0 ≤ c_car * s ^ 2 *
        (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) :=
      mul_nonneg (mul_nonneg hc_car.le (sq_nonneg s))
        (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have hneg_nn : 0 ≤ s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T :=
      mul_nonneg hs_pos.le
        (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hF_zero : C_car * (∫ z in cylOpenSet Ω T, ‖(0 : SpaceTime d →
        EuclideanSpace ℝ (Fin N)) z‖ ^ 2 * Real.exp (2 * s * φ z)) = 0 := by simp
    have hH0_slice_int : ∀ ξ ∈ Icc 0 T, Integrable (fun x =>
        ⟪(H 0 (mkST x ξ)).toEuclideanLin (h1TimeTrace hΩ T ξ u x),
          h1TimeTrace hΩ T ξ u x⟫_ℝ * Real.exp (2 * s * φ (mkST x ξ)))
        (volume.restrict Ω) := fun ξ hξ => by
      have hint_base : Integrable (fun x =>
          ⟪(H 0 (mkST x ξ)).toEuclideanLin (h1TimeTrace hΩ T ξ u x),
            h1TimeTrace hΩ T ξ u x⟫_ℝ) (volume.restrict Ω) := by
        refine integrable_inner_bounded_matrix (volume.restrict Ω) (K := KH)
          (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT hξ (hH 0) i j)
          ?_ (h1TimeTrace_memLp hΩ T ξ u) (h1TimeTrace_memLp hΩ T ξ u)
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
        exact hKH 0 _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) hξ) v
      have hmk : Continuous (fun x : EuclideanSpace ℝ (Fin d) => mkST x ξ) := by
        have hfn : (fun x : EuclideanSpace ℝ (Fin d) => mkST x ξ) =
            (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
              fun x => (x, ξ) := by
          funext x; rw [mkST_def]; rfl
        rw [hfn]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      have hcont : ContinuousOn (fun x => Real.exp (2 * s * φ (mkST x ξ))) Ω :=
        Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
          ((isC1OnClosure_continuousOn hφ).comp hmk.continuousOn fun x hx =>
            mkST_mem_closure_cylOpenSet hT (subset_closure hx) hξ)))
      refine (hint_base.norm.const_mul (Real.exp (2 * s * Mφ))).mono'
        (hint_base.aestronglyMeasurable.mul
          (hcont.aestronglyMeasurable hΩ.isOpen.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      have hbd : |φ (mkST x ξ)| ≤ Mφ :=
        hφ_bd _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) hξ)
      have hexp : Real.exp (2 * s * φ (mkST x ξ)) ≤ Real.exp (2 * s * Mφ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hbd)
          (by positivity))
      exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    have hT0_low : δ₁ * Real.exp (2 * s * η₀) * E0 ≤
        ∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
          h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0)) := by
      have hint_l : Integrable (fun x => δ₁ * Real.exp (2 * s * η₀) *
          ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) (volume.restrict Ω) :=
        ((h1TimeTrace_memLp hΩ T 0 u).integrable_norm_pow two_ne_zero).const_mul _
      have hmono := integral_mono_ae hint_l (hH0_slice_int 0 ⟨le_rfl, hT.le⟩) (by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
        have hco := (h0Coercive_on_closure_obs hT (hH 0) hH0 (subset_closure hx)
          ⟨le_rfl, hT.le⟩ (h1TimeTrace hΩ T 0 u x)).1
        have hφ0 : η₀ ≤ φ (mkST x 0) := by
          dsimp only [φ]; simp only [mkST_fst, mkST_snd, mul_zero, sub_zero]
          exact (hη_bounds x (subset_closure hx)).1
        have hexp : Real.exp (2 * s * η₀) ≤ Real.exp (2 * s * φ (mkST x 0)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ0 (by positivity))
        calc
          δ₁ * Real.exp (2 * s * η₀) * ‖h1TimeTrace hΩ T 0 u x‖ ^ 2
            = (δ₁ * ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) * Real.exp (2 * s * η₀) := by ring
          _ ≤ ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0)) :=
              mul_le_mul hco hexp (Real.exp_pos _).le
                (le_trans (mul_nonneg hδ₁.le (sq_nonneg _)) hco))
      rwa [integral_const_mul] at hmono
    have hTT_up : ∫ x in Ω, ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
          h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T)) ≤
        M * Real.exp (2 * s * (η₁ - β * T)) * ET := by
      have hint_r : Integrable (fun x => M * Real.exp (2 * s * (η₁ - β * T)) *
          ‖h1TimeTrace hΩ T T u x‖ ^ 2) (volume.restrict Ω) :=
        ((h1TimeTrace_memLp hΩ T T u).integrable_norm_pow two_ne_zero).const_mul _
      have hmono := integral_mono_ae (hH0_slice_int T ⟨hT.le, le_rfl⟩) hint_r (by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
        have hco := h0Coercive_on_closure_obs hT (hH 0) hH0 (subset_closure hx)
          ⟨hT.le, le_rfl⟩ (h1TimeTrace hΩ T T u x)
        have hφT : φ (mkST x T) ≤ η₁ - β * T := by
          dsimp only [φ]; simp only [mkST_fst, mkST_snd]
          exact sub_le_sub_right (hη_bounds x (subset_closure hx)).2 (β * T)
        have hexp : Real.exp (2 * s * φ (mkST x T)) ≤ Real.exp (2 * s * (η₁ - β * T)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφT (by positivity))
        calc
          ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
              h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))
            ≤ (M * ‖h1TimeTrace hΩ T T u x‖ ^ 2) * Real.exp (2 * s * (η₁ - β * T)) :=
              mul_le_mul hco.2 hexp (Real.exp_pos _).le (mul_nonneg hM.le (sq_nonneg _))
          _ = M * Real.exp (2 * s * (η₁ - β * T)) * ‖h1TimeTrace hΩ T T u x‖ ^ 2 := by ring)
      rwa [integral_const_mul] at hmono
    let S_neg_rem : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1}
    have hlat_up : ∫ p in S_neg_rem,
          ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T ≤
        Real.exp (2 * s * η₁) * L_b := by
      have hint_base : Integrable (fun p => ‖h1LatTrace hΩ T u p‖ ^ 2) (latMeasure Ω T) :=
        (h1LatTrace_memLp hΩ T u).integrable_norm_pow two_ne_zero
      have hmk : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) := by
        have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) =
            (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
              fun p => (p.2, p.1) := by
          funext p; rw [mkST_def]; rfl
        rw [hfn]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
          (continuous_snd.prodMk continuous_fst)
      have hS_meas : MeasurableSet S_neg_rem := by
        have heq : S_neg_rem = (Ioo 0 T ×ˢ frontier Ω) \
            {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1} := by
          ext ⟨ξ, x⟩
          simp only [S_neg_rem, mem_ofPred_eq, Set.mem_sdiff, mem_prod]
          tauto
        rw [heq]
        exact (measurableSet_Ioo.prod isClosed_frontier.measurableSet).diff
          (measurableSet_nonposBoundary_prod hΩ T hH)
      have hS_sub : S_neg_rem ⊆ Ioo 0 T ×ˢ frontier Ω := fun _ hp => ⟨hp.1, hp.2.1⟩
      have hexp_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          Real.exp (2 * s * φ (mkST p.2 p.1))) S_neg_rem := by
        refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
        exact (isC1OnClosure_continuousOn hφ).comp hmk.continuousOn fun p hp =>
          mkST_mem_closure_cylOpenSet hT (frontier_subset_closure (hS_sub hp).2)
            (Ioo_subset_Icc_self (hS_sub hp).1)
      have hint_lhs : IntegrableOn (fun p =>
          ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)))
          S_neg_rem (latMeasure Ω T) := by
        refine (hint_base.const_mul (Real.exp (2 * s * η₁))).integrableOn.mono'
          ((hint_base.aestronglyMeasurable.restrict).mul
            (hexp_cont.aestronglyMeasurable hS_meas)) ?_
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hφp : φ (mkST p.2 p.1) ≤ η₁ := by
          dsimp only [φ]; simp only [mkST_fst, mkST_snd]
          have h1 := (hη_bounds p.2 (frontier_subset_closure (hS_sub hp).2)).2
          have h2 : 0 ≤ β * p.1 := mul_nonneg hβ_pos.le (hS_sub hp).1.1.le
          linarith only [h1, h2]
        have hexp_le : Real.exp (2 * s * φ (mkST p.2 p.1)) ≤ Real.exp (2 * s * η₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφp (by positivity))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      have h1 : ∫ p in S_neg_rem,
            ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T ≤
          ∫ p in S_neg_rem, Real.exp (2 * s * η₁) * ‖h1LatTrace hΩ T u p‖ ^ 2
            ∂latMeasure Ω T := by
        refine integral_mono_ae hint_lhs (hint_base.const_mul (Real.exp (2 * s * η₁))).integrableOn
          ?_
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hφp : φ (mkST p.2 p.1) ≤ η₁ := by
          dsimp only [φ]; simp only [mkST_fst, mkST_snd]
          have h1 := (hη_bounds p.2 (frontier_subset_closure (hS_sub hp).2)).2
          have h2 : 0 ≤ β * p.1 := mul_nonneg hβ_pos.le (hS_sub hp).1.1.le
          linarith only [h1, h2]
        have hexp_le : Real.exp (2 * s * φ (mkST p.2 p.1)) ≤ Real.exp (2 * s * η₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφp (by positivity))
        rw [mul_comm (Real.exp (2 * s * η₁))]
        exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      have h2 : ∫ p in S_neg_rem, Real.exp (2 * s * η₁) * ‖h1LatTrace hΩ T u p‖ ^ 2
            ∂latMeasure Ω T ≤
          ∫ p, Real.exp (2 * s * η₁) * ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T :=
        setIntegral_le_integral (hint_base.const_mul _)
          (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have h3 : ∫ p, Real.exp (2 * s * η₁) * ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T =
          Real.exp (2 * s * η₁) * L_b := integral_const_mul _ _
      linarith only [h1, h2, h3]
    have hcar_simp : s * δ₁ * Real.exp (2 * s * η₀) * E0 ≤
        C_car * s * Real.exp (2 * s * η₁) * L_b +
          s * M * Real.exp (2 * s * (η₁ - β * T)) * ET := by
      have hm1 := mul_le_mul_of_nonneg_left hT0_low hs_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hlat_up (mul_nonneg hC_car.le hs_pos.le)
      have hm3 := mul_le_mul_of_nonneg_left hTT_up hs_pos.le
      linarith only [hc_u, hvol_nn, hneg_nn, hF_zero, hm1, hm2, hm3]
    have hden_pos : 0 < s * δ₁ * Real.exp (2 * s * η₀) := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hcar_simp (inv_nonneg.mpr hden_pos.le)
    have heq_L : (s * δ₁ * Real.exp (2 * s * η₀))⁻¹ * (s * δ₁ * Real.exp (2 * s * η₀) * E0) =
        E0 := by
      field_simp [hs_pos.ne', hδ₁.ne', (Real.exp_pos (2 * s * η₀)).ne']
    have heq_R1 : (s * δ₁ * Real.exp (2 * s * η₀))⁻¹ * (C_car * s * Real.exp (2 * s * η₁) * L_b) =
        (C_car / δ₁) * Real.exp (2 * s * D) * L_b := by
      have hexp : Real.exp (2 * s * η₁) * (Real.exp (2 * s * η₀))⁻¹ = Real.exp (2 * s * D) := by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; dsimp only [D]; ring
      calc
        (s * δ₁ * Real.exp (2 * s * η₀))⁻¹ * (C_car * s * Real.exp (2 * s * η₁) * L_b)
          = (C_car / δ₁) * (Real.exp (2 * s * η₁) * (Real.exp (2 * s * η₀))⁻¹) * L_b := by
              field_simp [hs_pos.ne', hδ₁.ne', (Real.exp_pos (2 * s * η₀)).ne']
        _ = (C_car / δ₁) * Real.exp (2 * s * D) * L_b := by rw [hexp]
    have heq_R2 : (s * δ₁ * Real.exp (2 * s * η₀))⁻¹ *
          (s * M * Real.exp (2 * s * (η₁ - β * T)) * ET) =
        (M / δ₁) * Real.exp (-2 * s * Δ_T) * ET := by
      have hexp : Real.exp (2 * s * (η₁ - β * T)) * (Real.exp (2 * s * η₀))⁻¹ =
          Real.exp (-2 * s * Δ_T) := by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; dsimp only [Δ_T, D]; ring
      calc
        (s * δ₁ * Real.exp (2 * s * η₀))⁻¹ * (s * M * Real.exp (2 * s * (η₁ - β * T)) * ET)
          = (M / δ₁) * (Real.exp (2 * s * (η₁ - β * T)) * (Real.exp (2 * s * η₀))⁻¹) * ET := by
              field_simp [hs_pos.ne', hδ₁.ne', (Real.exp_pos (2 * s * η₀)).ne']
        _ = (M / δ₁) * Real.exp (-2 * s * Δ_T) * ET := by rw [hexp]
    have h35 : E0 ≤ (C_car / δ₁) * Real.exp (2 * s * D) * L_b +
        (M / δ₁) * Real.exp (-2 * s * Δ_T) * ET := by
      linarith only [hdiv, heq_L, heq_R1, heq_R2]
    have hET_le : ET ≤ C_en * (E0 + L_b) := by
      have hen_T := hen u hsys T ⟨hT.le, le_rfl⟩
      have hpos_nn : 0 ≤ ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1},
          ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T := by
        refine setIntegral_nonneg (measurableSet_posBoundary_prod hΩ T hH) fun p hp => ?_
        by_cases hv : h1LatTrace hΩ T u p = 0
        · simp [hv]
        · exact ((mem_posBoundary_iff.mp hp.2).2 (h1LatTrace hΩ T u p) hv).le
      have hrem_le : ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1},
          ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T ≤ L_b :=
        setIntegral_le_integral ((h1LatTrace_memLp hΩ T u).integrable_norm_pow two_ne_zero)
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hmul_en := mul_le_mul_of_nonneg_left (add_le_add (le_refl E0) hrem_le) hC_en.le
      change ET + _ ≤ C_en * (E0 + _) at hen_T
      linarith only [hen_T, hpos_nn, hmul_en]
    have hsub_ET := mul_le_mul_of_nonneg_left hET_le
      (mul_nonneg (div_nonneg hM.le hδ₁.le) (Real.exp_pos (-2 * s * Δ_T)).le)
    have hE0_nn : 0 ≤ E0 := integral_nonneg fun _ => sq_nonneg _
    have hE0_abs : (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en * E0 ≤ (1 / 2) * E0 := by
      have hcoeff : (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en =
          A_abs * Real.exp (-2 * s * Δ_T) := by
        dsimp only [A_abs]; ring
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_right hA_exp hE0_nn
    have hrew_sub : (M / δ₁) * Real.exp (-2 * s * Δ_T) * (C_en * (E0 + L_b)) =
        (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en * E0 +
          (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en * L_b := by ring
    have hC_sq_eq : C_sq * L_b = 2 * ((C_car / δ₁) * Real.exp (2 * s * D) * L_b +
        (M / δ₁) * Real.exp (-2 * s * Δ_T) * C_en * L_b) := by
      dsimp only [C_sq]; ring
    linarith only [h35, hsub_ET, hE0_abs, hrew_sub, hC_sq_eq]

/-- Theorem 2 (`main.tex:347–363, 808–877`): observability inequality
`‖u(·, 0)‖_{L²(Ω)} ≤ C ‖u‖_{L²(∂Ω × (0, T))}` under `(1.6)`, `(1.7)`, and `(1.8)`. -/
theorem observability_inequality {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsC1OnClosure Ω η)
    {δ₀ δ₁ M : ℝ} (hEta : ObservabilityEtaCond Ω T H η δ₀)
    (hH0 : H0CoerciveCond Ω T H δ₁ M)
    (hTime : ObservabilityTimeCond Ω η δ₀ M T) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1Cyl hΩ.isOpen T N,
      SatisfiesSystem hΩ.isOpen T H P 0 u →
      Real.sqrt (∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) ≤
        C * Real.sqrt (∫ p, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T) := by
  obtain ⟨C_sq, hC_sq, hobs⟩ :=
    observability_inequality_sq hΩ hT hH hSymm hP hη hEta hH0 hTime
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun u hsys => ?_⟩
  rw [← Real.sqrt_mul hC_sq.le]
  exact Real.sqrt_le_sqrt (hobs u hsys)

end ObservabilityTheorems

end Papers.arxiv_2110_12465
