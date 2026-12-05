module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.NegRatioAsymptotics
public import Papers.arxiv_2109_03677.PosRatioAsymptotics
public import Papers.arxiv_2109_03677.SolitonAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Existence and Classification Theorem (`Theorem c3t4`)

Formalization of `Theorem c3t4` from Section 1 (`lines 218–222`) and Section 2 (`lines 1003–1028`)
of `Self_similar_cone2021.tex`: for every $v \in \mathbb{R}_1^3 \setminus \{0\}$ and
$c \in \mathbb{R}$, existence of a 2-parameter family of nontrivial self-similar (soliton when
$c = 0$) solutions $X$ to the curvature flow on $Q_+^2$, classified into three disjoint causal
classes (`H`, `C`, `S`), with at most two curvature zeros, endpoint curvature trichotomy
(unbounded or converging to $0$ or $c$), and dual inverse curvature flow solutions `-Y` having at
most three connected components.

## Main declarations

- `thm_c3t4`: main existence, classification, zero-bound, endpoint-asymptotics, and ICF-duality
  theorem for self-similar solutions on $Q_+^2$.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Connected Components, Curve Pullback, and Curvature Endpoint Helpers -/

private lemma preimage_ordConnected_pm {I : Set ℝ} (hord : I.OrdConnected) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ((fun s ↦ σ * s) ⁻¹' I).OrdConnected :=
  ⟨fun _ hu₁ _ hu₂ _ hu ↦ by
    change σ * _ ∈ I
    rcases hσ with rfl | rfl
    · exact hord.out hu₁ hu₂ ⟨by simpa using hu.1, by simpa using hu.2⟩
    · exact hord.out hu₂ hu₁ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

private lemma pullback_curve_of_posIso {Xtilde : ℝ → Fin 3 → ℝ} {I : Set ℝ} {Q : O13} {σ : ℝ}
    (hX : IsSpacelikeCurveOn Xtilde I) (hU : IsUnitSpeedOn Xtilde I)
    (hQ : IsPosLightConeIsometry Q) (hσ : σ = 1 ∨ σ = -1) :
    let X : ℝ → Fin 3 → ℝ :=
      fun s ↦ ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Xtilde (σ * s))
    let I' : Set ℝ := (fun s ↦ σ * s) ⁻¹' I
    IsSpacelikeCurveOn X I' ∧ IsUnitSpeedOn X I' ∧
      (∀ s ∈ I', unitTangent X s =
        σ • ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
          (unitTangent Xtilde (σ * s))) ∧
      (∀ s ∈ I', curvature X s = curvature Xtilde (σ * s)) ∧
      (∀ s ∈ I', assocCurve X s =
        ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve Xtilde (σ * s))) := by
  intro X I'
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let X₁ : ℝ → Fin 3 → ℝ := fun s ↦ Xtilde (σ * s)
  have hI'_open : IsOpen I' := hX.isOpen.preimage (continuous_const.mul continuous_id)
  have hI'_ord : I'.OrdConnected := preimage_ordConnected_pm hX.ordConnected hσ
  have hI'_ne : I'.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hX.nonempty
    exact ⟨σ * u₀, by
      change σ * (σ * u₀) ∈ I
      rw [← mul_assoc, hσsq, one_mul]
      exact hu₀⟩
  have hX₁_sm : ContDiffOn ℝ ∞ X₁ I' :=
    hX.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hs ↦ hs
  have hX₁_d : ∀ s ∈ I', deriv X₁ s = σ • deriv Xtilde (σ * s) := fun s hs ↦ by
    have hd := (hX.hasDerivAt_X hs).scomp s (by simpa using (hasDerivAt_id s).const_mul σ)
    simpa only [X₁, Function.comp_def] using hd.deriv
  have hX₁_sp : IsSpacelikeCurveOn X₁ I' :=
    IsSpacelikeCurveOn.mk hI'_open hI'_ord hI'_ne hX₁_sm (fun _ hs ↦ hX.mem_posLightCone hs)
      fun s hs ↦ by
        rw [hX₁_d s hs, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
          ← mul_assoc, hσsq, one_mul]
        exact hX.inner_deriv_pos hs
  have hX₁_U : IsUnitSpeedOn X₁ I' := isUnitSpeedOn_iff.mpr fun s hs ↦ by
    rw [hX₁_d s hs, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
      ← mul_assoc, hσsq, one_mul, isUnitSpeedOn_iff.mp hU _ hs]
  have hX₁_frame : ∀ s ∈ I',
      unitTangent X₁ s = σ • unitTangent Xtilde (σ * s) ∧
      curvature X₁ s = curvature Xtilde (σ * s) ∧
      assocCurve X₁ s = assocCurve Xtilde (σ * s) := fun s hs ↦ by
    have hT_ev : ∀ t ∈ I', unitTangent X₁ t = σ • unitTangent Xtilde (σ * t) := fun t ht ↦ by
      rw [unitTangent_def, hX₁_d t ht, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        ← mul_assoc, hσsq, one_mul, unitTangent_def, smul_smul, mul_comm _ σ, ← smul_smul]
    have hTs := hT_ev s hs
    have hT_nhds : unitTangent X₁ =ᶠ[𝓝 s] fun t ↦ σ • unitTangent Xtilde (σ * t) := by
      filter_upwards [hI'_open.mem_nhds hs] with t ht; exact hT_ev t ht
    have hdT_X : HasDerivAt (unitTangent Xtilde) (deriv (unitTangent Xtilde) (σ * s)) (σ * s) :=
      ((contDiffOn_unitTangent_of_isSpacelike hX).differentiableOn (by simp) (σ * s)
        hs).differentiableAt (hX.isOpen.mem_nhds hs) |>.hasDerivAt
    have hdT₁ : deriv (unitTangent X₁) s = σ ^ 2 • deriv (unitTangent Xtilde) (σ * s) := by
      have hd := (hdT_X.scomp s (by simpa using (hasDerivAt_id s).const_mul σ)).const_smul σ
      have hd₁ : HasDerivAt (unitTangent X₁)
          (σ • (σ • deriv (unitTangent Xtilde) (σ * s))) s :=
        hd.congr_of_eventuallyEq hT_nhds
      simpa only [smul_smul, pow_two] using hd₁.deriv
    have harc₁ : arcDerivUnitTangent X₁ s = arcDerivUnitTangent Xtilde (σ * s) := by
      rw [arcDerivUnitTangent_def, hX₁_d s hs, minkowski3Inner_smul_left,
        minkowski3Inner_smul_right, ← mul_assoc, hσsq, one_mul, hdT₁, smul_smul,
        show σ ^ 2 = 1 by nlinarith [hσsq], mul_one, arcDerivUnitTangent_def]
    have hk₁ : curvature X₁ s = curvature Xtilde (σ * s) := by
      rw [curvature_def, harc₁, curvature_def]
    refine ⟨hTs, hk₁, ?_⟩
    rw [assocCurve_def, hk₁, harc₁, assocCurve_def]
  have hQinv := isPosLightConeIsometry_inv hQ
  have hX_sp : IsSpacelikeCurveOn X I' := by
    simpa [X, X₁] using isSpacelikeCurveOn_smul_o13 hX₁_sp one_pos hQinv
  have hX_U : IsUnitSpeedOn X I' := isUnitSpeedOn_iff.mpr fun s hs ↦ by
    let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap
    have hd : deriv X s = ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (deriv X₁ s) := by
      simpa [X, X₁, L, Function.comp_def] using
        (L.hasFDerivAt.comp_hasDerivAt s (hX₁_sp.hasDerivAt_X hs)).deriv
    rw [hd, o13_apply_inner, isUnitSpeedOn_iff.mp hX₁_U s hs]
  refine ⟨hX_sp, hX_U, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨hT, _, _, _⟩ := frame_smul_o13 hX₁_sp one_pos Q⁻¹ hs
    rw [show X = fun t ↦ (1 : ℝ) • ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X₁ t) by
      ext t i; simp [X, X₁]]
    rw [hT, (hX₁_frame s hs).1, map_smul]
  · obtain ⟨_, _, hk, _⟩ := frame_smul_o13 hX₁_sp one_pos Q⁻¹ hs
    rw [show X = fun t ↦ (1 : ℝ) • ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X₁ t) by
      ext t i; simp [X, X₁]]
    rw [hk, one_pow, div_one, (hX₁_frame s hs).2.1]
  · obtain ⟨_, _, _, hY⟩ := frame_smul_o13 hX₁_sp one_pos Q⁻¹ hs
    rw [show X = fun t ↦ (1 : ℝ) • ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X₁ t) by
      ext t i; simp [X, X₁]]
    rw [hY, inv_one, one_smul, (hX₁_frame s hs).2.2]

private lemma curvature_endpoint_trichotomy {a c : ℝ} (ha : 0 < a) {X : ℝ → Fin 3 → ℝ}
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) (hk : ∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) :
    (Tendsto (fun s ↦ |curvature X s|) (leftEnd I) atTop ∨
      Tendsto (curvature X) (leftEnd I) (𝓝 0) ∨
      Tendsto (curvature X) (leftEnd I) (𝓝 c)) ∧
    (Tendsto (fun s ↦ |curvature X s|) (rightEnd I) atTop ∨
      Tendsto (curvature X) (rightEnd I) (𝓝 0) ∨
      Tendsto (curvature X) (rightEnd I) (𝓝 c)) := by
  have hord := hX.ordConnected
  have hne := hX.nonempty
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · obtain ⟨hHC, hS⟩ := cor_c5_6_9 hX ha hc hmax hnontriv h0 hk
    rcases h0 with h0HC | h0S
    · obtain ⟨_, hnb, htop, hleft⟩ := hHC h0HC
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · rcases hleft with h | ⟨_, hnb_l, hbot⟩
        · exact Or.inl (tendsto_abs_atTop_atTop.comp h)
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inl hbot)
      · rw [rightEnd_eq_atTop hord hne hnb]; exact htop
    · obtain ⟨hl, hr⟩ := hS h0S
      refine ⟨?_, ?_⟩
      · rcases hl with h | ⟨_, hnb_l, hbot⟩
        · exact Or.inl h
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inl hbot)
      · rcases hr with h | ⟨_, hnb_r, htop⟩
        · exact Or.inl h
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inl htop)
  · have hk' : ∀ s ∈ I, curvature X s = a * (ψ s).2.1 := fun s hs ↦ by
      simpa only [zero_add] using hk s hs
    obtain ⟨hHC, hS⟩ := cor_c3_4 hX ha hmax hnontriv h0 hk'
    rcases h0 with h0HC | h0S
    · obtain ⟨_, hnb, hl, hr⟩ := hHC h0HC
      exact ⟨Or.inl (tendsto_abs_atTop_atTop.comp hl),
        Or.inr (Or.inl (by rw [rightEnd_eq_atTop hord hne hnb]; exact hr))⟩
    · obtain ⟨hl, hr⟩ := hS h0S
      refine ⟨?_, ?_⟩
      · rcases hl with h | ⟨_, hnb_l, hbot⟩
        · exact Or.inl (tendsto_abs_atTop_atTop.comp h)
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inl hbot)
      · rcases hr with h | ⟨_, hnb_r, htop⟩
        · exact Or.inl (tendsto_abs_atTop_atTop.comp h)
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inl htop)
  · obtain ⟨hH, hCS⟩ := cor_c10_11_12 hX ha hc hmax hnontriv h0 hk
    rcases h0 with (h0H | h0C) | h0S
    · obtain ⟨_, hnb, hl, hr⟩ := hH h0H
      exact ⟨Or.inl (tendsto_abs_atTop_atTop.comp hl),
        Or.inr (Or.inl (by rw [rightEnd_eq_atTop hord hne hnb]; exact hr))⟩
    · obtain ⟨hl, hr⟩ := hCS (Or.inl h0C)
      refine ⟨?_, ?_⟩
      · rcases hl with h | ⟨_, hnb_l, hbot0 | hbotc⟩
        · exact Or.inl h
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inl hbot0)
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inr hbotc)
      · rcases hr with h | ⟨_, hnb_r, htop0 | htopc⟩
        · exact Or.inl h
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inl htop0)
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inr htopc)
    · obtain ⟨hl, hr⟩ := hCS (Or.inr h0S)
      refine ⟨?_, ?_⟩
      · rcases hl with h | ⟨_, hnb_l, hbot0 | hbotc⟩
        · exact Or.inl h
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inl hbot0)
        · rw [leftEnd_eq_atBot hord hne hnb_l]; exact Or.inr (Or.inr hbotc)
      · rcases hr with h | ⟨_, hnb_r, htop0 | htopc⟩
        · exact Or.inl h
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inl htop0)
        · rw [rightEnd_eq_atTop hord hne hnb_r]; exact Or.inr (Or.inr htopc)

private lemma open_interval_sub_structure {I Z K : Set ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) (hZ_fin : Z.Finite) (hZ_sub : Z ⊆ I)
    (hK : K ∈ connectedComponentIn (I \ Z) '' (I \ Z)) :
    IsOpen K ∧ K.OrdConnected ∧ K.Nonempty ∧ K ⊆ I \ Z ∧
    ((leftEnd K = leftEnd I) ∨ (∃ a ∈ Z, leftEnd K = 𝓝[>] a)) ∧
    ((rightEnd K = rightEnd I) ∨ (∃ b ∈ Z, rightEnd K = 𝓝[<] b)) := by
  classical
  obtain ⟨u₀, hu₀, rfl⟩ := hK
  let U := I \ Z
  have hU_open : IsOpen U := hI_open.sdiff hZ_fin.isClosed
  have hK_open : IsOpen (connectedComponentIn U u₀) := hU_open.connectedComponentIn
  have hK_conn : IsConnected (connectedComponentIn U u₀) :=
    isConnected_connectedComponentIn_iff.mpr hu₀
  have hK_ord : (connectedComponentIn U u₀).OrdConnected :=
    hK_conn.isPreconnected.ordConnected
  have hK_ne : (connectedComponentIn U u₀).Nonempty := hK_conn.nonempty
  have hK_sub : connectedComponentIn U u₀ ⊆ U := connectedComponentIn_subset U u₀
  let ZL : Set ℝ := Z ∩ Iio u₀
  let ZR : Set ℝ := Z ∩ Ioi u₀
  have hZL_fin : ZL.Finite := hZ_fin.inter_of_left _
  have hZR_fin : ZR.Finite := hZ_fin.inter_of_left _
  have hcc_sub_U : ∀ x y, x ∈ U → y ∈ U →
      (∀ z ∈ Z, ¬ (x ≤ z ∧ z ≤ y)) → x ≤ y → Icc x y ⊆ U := by
    intro x y hx hy hno _ z hz
    exact ⟨hI_ord.out hx.1 hy.1 hz, fun hzZ ↦ hno z hzZ hz⟩
  have hK_eq_iff : ∀ v ∈ U, v ∈ connectedComponentIn U u₀ ↔
      (∀ z ∈ ZL, z < v) ∧ (∀ z ∈ ZR, v < z) := by
    intro v hv
    constructor
    · intro hvK
      have hseg : Icc (min u₀ v) (max u₀ v) ⊆ U := by
        rcases le_total u₀ v with h | h
        · rw [min_eq_left h, max_eq_right h]
          exact (hK_ord.out (mem_connectedComponentIn hu₀) hvK).trans hK_sub
        · rw [min_eq_right h, max_eq_left h]
          exact (hK_ord.out hvK (mem_connectedComponentIn hu₀)).trans hK_sub
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · by_contra hle
        exact (hseg ⟨min_le_iff.mpr (Or.inr (not_lt.mp hle)),
          le_max_iff.mpr (Or.inl hz.2.le)⟩).2 hz.1
      · by_contra hle
        exact (hseg ⟨min_le_iff.mpr (Or.inl hz.2.le),
          le_max_iff.mpr (Or.inr (not_lt.mp hle))⟩).2 hz.1
    · rintro ⟨hL, hR⟩
      have hseg : Icc (min u₀ v) (max u₀ v) ⊆ U := by
        rcases le_total u₀ v with huv | hvu
        · rw [min_eq_left huv, max_eq_right huv]
          refine hcc_sub_U u₀ v hu₀ hv (fun z hzZ hz ↦ ?_) huv
          have hne_z : z ≠ u₀ := fun h ↦ hu₀.2 (h ▸ hzZ)
          rcases lt_or_gt_of_ne hne_z with hzu | huz
          · linarith [hL z ⟨hzZ, hzu⟩]
          · linarith [hR z ⟨hzZ, huz⟩, hz.2]
        · rw [min_eq_right hvu, max_eq_left hvu]
          refine hcc_sub_U v u₀ hv hu₀ (fun z hzZ hz ↦ ?_) hvu
          have hne_z : z ≠ u₀ := fun h ↦ hu₀.2 (h ▸ hzZ)
          rcases lt_or_gt_of_ne hne_z with hzu | huz
          · linarith [hL z ⟨hzZ, hzu⟩, hz.1]
          · linarith [hR z ⟨hzZ, huz⟩]
      exact (isPreconnected_Icc.subset_connectedComponentIn
        ⟨min_le_left _ _, le_max_left _ _⟩ hseg) ⟨min_le_right _ _, le_max_right _ _⟩
  have hleft_end : (leftEnd (connectedComponentIn U u₀) = leftEnd I) ∨
      (∃ a ∈ Z, leftEnd (connectedComponentIn U u₀) = 𝓝[>] a) := by
    by_cases hL : ZL.Nonempty
    · right
      let a := hZL_fin.toFinset.max' (by simpa [ZL] using hL)
      have ha_mem : a ∈ ZL := hZL_fin.mem_toFinset.mp (Finset.max'_mem _ _)
      have ha_max : ∀ z ∈ ZL, z ≤ a := fun z hz ↦
        Finset.le_max' _ z (hZL_fin.mem_toFinset.mpr hz)
      have ha_lt : a < u₀ := ha_mem.2
      have haI : a ∈ I := hZ_sub ha_mem.1
      have hK_Ioo : Ioo a u₀ ⊆ connectedComponentIn U u₀ := by
        intro v hv
        have hvI : v ∈ I := hI_ord.out haI hu₀.1 ⟨hv.1.le, hv.2.le⟩
        have hvZ : v ∉ Z := fun hvZ ↦ by linarith [ha_max v ⟨hvZ, hv.2⟩, hv.1]
        exact (hK_eq_iff v ⟨hvI, hvZ⟩).mpr ⟨fun z hz ↦ (ha_max z hz).trans_lt hv.1,
          fun z hz ↦ hv.2.trans hz.2⟩
      have hsub_K : connectedComponentIn U u₀ ⊆ Ioi a := fun v hv ↦
        (hK_eq_iff v (hK_sub hv)).mp hv |>.1 a ha_mem
      refine ⟨a, ha_mem.1, le_antisymm ?_ ?_⟩
      · rw [(nhdsGT_basis a).ge_iff]
        intro b hab
        let r := min u₀ b
        have hr_mem : r ∈ connectedComponentIn U u₀ := by
          rcases lt_or_ge b u₀ with h | h
          · simp only [r, min_eq_right h.le]; exact hK_Ioo ⟨hab, h⟩
          · simp only [r, min_eq_left h]; exact mem_connectedComponentIn hu₀
        refine (leftEnd_hasBasis hK_ne).mem_iff.mpr ⟨r, hr_mem, fun x hx ↦ ?_⟩
        exact ⟨hsub_K hx.1, hx.2.trans_le (min_le_right _ _)⟩
      · rw [leftEnd_def (connectedComponentIn U u₀)]
        refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
        have har : a < r := hsub_K hr
        filter_upwards [Ioo_mem_nhdsGT (lt_min ha_lt har)] with x hx
        have hx_min : x < min u₀ r := hx.2
        have hxK : x ∈ connectedComponentIn U u₀ :=
          hK_Ioo ⟨hx.1, hx_min.trans_le (min_le_left _ _)⟩
        exact ⟨hxK, hx_min.trans_le (min_le_right _ _)⟩
    · left
      have hL_empty : ZL = ∅ := Set.not_nonempty_iff_eq_empty.mp hL
      have hIio_sub : I ∩ Iic u₀ ⊆ connectedComponentIn U u₀ := fun v hv ↦ by
        have hvZ : v ∉ Z := fun hvZ ↦ by
          rcases eq_or_lt_of_le hv.2 with rfl | hlt
          · exact hu₀.2 hvZ
          · have : v ∈ ZL := ⟨hvZ, hlt⟩; rw [hL_empty] at this; exact this
        refine (hK_eq_iff v ⟨hv.1, hvZ⟩).mpr ⟨fun z hz ↦ ?_, fun z hz ↦ hv.2.trans_lt hz.2⟩
        rw [hL_empty] at hz; exact False.elim hz
      refine le_antisymm ?_ ?_
      · rw [(leftEnd_hasBasis ⟨u₀, hu₀.1⟩).ge_iff]
        intro r hr
        have hr_min := min_le_left r u₀
        have hminI : min r u₀ ∈ I := by
          rcases le_total r u₀ with h | h <;> simp [h, hr, hu₀.1]
        have hminK : min r u₀ ∈ connectedComponentIn U u₀ :=
          hIio_sub ⟨hminI, min_le_right _ _⟩
        exact (leftEnd_hasBasis hK_ne).mem_iff.mpr
          ⟨min r u₀, hminK, fun x hx ↦ ⟨(hK_sub hx.1).1, hx.2.trans_le hr_min⟩⟩
      · rw [leftEnd_def (connectedComponentIn U u₀)]
        refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
        have hrI : r ∈ I := (hK_sub hr).1
        have hminI : min r u₀ ∈ I := by
          rcases le_total r u₀ with h | h <;> simp [h, hrI, hu₀.1]
        exact (leftEnd_hasBasis ⟨u₀, hu₀.1⟩).mem_iff.mpr
          ⟨min r u₀, hminI, fun x hx ↦
            ⟨hIio_sub ⟨hx.1, (hx.2.trans_le (min_le_right _ _)).le⟩,
             hx.2.trans_le (min_le_left _ _)⟩⟩
  have hright_end : (rightEnd (connectedComponentIn U u₀) = rightEnd I) ∨
      (∃ b ∈ Z, rightEnd (connectedComponentIn U u₀) = 𝓝[<] b) := by
    by_cases hR : ZR.Nonempty
    · right
      let b := hZR_fin.toFinset.min' (by simpa [ZR] using hR)
      have hb_mem : b ∈ ZR := hZR_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      have hb_min : ∀ z ∈ ZR, b ≤ z := fun z hz ↦
        Finset.min'_le _ z (hZR_fin.mem_toFinset.mpr hz)
      have hb_gt : u₀ < b := hb_mem.2
      have hbI : b ∈ I := hZ_sub hb_mem.1
      have hK_Ioo : Ioo u₀ b ⊆ connectedComponentIn U u₀ := by
        intro v hv
        have hvI : v ∈ I := hI_ord.out hu₀.1 hbI ⟨hv.1.le, hv.2.le⟩
        have hvZ : v ∉ Z := fun hvZ ↦ by linarith [hb_min v ⟨hvZ, hv.1⟩, hv.2]
        exact (hK_eq_iff v ⟨hvI, hvZ⟩).mpr ⟨fun z hz ↦ hz.2.trans hv.1,
          fun z hz ↦ hv.2.trans_le (hb_min z hz)⟩
      have hsub_K : connectedComponentIn U u₀ ⊆ Iio b := fun v hv ↦
        (hK_eq_iff v (hK_sub hv)).mp hv |>.2 b hb_mem
      refine ⟨b, hb_mem.1, le_antisymm ?_ ?_⟩
      · rw [(nhdsLT_basis b).ge_iff]
        intro a hab
        let r := max u₀ a
        have hr_mem : r ∈ connectedComponentIn U u₀ := by
          rcases lt_or_ge u₀ a with h | h
          · simp only [r, max_eq_right h.le]; exact hK_Ioo ⟨h, hab⟩
          · simp only [r, max_eq_left h]; exact mem_connectedComponentIn hu₀
        refine (rightEnd_hasBasis hK_ne).mem_iff.mpr ⟨r, hr_mem, fun x hx ↦ ?_⟩
        exact ⟨(le_max_right u₀ a).trans_lt hx.2, hsub_K hx.1⟩
      · rw [rightEnd_def (connectedComponentIn U u₀)]
        refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
        have hrb : r < b := hsub_K hr
        filter_upwards [Ioo_mem_nhdsLT (max_lt hb_gt hrb)] with x hx
        have hx_max : max u₀ r < x := hx.1
        have hxK : x ∈ connectedComponentIn U u₀ :=
          hK_Ioo ⟨(le_max_left _ _).trans_lt hx_max, hx.2⟩
        exact ⟨hxK, (le_max_right _ _).trans_lt hx_max⟩
    · left
      have hR_empty : ZR = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
      have hIci_sub : I ∩ Ici u₀ ⊆ connectedComponentIn U u₀ := fun v hv ↦ by
        have hvZ : v ∉ Z := fun hvZ ↦ by
          rcases eq_or_lt_of_le hv.2 with rfl | hlt
          · exact hu₀.2 hvZ
          · have : v ∈ ZR := ⟨hvZ, hlt⟩; rw [hR_empty] at this; exact this
        refine (hK_eq_iff v ⟨hv.1, hvZ⟩).mpr ⟨fun z hz ↦ hz.2.trans_le hv.2, fun z hz ↦ ?_⟩
        rw [hR_empty] at hz; exact False.elim hz
      refine le_antisymm ?_ ?_
      · rw [(rightEnd_hasBasis ⟨u₀, hu₀.1⟩).ge_iff]
        intro r hr
        have hmaxI : max r u₀ ∈ I := by
          rcases le_total r u₀ with h | h <;> simp [h, hr, hu₀.1]
        have hmaxK : max r u₀ ∈ connectedComponentIn U u₀ :=
          hIci_sub ⟨hmaxI, le_max_right _ _⟩
        exact (rightEnd_hasBasis hK_ne).mem_iff.mpr
          ⟨max r u₀, hmaxK, fun x hx ↦ ⟨(hK_sub hx.1).1, (le_max_left _ _).trans_lt hx.2⟩⟩
      · rw [rightEnd_def (connectedComponentIn U u₀)]
        refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
        have hrI : r ∈ I := (hK_sub hr).1
        have hmaxI : max r u₀ ∈ I := by
          rcases le_total r u₀ with h | h <;> simp [h, hrI, hu₀.1]
        exact (rightEnd_hasBasis ⟨u₀, hu₀.1⟩).mem_iff.mpr
          ⟨max r u₀, hmaxI, fun x hx ↦
            ⟨hIci_sub ⟨hx.1, (le_max_right _ _).trans hx.2.le⟩,
             (le_max_left _ _).trans_lt hx.2⟩⟩
  exact ⟨hK_open, hK_ord, hK_ne, hK_sub, hleft_end, hright_end⟩

private lemma components_ncard_le_succ {I Z : Set ℝ} (hI_ord : I.OrdConnected)
    (hZ_fin : Z.Finite) :
    let U := I \ Z
    (connectedComponentIn U '' U).Finite ∧
      (connectedComponentIn U '' U).ncard ≤ Z.ncard + 1 := by
  classical
  intro U
  let φ : Set ℝ → ℕ := fun K ↦
    if hK : K.Nonempty then (hZ_fin.toFinset.filter (· < hK.some)).card else 0
  have hmaps : MapsTo φ (connectedComponentIn U '' U)
      (↑(Finset.range (hZ_fin.toFinset.card + 1))) := by
    rintro K ⟨u, hu, rfl⟩
    have hK_ne : (connectedComponentIn U u).Nonempty := ⟨u, mem_connectedComponentIn hu⟩
    simp only [φ, hK_ne, ↓reduceDIte, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hinj : InjOn φ (connectedComponentIn U '' U) := by
    rintro K₁ ⟨u₁, hu₁, rfl⟩ K₂ ⟨u₂, hu₂, rfl⟩ hφ
    have h1_ne : (connectedComponentIn U u₁).Nonempty := ⟨u₁, mem_connectedComponentIn hu₁⟩
    have h2_ne : (connectedComponentIn U u₂).Nonempty := ⟨u₂, mem_connectedComponentIn hu₂⟩
    let x₁ := h1_ne.some
    let x₂ := h2_ne.some
    have hx₁ : x₁ ∈ connectedComponentIn U u₁ := h1_ne.some_mem
    have hx₂ : x₂ ∈ connectedComponentIn U u₂ := h2_ne.some_mem
    have hK₁_eq : connectedComponentIn U u₁ = connectedComponentIn U x₁ :=
      connectedComponentIn_eq hx₁
    have hK₂_eq : connectedComponentIn U u₂ = connectedComponentIn U x₂ :=
      connectedComponentIn_eq hx₂
    have hcard : (hZ_fin.toFinset.filter (· < x₁)).card =
        (hZ_fin.toFinset.filter (· < x₂)).card := by
      simpa only [φ, h1_ne, h2_ne, ↓reduceDIte] using hφ
    have hsame : Icc (min x₁ x₂) (max x₁ x₂) ⊆ U := by
      have hx₁U : x₁ ∈ U := connectedComponentIn_subset U u₁ hx₁
      have hx₂U : x₂ ∈ U := connectedComponentIn_subset U u₂ hx₂
      refine fun t ht ↦ ⟨?_, fun htZ ↦ ?_⟩
      · rcases le_total x₁ x₂ with h | h
        · rw [min_eq_left h, max_eq_right h] at ht
          exact hI_ord.out hx₁U.1 hx₂U.1 ht
        · rw [min_eq_right h, max_eq_left h] at ht
          exact hI_ord.out hx₂U.1 hx₁U.1 ht
      · rcases le_total x₁ x₂ with h | h
        · rw [min_eq_left h, max_eq_right h] at ht
          have hsub : hZ_fin.toFinset.filter (· < x₁) ⊆ hZ_fin.toFinset.filter (· < x₂) :=
            fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              (Finset.mem_filter.mp hz).2.trans_le h⟩
          have heq_set := Finset.eq_of_subset_of_card_le hsub hcard.ge
          have ht_ne : t ≠ x₂ := fun htx ↦ hx₂U.2 (htx ▸ htZ)
          have ht_lt : t < x₂ := lt_of_le_of_ne ht.2 ht_ne
          have ht_in : t ∈ hZ_fin.toFinset.filter (· < x₂) :=
            Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr htZ, ht_lt⟩
          rw [← heq_set] at ht_in
          linarith [(Finset.mem_filter.mp ht_in).2, ht.1]
        · rw [min_eq_right h, max_eq_left h] at ht
          have hsub : hZ_fin.toFinset.filter (· < x₂) ⊆ hZ_fin.toFinset.filter (· < x₁) :=
            fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              (Finset.mem_filter.mp hz).2.trans_le h⟩
          have heq_set := Finset.eq_of_subset_of_card_le hsub hcard.le
          have ht_ne : t ≠ x₁ := fun htx ↦ hx₁U.2 (htx ▸ htZ)
          have ht_lt : t < x₁ := lt_of_le_of_ne ht.2 ht_ne
          have ht_in : t ∈ hZ_fin.toFinset.filter (· < x₁) :=
            Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr htZ, ht_lt⟩
          rw [← heq_set] at ht_in
          linarith [(Finset.mem_filter.mp ht_in).2, ht.1]
    have hcomp_eq : connectedComponentIn U x₁ = connectedComponentIn U x₂ :=
      connectedComponentIn_eq (isPreconnected_Icc.subset_connectedComponentIn
        ⟨min_le_left _ _, le_max_left _ _⟩ hsame ⟨min_le_right _ _, le_max_right _ _⟩)
    exact hK₁_eq.trans (hcomp_eq.trans hK₂_eq.symm)
  have hfin_rng : (↑(Finset.range (hZ_fin.toFinset.card + 1)) : Set ℕ).Finite :=
    Finset.finite_toSet _
  let S := connectedComponentIn U '' U
  let T : Set ℕ := ↑(Finset.range (hZ_fin.toFinset.card + 1))
  let f : S → T := fun K ↦ ⟨φ K, hmaps K.2⟩
  have hf_inj : Function.Injective f := fun K₁ K₂ h ↦
    Subtype.ext (hinj K₁.2 K₂.2 (congrArg Subtype.val h))
  have : Finite S := Finite.of_injective f hf_inj
  refine ⟨Set.toFinite S, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfin_rng
  rw [Set.ncard_coe_finset, Finset.card_range, ← Set.ncard_eq_toFinset_card Z hZ_fin] at hle
  exact hle

private lemma exists_const_negAssoc_tangent_sign_local {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ u ∈ I, unitTangent (fun v ↦ -assocCurve X v) u = σ • unitTangent X u := by
  have hk_cont : ContinuousOn (curvature X) I :=
    (contDiffOn_curvature_of_isSpacelike hX).continuousOn
  obtain ⟨u₀, hu₀⟩ := hX.nonempty
  let ρ : ℝ → ℝ := fun u ↦ if 0 < curvature X u then 1 else -1
  have hρ_pm : ∀ u ∈ I, ρ u = 1 ∨ ρ u = -1 := fun u _ ↦ by
    by_cases h : 0 < curvature X u <;> simp [ρ, h]
  have hρ_eq : ∀ u ∈ I, ρ u = ρ u₀ := fun u hu ↦ by
    by_contra hne
    have h0 : ∃ w ∈ I, curvature X w = 0 := by
      rcases lt_or_gt_of_ne (hk u hu) with hun | hup <;>
        rcases lt_or_gt_of_ne (hk u₀ hu₀) with hu0n | hu0p
      · have : ρ u = -1 ∧ ρ u₀ = -1 := by simp [ρ, hun.not_gt, hu0n.not_gt]
        exact absurd (this.1.trans this.2.symm) hne
      · rcases le_total u u₀ with hle | hle
        · have hseg := hX.ordConnected.out hu hu₀
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc hle (hk_cont.mono hseg) ⟨hun.le, hu0p.le⟩
          exact ⟨w, hseg hw, hw0⟩
        · have hseg := hX.ordConnected.out hu₀ hu
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc' hle (hk_cont.mono hseg) ⟨hun.le, hu0p.le⟩
          exact ⟨w, hseg hw, hw0⟩
      · rcases le_total u u₀ with hle | hle
        · have hseg := hX.ordConnected.out hu hu₀
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc' hle (hk_cont.mono hseg) ⟨hu0n.le, hup.le⟩
          exact ⟨w, hseg hw, hw0⟩
        · have hseg := hX.ordConnected.out hu₀ hu
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc hle (hk_cont.mono hseg) ⟨hu0n.le, hup.le⟩
          exact ⟨w, hseg hw, hw0⟩
      · have : ρ u = 1 ∧ ρ u₀ = 1 := by simp [ρ, hup, hu0p]
        exact absurd (this.1.trans this.2.symm) hne
    obtain ⟨w, hw, hw0⟩ := h0
    exact hk w hw hw0
  refine ⟨ρ u₀, hρ_pm u₀ hu₀, fun u hu ↦ ?_⟩
  rw [(frame_negAssoc hX hk hu).1]
  change ρ u • unitTangent X u = ρ u₀ • unitTangent X u
  rw [hρ_eq u hu]

private lemma match_region_eq {i : Fin 3} {x y : ℝ × ℝ × ℝ} (h : x = y) :
    (match i with | 0 => y ∈ setH | 1 => y ∈ setC | 2 => y ∈ setS) →
    (match i with | 0 => x ∈ setH | 1 => x ∈ setC | 2 => x ∈ setS) := by
  subst h; exact id

/-! ### 2. Main Existence and Classification Theorem (`Theorem c3t4`) -/

/-- **Theorem `c3t4`** (`\label{c3t4}`, lines 218–222, proof lines 1003–1028):
for every nonzero vector $v \in \mathbb{R}_1^3 \setminus \{0\}$ and constant $c \in \mathbb{R}$,
there is a 2-parameter family of nontrivial self-similar (soliton when $c = 0$) unit-speed
spacelike solutions $X : I' \to Q_+^2$ to the curvature flow, classified into three disjoint
causal classes according to whether $v$ is timelike ($H$), lightlike ($C$), or spacelike ($S$).
Each curve $X$ has at most two curvature zeros, its curvature at each endpoint is either
unbounded or converges to $0$ or $c$, and the dual curve $-Y$ on $\{s \in I' \mid k(s) \neq 0\}$
has at most three connected components, each a self-similar solution to the ICF whose curvature
$1/k$ at each end is unbounded or tends to $0$ or (when $c \neq 0$) $1/c$. -/
theorem thm_c3t4 {v : Fin 3 → ℝ} (hv : v ≠ 0) (c : ℝ) :
    ∃ (Q : O13) (a σ : ℝ) (i : Fin 3),
      IsPosLightConeIsometry Q ∧ 0 < a ∧ (σ = 1 ∨ σ = -1) ∧
      ((TauCeti.Manifold.IsTimelikeVec minkowski3Bilin v ∧ i = 0) ∨
       (TauCeti.Manifold.IsNullVec minkowski3Bilin v ∧ i = 1) ∨
       (TauCeti.Manifold.IsSpacelikeVec minkowski3Bilin v ∧ i = 2)) ∧
      (∀ (ψ₀ : ℝ × ℝ × ℝ),
        (match i with | 0 => ψ₀ ∈ setH | 1 => ψ₀ ∈ setC | 2 => ψ₀ ∈ setS) →
        ¬ ((ψ₀.2.1 = 0 ∧ ψ₀.2.2 = c * ψ₀.1) ∨
           ((ψ₀.2.1 = 1 ∨ ψ₀.2.1 = -1) ∧ c + a * ψ₀.2.1 = 0 ∧ ψ₀.2.2 = 0)) →
        ∃ (X : ℝ → Fin 3 → ℝ) (I' : Set ℝ),
          (0 : ℝ) ∈ I' ∧ IsSpacelikeCurveOn X I' ∧ IsUnitSpeedOn X I' ∧
          minkowski3Inner (X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.1 ∧
          minkowski3Inner (unitTangent X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = σ * ψ₀.2.1 ∧
          minkowski3Inner (assocCurve X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.2.2 ∧
          (∀ s ∈ I', curvature X s = c + minkowski3Inner (unitTangent X s) v) ∧
          IsSelfSimilarCurvatureFlowSol X I' ∧
          (c = 0 → IsSolitonCurvatureFlowSol X I') ∧
          ¬ IsParabolaOn X I' ∧ ¬ IsEllipseOn X I' ∧ ¬ IsHyperbolaOn X I' ∧
          (I' ∩ {s | curvature X s = 0}).Finite ∧
          (I' ∩ {s | curvature X s = 0}).ncard ≤ 2 ∧
          (Tendsto (fun s ↦ |curvature X s|) (leftEnd I') atTop ∨
            Tendsto (curvature X) (leftEnd I') (𝓝 0) ∨
            Tendsto (curvature X) (leftEnd I') (𝓝 c)) ∧
          (Tendsto (fun s ↦ |curvature X s|) (rightEnd I') atTop ∨
            Tendsto (curvature X) (rightEnd I') (𝓝 0) ∨
            Tendsto (curvature X) (rightEnd I') (𝓝 c)) ∧
          (let U := I' \ (I' ∩ {s | curvature X s = 0})
           let W : ℝ → Fin 3 → ℝ := fun s ↦ -assocCurve X s
           (connectedComponentIn U '' U).Finite ∧
           (connectedComponentIn U '' U).ncard ≤ 3 ∧
           ∀ K ∈ connectedComponentIn U '' U,
             IsSpacelikeCurveOn W K ∧
             IsSelfSimilarInverseCurvatureFlowSol W K ∧
             (c = 0 → IsSolitonInverseCurvatureFlowSol W K) ∧
             (∀ s ∈ K, curvature W s = (curvature X s)⁻¹) ∧
             ((c = 0 →
               (Tendsto (fun s ↦ |curvature W s|) (leftEnd K) atTop ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 0)) ∧
               (Tendsto (fun s ↦ |curvature W s|) (rightEnd K) atTop ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 0))) ∧
              (c ≠ 0 →
               (Tendsto (fun s ↦ |curvature W s|) (leftEnd K) atTop ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 0) ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 c⁻¹)) ∧
               (Tendsto (fun s ↦ |curvature W s|) (rightEnd K) atTop ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 0) ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 c⁻¹)))))) ∧
      (match i with
      | 0 => ∀ α₀ τ₀ : ℝ, α₀ < 0 → (τ₀ ≠ 0 ∨ 2 * c * α₀ ^ 2 ≠ -1) →
          let ψ₀ := (α₀, τ₀, (-1 - τ₀ ^ 2) / (2 * α₀))
          ψ₀ ∈ setH ∧
          ¬ ((ψ₀.2.1 = 0 ∧ ψ₀.2.2 = c * ψ₀.1) ∨
             ((ψ₀.2.1 = 1 ∨ ψ₀.2.1 = -1) ∧ c + a * ψ₀.2.1 = 0 ∧ ψ₀.2.2 = 0))
      | 1 => ∀ α₀ τ₀ : ℝ, α₀ < 0 → (τ₀ ≠ 0 ∨ c ≠ 0) →
          let ψ₀ := (α₀, τ₀, -(τ₀ ^ 2) / (2 * α₀))
          ψ₀ ∈ setC ∧
          ¬ ((ψ₀.2.1 = 0 ∧ ψ₀.2.2 = c * ψ₀.1) ∨
             ((ψ₀.2.1 = 1 ∨ ψ₀.2.1 = -1) ∧ c + a * ψ₀.2.1 = 0 ∧ ψ₀.2.2 = 0))
      | 2 => ∀ α₀ τ₀ : ℝ, α₀ ≠ 0 → τ₀ ≠ 0 → τ₀ ^ 2 ≠ 1 →
          let ψ₀ := (α₀, τ₀, (1 - τ₀ ^ 2) / (2 * α₀))
          ψ₀ ∈ setS ∧
          ¬ ((ψ₀.2.1 = 0 ∧ ψ₀.2.2 = c * ψ₀.1) ∨
             ((ψ₀.2.1 = 1 ∨ ψ₀.2.1 = -1) ∧ c + a * ψ₀.2.1 = 0 ∧ ψ₀.2.2 = 0))) := by
  obtain ⟨Q, hQ, a, σ, ha, hσ, horb⟩ := exists_posLightConeIsometry_map_eq hv
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have core : ∀ (i : Fin 3),
      (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (σ * a) • canonicalEi i →
      ∀ (ψ₀ : ℝ × ℝ × ℝ),
        (match i with | 0 => ψ₀ ∈ setH | 1 => ψ₀ ∈ setC | 2 => ψ₀ ∈ setS) →
        ¬ ((ψ₀.2.1 = 0 ∧ ψ₀.2.2 = c * ψ₀.1) ∨
           ((ψ₀.2.1 = 1 ∨ ψ₀.2.1 = -1) ∧ c + a * ψ₀.2.1 = 0 ∧ ψ₀.2.2 = 0)) →
        ∃ (X : ℝ → Fin 3 → ℝ) (I' : Set ℝ),
          (0 : ℝ) ∈ I' ∧ IsSpacelikeCurveOn X I' ∧ IsUnitSpeedOn X I' ∧
          minkowski3Inner (X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.1 ∧
          minkowski3Inner (unitTangent X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = σ * ψ₀.2.1 ∧
          minkowski3Inner (assocCurve X 0)
            (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.2.2 ∧
          (∀ s ∈ I', curvature X s = c + minkowski3Inner (unitTangent X s) v) ∧
          IsSelfSimilarCurvatureFlowSol X I' ∧
          (c = 0 → IsSolitonCurvatureFlowSol X I') ∧
          ¬ IsParabolaOn X I' ∧ ¬ IsEllipseOn X I' ∧ ¬ IsHyperbolaOn X I' ∧
          (I' ∩ {s | curvature X s = 0}).Finite ∧
          (I' ∩ {s | curvature X s = 0}).ncard ≤ 2 ∧
          (Tendsto (fun s ↦ |curvature X s|) (leftEnd I') atTop ∨
            Tendsto (curvature X) (leftEnd I') (𝓝 0) ∨
            Tendsto (curvature X) (leftEnd I') (𝓝 c)) ∧
          (Tendsto (fun s ↦ |curvature X s|) (rightEnd I') atTop ∨
            Tendsto (curvature X) (rightEnd I') (𝓝 0) ∨
            Tendsto (curvature X) (rightEnd I') (𝓝 c)) ∧
          (let U := I' \ (I' ∩ {s | curvature X s = 0})
           let W : ℝ → Fin 3 → ℝ := fun s ↦ -assocCurve X s
           (connectedComponentIn U '' U).Finite ∧
           (connectedComponentIn U '' U).ncard ≤ 3 ∧
           ∀ K ∈ connectedComponentIn U '' U,
             IsSpacelikeCurveOn W K ∧
             IsSelfSimilarInverseCurvatureFlowSol W K ∧
             (c = 0 → IsSolitonInverseCurvatureFlowSol W K) ∧
             (∀ s ∈ K, curvature W s = (curvature X s)⁻¹) ∧
             ((c = 0 →
               (Tendsto (fun s ↦ |curvature W s|) (leftEnd K) atTop ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 0)) ∧
               (Tendsto (fun s ↦ |curvature W s|) (rightEnd K) atTop ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 0))) ∧
              (c ≠ 0 →
               (Tendsto (fun s ↦ |curvature W s|) (leftEnd K) atTop ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 0) ∨
                 Tendsto (curvature W) (leftEnd K) (𝓝 c⁻¹)) ∧
               (Tendsto (fun s ↦ |curvature W s|) (rightEnd K) atTop ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 0) ∨
                 Tendsto (curvature W) (rightEnd K) (𝓝 c⁻¹))))) := by
    intro i hQv ψ₀ hψ₀ hnontriv_init
    obtain ⟨I, ψ, hψ_init, hmax⟩ := exists_maximalSsSol a c ψ₀
    have h0_all : ψ 0 ∈ setH ∪ setC ∪ setS := by
      rw [hψ_init]; fin_cases i
      · exact Or.inl (Or.inl hψ₀)
      · exact Or.inl (Or.inr hψ₀)
      · exact Or.inr hψ₀
    have hψ₀_reg := match_region_eq hψ_init hψ₀
    have hnontriv : ¬ IsTrivialSsSol ψ I := fun htriv ↦ by
      obtain ⟨b, hb⟩ := isTrivialSsSol_iff.mp htriv
      obtain ⟨⟨hb_mem, _⟩, hb0, hb1⟩ := lem_tri hmax h0_all hb
      rcases hb_mem with rfl | rfl | rfl
      · obtain ⟨_, hc0, h_all, _⟩ := hb1 (by norm_num)
        have htri := h_all 0
        rw [hψ_init] at htri
        have hτ : ψ₀.2.1 = -1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) htri
        have hη : ψ₀.2.2 = 0 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) htri
        exact hnontriv_init (Or.inr ⟨Or.inr hτ, by simpa [hτ] using hc0, hη⟩)
      · obtain ⟨h_all, _, _, _⟩ := hb0 rfl
        have htri := h_all 0
        rw [hψ_init] at htri
        have hτ : ψ₀.2.1 = 0 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) htri
        have hη : ψ₀.2.2 = c * ψ₀.1 := by
          simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) htri
        exact hnontriv_init (Or.inl ⟨hτ, hη⟩)
      · obtain ⟨_, hc0, h_all, _⟩ := hb1 (by norm_num)
        have htri := h_all 0
        rw [hψ_init] at htri
        have hτ : ψ₀.2.1 = 1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) htri
        have hη : ψ₀.2.2 = 0 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) htri
        exact hnontriv_init (Or.inr ⟨Or.inl hτ, by simpa [hτ] using hc0, hη⟩)
    obtain ⟨Xtilde, hXt_sp, hXt_U, _, hk_Xt, hcoords_Xt⟩ :=
      prop_c4p2 i ha hmax.isSsSolOn hψ₀_reg
    obtain ⟨hXt_sp', hXt_U', hT_X, hk_X, hY_X⟩ :=
      pullback_curve_of_posIso hXt_sp hXt_U hQ hσ
    let X : ℝ → Fin 3 → ℝ :=
      fun s ↦ ((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Xtilde (σ * s))
    let I' : Set ℝ := (fun s ↦ σ * s) ⁻¹' I
    have h0I' : (0 : ℝ) ∈ I' := by change σ * 0 ∈ I; simp [hmax.isSsSolOn.zero_mem]
    have hcoords_X :
        minkowski3Inner (X 0)
          (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.1 ∧
        minkowski3Inner (unitTangent X 0)
          (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = σ * ψ₀.2.1 ∧
        minkowski3Inner (assocCurve X 0)
          (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (canonicalEi i)) = ψ₀.2.2 := by
      have hc0 := hcoords_Xt 0 hmax.isSsSolOn.zero_mem
      rw [hψ_init] at hc0
      refine ⟨?_, ?_, ?_⟩
      · simpa only [X, mul_zero, o13_apply_inner] using hc0.1
      · rw [hT_X 0 h0I', mul_zero, minkowski3Inner_smul_left, o13_apply_inner, hc0.2.1]
      · rw [hY_X 0 h0I', mul_zero, o13_apply_inner]; exact hc0.2.2
    have hk_v : ∀ s ∈ I', curvature X s = c + minkowski3Inner (unitTangent X s) v := by
      intro s hs
      rw [hk_X s hs, hk_Xt (σ * s) hs, hT_X s hs, minkowski3Inner_smul_left]
      have hT_eq : minkowski3Inner (((Q⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
          (unitTangent Xtilde (σ * s))) v =
          minkowski3Inner (unitTangent Xtilde (σ * s))
            ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v) := by
        rw [← o13_apply_inner Q]
        simp only [o13_inv_apply, LinearEquiv.apply_symm_apply]
      rw [hT_eq, hQv, minkowski3Inner_smul_right, (hcoords_Xt (σ * s) hs).2.1]
      have h2 : σ * ((σ * a) * (ψ (σ * s)).2.1) = (σ * σ) * a * (ψ (σ * s)).2.1 := by ring
      rw [h2, hσsq, one_mul]
    have hCF : IsSelfSimilarCurvatureFlowSol X I' :=
      (thm_c3t2 hXt_sp').1.mpr ⟨v, c, hv, hk_v⟩
    have hSol : c = 0 → IsSolitonCurvatureFlowSol X I' := fun hc0 ↦
      (thm_c3t2_soliton hXt_sp').mpr ⟨v, hv, fun s hs ↦ by
        have h := hk_v s hs; rw [hc0, zero_add] at h; exact h⟩
    have hnot_const : ¬ ∃ k₀ : ℝ, ∀ s ∈ I', curvature X s = k₀ := fun ⟨k₀, hk₀⟩ ↦
      hnontriv (isTrivialSsSol_iff.mpr ⟨(k₀ - c) / a, fun u hu ↦ by
        have hmem : σ * u ∈ I' := by
          change σ * (σ * u) ∈ I; rw [← mul_assoc, hσsq, one_mul]; exact hu
        have h1 := hk₀ (σ * u) hmem
        rw [hk_X (σ * u) hmem, ← mul_assoc, hσsq, one_mul, hk_Xt u hu] at h1
        field_simp [ha.ne']; linarith⟩)
    have hnotP : ¬ IsParabolaOn X I' := fun hP ↦ hnot_const ⟨0, (isParabolaOn_iff.mp hP).2⟩
    have hnotE : ¬ IsEllipseOn X I' := fun hE ↦
      let ⟨k₀, _, hk₀⟩ := (isEllipseOn_iff.mp hE).2; hnot_const ⟨k₀, hk₀⟩
    have hnotH : ¬ IsHyperbolaOn X I' := fun hH ↦
      let ⟨k₀, _, hk₀⟩ := (isHyperbolaOn_iff.mp hH).2; hnot_const ⟨k₀, hk₀⟩
    let Ztilde : Set ℝ := I ∩ {u | c + a * (ψ u).2.1 = 0}
    let Z : Set ℝ := I' ∩ {s | curvature X s = 0}
    have hZ_pre : Z = (fun s ↦ σ * s) ⁻¹' Ztilde := by
      ext s; refine and_congr_right fun hs ↦ ?_
      change curvature X s = 0 ↔ c + a * (ψ (σ * s)).2.1 = 0
      rw [hk_X s hs, hk_Xt (σ * s) hs]
    obtain ⟨hZt_fin, hZt_card⟩ := lem_ln4_iii ha hmax hnontriv h0_all
    have hZ_fin : Z.Finite := by
      rw [hZ_pre]
      exact hZt_fin.preimage fun s₁ _ s₂ _ h ↦ by
        have h1 := congrArg (σ * ·) h
        simpa [← mul_assoc, hσsq] using h1
    have hZ_card : Z.ncard ≤ 2 := by
      have hinj : InjOn (fun s ↦ σ * s) Z := fun s₁ _ s₂ _ h ↦ by
        have h1 := congrArg (σ * ·) h
        simpa [← mul_assoc, hσsq] using h1
      have himg : (fun s ↦ σ * s) '' Z ⊆ Ztilde := fun u ⟨s, hs, hsu⟩ ↦ by
        rw [hZ_pre] at hs; exact hsu ▸ hs
      exact (hinj.ncard_image).symm.trans_le
        ((Set.ncard_le_ncard himg hZt_fin).trans hZt_card)
    obtain ⟨hL_Xt, hR_Xt⟩ := curvature_endpoint_trichotomy ha hXt_sp hmax hnontriv h0_all hk_Xt
    have hL_X : Tendsto (fun s ↦ |curvature X s|) (leftEnd I') atTop ∨
        Tendsto (curvature X) (leftEnd I') (𝓝 0) ∨
        Tendsto (curvature X) (leftEnd I') (𝓝 c) := by
      rcases hσ with rfl | rfl
      · have hIeq : I' = I := by ext s; simp [I']
        have hkeq : ∀ s ∈ I, curvature X s = curvature Xtilde s := fun s hs ↦
          (hk_X s (by simpa [I'] using hs)).trans (congrArg (curvature Xtilde) (one_mul s))
        have hev_left : curvature X =ᶠ[leftEnd I] curvature Xtilde :=
          (leftEnd_hasBasis hXt_sp.nonempty).eventually_iff.mpr
            ⟨0, hmax.isSsSolOn.zero_mem, fun s hs ↦ hkeq s hs.1⟩
        rw [hIeq]
        rcases hL_Xt with h | h | h
        · exact Or.inl (h.congr' (hev_left.mono fun _ hs ↦ congrArg abs hs.symm))
        · exact Or.inr (Or.inl (h.congr' hev_left.symm))
        · exact Or.inr (Or.inr (h.congr' hev_left.symm))
      · have hev_I' : (fun s ↦ curvature X s) =ᶠ[leftEnd I']
            fun s ↦ curvature Xtilde ((-1) * s) :=
          (leftEnd_hasBasis ⟨0, h0I'⟩).eventually_iff.mpr ⟨0, h0I', fun s hs ↦ hk_X s hs.1⟩
        have hev_neg : (fun s ↦ curvature X s) =ᶠ[leftEnd I']
            fun s ↦ curvature Xtilde (-s) :=
          hev_I'.mono fun s hs ↦ by simpa using hs
        have hI'eq : I' = Neg.neg ⁻¹' I := by ext s; simp [I']
        rcases hR_Xt with h | h | h
        · refine Or.inl ?_
          rw [hI'eq]
          have h1 := (tendsto_leftEnd_rev_iff (I := I) hXt_sp.nonempty
            (f := fun u ↦ |curvature Xtilde u|)).mpr h
          exact h1.congr' (by
            filter_upwards [hI'eq ▸ hev_neg] with s hs; exact congrArg abs hs.symm)
        · refine Or.inr (Or.inl ?_)
          rw [hI'eq]
          have h1 := (tendsto_leftEnd_rev_iff (I := I) hXt_sp.nonempty
            (f := curvature Xtilde)).mpr h
          exact h1.congr' (by filter_upwards [hI'eq ▸ hev_neg] with s hs; exact hs.symm)
        · refine Or.inr (Or.inr ?_)
          rw [hI'eq]
          have h1 := (tendsto_leftEnd_rev_iff (I := I) hXt_sp.nonempty
            (f := curvature Xtilde)).mpr h
          exact h1.congr' (by filter_upwards [hI'eq ▸ hev_neg] with s hs; exact hs.symm)
    have hR_X : Tendsto (fun s ↦ |curvature X s|) (rightEnd I') atTop ∨
        Tendsto (curvature X) (rightEnd I') (𝓝 0) ∨
        Tendsto (curvature X) (rightEnd I') (𝓝 c) := by
      rcases hσ with rfl | rfl
      · have hIeq : I' = I := by ext s; simp [I']
        have hkeq : ∀ s ∈ I, curvature X s = curvature Xtilde s := fun s hs ↦
          (hk_X s (by simpa [I'] using hs)).trans (congrArg (curvature Xtilde) (one_mul s))
        have hev_right : curvature X =ᶠ[rightEnd I] curvature Xtilde :=
          (rightEnd_hasBasis hXt_sp.nonempty).eventually_iff.mpr
            ⟨0, hmax.isSsSolOn.zero_mem, fun s hs ↦ hkeq s hs.1⟩
        rw [hIeq]
        rcases hR_Xt with h | h | h
        · exact Or.inl (h.congr' (hev_right.mono fun _ hs ↦ congrArg abs hs.symm))
        · exact Or.inr (Or.inl (h.congr' hev_right.symm))
        · exact Or.inr (Or.inr (h.congr' hev_right.symm))
      · have hI_rev : Neg.neg ⁻¹' I' = I := by ext u; simp [I']
        rcases hL_Xt with h | h | h
        · refine Or.inl ?_
          have h1 := (tendsto_leftEnd_rev_iff (I := I') ⟨0, h0I'⟩
            (f := fun s ↦ |curvature X s|) (F := atTop)).mp
          have h2 : Tendsto (fun u ↦ |curvature X (-u)|) (leftEnd I) atTop := by
            have hev_rev : (fun u ↦ |curvature X (-u)|) =ᶠ[leftEnd I]
                fun u ↦ |curvature Xtilde u| :=
              (leftEnd_hasBasis hXt_sp.nonempty).eventually_iff.mpr
                ⟨0, hmax.isSsSolOn.zero_mem, fun u hu ↦ by
                  have hmem : -u ∈ I' := by simpa [I'] using hu.1
                  exact congrArg abs ((hk_X (-u) hmem).trans (by simp))⟩
            exact h.congr' hev_rev.symm
          exact h1 (hI_rev ▸ h2)
        · refine Or.inr (Or.inl ?_)
          have h1 := (tendsto_leftEnd_rev_iff (I := I') ⟨0, h0I'⟩
            (f := curvature X) (F := 𝓝 0)).mp
          have h2 : Tendsto (fun u ↦ curvature X (-u)) (leftEnd I) (𝓝 0) := by
            have hev_rev : (fun u ↦ curvature X (-u)) =ᶠ[leftEnd I] curvature Xtilde :=
              (leftEnd_hasBasis hXt_sp.nonempty).eventually_iff.mpr
                ⟨0, hmax.isSsSolOn.zero_mem, fun u hu ↦ by
                  have hmem : -u ∈ I' := by simpa [I'] using hu.1
                  exact (hk_X (-u) hmem).trans (by simp)⟩
            exact h.congr' hev_rev.symm
          exact h1 (hI_rev ▸ h2)
        · refine Or.inr (Or.inr ?_)
          have h1 := (tendsto_leftEnd_rev_iff (I := I') ⟨0, h0I'⟩
            (f := curvature X) (F := 𝓝 c)).mp
          have h2 : Tendsto (fun u ↦ curvature X (-u)) (leftEnd I) (𝓝 c) := by
            have hev_rev : (fun u ↦ curvature X (-u)) =ᶠ[leftEnd I] curvature Xtilde :=
              (leftEnd_hasBasis hXt_sp.nonempty).eventually_iff.mpr
                ⟨0, hmax.isSsSolOn.zero_mem, fun u hu ↦ by
                  have hmem : -u ∈ I' := by simpa [I'] using hu.1
                  exact (hk_X (-u) hmem).trans (by simp)⟩
            exact h.congr' hev_rev.symm
          exact h1 (hI_rev ▸ h2)
    let U := I' \ Z
    let W : ℝ → Fin 3 → ℝ := fun s ↦ -assocCurve X s
    obtain ⟨hU_fin, hU_card⟩ := components_ncard_le_succ hXt_sp'.ordConnected hZ_fin
    refine ⟨X, I', h0I', hXt_sp', hXt_U', hcoords_X.1, hcoords_X.2.1, hcoords_X.2.2, hk_v, hCF,
      hSol, hnotP, hnotE, hnotH, hZ_fin, hZ_card, hL_X, hR_X, hU_fin, hU_card.trans (by omega),
      fun K hK ↦ ?_⟩
    obtain ⟨hK_open, hK_ord, hK_ne, hK_sub, hK_left, hK_right⟩ :=
      open_interval_sub_structure hXt_sp'.isOpen hXt_sp'.ordConnected hZ_fin
        inter_subset_left hK
    have hK_sub_I' : K ⊆ I' := hK_sub.trans Set.sdiff_subset
    have hk_K_ne : ∀ s ∈ K, curvature X s ≠ 0 := fun s hs h0 ↦ (hK_sub hs).2 ⟨hK_sub_I' hs, h0⟩
    have hX_K : IsSpacelikeCurveOn X K :=
      IsSpacelikeCurveOn.mk hK_open hK_ord hK_ne (hXt_sp'.contDiffOn.mono hK_sub_I')
        (fun _ hs ↦ hXt_sp'.mem_posLightCone (hK_sub_I' hs))
        (fun _ hs ↦ hXt_sp'.inner_deriv_pos (hK_sub_I' hs))
    have hW_K : IsSpacelikeCurveOn W K := isSpacelikeCurveOn_negAssoc hX_K hk_K_ne
    have hcurv_K : ∀ s ∈ K, curvature W s = (curvature X s)⁻¹ := fun s hs ↦
      negAssoc_curvature_eq_inv hX_K hk_K_ne hs
    have hkW_K_ne : ∀ s ∈ K, curvature W s ≠ 0 := fun s hs ↦ by
      rw [hcurv_K s hs]; exact inv_ne_zero (hk_K_ne s hs)
    obtain ⟨σ_W, hσW_pm, hTW⟩ := exists_const_negAssoc_tangent_sign_local hX_K hk_K_ne
    have hσW_ne : σ_W ≠ 0 := by rcases hσW_pm with h | h <;> simp [h]
    have hσW_sq : σ_W * σ_W = 1 := by rcases hσW_pm with h | h <;> simp [h]
    have hkW_v : ∀ s ∈ K,
        (curvature W s)⁻¹ = c + minkowski3Inner (unitTangent W s) (σ_W • v) := fun s hs ↦ by
      rw [hcurv_K s hs, inv_inv, hTW s hs, minkowski3Inner_smul_left,
        minkowski3Inner_smul_right, ← mul_assoc, hσW_sq, one_mul, hk_v s (hK_sub_I' hs)]
    have hICF_K : IsSelfSimilarInverseCurvatureFlowSol W K :=
      (thm_c3t3 hW_K hkW_K_ne).1.mpr ⟨σ_W • v, c, smul_ne_zero hσW_ne hv, hkW_v⟩
    have hSol_K : c = 0 → IsSolitonInverseCurvatureFlowSol W K := fun hc0 ↦
      (thm_c3t3 hW_K hkW_K_ne).2 (smul_ne_zero hσW_ne hv) fun s hs ↦ by
        simpa [hc0] using hkW_v s hs
    have hEnd_dual : ∀ {E : Filter ℝ} {E_I : Filter ℝ},
        (E.NeBot) → (∀ᶠ s in E, s ∈ K) →
        ((E = E_I ∧ (Tendsto (fun s ↦ |curvature X s|) E_I atTop ∨
          Tendsto (curvature X) E_I (𝓝 0) ∨ Tendsto (curvature X) E_I (𝓝 c))) ∨
         (∃ z ∈ Z, E = 𝓝[>] z ∨ E = 𝓝[<] z)) →
        (c = 0 → Tendsto (fun s ↦ |curvature W s|) E atTop ∨ Tendsto (curvature W) E (𝓝 0)) ∧
        (c ≠ 0 → Tendsto (fun s ↦ |curvature W s|) E atTop ∨ Tendsto (curvature W) E (𝓝 0) ∨
          Tendsto (curvature W) E (𝓝 c⁻¹)) := by
      intro E E_I _ hev_K hE_cases
      have hev_W : curvature W =ᶠ[E] fun s ↦ (curvature X s)⁻¹ :=
        hev_K.mono fun s hs ↦ hcurv_K s hs
      have hev_absW : (fun s ↦ |curvature W s|) =ᶠ[E] fun s ↦ |curvature X s|⁻¹ :=
        hev_K.mono fun s hs ↦ by dsimp only; rw [hcurv_K s hs, abs_inv]
      have h_of_zero : Tendsto (curvature X) E (𝓝 0) →
          Tendsto (fun s ↦ |curvature W s|) E atTop := fun hk0 ↦ by
        have hpos : Tendsto (fun s ↦ |curvature X s|) E (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using hk0.abs,
            hev_K.mono fun s hs ↦ abs_pos.mpr (hk_K_ne s hs)⟩
        exact (tendsto_inv_nhdsGT_zero.comp hpos).congr' hev_absW.symm
      have h_of_unbdd : Tendsto (fun s ↦ |curvature X s|) E atTop →
          Tendsto (curvature W) E (𝓝 0) := fun htop ↦ by
        have h1 : Tendsto (fun s ↦ |curvature W s|) E (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp htop).congr' hev_absW.symm
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h1)
      rcases hE_cases with ⟨rfl, hX_end⟩ | ⟨z, hzZ, rfl | rfl⟩
      · refine ⟨fun hc0 ↦ ?_, fun hc_ne ↦ ?_⟩
        · rcases hX_end with htop | h0 | hc_lim
          · exact Or.inr (h_of_unbdd htop)
          · exact Or.inl (h_of_zero h0)
          · exact Or.inl (h_of_zero (hc0 ▸ hc_lim))
        · rcases hX_end with htop | h0 | hc_lim
          · exact Or.inr (Or.inl (h_of_unbdd htop))
          · exact Or.inl (h_of_zero h0)
          · exact Or.inr (Or.inr ((hc_lim.inv₀ hc_ne).congr' hev_W.symm))
      · have hzI' : z ∈ I' := hzZ.1
        have hz0 : curvature X z = 0 := hzZ.2
        have hcont : ContinuousAt (curvature X) z :=
          (contDiffOn_curvature_of_isSpacelike hXt_sp').continuousOn.continuousAt
            (hXt_sp'.isOpen.mem_nhds hzI')
        have hk_lim : Tendsto (curvature X) (𝓝[>] z) (𝓝 0) :=
          hz0 ▸ hcont.continuousWithinAt
        have htopW := h_of_zero hk_lim
        exact ⟨fun _ ↦ Or.inl htopW, fun _ ↦ Or.inl htopW⟩
      · have hzI' : z ∈ I' := hzZ.1
        have hz0 : curvature X z = 0 := hzZ.2
        have hcont : ContinuousAt (curvature X) z :=
          (contDiffOn_curvature_of_isSpacelike hXt_sp').continuousOn.continuousAt
            (hXt_sp'.isOpen.mem_nhds hzI')
        have hk_lim : Tendsto (curvature X) (𝓝[<] z) (𝓝 0) :=
          hz0 ▸ hcont.continuousWithinAt
        have htopW := h_of_zero hk_lim
        exact ⟨fun _ ↦ Or.inl htopW, fun _ ↦ Or.inl htopW⟩
    have hev_KL : ∀ᶠ s in leftEnd K, s ∈ K :=
      (leftEnd_hasBasis hK_ne).eventually_iff.mpr ⟨hK_ne.some, hK_ne.some_mem, fun _ h ↦ h.1⟩
    have hev_KR : ∀ᶠ s in rightEnd K, s ∈ K :=
      (rightEnd_hasBasis hK_ne).eventually_iff.mpr ⟨hK_ne.some, hK_ne.some_mem, fun _ h ↦ h.1⟩
    have hW_L := hEnd_dual (leftEnd_neBot hK_open hK_ne) hev_KL
      (hK_left.elim (fun h ↦ Or.inl ⟨h, hL_X⟩) fun ⟨a, haZ, ha⟩ ↦ Or.inr ⟨a, haZ, Or.inl ha⟩)
    have hW_R := hEnd_dual (rightEnd_neBot hK_open hK_ne) hev_KR
      (hK_right.elim (fun h ↦ Or.inl ⟨h, hR_X⟩) fun ⟨b, hbZ, hb⟩ ↦ Or.inr ⟨b, hbZ, Or.inr hb⟩)
    exact ⟨hW_K, hICF_K, hSol_K, hcurv_K,
      ⟨fun hc0 ↦ ⟨hW_L.1 hc0, hW_R.1 hc0⟩, fun hc_ne ↦ ⟨hW_L.2 hc_ne, hW_R.2 hc_ne⟩⟩⟩
  rcases horb with ⟨htm, hQeq⟩ | ⟨hnl, hQeq⟩ | ⟨hsp, hσ1, hQeq⟩
  · refine ⟨Q, a, σ, 0, hQ, ha, hσ, Or.inl ⟨htm, rfl⟩, core 0 (by simpa using hQeq), ?_⟩
    intro α₀ τ₀ hα hnt ψ₀
    have hinv : ssInvariant ψ₀ = -1 := by
      dsimp only [ψ₀]; rw [ssInvariant_mk]; field_simp [hα.ne]; ring
    refine ⟨mem_setH_iff.mpr ⟨hinv, hα⟩, fun htriv ↦ ?_⟩
    rcases htriv with ⟨hτ, hη⟩ | ⟨(rfl | rfl), _, hη0⟩
    · rcases hnt with hτ_ne | h_ne
      · exact hτ_ne hτ
      · have hmul : 2 * c * α₀ ^ 2 = -1 := by
          dsimp only [ψ₀] at hτ hη; rw [hτ] at hη
          have h1 := congrArg (2 * α₀ * ·) hη
          field_simp [hα.ne] at h1; linarith
        exact h_ne hmul
    · dsimp only [ψ₀] at hη0
      have hpos : 0 < (-1 - (1 : ℝ) ^ 2) / (2 * α₀) :=
        div_pos_of_neg_of_neg (by norm_num) (by linarith)
      linarith
    · dsimp only [ψ₀] at hη0
      have hpos : 0 < (-1 - (-1 : ℝ) ^ 2) / (2 * α₀) :=
        div_pos_of_neg_of_neg (by norm_num) (by linarith)
      linarith
  · refine ⟨Q, a, σ, 1, hQ, ha, hσ, Or.inr (Or.inl ⟨hnl, rfl⟩), core 1 (by simpa using hQeq), ?_⟩
    intro α₀ τ₀ hα hnt ψ₀
    have hinv : ssInvariant ψ₀ = 0 := by
      dsimp only [ψ₀]; rw [ssInvariant_mk]; field_simp [hα.ne]; ring
    have hne : ψ₀ ≠ 0 := fun h0 ↦ by
      have := congrArg Prod.fst h0; exact hα.ne this
    have hη_nn : 0 ≤ ψ₀.2.2 := by
      dsimp only [ψ₀]
      rw [show -(τ₀ ^ 2) / (2 * α₀) = τ₀ ^ 2 / (-2 * α₀) by ring]
      exact div_nonneg (sq_nonneg _) (by linarith)
    refine ⟨mem_setC_iff.mpr ⟨hne, hinv, hα.le, hη_nn⟩, fun htriv ↦ ?_⟩
    rcases htriv with ⟨hτ, hη⟩ | ⟨(rfl | rfl), _, hη0⟩
    · rcases hnt with hτ_ne | hc_ne
      · exact hτ_ne hτ
      · dsimp only [ψ₀] at hτ hη; rw [hτ] at hη
        simp only [zero_pow two_ne_zero, neg_zero, zero_div] at hη
        exact hc_ne ((mul_eq_zero.mp hη.symm).resolve_right hα.ne)
    · dsimp only [ψ₀] at hη0
      have hpos : 0 < -(1 : ℝ) ^ 2 / (2 * α₀) := by
        rw [show -(1 : ℝ) ^ 2 / (2 * α₀) = 1 / (-2 * α₀) by ring]
        exact div_pos one_pos (by linarith)
      linarith
    · dsimp only [ψ₀] at hη0
      have hpos : 0 < -((-1 : ℝ) ^ 2) / (2 * α₀) := by
        rw [show -((-1 : ℝ) ^ 2) / (2 * α₀) = 1 / (-2 * α₀) by ring]
        exact div_pos one_pos (by linarith)
      linarith
  · subst hσ1
    refine ⟨Q, a, 1, 2, hQ, ha, Or.inl rfl, Or.inr (Or.inr ⟨hsp, rfl⟩),
      core 2 (by simpa using hQeq), ?_⟩
    intro α₀ τ₀ hα hτ hτsq ψ₀
    have hinv : ssInvariant ψ₀ = 1 := by
      dsimp only [ψ₀]; rw [ssInvariant_mk]; field_simp [hα]; ring
    refine ⟨mem_setS_iff.mpr hinv, fun htriv ↦ ?_⟩
    rcases htriv with ⟨h0, _⟩ | ⟨(h1 | hm1), _, _⟩
    · exact hτ h0
    · change τ₀ = 1 at h1; exact hτsq (by rw [h1]; norm_num)
    · change τ₀ = -1 at hm1; exact hτsq (by rw [hm1]; norm_num)

end Papers.arxiv_2109_03677
