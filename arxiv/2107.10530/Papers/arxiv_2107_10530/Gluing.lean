module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Continuous-Flux Gluing and Plateau Stretchings for Traveling Waves

This module establishes the converse gluing infrastructure used to assemble weak and global
traveling-wave solutions across finite interface sets where the flux `D(φ) φ'` admits a continuous
extension (Section 5, proof of Proposition 3.2, and Section 6 examples), together with the
invariance of wavefronts under plateau stretchings at level `γ` (`(2.3)`) whenever the continuous
flux vanishes at `ξ_γ`, for Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection
reaction equations with sign-changing diffusivity and bistable reaction term*
(`arXiv:2107.10530v1`, Sections 2 and 5).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Constant and disjoint-union traveling waves**: `isTravelingWave_const`,
  `IsTravelingWave.translate_open`, `IsTravelingWave.disjoint_union`.
* **Piecewise continuous-flux gluing**: `isTravelingWave_of_piecewise_classical`,
  `isGlobalTW_of_piecewise_classical`.
* **Plateau stretchings at level `γ`**: `isWavefront_stretchProfile`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 2 (``): `isWavefront_stretchProfile`.
  - Section 5 (proof of ``, pasting smooth branches and constant plateaus across
    continuous-flux interfaces): `isTravelingWave_const`, `IsTravelingWave.disjoint_union`,
    `isTravelingWave_of_piecewise_classical`, `isGlobalTW_of_piecewise_classical`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Constant Pieces, Shifts, and Disjoint Open Unions -/

section BasicPieces

/-- Any constant `ρ₀ ∈ [0, 1]` with `g ρ₀ = 0` defines a weak traveling wave on any open set `I`. -/
theorem isTravelingWave_const {f D g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (c : ℝ) {ρ₀ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc (0 : ℝ) 1) (hg₀ : g ρ₀ = 0) :
    IsTravelingWave f D g I c (fun _ ↦ ρ₀) := by
  have hd : deriv (fun _ : ℝ ↦ ρ₀) = fun _ ↦ 0 := funext fun x ↦ deriv_const x ρ₀
  refine ⟨hI, continuousOn_const, fun _ _ ↦ hρ₀,
    Eventually.of_forall fun _ ↦ differentiableAt_const ρ₀, ?_, ?_, ?_⟩
  · simp only [hd, mul_zero]; exact locallyIntegrableOn_const 0
  · intro a _ b _ _ _; simp [hd]
  · intro ψ hψ hcs _
    simp only [hd, mul_zero, zero_sub, hg₀, zero_mul, sub_zero]
    rw [MeasureTheory.integral_const_mul]
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball 0
    let M := max R 1
    have hsub : tsupport ψ ⊆ Ioo (-M) M := fun x hx ↦ by
      have hx' : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hR hx
      exact ⟨by dsimp [M]; linarith [(abs_lt.mp hx').1, le_max_left R 1],
        by dsimp [M]; linarith [(abs_lt.mp hx').2, le_max_left R 1]⟩
    have hd_sub : tsupport (deriv ψ) ⊆ Ioo (-M) M := tsupport_deriv_subset.trans hsub
    have hint : ∫ ξ, deriv ψ ξ = ∫ ξ in (-M)..M, deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 1]),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦
        hx (mem_Ioc.mpr ⟨(hd_sub h).1, (hd_sub h).2.le⟩)
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hψ.contDiffAt.differentiableAt (by simp)).hasDerivAt)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable (-M) M)]
    have hψM : ψ M = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub h).2.ne rfl
    have hψmM : ψ (-M) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub h).1.ne rfl
    simp [hψM, hψmM]

/-- Spatial translation of a weak traveling wave on an open set `I`: if `φ` is a traveling wave on
`I`, then `ξ ↦ φ (ξ + τ)` is a traveling wave on `{ξ | ξ + τ ∈ I}`. -/
theorem IsTravelingWave.translate_open {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) (τ : ℝ) :
    IsTravelingWave f D g ((fun ξ ↦ ξ + τ) ⁻¹' I) c (fun ξ ↦ φ (ξ + τ)) := by
  let J := (fun ξ : ℝ ↦ ξ + τ) ⁻¹' I
  have hJ_open : IsOpen J := h.isOpen.preimage (continuous_id.add continuous_const)
  refine ⟨hJ_open, h.continuousOn.comp (continuous_id.add continuous_const).continuousOn
    fun _ hx ↦ hx, fun ξ hξ ↦ h.mem_Icc hξ, ?_, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ y ∂volume, y ∈ I → DifferentiableAt ℝ φ y :=
      (ae_restrict_iff' h.isOpen.measurableSet).mp h.ae_differentiableAt
    have hcomp : ∀ᵐ ξ ∂volume, ξ + τ ∈ I → DifferentiableAt ℝ φ (ξ + τ) :=
      (measurePreserving_add_right volume τ).quasiMeasurePreserving.ae hae
    refine (ae_restrict_iff' hJ_open.measurableSet).mpr ?_
    filter_upwards [hcomp] with ξ hξ hξJ
    exact (hξ hξJ).comp ξ ((differentiableAt_id).add_const τ)
  · intro ξ hξ
    obtain ⟨U, hU_mem, hU_int⟩ := h.locallyIntegrableOn (ξ + τ) hξ
    rw [nhdsWithin_eq_nhds.mpr (h.isOpen.mem_nhds hξ)] at hU_mem
    rw [nhdsWithin_eq_nhds.mpr (hJ_open.mem_nhds hξ)]
    refine ⟨(fun x ↦ x + τ) ⁻¹' U,
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hU_mem, ?_⟩
    have heq : (fun x ↦ D (φ (x + τ)) * deriv (fun s ↦ φ (s + τ)) x) =
        (fun y ↦ D (φ y) * deriv φ y) ∘ (Homeomorph.addRight τ) := by
      ext x; simp [deriv_comp_add_const]
    rw [IntegrableOn, heq]
    have hmp : MeasurePreserving (Homeomorph.addRight τ)
        (volume.restrict ((Homeomorph.addRight τ) ⁻¹' U)) (volume.restrict U) :=
      (measurePreserving_add_right volume τ).restrict_preimage_emb
        (Homeomorph.addRight τ).measurableEmbedding U
    exact hmp.integrable_comp_emb (Homeomorph.addRight τ).measurableEmbedding |>.mpr hU_int
  · intro a ha b hb hab hsub
    have heq : (fun ξ ↦ D (φ (ξ + τ)) * deriv (fun s ↦ φ (s + τ)) ξ) =
        fun ξ ↦ D (φ (ξ + τ)) * deriv φ (ξ + τ) := by
      ext ξ; rw [deriv_comp_add_const]
    rw [heq, intervalIntegral.integral_comp_add_right (fun s ↦ D (φ s) * deriv φ s) τ]
    exact h.primitive_sub_eq ha hb (add_le_add_left hab τ) fun y hy ↦ by
      have : y - τ ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simpa [J] using hsub this
  · intro ψ hψ hcs hsupp
    let ψ_s : ℝ → ℝ := fun y ↦ ψ (y - τ)
    have hψs : ContDiff ℝ ∞ ψ_s := hψ.comp (contDiff_id.sub contDiff_const)
    have hcss : HasCompactSupport ψ_s := hcs.comp_homeomorph (Homeomorph.subRight τ)
    have hsupps : tsupport ψ_s ⊆ I := by
      have hpre : tsupport ψ_s = (Homeomorph.subRight τ) ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ (Homeomorph.subRight τ)
      rw [hpre]
      intro y hy
      have : y - τ ∈ J := hsupp hy
      simpa [J] using this
    have hweak := h.weak_eq hψs hcss hsupps
    have heq : ∀ ξ,
        ((D (φ (ξ + τ)) * deriv (fun s ↦ φ (s + τ)) ξ - f (φ (ξ + τ)) + c * φ (ξ + τ)) *
          deriv ψ ξ - g (φ (ξ + τ)) * ψ ξ) =
        ((D (φ (ξ + τ)) * deriv φ (ξ + τ) - f (φ (ξ + τ)) + c * φ (ξ + τ)) *
          deriv ψ_s (ξ + τ) - g (φ (ξ + τ)) * ψ_s (ξ + τ)) := by
      intro ξ
      rw [deriv_comp_add_const]
      have hdψ : deriv ψ_s (ξ + τ) = deriv ψ ξ := by
        simpa [ψ_s] using deriv_comp_sub_const ψ τ (ξ + τ)
      simp only [ψ_s, add_sub_cancel_right, hdψ]
    simp_rw [heq]
    rw [integral_add_right_eq_self
      (fun y ↦ (D (φ y) * deriv φ y - f (φ y) + c * φ y) * deriv ψ_s y - g (φ y) * ψ_s y) τ]
    exact hweak

/-- Union of weak traveling waves on two disjoint open sets when `f, g ∈ C⁰([0, 1])`. -/
theorem IsTravelingWave.disjoint_union {f D g : ℝ → ℝ} {U V : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hU : IsTravelingWave f D g U c φ) (hV : IsTravelingWave f D g V c φ) (hdisj : Disjoint U V) :
    IsTravelingWave f D g (U ∪ V) c φ := by
  refine ⟨hU.isOpen.union hV.isOpen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hxU | hxV
    · exact (hU.continuousOn.continuousAt (hU.isOpen.mem_nhds hxU)).continuousWithinAt
    · exact (hV.continuousOn.continuousAt (hV.isOpen.mem_nhds hxV)).continuousWithinAt
  · rintro ξ (hξ | hξ)
    · exact hU.mem_Icc hξ
    · exact hV.mem_Icc hξ
  · rw [ae_restrict_union_iff]
    exact ⟨hU.ae_differentiableAt, hV.ae_differentiableAt⟩
  · intro x hx
    rcases hx with hxU | hxV
    · have h := hU.locallyIntegrableOn x hxU
      have heq : 𝓝[U ∪ V] x = 𝓝[U] x := by
        rw [nhdsWithin_eq_nhds.mpr (hU.isOpen.mem_nhds hxU),
          nhdsWithin_eq_nhds.mpr ((hU.isOpen.union hV.isOpen).mem_nhds (Or.inl hxU))]
      rwa [heq]
    · have h := hV.locallyIntegrableOn x hxV
      have heq : 𝓝[U ∪ V] x = 𝓝[V] x := by
        rw [nhdsWithin_eq_nhds.mpr (hV.isOpen.mem_nhds hxV),
          nhdsWithin_eq_nhds.mpr ((hU.isOpen.union hV.isOpen).mem_nhds (Or.inr hxV))]
      rwa [heq]
  · intro a ha b hb hab hsub
    rcases ha with haU | haV
    · have hsubU : Icc a b ⊆ U :=
        isPreconnected_Icc.subset_left_of_subset_union hU.isOpen hV.isOpen hdisj hsub
          ⟨a, left_mem_Icc.mpr hab, haU⟩
      exact hU.primitive_sub_eq haU (hsubU (right_mem_Icc.mpr hab)) hab hsubU
    · have hsubV : Icc a b ⊆ V :=
        isPreconnected_Icc.subset_right_of_subset_union hU.isOpen hV.isOpen hdisj hsub
          ⟨a, left_mem_Icc.mpr hab, haV⟩
      exact hV.primitive_sub_eq haV (hsubV (right_mem_Icc.mpr hab)) hab hsubV
  · intro ψ hψ hcs hsupp
    classical
    let ψU : ℝ → ℝ := fun x ↦ if x ∈ U then ψ x else 0
    let ψV : ℝ → ℝ := fun x ↦ if x ∈ V then ψ x else 0
    have hψU_eq : ∀ x, (x ∈ U → ψU =ᶠ[𝓝 x] ψ) ∧ (x ∈ V → ψU =ᶠ[𝓝 x] 0) ∧
        (x ∉ tsupport ψ → ψU =ᶠ[𝓝 x] 0) := fun x ↦
      ⟨fun hx ↦ eventually_of_mem (hU.isOpen.mem_nhds hx) fun y hy ↦ by simp [ψU, hy],
        fun hx ↦ eventually_of_mem (hV.isOpen.mem_nhds hx) fun y hy ↦ by
          simp [ψU, disjoint_left.mp hdisj.symm hy],
        fun hx ↦ eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx) fun y hy ↦ by
          dsimp [ψU]; split_ifs <;> [exact image_eq_zero_of_notMem_tsupport hy; rfl]⟩
    have hψV_eq : ∀ x, (x ∈ V → ψV =ᶠ[𝓝 x] ψ) ∧ (x ∈ U → ψV =ᶠ[𝓝 x] 0) ∧
        (x ∉ tsupport ψ → ψV =ᶠ[𝓝 x] 0) := fun x ↦
      ⟨fun hx ↦ eventually_of_mem (hV.isOpen.mem_nhds hx) fun y hy ↦ by simp [ψV, hy],
        fun hx ↦ eventually_of_mem (hU.isOpen.mem_nhds hx) fun y hy ↦ by
          simp [ψV, disjoint_left.mp hdisj hy],
        fun hx ↦ eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx) fun y hy ↦ by
          dsimp [ψV]; split_ifs <;> [exact image_eq_zero_of_notMem_tsupport hy; rfl]⟩
    have hψU_smooth : ContDiff ℝ ∞ ψU := contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · rcases hsupp hx with hxU | hxV
        · exact hψ.contDiffAt.congr_of_eventuallyEq ((hψU_eq x).1 hxU)
        · exact contDiff_const.contDiffAt.congr_of_eventuallyEq ((hψU_eq x).2.1 hxV)
      · exact contDiff_const.contDiffAt.congr_of_eventuallyEq ((hψU_eq x).2.2 hx)
    have hψV_smooth : ContDiff ℝ ∞ ψV := contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · rcases hsupp hx with hxU | hxV
        · exact contDiff_const.contDiffAt.congr_of_eventuallyEq ((hψV_eq x).2.1 hxU)
        · exact hψ.contDiffAt.congr_of_eventuallyEq ((hψV_eq x).1 hxV)
      · exact contDiff_const.contDiffAt.congr_of_eventuallyEq ((hψV_eq x).2.2 hx)
    have hsuppU : tsupport ψU ⊆ U := by
      have hsub : tsupport ψU ⊆ tsupport ψ ∩ Vᶜ :=
        closure_minimal (fun x hx ↦ ⟨subset_tsupport ψ fun h0 ↦ hx (by simp [ψU, h0]),
          fun hxV ↦ hx (by simp [ψU, disjoint_left.mp hdisj.symm hxV])⟩)
          ((isClosed_tsupport ψ).inter hV.isOpen.isClosed_compl)
      exact fun x hx ↦ (hsupp (hsub hx).1).resolve_right (hsub hx).2
    have hsuppV : tsupport ψV ⊆ V := by
      have hsub : tsupport ψV ⊆ tsupport ψ ∩ Uᶜ :=
        closure_minimal (fun x hx ↦ ⟨subset_tsupport ψ fun h0 ↦ hx (by simp [ψV, h0]),
          fun hxU ↦ hx (by simp [ψV, disjoint_left.mp hdisj hxU])⟩)
          ((isClosed_tsupport ψ).inter hU.isOpen.isClosed_compl)
      exact fun x hx ↦ (hsupp (hsub hx).1).resolve_left (hsub hx).2
    have hcsU : HasCompactSupport ψU :=
      hcs.of_isClosed_subset (isClosed_tsupport ψU)
        (closure_mono fun x hx h0 ↦ hx (by simp [ψU, show ψ x = 0 from h0]))
    have hcsV : HasCompactSupport ψV :=
      hcs.of_isClosed_subset (isClosed_tsupport ψV)
        (closure_mono fun x hx h0 ↦ hx (by simp [ψV, show ψ x = 0 from h0]))
    have hsum : ∀ x, ψ x = ψU x + ψV x := fun x ↦ by
      by_cases hxU : x ∈ U
      · simp [ψU, ψV, hxU, disjoint_left.mp hdisj hxU]
      · by_cases hxV : x ∈ V
        · simp [ψU, ψV, hxU, hxV]
        · simp [ψU, ψV, hxU, hxV, image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).elim hxU hxV]
    have hdsum : ∀ x, deriv ψ x = deriv ψU x + deriv ψV x := fun x ↦ by
      have hd1 : HasDerivAt ψU (deriv ψU x) x :=
        (hψU_smooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt ψV (deriv ψV x) x :=
        (hψV_smooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall hsum)).deriv
    let F_int : (ℝ → ℝ) → ℝ → ℝ := fun η ξ ↦
      (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv η ξ - g (φ ξ) * η ξ
    have hint_part : ∀ (W : Set ℝ) (hW : IsTravelingWave f D g W c φ) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ W → Integrable (F_int η) := by
      intro W hW η hη hcs_η hsupp_η
      have hloc1 : LocallyIntegrableOn
          (fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) W volume :=
        (hW.locallyIntegrableOn.sub
          ((hf.comp hW.continuousOn fun _ hx ↦ hW.mem_Icc hx).locallyIntegrableOn
            hW.isOpen.measurableSet)).add
          ((continuousOn_const.mul hW.continuousOn).locallyIntegrableOn hW.isOpen.measurableSet)
      have hloc2 : LocallyIntegrableOn (fun ξ ↦ g (φ ξ)) W volume :=
        (hg.comp hW.continuousOn fun _ hx ↦ hW.mem_Icc hx).locallyIntegrableOn
          hW.isOpen.measurableSet
      have hi1' : Integrable
          (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv η ξ) volume := by
        simpa [mul_comm] using _root_.TestFunction.integrable_smul (Ω := ⟨W, hW.isOpen⟩)
          ⟨deriv η, (contDiff_infty_iff_deriv.mp hη).2, hcs_η.deriv,
            tsupport_deriv_subset.trans hsupp_η⟩ hloc1
      have hi2' : Integrable (fun ξ ↦ g (φ ξ) * η ξ) volume := by
        simpa [mul_comm] using _root_.TestFunction.integrable_smul (Ω := ⟨W, hW.isOpen⟩)
          ⟨η, hη, hcs_η, hsupp_η⟩ hloc2
      exact hi1'.sub hi2'
    have hpt : F_int ψ = fun ξ ↦ F_int ψU ξ + F_int ψV ξ := by
      ext ξ; dsimp [F_int]; rw [hsum ξ, hdsum ξ]; ring
    change ∫ ξ, F_int ψ ξ = 0
    rw [hpt, integral_add (hint_part U hU ψU hψU_smooth hcsU hsuppU)
      (hint_part V hV ψV hψV_smooth hcsV hsuppV),
      hU.weak_eq hψU_smooth hcsU hsuppU, hV.weak_eq hψV_smooth hcsV hsuppV, add_zero]

/-- Congruence of `IsTravelingWave` under equality of profiles on an open set `I`. -/
theorem IsTravelingWave.congr_on {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ₁) (heq : EqOn φ₁ φ₂ I) :
    IsTravelingWave f D g I c φ₂ := by
  have hderiv : ∀ ξ ∈ I, deriv φ₁ ξ = deriv φ₂ ξ := fun ξ hξ ↦
    (Filter.EventuallyEq.deriv_eq (eventually_of_mem (h.isOpen.mem_nhds hξ) fun t ht ↦ heq ht))
  refine ⟨h.isOpen, h.continuousOn.congr heq.symm, fun ξ hξ ↦ heq hξ ▸ h.mem_Icc hξ,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.ae_differentiableAt, self_mem_ae_restrict h.isOpen.measurableSet]
      with ξ hξ hξ_mem
    exact hξ.congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hξ_mem) fun t ht ↦ (heq ht).symm)
  · refine h.locallyIntegrableOn.congr ?_
    filter_upwards [self_mem_ae_restrict h.isOpen.measurableSet] with ξ hξ
    rw [heq hξ, hderiv ξ hξ]
  · intro u hu v hv huv hsub
    rw [← heq hu, ← heq hv, h.primitive_sub_eq hu hv huv hsub]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le huv] at hξ
    rw [heq (hsub hξ), hderiv ξ (hsub hξ)]
  · intro ψ hψ hcs hsupp
    rw [← h.weak_eq hψ hcs hsupp]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ I
    · change (D (φ₂ ξ) * deriv φ₂ ξ - f (φ₂ ξ) + c * φ₂ ξ) * deriv ψ ξ - g (φ₂ ξ) * ψ ξ =
        (D (φ₁ ξ) * deriv φ₁ ξ - f (φ₁ ξ) + c * φ₁ ξ) * deriv ψ ξ - g (φ₁ ξ) * ψ ξ
      rw [heq hξ, hderiv ξ hξ]
    · have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ (hsupp hm)
      have hd0 : deriv ψ ξ = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_deriv_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot, hd0]

end BasicPieces

/-! ### 2. Piecewise Continuous-Flux Gluing and Stretchings at Level `γ` -/

section PiecewiseGluing

private lemma uIcc_subset_Ioo_of_mem' {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b :=
  fun _ hz ↦ ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩

/-- **Piecewise continuous-flux gluing for weak traveling waves**: if `φ` is continuous on an open
set `I` with values in `[0, 1]`, is a weak traveling wave on `I \ S` for a finite interface set
`S : Finset ℝ`, and `D(φ) φ'` admits a continuous extension `𝒱` across `S` on `I`, then `φ` is a
weak traveling wave on all of `I`. -/
theorem isTravelingWave_of_piecewise_classical {f D g : ℝ → ℝ} {I : Set ℝ} {S : Finset ℝ}
    {c : ℝ} {φ 𝒱 : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hI : IsOpen I) (hφ_cont : ContinuousOn φ I)
    (hφ_mem : ∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1)
    (htw : IsTravelingWave f D g (I \ (S : Set ℝ)) c φ)
    (h𝒱_cont : ContinuousOn 𝒱 I)
    (h𝒱_ae : 𝒱 =ᵐ[volume.restrict (I \ (S : Set ℝ))] fun ξ ↦ D (φ ξ) * deriv φ ξ) :
    IsTravelingWave f D g I c φ := by
  have hS_null : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
  have hrestr_eq : volume.restrict (I \ (S : Set ℝ)) = volume.restrict I :=
    Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hS_null))
  have h𝒱_ae_I : 𝒱 =ᵐ[volume.restrict I] fun ξ ↦ D (φ ξ) * deriv φ ξ := by rwa [← hrestr_eq]
  have hae_diff : ∀ᵐ ξ ∂(volume.restrict I), DifferentiableAt ℝ φ ξ := by
    rw [← hrestr_eq]; exact htw.ae_differentiableAt
  have hloc_int : LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) I volume :=
    (h𝒱_cont.locallyIntegrableOn hI.measurableSet).congr h𝒱_ae_I
  have hprim : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → Icc a b ⊆ I →
      diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) =
        ∫ ξ in a..b, D (φ ξ) * deriv φ ξ := by
    have hkey : ∀ (n : ℕ) (a b : ℝ), a ∈ I → b ∈ I → a ≤ b → Icc a b ⊆ I →
        (S.filter fun x ↦ x ∈ Ioo a b).card ≤ n →
        diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) = ∫ ξ in a..b, 𝒱 ξ := by
      intro n
      induction n with
      | zero =>
        intro a b _ _ hab hsub hcard
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hempty : S.filter (fun x ↦ x ∈ Ioo a b) = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          have hIoo_sub : Ioo a b ⊆ I \ (S : Set ℝ) := fun x hx ↦
            ⟨hsub (Ioo_subset_Icc_self hx), fun hxS ↦ by
              have : x ∈ S.filter (fun t ↦ t ∈ Ioo a b) := Finset.mem_filter.mpr ⟨hxS, hx⟩
              rw [hempty] at this; simp at this⟩
          let P : ℝ → ℝ := fun t ↦ diffusivityPrimitive D (φ t)
          let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, 𝒱 s
          have hA_cont : ContinuousOn (diffusivityPrimitive D) (Icc 0 1) :=
            fun ρ hρ ↦ (diffusivityPrimitive_hasDerivWithinAt hD hρ).continuousWithinAt
          have hP_cont : ContinuousOn P (Icc a b) :=
            hA_cont.comp (hφ_cont.mono hsub) fun t ht ↦ hφ_mem t (hsub ht)
          have hF_cont : ContinuousOn F (Icc a b) := by
            intro t ht
            have : Fact (t ∈ Icc a b) := ⟨ht⟩
            have hi : IntervalIntegrable 𝒱 volume a t :=
              (h𝒱_cont.mono ((uIcc_subset_Icc (left_mem_Icc.mpr hab) ht).trans
                hsub)).intervalIntegrable
            exact (intervalIntegral.integral_hasDerivWithinAt_right hi
              ((h𝒱_cont.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
              ((h𝒱_cont.mono hsub) t ht)).continuousWithinAt
          let m := (a + b) / 2
          have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
          have hconst_Ioo : EqOn (fun t ↦ P t - F t) (fun _ ↦ P m - F m) (Ioo a b) := by
            intro t ht
            have hF_diff : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, F v - F u = ∫ s in u..v, 𝒱 s := by
              intro u hu v hv
              have h1 := (h𝒱_cont.mono ((uIcc_subset_Icc (left_mem_Icc.mpr hab) hu).trans
                hsub)).intervalIntegrable (μ := volume)
              have h2 := (h𝒱_cont.mono ((uIcc_subset_Icc hu hv).trans hsub)).intervalIntegrable
                (μ := volume)
              have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
              dsimp [F]; linarith
            rcases le_total m t with hmt | htm
            · have hp := htw.primitive_sub_eq (hIoo_sub hm) (hIoo_sub ht) hmt
                ((Icc_subset_Ioo hm.1 ht.2).trans hIoo_sub)
              have hint_eq : ∫ s in m..t, D (φ s) * deriv φ s = ∫ s in m..t, 𝒱 s := by
                refine intervalIntegral.integral_congr_ae ?_
                rw [uIoc_of_le hmt]
                filter_upwards [ae_imp_of_ae_restrict h𝒱_ae_I.symm] with s hs hs_mem
                exact hs (hsub ⟨hm.1.le.trans hs_mem.1.le, hs_mem.2.trans ht.2.le⟩)
              have hf_eq := hF_diff m (Ioo_subset_Icc_self hm) t (Ioo_subset_Icc_self ht)
              dsimp [P] at hp ⊢; linarith
            · have hp := htw.primitive_sub_eq (hIoo_sub ht) (hIoo_sub hm) htm
                ((Icc_subset_Ioo ht.1 hm.2).trans hIoo_sub)
              have hint_eq : ∫ s in t..m, D (φ s) * deriv φ s = ∫ s in t..m, 𝒱 s := by
                refine intervalIntegral.integral_congr_ae ?_
                rw [uIoc_of_le htm]
                filter_upwards [ae_imp_of_ae_restrict h𝒱_ae_I.symm] with s hs hs_mem
                exact hs (hsub ⟨ht.1.le.trans hs_mem.1.le, hs_mem.2.trans hm.2.le⟩)
              have hf_eq := hF_diff t (Ioo_subset_Icc_self ht) m (Ioo_subset_Icc_self hm)
              dsimp [P] at hp ⊢; linarith
          have hconst_a : P a - F a = P m - F m := by
            have : (𝓝[Ioo a b] a).NeBot := left_nhdsWithin_Ioo_neBot hlt
            refine tendsto_nhds_unique
              (((hP_cont.sub hF_cont) a (left_mem_Icc.mpr hab)).tendsto.mono_left
                (nhdsWithin_mono a Ioo_subset_Icc_self)) ?_
            exact tendsto_const_nhds.congr'
              (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hconst_Ioo ht).symm)
          have hconst_b : P b - F b = P m - F m := by
            have : (𝓝[Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hlt
            refine tendsto_nhds_unique
              (((hP_cont.sub hF_cont) b (right_mem_Icc.mpr hab)).tendsto.mono_left
                (nhdsWithin_mono b Ioo_subset_Icc_self)) ?_
            exact tendsto_const_nhds.congr'
              (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hconst_Ioo ht).symm)
          have hFa : F a = 0 := by simp [F]
          change P b - P a = F b
          linarith
      | succ n ih =>
        intro a b ha hb hab hsub hcard
        by_cases hne : (S.filter fun x ↦ x ∈ Ioo a b).Nonempty
        · obtain ⟨p, hp⟩ := hne
          have hp_Ioo : p ∈ Ioo a b := (Finset.mem_filter.mp hp).2
          have hpI : p ∈ I := hsub (Ioo_subset_Icc_self hp_Ioo)
          have hcard_L : (S.filter fun x ↦ x ∈ Ioo a p).card ≤ n := by
            have hss : S.filter (fun x ↦ x ∈ Ioo a p) ⊂ S.filter (fun x ↦ x ∈ Ioo a b) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                ⟨(Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.trans hp_Ioo.2⟩⟩, ?_⟩
              intro heq
              exact (Finset.mem_filter.mp (heq ▸ hp)).2.2.ne rfl
            exact Nat.le_of_lt_succ ((Finset.card_lt_card hss).trans_le hcard)
          have hcard_R : (S.filter fun x ↦ x ∈ Ioo p b).card ≤ n := by
            have hss : S.filter (fun x ↦ x ∈ Ioo p b) ⊂ S.filter (fun x ↦ x ∈ Ioo a b) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                ⟨hp_Ioo.1.trans (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2⟩⟩, ?_⟩
              intro heq
              exact (Finset.mem_filter.mp (heq ▸ hp)).2.1.ne rfl
            exact Nat.le_of_lt_succ ((Finset.card_lt_card hss).trans_le hcard)
          have hL := ih a p ha hpI hp_Ioo.1.le ((Icc_subset_Icc_right hp_Ioo.2.le).trans hsub)
            hcard_L
          have hR := ih p b hpI hb hp_Ioo.2.le ((Icc_subset_Icc_left hp_Ioo.1.le).trans hsub)
            hcard_R
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((h𝒱_cont.mono (by rw [uIcc_of_le hp_Ioo.1.le]; exact
              (Icc_subset_Icc_right hp_Ioo.2.le).trans hsub)).intervalIntegrable (μ := volume))
            ((h𝒱_cont.mono (by rw [uIcc_of_le hp_Ioo.2.le]; exact
              (Icc_subset_Icc_left hp_Ioo.1.le).trans hsub)).intervalIntegrable (μ := volume))
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ih a b ha hb hab hsub (by rw [hne]; simp)
    intro a ha b hb hab hsub
    rw [hkey (S.filter fun x ↦ x ∈ Ioo a b).card a b ha hb hab hsub le_rfl]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_imp_of_ae_restrict h𝒱_ae_I] with s hs hs_mem
    exact hs (hsub (Ioc_subset_Icc_self hs_mem))
  refine ⟨hI, hφ_cont, hφ_mem, hae_diff, hloc_int, hprim, ?_⟩
  let H : ℝ → ℝ := fun ξ ↦ 𝒱 ξ - f (φ ξ) + c * φ ξ
  have hH_cont : ContinuousOn H I :=
    (h𝒱_cont.sub (hf.comp hφ_cont hφ_mem)).add (continuousOn_const.mul hφ_cont)
  have hgφ_cont : ContinuousOn (fun ξ ↦ -g (φ ξ)) I := (hg.comp hφ_cont hφ_mem).neg
  have hH_deriv_off : ∀ ξ ∈ I \ (S : Set ℝ), HasDerivAt H (-g (φ ξ)) ξ := by
    intro ξ hξ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp htw.isOpen ξ hξ
    have hab : ξ - δ < ξ + δ := by linarith
    have hξ_mem : ξ ∈ Ioo (ξ - δ) (ξ + δ) := ⟨by linarith, by linarith⟩
    have hsub : Ioo (ξ - δ) (ξ + δ) ⊆ I \ (S : Set ℝ) := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨C, _, hflux_loc, hG_deriv, _⟩ :=
      exists_const_flux_primitive_deriv_on_Ioo hf hg hab (htw.mono isOpen_Ioo hsub)
    let m := (ξ - δ + (ξ + δ)) / 2
    have h𝒱_loc : 𝒱 =ᵐ[volume.restrict (Ioo (ξ - δ) (ξ + δ))]
        fun t ↦ C + f (φ t) - c * φ t - ∫ s in m..t, g (φ s) :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub h𝒱_ae) hflux_loc
    have hRHS_cont : ContinuousOn (fun t ↦ C - ∫ s in m..t, g (φ s)) (Ioo (ξ - δ) (ξ + δ)) :=
      continuousOn_const.sub fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt
    have hH_ae : H =ᵐ[volume.restrict (Ioo (ξ - δ) (ξ + δ))]
        fun t ↦ C - ∫ s in m..t, g (φ s) := by
      filter_upwards [h𝒱_loc] with t ht; dsimp [H]; linarith
    have hH_eq := Measure.eqOn_open_of_ae_eq hH_ae isOpen_Ioo
      (hH_cont.mono (hsub.trans sdiff_subset)) hRHS_cont
    have hd : HasDerivAt (fun t ↦ C - ∫ s in m..t, g (φ s)) (-g (φ ξ)) ξ := by
      have hgm : HasDerivAt (fun t ↦ ∫ s in m..t, g (φ s)) (g (φ ξ)) ξ := hG_deriv ξ hξ_mem
      simpa using hgm.const_sub C
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hξ_mem) fun t ht ↦ hH_eq ht)
  have hH_deriv_all : ∀ ξ ∈ I, HasDerivAt H (-g (φ ξ)) ξ := by
    intro ξ hξ
    by_cases hξS : ξ ∈ (S : Set ℝ)
    · have hopen_punct : IsOpen (I \ ((S.erase ξ : Finset ℝ) : Set ℝ)) :=
        hI.sdiff (S.erase ξ).finite_toSet.isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_punct ξ ⟨hξ, by simp⟩
      have hsub_punct : Ioo (ξ - δ) (ξ + δ) ⊆ I \ ((S.erase ξ : Finset ℝ) : Set ℝ) :=
        fun x hx ↦ hball <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsub_I : Ioo (ξ - δ) (ξ + δ) ⊆ I := hsub_punct.trans sdiff_subset
      have hH_ne : ∀ y ∈ Ioo (ξ - δ) (ξ + δ), y ≠ ξ → HasDerivAt H (-g (φ y)) y :=
        fun y hy hne ↦ hH_deriv_off y ⟨hsub_I hy, fun hyS ↦
          (hsub_punct hy).2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hyS⟩))⟩
      let K_int : ℝ → ℝ := fun t ↦ ∫ s in ξ..t, -g (φ s)
      have hK_deriv : ∀ t ∈ Ioo (ξ - δ) (ξ + δ), HasDerivAt K_int (-g (φ t)) t := by
        intro t ht
        have hint : IntervalIntegrable (fun s ↦ -g (φ s)) volume ξ t :=
          (hgφ_cont.mono ((uIcc_subset_Ioo_of_mem' ⟨by linarith, by linarith⟩ ht).trans
            hsub_I)).intervalIntegrable
        exact intervalIntegral.integral_hasDerivAt_right hint
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hgφ_cont.mono hsub_I) t ht)
          ((hgφ_cont.mono hsub_I).continuousAt (isOpen_Ioo.mem_nhds ht))
      have hconst_half : ∀ a' b', a' < b' → Icc a' b' ⊆ Ioo (ξ - δ) (ξ + δ) →
          (∀ y ∈ Ioo a' b', y ≠ ξ) → ∀ t ∈ Icc a' b', H t - K_int t = H a' - K_int a' := by
        intro a' b' hab' hIcc_sub hy_ne t ht
        have hc : ContinuousOn (fun s ↦ H s - K_int s) (Icc a' b') :=
          (hH_cont.mono (hIcc_sub.trans hsub_I)).sub
            fun s hs ↦ (hK_deriv s (hIcc_sub hs)).continuousAt.continuousWithinAt
        have hd0 : ∀ s ∈ Ioo a' b', HasDerivAt (fun u ↦ H u - K_int u) 0 s := fun s hs ↦ by
          have h1 := hH_ne s (hIcc_sub (Ioo_subset_Icc_self hs)) (hy_ne s hs)
          have h2 := hK_deriv s (hIcc_sub (Ioo_subset_Icc_self hs))
          exact (h1.sub h2).congr_deriv (sub_self _)
        have hdiff_int : DifferentiableOn ℝ (fun s ↦ H s - K_int s) (interior (Icc a' b')) := by
          rw [interior_Icc]
          exact fun s hs ↦ (hd0 s hs).differentiableAt.differentiableWithinAt
        have hmono : MonotoneOn (fun s ↦ H s - K_int s) (Icc a' b') :=
          monotoneOn_of_deriv_nonneg (convex_Icc a' b') hc hdiff_int fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hd0 s hs).deriv]
        have hanti : AntitoneOn (fun s ↦ H s - K_int s) (Icc a' b') :=
          antitoneOn_of_deriv_nonpos (convex_Icc a' b') hc hdiff_int fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hd0 s hs).deriv]
        exact le_antisymm (hanti ⟨le_rfl, hab'.le⟩ ht ht.1) (hmono ⟨le_rfl, hab'.le⟩ ht ht.1)
      have hR_eq := hconst_half ξ (ξ + δ / 2) (by linarith)
        (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (fun y hy ↦ hy.1.ne')
      have hL_eq := hconst_half (ξ - δ / 2) ξ (by linarith)
        (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (fun y hy ↦ hy.2.ne)
      have hH_eq_loc : H =ᶠ[𝓝 ξ] fun t ↦ H ξ + K_int t := by
        have hKξ : K_int ξ = 0 := by simp [K_int]
        filter_upwards [isOpen_Ioo.mem_nhds (show ξ ∈ Ioo (ξ - δ / 2) (ξ + δ / 2) by
          exact ⟨by linarith, by linarith⟩)] with t ht
        rcases le_total ξ t with hle | hge
        · have h1 := hR_eq t ⟨hle, ht.2.le⟩
          linarith
        · have h1 := hL_eq t ⟨ht.1.le, hge⟩
          have h2 := hL_eq ξ ⟨by linarith, le_rfl⟩
          linarith
      exact ((hK_deriv ξ ⟨by linarith, by linarith⟩).const_add (H ξ)).congr_of_eventuallyEq
        hH_eq_loc
    · exact hH_deriv_off ξ ⟨hξ, hξS⟩
  -- Finish `weak_eq` by integrating `(H * ψ)'` on `[-M, M]`.
  intro ψ hψ hcs hsupp
  classical
  let K_prod : ℝ → ℝ := fun ξ ↦ if ξ ∈ I then H ξ * ψ ξ else 0
  let K_deriv : ℝ → ℝ := fun ξ ↦ if ξ ∈ I then H ξ * deriv ψ ξ - g (φ ξ) * ψ ξ else 0
  have hK_hasDeriv : ∀ ξ : ℝ, HasDerivAt K_prod (K_deriv ξ) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ I
    · have hev : K_prod =ᶠ[𝓝 ξ] fun t ↦ H t * ψ t :=
        eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ by simp [K_prod, ht]
      have hd := (hH_deriv_all ξ hξ).mul (hψ.contDiffAt.differentiableAt (by simp)).hasDerivAt
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [K_deriv, hξ, ↓reduceIte]; ring
    · have hnot_supp : ξ ∉ tsupport ψ := fun h ↦ hξ (hsupp h)
      have hev : K_prod =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot_supp) fun t ht ↦ by
          dsimp [K_prod]; split_ifs <;> [simp [image_eq_zero_of_notMem_tsupport ht]; rfl]
      refine ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      simp [K_deriv, hξ]
  have hK_deriv_cont : Continuous K_deriv := by
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ξ ∈ I
    · have hc_on : ContinuousOn (fun t ↦ H t * deriv ψ t - g (φ t) * ψ t) I :=
        (hH_cont.mul (hψ.continuous_deriv (by simp)).continuousOn).sub
          ((hg.comp hφ_cont hφ_mem).mul hψ.continuous.continuousOn)
      exact (hc_on.continuousAt (hI.mem_nhds hξ)).congr
        (eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ by simp [K_deriv, ht])
    · have hnot_supp : ξ ∉ tsupport ψ := fun h ↦ hξ (hsupp h)
      have hev0 : K_deriv =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot_supp) fun t ht ↦ by
          have ht' : t ∉ tsupport ψ := ht
          have hd0 : deriv ψ t = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ ht' (tsupport_deriv_subset h)
          dsimp [K_deriv]
          split_ifs
          · simp [image_eq_zero_of_notMem_tsupport ht', hd0]
          · rfl
      exact continuousAt_const.congr hev0.symm
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball 0
  let M := max R 1
  have hsubM : tsupport ψ ⊆ Ioo (-M) M := fun x hx ↦ by
    have hx' : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hR hx
    exact ⟨by dsimp [M]; linarith [(abs_lt.mp hx').1, le_max_left R 1],
      by dsimp [M]; linarith [(abs_lt.mp hx').2, le_max_left R 1]⟩
  have hK_zero_outside : ∀ x, x ∉ Ioo (-M) M → K_prod x = 0 ∧ K_deriv x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport ψ := fun h ↦ hx (hsubM h)
    have hd0 : deriv ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h)
    have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    refine ⟨by dsimp [K_prod]; split_ifs <;> simp [h0],
      by dsimp [K_deriv]; split_ifs <;> simp [h0, hd0]⟩
  have hint_K : ∫ ξ, K_deriv ξ = 0 := by
    have h1 : ∫ ξ, K_deriv ξ = ∫ ξ in (-M)..M, K_deriv ξ := by
      rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 1]),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      exact (hK_zero_outside x fun hm ↦ hx (mem_Ioc.mpr ⟨hm.1, hm.2.le⟩)).2
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hK_hasDeriv x)
      (hK_deriv_cont.intervalIntegrable (-M) M)]
    rw [(hK_zero_outside M fun h ↦ h.2.ne rfl).1, (hK_zero_outside (-M) fun h ↦ h.1.ne rfl).1,
      sub_self]
  rw [← hint_K]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hI.measurableSet).mp h𝒱_ae_I] with ξ hξ_ae
  by_cases hξ : ξ ∈ I
  · simp only [K_deriv, hξ, ↓reduceIte, H, ← hξ_ae hξ]
  · have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (hsupp h)
    have hd0 : deriv ψ ξ = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h)
    simp [K_deriv, hξ, image_eq_zero_of_notMem_tsupport hnot, hd0]

/-- **Global continuous-flux gluing for traveling waves on `ℝ`**: if `φ : ℝ → ℝ` is continuous with
values in `[0, 1]`, is a weak traveling wave on `ℝ \ S` for a finite interface set `S`, and
`D(φ) φ'` admits a globally continuous extension `𝒱` on `ℝ`, then `φ` is a global traveling wave
(`IsGlobalTW f D g c φ`). -/
theorem isGlobalTW_of_piecewise_classical {f D g : ℝ → ℝ} {S : Finset ℝ} {c : ℝ} {φ 𝒱 : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hφ_cont : Continuous φ)
    (hφ_mem : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (htw : IsTravelingWave f D g (univ \ (S : Set ℝ)) c φ)
    (h𝒱_cont : Continuous 𝒱)
    (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ) :
    IsGlobalTW f D g c φ :=
  isTravelingWave_of_piecewise_classical hf hD hg isOpen_univ hφ_cont.continuousOn
    (fun ξ _ ↦ hφ_mem ξ) htw h𝒱_cont.continuousOn (ae_restrict_of_ae h𝒱_ae)

/-- **Plateau stretching invariance at level `γ` (`(2.3)` / Lemma 3.1)**:
if `(f, D, g)` is a sign-changing bistable system, `φ` is a wavefront with speed `c`, `φ ξ_γ = γ`,
the continuous flux extension `𝒱` of `D(φ) φ'` satisfies `𝒱 ξ_γ = 0`, and `0 ≤ δ₁`, `0 ≤ δ₂`, then
`stretchProfile φ γ ξ_γ δ₁ δ₂` is also a wavefront with speed `c`. -/
theorem isWavefront_stretchProfile {f D g : ℝ → ℝ} {α γ c ξ_γ δ₁ δ₂ : ℝ} {φ 𝒱 : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (hφ_γ : φ ξ_γ = γ) (h𝒱_cont : Continuous 𝒱)
    (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ) (h𝒱_γ : 𝒱 ξ_γ = 0)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    IsWavefront f D g c (stretchProfile φ γ ξ_γ δ₁ δ₂) := by
  let a := ξ_γ - δ₁
  let b := ξ_γ + δ₂
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let φ_s := stretchProfile φ γ ξ_γ δ₁ δ₂
  -- 1. Continuity of `φ_s` on `ℝ`
  have hφs_cont : Continuous φ_s := by
    have h1 : Continuous (fun ξ ↦ if ξ ≤ a then φ (ξ + δ₁) else γ) := by
      refine Continuous.if_le (hwf.continuous.comp (continuous_id.add continuous_const))
        continuous_const continuous_id continuous_const ?_
      intro x hx; subst hx; simp [a, hφ_γ]
    have heq : φ_s = fun ξ ↦ if ξ ≤ b then (if ξ ≤ a then φ (ξ + δ₁) else γ) else φ (ξ - δ₂) := by
      ext ξ; dsimp [φ_s, a, b]
      by_cases hlt : ξ < ξ_γ - δ₁
      · have hle_a : ξ ≤ ξ_γ - δ₁ := hlt.le
        have hle_b : ξ ≤ ξ_γ + δ₂ := by linarith
        simp [hlt, hle_a, hle_b]
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt_a
        · have hle_b : ξ_γ - δ₁ ≤ ξ_γ + δ₂ := by linarith
          simp [hle_b, hφ_γ]
        · by_cases hle_b : ξ ≤ ξ_γ + δ₂
          · simp [hlt, not_le.mpr hgt_a, hle_b]
          · simp [hlt, hle_b]
    rw [heq]
    refine Continuous.if_le h1 (hwf.continuous.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const ?_
    intro x hx; subst hx
    rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
    · have hδ10 : δ₁ = 0 := by dsimp [a, b] at heq_ab; linarith
      have hδ20 : δ₂ = 0 := by dsimp [a, b] at heq_ab; linarith
      simp [a, b, hδ10, hδ20]
    · simp [not_le.mpr hlt_ab, b, hφ_γ]
  have hφs_mem : ∀ ξ : ℝ, φ_s ξ ∈ Icc (0 : ℝ) 1 := by
    intro ξ
    dsimp [φ_s]
    split_ifs
    · exact hwf.range_subset_Icc _
    · exact Ioo_subset_Icc_self hs.reaction.gamma_mem
    · exact hwf.range_subset_Icc _
  have hφs_anti : Antitone φ_s := by
    intro x y hxy
    by_cases hx1 : x < a
    · rw [show φ_s x = φ (x + δ₁) from stretchProfile_of_lt hx1]
      by_cases hy1 : y < a
      · rw [show φ_s y = φ (y + δ₁) from stretchProfile_of_lt hy1]
        exact hwf.antitone (add_le_add_left hxy δ₁)
      · by_cases hy2 : y ≤ b
        · rw [show φ_s y = γ from stretchProfile_of_mem_Icc (not_lt.mp hy1) hy2, ← hφ_γ]
          exact hwf.antitone (by dsimp [a] at hx1; linarith)
        · rw [show φ_s y = φ (y - δ₂) from stretchProfile_of_gt (not_lt.mp hy1) (not_le.mp hy2)]
          exact hwf.antitone (by dsimp [a, b] at hx1 hy2; linarith)
    · have hxa : a ≤ x := not_lt.mp hx1
      have hya : a ≤ y := hxa.trans hxy
      by_cases hx2 : x ≤ b
      · rw [show φ_s x = γ from stretchProfile_of_mem_Icc hxa hx2]
        by_cases hy2 : y ≤ b
        · rw [show φ_s y = γ from stretchProfile_of_mem_Icc hya hy2]
        · rw [show φ_s y = φ (y - δ₂) from stretchProfile_of_gt hya (not_le.mp hy2), ← hφ_γ]
          exact hwf.antitone (by dsimp [b] at hy2; linarith)
      · have hxb : b < x := not_le.mp hx2
        have hyb : b < y := hxb.trans_le hxy
        rw [show φ_s x = φ (x - δ₂) from stretchProfile_of_gt hxa hxb,
          show φ_s y = φ (y - δ₂) from stretchProfile_of_gt hya hyb]
        exact hwf.antitone (sub_le_sub_right hxy δ₂)
  have hφs_bot : Tendsto φ_s atBot (𝓝 1) := by
    refine (hwf.translate δ₁).tendsto_atBot.congr' ?_
    filter_upwards [eventually_lt_atBot a] with ξ hξ
    exact (stretchProfile_of_lt hξ).symm
  have hφs_top : Tendsto φ_s atTop (𝓝 0) := by
    refine (hwf.translate (-δ₂)).tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop b] with ξ hξ
    change φ (ξ + -δ₂) = stretchProfile φ γ ξ_γ δ₁ δ₂ ξ
    rw [← sub_eq_add_neg, stretchProfile_of_gt (hab.trans hξ.le) hξ]
  let 𝒱_s : ℝ → ℝ := fun ξ ↦
    if ξ < a then 𝒱 (ξ + δ₁) else if ξ ≤ b then 0 else 𝒱 (ξ - δ₂)
  have h𝒱s_cont : Continuous 𝒱_s := by
    have h1 : Continuous (fun ξ ↦ if ξ ≤ a then 𝒱 (ξ + δ₁) else 0) := by
      refine Continuous.if_le (h𝒱_cont.comp (continuous_id.add continuous_const))
        continuous_const continuous_id continuous_const ?_
      intro x hx; subst hx; simp [a, h𝒱_γ]
    have heq : 𝒱_s = fun ξ ↦ if ξ ≤ b then (if ξ ≤ a then 𝒱 (ξ + δ₁) else 0) else 𝒱 (ξ - δ₂) := by
      ext ξ; dsimp [𝒱_s]
      by_cases hlt : ξ < a
      · have hle_b : ξ ≤ b := hlt.le.trans hab
        simp [hlt, hlt.le, hle_b]
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt_a
        · simp [hab, a, h𝒱_γ]
        · by_cases hle_b : ξ ≤ b
          · simp [hlt, not_le.mpr hgt_a, hle_b]
          · simp [hlt, hle_b]
    rw [heq]
    refine Continuous.if_le h1 (h𝒱_cont.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const ?_
    intro x hx; subst hx
    rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
    · have hδ10 : δ₁ = 0 := by dsimp [a, b] at heq_ab; linarith
      have hδ20 : δ₂ = 0 := by dsimp [a, b] at heq_ab; linarith
      simp [a, b, hδ10, hδ20]
    · simp [not_le.mpr hlt_ab, b, h𝒱_γ]
  let S : Finset ℝ := {a, b}
  have hunion : univ \ (S : Set ℝ) = (Iio a ∪ Ioo a b) ∪ Ioi b := by
    ext x
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_univ, mem_insert_iff,
      mem_singleton_iff, not_or, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨hxa, hxb⟩
      rcases lt_or_gt_of_ne hxa with hlt | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases lt_or_gt_of_ne hxb with hlt' | hgt'
        · exact Or.inl (Or.inr ⟨hgt, hlt'⟩)
        · exact Or.inr hgt'
    · rintro ((hlt | ⟨h1, h2⟩) | hgt)
      · exact ⟨hlt.ne, (hlt.trans_le hab).ne⟩
      · exact ⟨h1.ne', h2.ne⟩
      · exact ⟨(hab.trans_lt hgt).ne', hgt.ne'⟩
  have htw_L : IsTravelingWave f D g (Iio a) c φ_s :=
    ((hwf.translate δ₁).globalTW.mono isOpen_Iio (subset_univ (Iio a))).congr_on
      fun ξ hξ ↦ (stretchProfile_of_lt hξ).symm
  have htw_M : IsTravelingWave f D g (Ioo a b) c φ_s :=
    (isTravelingWave_const (f := f) (D := D) isOpen_Ioo c
      (Ioo_subset_Icc_self hs.reaction.gamma_mem) hs.reaction.map_gamma).congr_on
      fun ξ hξ ↦ (stretchProfile_of_mem_Icc hξ.1.le hξ.2.le).symm
  have htw_R : IsTravelingWave f D g (Ioi b) c φ_s :=
    ((hwf.translate (-δ₂)).globalTW.mono isOpen_Ioi (subset_univ (Ioi b))).congr_on fun ξ hξ ↦ by
      change φ (ξ + -δ₂) = stretchProfile φ γ ξ_γ δ₁ δ₂ ξ
      rw [← sub_eq_add_neg, stretchProfile_of_gt (hab.trans hξ.le) hξ]
  have htw_off : IsTravelingWave f D g (univ \ (S : Set ℝ)) c φ_s := by
    rw [hunion]
    have hd1 : Disjoint (Iio a) (Ioo a b) := disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.not_gt hx2.1
    have hd2 : Disjoint (Iio a ∪ Ioo a b) (Ioi b) := disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx1 with hx1 | hx1
      · exact (lt_of_lt_of_le hx1 hab).not_gt hx2
      · exact hx1.2.not_gt hx2
    exact (htw_L.disjoint_union hs.convection.continuousOn hs.reaction.continuousOn htw_M
      hd1).disjoint_union hs.convection.continuousOn hs.reaction.continuousOn htw_R hd2
  have h𝒱s_ae : 𝒱_s =ᵐ[volume] fun ξ ↦ D (φ_s ξ) * deriv φ_s ξ := by
    have hae_L : ∀ᵐ ξ ∂volume, 𝒱 (ξ + δ₁) = D (φ (ξ + δ₁)) * deriv φ (ξ + δ₁) :=
      (measurePreserving_add_right volume δ₁).quasiMeasurePreserving.ae h𝒱_ae
    have hae_R : ∀ᵐ ξ ∂volume, 𝒱 (ξ - δ₂) = D (φ (ξ - δ₂)) * deriv φ (ξ - δ₂) :=
      (measurePreserving_sub_right volume δ₂).quasiMeasurePreserving.ae h𝒱_ae
    have hnot_ab : ∀ᵐ ξ ∂volume, ξ ≠ a ∧ ξ ≠ b :=
      (ae_iff.mpr (by simp : volume {ξ : ℝ | ¬ ξ ≠ a} = 0)).and
        (ae_iff.mpr (by simp : volume {ξ : ℝ | ¬ ξ ≠ b} = 0))
    filter_upwards [hae_L, hae_R, hnot_ab] with ξ hL hR ⟨hne_a, hne_b⟩
    rcases lt_or_gt_of_ne hne_a with hlt_a | hgt_a
    · have hev : φ_s =ᶠ[𝓝 ξ] fun t ↦ φ (t + δ₁) :=
        eventually_of_mem (Iio_mem_nhds hlt_a) fun t ht ↦ stretchProfile_of_lt ht
      simp only [𝒱_s, hlt_a, ↓reduceIte, stretchProfile_of_lt hlt_a, φ_s]
      rw [hev.deriv_eq, deriv_comp_add_const]
      exact hL
    · rcases lt_or_gt_of_ne hne_b with hlt_b | hgt_b
      · have hev : φ_s =ᶠ[𝓝 ξ] fun _ ↦ γ :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt_a, hlt_b⟩) fun t ht ↦
            stretchProfile_of_mem_Icc ht.1.le ht.2.le
        simp only [𝒱_s, not_lt.mpr hgt_a.le, ↓reduceIte, hlt_b.le]
        rw [hev.deriv_eq, deriv_const, mul_zero]
      · have hev : φ_s =ᶠ[𝓝 ξ] fun t ↦ φ (t - δ₂) :=
          eventually_of_mem (Ioi_mem_nhds hgt_b) fun t ht ↦
            stretchProfile_of_gt (hab.trans ht.le) ht
        simp only [𝒱_s, not_lt.mpr hgt_a.le, not_le.mpr hgt_b, ↓reduceIte,
          stretchProfile_of_gt hgt_a.le hgt_b, φ_s]
        rw [hev.deriv_eq, deriv_comp_sub_const]
        exact hR
  exact ⟨isGlobalTW_of_piecewise_classical hs.convection.continuousOn hs.diffusivity.continuousOn
    hs.reaction.continuousOn hφs_cont hφs_mem htw_off h𝒱s_cont h𝒱s_ae,
    hφs_anti, hφs_bot, hφs_top⟩

end PiecewiseGluing

end Papers.arxiv_2107_10530

end
