module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.MemoryInequalities

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Energy Estimates and Coupling Bounds for Unequal Wave Speeds

This module formalizes the second-order differentiated system `(P_*)` and Lemmas 5.1–5.3 and
Corollary 5.1 from Section 5 of `arXiv:2102.12590v1` (`main.tex:805-904`):
1. The time-differentiated viscoelastic Bresse system `IsDiffSystemSolution` (`\label{p2}`) and
   second-order energy derivative `energyStarDeriv` (`\label{e5s2}`).
2. **Lemma 5.1** (`\label{l5s2}`, `\label{e6s2}`): `hasDerivWithinAt_energyStar`,
   `energyStar_le_uniform`, and `energyStar_le`.
3. **Lemma 5.2** (`\label{l6s2}`, `\label{e7s2}`): fractional Hölder bounds
   `memoryConv_dtH1_le_rpow_mul_rpow(_uniform)` and
   `memoryConv_dtH1_le_rpow_mul_rpow_half(_uniform)`.
4. **Corollary 5.1** (`\label{c2s2}`): `xi_mul_memoryConv_dtH1_le_uniform` and
   `xi_mul_memoryConv_dtH1_le` (the Errata Item 4 counterexample correcting `2 / ρ₁` to `2 / ρ₂`
   in `main.tex:870` lives in `SecondOrderErratum.lean`).
5. **Lemma 5.3** (`\label{l1s5}`, `\label{e2s5}`): `coupling_inner_dt_phi_deriv_dt_psi_le_uniform`
   and `coupling_inner_dt_phi_deriv_dt_psi_le` (with typographical `k₂ / k₂` in `main.tex:889`
   corrected to `k₂ / k₁`).
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Differentiated System `(P_*)` (`\label{p2}`) and Second-Order Energy Derivative -/

/-- Time-differentiated viscoelastic Bresse system `(P_*)` (`\label{p2}`, `main.tex:812-818`)
satisfied by `(φ_t, ψ_t, w_t) = (dtH1 φ, dtH1 ψ, dtH1 w)` along regular solutions of `(P)` on
`[0, ∞)`. -/
structure IsDiffSystemSolution (P : BresseParams) (g : ℝ → ℝ) (ψ₀ : SpaceH2 P.L)
    (φ ψ w : ℝ → SpaceH2 P.L)
    (φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L)
    (φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L) : Prop where
  /-- First differentiability of `φ` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_φ : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (φ t)) (Ici 0)
  /-- First differentiability of `ψ` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_ψ : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (ψ t)) (Ici 0)
  /-- First differentiability of `w` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_w : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (w t)) (Ici 0)
  /-- Dirichlet boundary membership `φ_t(t) ∈ H¹_0(0, L)` for `t ≥ 0`. -/
  mem_dt_φ : ∀ t ≥ 0, dtH1 φ t ∈ DirichletH1 P.L
  /-- Mean-zero membership `ψ_t(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dt_ψ : ∀ t ≥ 0, dtH1 ψ t ∈ MeanZeroH1 P.L
  /-- Mean-zero membership `w_t(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dt_w : ∀ t ≥ 0, dtH1 w t ∈ MeanZeroH1 P.L
  /-- Continuity `φ_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_φ : ContinuousOn (dtH1 φ) (Ici 0)
  /-- Continuity `ψ_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_ψ : ContinuousOn (dtH1 ψ) (Ici 0)
  /-- Continuity `w_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_w : ContinuousOn (dtH1 w) (Ici 0)
  /-- Dirichlet boundary membership `φ_tt(t) ∈ H¹_0(0, L)` for `t ≥ 0`. -/
  mem_dtt_φ : ∀ t ≥ 0, φ_tt t ∈ DirichletH1 P.L
  /-- Mean-zero membership `ψ_tt(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dtt_ψ : ∀ t ≥ 0, ψ_tt t ∈ MeanZeroH1 P.L
  /-- Mean-zero membership `w_tt(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dtt_w : ∀ t ≥ 0, w_tt t ∈ MeanZeroH1 P.L
  /-- Right-sided `H¹` derivative of `φ_t` is `φ_tt` on `[0, ∞)`. -/
  hasDeriv_dt_φ : ∀ t ≥ 0, HasDerivWithinAt (dtH1 φ) (φ_tt t) (Ici 0) t
  /-- Right-sided `H¹` derivative of `ψ_t` is `ψ_tt` on `[0, ∞)`. -/
  hasDeriv_dt_ψ : ∀ t ≥ 0, HasDerivWithinAt (dtH1 ψ) (ψ_tt t) (Ici 0) t
  /-- Right-sided `H¹` derivative of `w_t` is `w_tt` on `[0, ∞)`. -/
  hasDeriv_dt_w : ∀ t ≥ 0, HasDerivWithinAt (dtH1 w) (w_tt t) (Ici 0) t
  /-- Continuity `φ_tt ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dtt_φ : ContinuousOn φ_tt (Ici 0)
  /-- Continuity `ψ_tt ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dtt_ψ : ContinuousOn ψ_tt (Ici 0)
  /-- Continuity `w_tt ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dtt_w : ContinuousOn w_tt (Ici 0)
  /-- Right-sided `L²` derivative of `φ_tt` is `φ_ttt` on `[0, ∞)`. -/
  hasDeriv_dtt_φ : ∀ t ≥ 0, HasDerivWithinAt (dttL2 φ) (φ_ttt t) (Ici 0) t
  /-- Right-sided `L²` derivative of `ψ_tt` is `ψ_ttt` on `[0, ∞)`. -/
  hasDeriv_dtt_ψ : ∀ t ≥ 0, HasDerivWithinAt (dttL2 ψ) (ψ_ttt t) (Ici 0) t
  /-- Right-sided `L²` derivative of `w_tt` is `w_ttt` on `[0, ∞)`. -/
  hasDeriv_dtt_w : ∀ t ≥ 0, HasDerivWithinAt (dttL2 w) (w_ttt t) (Ici 0) t
  /-- Variational form of the first equation of `(P_*)` (`\label{p2}`, `main.tex:814`). -/
  diff_pde1 : ∀ v ∈ DirichletH1 P.L, ∀ t ≥ 0,
    P.ρ₁ * ⟪φ_ttt t, h1ValL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
        P.l • h1ValL P.L (dtH1 w t), h1DerivL P.L v⟫_ℝ -
      P.l * P.k₃ * ⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t),
        h1ValL P.L v⟫_ℝ = 0
  /-- Variational form of the second equation of `(P_*)` (`\label{p2}`, `main.tex:815`). -/
  diff_pde2 : ∀ v ∈ MeanZeroH1 P.L, ∀ t ≥ 0,
    P.ρ₂ * ⟪ψ_ttt t, h1ValL P.L v⟫_ℝ +
      P.k₂ * ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
        P.l • h1ValL P.L (dtH1 w t), h1ValL P.L v⟫_ℝ -
      (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (dtH1 ψ s), h1DerivL P.L v⟫_ℝ) +
      g t * ⟪h2Deriv2L P.L ψ₀, h1ValL P.L v⟫_ℝ = 0
  /-- Variational form of the third equation of `(P_*)` (`\label{p2}`, `main.tex:816`). -/
  diff_pde3 : ∀ v ∈ MeanZeroH1 P.L, ∀ t ≥ 0,
    P.ρ₁ * ⟪w_ttt t, h1ValL P.L v⟫_ℝ +
      P.k₃ * ⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t), h1DerivL P.L v⟫_ℝ +
      P.l * P.k₁ * ⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
        P.l • h1ValL P.L (dtH1 w t), h1ValL P.L v⟫_ℝ = 0
  /-- Initial shear angle `ψ(0) = ψ₀`. -/
  ic_ψ : ψ 0 = ψ₀

namespace IsDiffSystemSolution

private lemma dttL2_eq_of_hasDeriv {L : ℝ} {u : ℝ → SpaceH2 L} {u_tt : ℝ → SpaceH1 L}
    (hd : ∀ t ≥ 0, HasDerivWithinAt (dtH1 u) (u_tt t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    dttL2 u t = h1ValL L (u_tt t) := by
  rw [dttL2_def, dtL2_def]
  exact ((h1ValL L).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

lemma dttL2_φ_eq {P : BresseParams} {g : ℝ → ℝ} {ψ₀ : SpaceH2 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt)
    {t : ℝ} (ht : 0 ≤ t) : dttL2 φ t = h1ValL P.L (φ_tt t) :=
  dttL2_eq_of_hasDeriv hDiff.hasDeriv_dt_φ ht

lemma dttL2_ψ_eq {P : BresseParams} {g : ℝ → ℝ} {ψ₀ : SpaceH2 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt)
    {t : ℝ} (ht : 0 ≤ t) : dttL2 ψ t = h1ValL P.L (ψ_tt t) :=
  dttL2_eq_of_hasDeriv hDiff.hasDeriv_dt_ψ ht

lemma dttL2_w_eq {P : BresseParams} {g : ℝ → ℝ} {ψ₀ : SpaceH2 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt)
    {t : ℝ} (ht : 0 ≤ t) : dttL2 w t = h1ValL P.L (w_tt t) :=
  dttL2_eq_of_hasDeriv hDiff.hasDeriv_dt_w ht

end IsDiffSystemSolution

/-- Right-sided time derivative `E_*'(t)` of the second-order energy along `(P_*)`
(`\label{e5s2}`, `main.tex:830`). -/
noncomputable def energyStarDeriv (P : BresseParams) (g : ℝ → ℝ)
    (ψ : ℝ → SpaceH2 P.L) (ψ₀ : SpaceH2 P.L) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (dtH1 ψ t)‖ ^ 2 +
    (1 / 2 : ℝ) * memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t -
    g t * ⟪dttL2 ψ t, h2Deriv2L P.L ψ₀⟫_ℝ

lemma energyStarDeriv_def (P : BresseParams) (g : ℝ → ℝ)
    (ψ : ℝ → SpaceH2 P.L) (ψ₀ : SpaceH2 P.L) (t : ℝ) :
    energyStarDeriv P g ψ ψ₀ t =
      -(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (dtH1 ψ t)‖ ^ 2 +
        (1 / 2 : ℝ) * memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t -
        g t * ⟪dttL2 ψ t, h2Deriv2L P.L ψ₀⟫_ℝ := by rfl

/-! ### 2. Lemma 5.1 (`\label{l5s2}`, `\label{e5s2}`, `\label{e6s2}`): `E_*'(t)` and Gronwall -/

private noncomputable def gExt (g : ℝ → ℝ) (u : ℝ) : ℝ := g (max u 0)

private lemma continuous_gExt {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) : Continuous (gExt g) :=
  hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0

private lemma gExt_of_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : gExt g u = g u := by
  simp [gExt, max_eq_left hu]

private lemma hasDerivWithinAt_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {u' : E} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) (2 * ⟪u', u t⟫_ℝ) s t := by
  have hd : HasDerivWithinAt (fun τ ↦ ⟪u τ, u τ⟫_ℝ) (⟪u t, u'⟫_ℝ + ⟪u', u t⟫_ℝ) s t :=
    hu.inner ℝ hu
  refine (hd.congr (fun τ _ ↦ (real_inner_self_eq_norm_sq (u τ)).symm)
    (real_inner_self_eq_norm_sq (u t)).symm).congr_deriv ?_
  rw [real_inner_comm (u t) u']; ring

private lemma hilbert_memoryConv_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {v v' : ℝ → H}
    (hv : ContinuousOn v (Ici 0)) (hv' : ContinuousOn v' (Ici 0))
    (hdv : ∀ t ≥ 0, HasDerivWithinAt v (v' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * ‖v τ - v s‖ ^ 2)
      ((∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2) +
        2 * ⟪v' t, ∫ s in (0 : ℝ)..t, g (t - s) • (v t - v s)⟫_ℝ) (Ici 0) t := by
  set T := t + 1
  have h0T : (0 : ℝ) ≤ T := by linarith
  let vE : ℝ → H := fun s ↦ if 0 ≤ s then v s else v 0 + s • v' 0
  let vE' : ℝ → H := fun s ↦ if 0 ≤ s then v' s else v' 0
  have hvE_cont : Continuous vE := by
    have hIic : ContinuousOn vE (Iic 0) :=
      ((continuousOn_const (c := v 0)).add
        (continuousOn_id.smul (continuousOn_const (c := v' 0)))).congr
        fun s (hs : s ≤ 0) ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [vE]
          · simp [vE, not_le.mpr hlt]
    have hIci : ContinuousOn vE (Ici 0) := hv.congr fun s (hs : 0 ≤ s) ↦ by simp [vE, hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hvE'_cont : Continuous vE' := by
    have hIic : ContinuousOn vE' (Iic 0) :=
      (continuousOn_const (c := v' 0)).congr fun s (hs : s ≤ 0) ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [vE']
        · simp [vE', not_le.mpr hlt]
    have hIci : ContinuousOn vE' (Ici 0) := hv'.congr fun s (hs : 0 ≤ s) ↦ by simp [vE', hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hdvE : ∀ s, HasDerivAt vE (vE' s) s := by
    intro s
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have h0 : HasDerivAt (fun x : ℝ ↦ v 0 + x • v' 0) (v' 0) s := by
        simpa using ((hasDerivAt_id s).smul_const (v' 0)).const_add (v 0)
      have hev : vE =ᶠ[𝓝 s] fun x : ℝ ↦ v 0 + x • v' 0 := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
        simp [vE, not_le.mpr hx]
      simpa [vE', not_le.mpr hlt] using h0.congr_of_eventuallyEq hev
    · have h_ici : HasDerivWithinAt vE (vE' 0) (Ici 0) 0 := by
        simpa [vE'] using (hdv 0 le_rfl).congr
          (fun x (hx : 0 ≤ x) ↦ by simp [vE, hx]) (by simp [vE])
      have h_iic : HasDerivWithinAt vE (vE' 0) (Iic 0) 0 := by
        have h0 : HasDerivWithinAt (fun x : ℝ ↦ v 0 + x • v' 0) (v' 0) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (v' 0)).const_add (v 0)).hasDerivWithinAt
        simpa [vE'] using h0.congr (fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [vE]
          · simp [vE, not_le.mpr hlt]) (by simp [vE])
      have hunion := h_ici.union h_iic
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hev : vE =ᶠ[𝓝 s] v := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x)
        simp [vE, hx.le]
      simpa [vE', hgt.le] using ((hdv s hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
        hev
  let F : ℝ → ℝ → ℝ := fun u τ ↦ gExt g u * ‖vE τ - vE (τ - u)‖ ^ 2
  let Ft : ℝ → ℝ → ℝ := fun u τ ↦
    gExt g u * (2 * ⟪vE' τ - vE' (τ - u), vE τ - vE (τ - u)⟫_ℝ)
  have hF_cont : Continuous F.uncurry :=
    ((continuous_gExt hA1.continuousOn).comp continuous_fst).mul
      (((hvE_cont.comp continuous_snd).sub
        (hvE_cont.comp (continuous_snd.sub continuous_fst))).norm.pow 2)
  have hFt_cont : Continuous Ft.uncurry :=
    ((continuous_gExt hA1.continuousOn).comp continuous_fst).mul
      (continuous_const.mul
        (((hvE'_cont.comp continuous_snd).sub
          (hvE'_cont.comp (continuous_snd.sub continuous_fst))).inner
          ((hvE_cont.comp continuous_snd).sub
            (hvE_cont.comp (continuous_snd.sub continuous_fst)))))
  have hdF : ∀ u ∈ Icc 0 T, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ F u r) (Ft u τ) (Icc 0 T) τ := by
    intro u _ τ _
    have hd_sub : HasDerivAt (fun r : ℝ ↦ r - u) 1 τ := (hasDerivAt_id τ).sub_const u
    have hc1 : HasDerivAt (fun r : ℝ ↦ vE (r - u)) (vE' (τ - u)) τ := by
      simpa [Function.comp_def] using (hdvE (τ - u)).scomp τ hd_sub
    have hd_diff : HasDerivAt (fun r ↦ vE r - vE (r - u)) (vE' τ - vE' (τ - u)) τ :=
      (hdvE τ).sub hc1
    have hd_sq : HasDerivWithinAt (fun r ↦ ‖vE r - vE (r - u)‖ ^ 2)
        (2 * ⟪vE' τ - vE' (τ - u), vE τ - vE (τ - u)⟫_ℝ) (Icc 0 T) τ :=
      hasDerivWithinAt_norm_sq hd_diff.hasDerivWithinAt
    exact hd_sq.const_mul (gExt g u)
  have hd_leib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont.continuousOn hFt_cont.continuousOn hdF ⟨le_rfl, h0T⟩ ⟨ht, by linarith⟩
    self_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show t < T by linarith, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
  have hd_Ici : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, F u τ)
      (F t t * 1 + ∫ u in (0 : ℝ)..t, Ft u t) (Ici 0) t :=
    hd_leib.mono_of_mem_nhdsWithin hnhds
  have hcongr_fun : ∀ τ ≥ 0, (∫ u in (0 : ℝ)..τ, F u τ) =
      ∫ s in (0 : ℝ)..τ, g (τ - s) * ‖v τ - v s‖ ^ 2 := by
    intro τ hτ
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ F u τ) τ (a := 0) (b := τ)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    simp [F, gExt_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, vE, hτ, hs.1]
  refine (hd_Ici.congr (fun τ hτ ↦ (hcongr_fun τ hτ).symm) (hcongr_fun t ht).symm).congr_deriv ?_
  let G1 : ℝ → ℝ := fun u ↦ 2 * ⟪vE' t, gExt g u • (vE t - vE (t - u))⟫_ℝ
  let G2 : ℝ → ℝ := fun u ↦ gExt g u * (-2 * ⟪vE t - vE (t - u), vE' (t - u)⟫_ℝ)
  have hFt_split : (fun u ↦ Ft u t) = fun u ↦ G1 u + G2 u := by
    ext u; dsimp [Ft, G1, G2]
    rw [inner_sub_left, inner_smul_right,
      real_inner_comm (vE t - vE (t - u)) (vE' (t - u))]
    ring
  have hG1_int : IntervalIntegrable G1 volume 0 t :=
    (continuous_const.mul (continuous_const.inner
      ((continuous_gExt hA1.continuousOn).smul
        (continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id)))))
      ).intervalIntegrable 0 t
  have hG2_int : IntervalIntegrable G2 volume 0 t :=
    ((continuous_gExt hA1.continuousOn).mul
      (continuous_const.mul
        ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).inner
          (hvE'_cont.comp (continuous_const.sub continuous_id))))).intervalIntegrable 0 t
  rw [hFt_split, intervalIntegral.integral_add hG1_int hG2_int]
  have hI1 : ∫ u in (0 : ℝ)..t, G1 u =
      2 * ⟪v' t, ∫ s in (0 : ℝ)..t, g (t - s) • (v t - v s)⟫_ℝ := by
    simp only [G1, intervalIntegral.integral_const_mul]
    have hv't : vE' t = v' t := by simp [vE', ht]
    rw [hv't]; congr 1
    have hsm_int : IntervalIntegrable (fun u ↦ gExt g u • (vE t - vE (t - u))) volume 0 t :=
      ((continuous_gExt hA1.continuousOn).smul
        (continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id)))
        ).intervalIntegrable 0 t
    have hclm := (innerSL ℝ (v' t)).intervalIntegral_comp_comm hsm_int
    simp only [innerSL_apply_apply] at hclm
    rw [hclm]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u ↦ gExt g u • (vE t - vE (t - u))) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [gExt_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, vE, ht, hs.1]
  have hI2 : ∫ u in (0 : ℝ)..t, G2 u =
      -g t * ‖v t - v 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2 := by
    rcases eq_or_lt_of_le ht with rfl | _
    · simp
    · let V : ℝ → ℝ := fun u ↦ ‖vE t - vE (t - u)‖ ^ 2
      let V' : ℝ → ℝ := fun u ↦ 2 * ⟪vE t - vE (t - u), vE' (t - u)⟫_ℝ
      have hV_cont : ContinuousOn V (uIcc 0 t) :=
        ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).norm.pow 2
          ).continuousOn
      have hg_cont : ContinuousOn g (uIcc 0 t) := by
        rw [uIcc_of_le ht]; exact hA1.continuousOn.mono fun u hu ↦ hu.1
      have hdV : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt V (V' u) u := fun u hu ↦ by
        have hd_csub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) u := (hasDerivAt_id u).const_sub t
        have hc2 := (hdvE (t - u)).scomp u hd_csub
        have hd1 : HasDerivAt (fun r ↦ vE t - vE (t - r)) (vE' (t - u)) u := by
          have hsub := (hasDerivAt_const u (vE t)).sub hc2
          exact hsub.congr_deriv (by simp)
        have hd2 := (hasDerivWithinAt_norm_sq hd1.hasDerivWithinAt).hasDerivAt
          (Ioo_mem_nhds hu.1 hu.2)
        refine hd2.congr_deriv ?_; dsimp [V']; rw [real_inner_comm]
      have hdg : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt g (kernelDeriv g u) u := by
        rw [min_eq_left ht, max_eq_right ht]; intro u hu
        rw [kernelDeriv_eq_deriv_of_pos g hu.1]
        exact (hA1.differentiableAt_of_pos hu.1).hasDerivAt
      have hV'_int : IntervalIntegrable V' volume 0 t :=
        (continuous_const.mul
          ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).inner
            (hvE'_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hg_cont hV_cont hdg hdV (hA1.intervalIntegrable_kernelDeriv le_rfl ht) hV'_int
      have hG2_eq : ∫ u in (0 : ℝ)..t, G2 u = -(∫ u in (0 : ℝ)..t, g u * V' u) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ht] at hu; simp only [G2, V', gExt_of_nonneg g hu.1]; ring
      rw [hG2_eq, hibp, show V t = ‖v t - v 0‖ ^ 2 by simp [V, vE, ht],
        show V 0 = 0 by simp [V], mul_zero, sub_zero]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ kernelDeriv g u * V u) t (a := 0) (b := t)
      rw [sub_self, sub_zero] at hsub; rw [← hsub]
      have hint_eq : (∫ x in (0 : ℝ)..t, kernelDeriv g (t - x) * V (t - x)) =
          ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs; simp [V, sub_sub_cancel, vE, ht, hs.1]
      rw [hint_eq]; ring
  have hFtt : F t t * 1 = g t * ‖v t - v 0‖ ^ 2 := by simp [F, gExt_of_nonneg g ht, vE, ht]
  rw [hFtt, hI1, hI2]; ring

private lemma hasDerivWithinAt_integral_g {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici 0) t := by
  have hsm : StronglyMeasurableAtFilter (gExt g) (𝓝 (t : ℝ)) volume :=
    (continuous_gExt hA1.continuousOn).stronglyMeasurable.stronglyMeasurableAtFilter
  have hint := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_gExt hA1.continuousOn).intervalIntegrable 0 t) hsm
    (continuous_gExt hA1.continuousOn).continuousAt).hasDerivWithinAt (s := Ici 0)
  have hcongr : ∀ τ ∈ Ici (0 : ℝ),
      (∫ s in (0 : ℝ)..τ, g s) = ∫ s in (0 : ℝ)..τ, gExt g s :=
    fun τ (hτ : 0 ≤ τ) ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ] at hs; exact (gExt_of_nonneg g hs.1).symm
  have h0 := hint.congr hcongr (hcongr t ht)
  rwa [gExt_of_nonneg g ht] at h0

/-- **Lemma 5.1 (Part 1)** (`\label{l5s2}`, `\label{e5s2}`, `main.tex:827-831`):
exact right-sided derivative of the second-order energy `E_*(t)` along solutions of `(P_*)`. -/
theorem hasDerivWithinAt_energyStar {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ₀ : SpaceH2 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (energyStar P g φ ψ w) (energyStarDeriv P g ψ ψ₀ t) (Ici 0) t := by
  have h_k1 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₁ * ‖dttL2 φ τ‖ ^ 2))
      (P.ρ₁ * ⟪φ_ttt t, dttL2 φ t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq (hDiff.hasDeriv_dtt_φ t ht)).const_mul P.ρ₁).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have h_k2 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₂ * ‖dttL2 ψ τ‖ ^ 2))
      (P.ρ₂ * ⟪ψ_ttt t, dttL2 ψ t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq (hDiff.hasDeriv_dtt_ψ t ht)).const_mul P.ρ₂).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have h_k3 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₁ * ‖dttL2 w τ‖ ^ 2))
      (P.ρ₁ * ⟪w_ttt t, dttL2 w t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq (hDiff.hasDeriv_dtt_w t ht)).const_mul P.ρ₁).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have hd_ψx : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ h1DerivL P.L (dtH1 ψ τ))
      (h1DerivL P.L (ψ_tt s)) (Ici 0) s := fun s hs ↦
    (h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt s (hDiff.hasDeriv_dt_ψ s hs)
  have h_gint : HasDerivWithinAt (fun τ ↦ P.k₂ - ∫ s in (0 : ℝ)..τ, g s) (-g t) (Ici 0) t := by
    simpa using (hasDerivWithinAt_integral_g hA1 ht).const_sub P.k₂
  have h_bend : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ((P.k₂ - ∫ s in (0 : ℝ)..τ, g s) * ‖h1DerivL P.L (dtH1 ψ τ)‖ ^ 2))
      (-(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (dtH1 ψ t)‖ ^ 2 +
        (P.k₂ - ∫ s in (0 : ℝ)..t, g s) *
          ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) (Ici 0) t :=
    ((h_gint.mul (hasDerivWithinAt_norm_sq (hd_ψx t ht))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  let A : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (dtH1 w τ) - P.l • h1ValL P.L (dtH1 φ τ)
  have hd_A : HasDerivWithinAt A
      (h1DerivL P.L (w_tt t) - P.l • h1ValL P.L (φ_tt t)) (Ici 0) t :=
    ((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hDiff.hasDeriv_dt_w t ht)).sub
      (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hDiff.hasDeriv_dt_φ t ht)).const_smul P.l)
  have h_ax : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.k₃ * ‖A τ‖ ^ 2))
      (P.k₃ * ⟪h1DerivL P.L (w_tt t) - P.l • h1ValL P.L (φ_tt t), A t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq hd_A).const_mul P.k₃).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (dtH1 φ τ) + h1ValL P.L (dtH1 ψ τ) + P.l • h1ValL P.L (dtH1 w τ)
  have hd_B : HasDerivWithinAt B
      (h1DerivL P.L (φ_tt t) + h1ValL P.L (ψ_tt t) + P.l • h1ValL P.L (w_tt t)) (Ici 0) t :=
    (((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hDiff.hasDeriv_dt_φ t ht)).add
      ((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hDiff.hasDeriv_dt_ψ t ht))).add
      (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hDiff.hasDeriv_dt_w t ht)).const_smul P.l)
  have h_sh : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.k₁ * ‖B τ‖ ^ 2))
      (P.k₁ * ⟪h1DerivL P.L (φ_tt t) + h1ValL P.L (ψ_tt t) +
        P.l • h1ValL P.L (w_tt t), B t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq hd_B).const_mul P.k₁).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h_mem := (hilbert_memoryConv_hasDerivWithinAt hA1
    ((h1DerivL P.L).continuous.comp_continuousOn hDiff.cont_dt_ψ)
    ((h1DerivL P.L).continuous.comp_continuousOn hDiff.cont_dtt_ψ)
    hd_ψx ht).const_mul (1 / 2 : ℝ)
  have hsum := (((((h_k1.fun_add h_k2).fun_add h_k3).fun_add h_bend).fun_add h_ax).fun_add
    h_sh).fun_add h_mem
  have heq_fun : ∀ τ : ℝ,
      ((1 / 2 : ℝ) * (P.ρ₁ * ‖dttL2 φ τ‖ ^ 2) +
        (1 / 2 : ℝ) * (P.ρ₂ * ‖dttL2 ψ τ‖ ^ 2) +
        (1 / 2 : ℝ) * (P.ρ₁ * ‖dttL2 w τ‖ ^ 2) +
        (1 / 2 : ℝ) * ((P.k₂ - ∫ s in (0 : ℝ)..τ, g s) * ‖h1DerivL P.L (dtH1 ψ τ)‖ ^ 2) +
        (1 / 2 : ℝ) * (P.k₃ * ‖A τ‖ ^ 2) +
        (1 / 2 : ℝ) * (P.k₁ * ‖B τ‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ,
          g (τ - s) * ‖((h1DerivL P.L) ∘ dtH1 ψ) τ - ((h1DerivL P.L) ∘ dtH1 ψ) s‖ ^ 2) =
      energyStar P g φ ψ w τ := fun τ ↦ by
    rw [energyStar_def, energy_def, memoryConv_def, dttL2_def, dttL2_def, dttL2_def]
    dsimp only [A, B, Function.comp_apply]; ring
  refine (hsum.congr (fun τ _ ↦ (heq_fun τ).symm) (heq_fun t).symm).congr_deriv ?_
  have hpde1 := hDiff.diff_pde1 (φ_tt t) (hDiff.mem_dtt_φ t ht) t ht
  have hpde2 := hDiff.diff_pde2 (ψ_tt t) (hDiff.mem_dtt_ψ t ht) t ht
  have hpde3 := hDiff.diff_pde3 (w_tt t) (hDiff.mem_dtt_w t ht) t ht
  have hsym_ψ0 : ⟪h2Deriv2L P.L ψ₀, h1ValL P.L (ψ_tt t)⟫_ℝ =
      ⟪h1ValL P.L (ψ_tt t), h2Deriv2L P.L ψ₀⟫_ℝ :=
    real_inner_comm _ _
  have hsym_ψx : ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ_tt t)⟫_ℝ =
      ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ :=
    real_inner_comm _ _
  rw [hsym_ψ0, hsym_ψx] at hpde2
  have hint_mem : ⟪h1DerivL P.L (ψ_tt t),
      ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (dtH1 ψ t) - h1DerivL P.L (dtH1 ψ s))⟫_ℝ =
      (∫ s in (0 : ℝ)..t, g s) * ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ -
        ∫ s in (0 : ℝ)..t, g (t - s) *
          ⟪h1DerivL P.L (dtH1 ψ s), h1DerivL P.L (ψ_tt t)⟫_ℝ := by
    have hcont_g : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
      hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2
    have hcont_ψx : ContinuousOn (fun s ↦ h1DerivL P.L (dtH1 ψ s)) (Icc 0 t) :=
      (h1DerivL P.L).continuous.comp_continuousOn (hDiff.cont_dt_ψ.mono Icc_subset_Ici_self)
    have hint_sm : IntervalIntegrable
        (fun s ↦ g (t - s) • (h1DerivL P.L (dtH1 ψ t) - h1DerivL P.L (dtH1 ψ s))) volume 0 t :=
      (hcont_g.smul ((continuousOn_const (c := h1DerivL P.L (dtH1 ψ t))).sub hcont_ψx)
        ).intervalIntegrable_of_Icc (μ := volume) ht
    have hclm := ((innerSL ℝ (h1DerivL P.L (ψ_tt t))).intervalIntegral_comp_comm hint_sm).symm
    change innerSL ℝ (h1DerivL P.L (ψ_tt t)) _ = _
    rw [hclm]
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    have hmul_eq : (∫ s in (0 : ℝ)..t, g s) *
        ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ =
        ∫ s in (0 : ℝ)..t,
          g (t - s) * ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
      rw [← hsub, intervalIntegral.integral_mul_const]
    have hint1 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (ψ_tt t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) volume 0 t :=
      (hcont_g.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) ht
    have hint2 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (dtH1 ψ s), h1DerivL P.L (ψ_tt t)⟫_ℝ) volume 0 t :=
      (hcont_g.mul (hcont_ψx.inner (continuousOn_const (c := h1DerivL P.L (ψ_tt t))))
        ).intervalIntegrable_of_Icc (μ := volume) ht
    rw [hmul_eq, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_sub_right,
      real_inner_comm (h1DerivL P.L (dtH1 ψ s))]; ring
  have h_ax_id : ⟪h1DerivL P.L (w_tt t) - P.l • h1ValL P.L (φ_tt t), A t⟫_ℝ =
      ⟪A t, h1DerivL P.L (w_tt t)⟫_ℝ - P.l * ⟪A t, h1ValL P.L (φ_tt t)⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right, inner_smul_right]
  have h_sh_id : ⟪h1DerivL P.L (φ_tt t) + h1ValL P.L (ψ_tt t) + P.l • h1ValL P.L (w_tt t), B t⟫_ℝ =
      ⟪B t, h1DerivL P.L (φ_tt t)⟫_ℝ + ⟪B t, h1ValL P.L (ψ_tt t)⟫_ℝ +
        P.l * ⟪B t, h1ValL P.L (w_tt t)⟫_ℝ := by
    rw [real_inner_comm, inner_add_right, inner_add_right, inner_smul_right]
  dsimp only [A, B, Function.comp_apply] at h_ax_id h_sh_id ⊢
  rw [energyStarDeriv_def, memoryConv_def, hint_mem, h_ax_id, h_sh_id,
    hDiff.dttL2_φ_eq ht, hDiff.dttL2_ψ_eq ht, hDiff.dttL2_w_eq ht]
  ring_nf at hpde1 hpde2 hpde3 ⊢
  linarith

/-- Coercive bound `‖ψ_{tt}(t)‖² ≤ (2 / ρ₂) E_*(t)` for `t ≥ 0` under `(A1)`. -/
theorem norm_dttL2_ψ_sq_le_energyStar {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (φ ψ w : ℝ → SpaceH2 P.L) {t : ℝ} (ht : 0 ≤ t) :
    ‖dttL2 ψ t‖ ^ 2 ≤ (2 / P.ρ₂) * energyStar P g φ ψ w t := by
  rw [div_mul_eq_mul_div, le_div_iff₀ P.hρ₂, mul_comm, energyStar_def, energy_def,
    dttL2_def, dtL2_def]
  have hkc := le_of_lt (kernel_coeff_pos hA1 ht)
  have hmem := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (dtH1 ψ s)) ht
  linarith [mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (dtH1 φ) t‖),
    mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (dtH1 w) t‖),
    mul_nonneg hkc (sq_nonneg ‖h1DerivL P.L (dtH1 ψ t)‖),
    mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t)‖),
    mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
      P.l • h1ValL P.L (dtH1 w t)‖)]

/-- Coercive bound `‖ψ_{xt}(t)‖² ≤ (2 / (k₂ - g₀)) E_*(t)` for `t ≥ 0` under `(A1)`. -/
theorem norm_h1DerivL_dtH1_ψ_sq_le_energyStar {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (φ ψ w : ℝ → SpaceH2 P.L) {t : ℝ} (ht : 0 ≤ t) :
    ‖h1DerivL P.L (dtH1 ψ t)‖ ^ 2 ≤ (2 / (P.k₂ - kernelMass g)) * energyStar P g φ ψ w t := by
  have hk0 : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  have hkc : P.k₂ - kernelMass g ≤ P.k₂ - ∫ s in (0 : ℝ)..t, g s := by
    linarith [integral_kernel_le_kernelMass hA1 ht]
  rw [div_mul_eq_mul_div, le_div_iff₀ hk0, mul_comm, energyStar_def, energy_def]
  have hmem := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (dtH1 ψ s)) ht
  linarith [mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (dtH1 φ) t‖),
    mul_nonneg P.hρ₂.le (sq_nonneg ‖dtL2 (dtH1 ψ) t‖),
    mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (dtH1 w) t‖),
    mul_le_mul_of_nonneg_right hkc (sq_nonneg ‖h1DerivL P.L (dtH1 ψ t)‖),
    mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t)‖),
    mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
      P.l • h1ValL P.L (dtH1 w t)‖)]

/-- **Lemma 5.1 (Part 2, Uniform-Constant Form)** (`\label{l5s2}`, `\label{e6s2}`):
`c > 0` depends only on `P, g` and applies uniformly to every solution of `(P_*)`. -/
theorem energyStar_le_uniform {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g) :
    ∃ c > 0, ∀ {ψ₀ : SpaceH2 P.L}
      {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
      {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L},
      IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt →
      ∀ t ≥ 0,
        energyStar P g φ ψ w t ≤ c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
  let c : ℝ := Real.exp (kernelMass g / P.ρ₂) * max 1 (P.ρ₂ / 2)
  refine ⟨c, by positivity, fun {ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt} hDiff t ht ↦ ?_⟩
  let Y : ℝ → ℝ := fun τ ↦ energyStar P g φ ψ w τ + (P.ρ₂ / 2) * ‖h2Deriv2L P.L ψ₀‖ ^ 2
  let μ : ℝ → ℝ := fun τ ↦ Real.exp (-(∫ s in (0 : ℝ)..τ, g s) / P.ρ₂)
  let F : ℝ → ℝ := fun τ ↦ μ τ * Y τ
  have hF_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt F (μ τ * (energyStarDeriv P g ψ ψ₀ τ - (g τ / P.ρ₂) * Y τ)) (Ici 0) τ := by
    intro τ (hτ : 0 ≤ τ)
    have hY : HasDerivWithinAt Y (energyStarDeriv P g ψ ψ₀ τ) (Ici 0) τ :=
      (hasDerivWithinAt_energyStar hA1 hDiff hτ).add_const _
    have hμ : HasDerivWithinAt μ (-(g τ / P.ρ₂) * μ τ) (Ici 0) τ := by
      have h0 := (((hasDerivWithinAt_integral_g hA1 hτ).neg).div_const P.ρ₂).exp
      refine h0.congr_deriv ?_; dsimp [μ]; ring
    exact (hμ.mul hY).congr_deriv (by ring)
  have hF_anti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun τ hτ ↦ (hF_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ ((hF_deriv τ (interior_subset hτ)).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior (Ici 0), interior_subset, isOpen_interior, hτ⟩)
        ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ ?_)
    have hτ0 : 0 ≤ τ := interior_subset hτ
    have hdAt := (hF_deriv τ hτ0).hasDerivAt
      (mem_nhds_iff.mpr ⟨interior (Ici 0), interior_subset, isOpen_interior, hτ⟩)
    rw [hdAt.deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hdiss := energyDeriv_nonpos hA1 (dtH1 ψ) hτ0
    rw [energyDeriv_def] at hdiss
    have hcs : -⟪dttL2 ψ τ, h2Deriv2L P.L ψ₀⟫_ℝ ≤
        (1 / 2 : ℝ) * (‖dttL2 ψ τ‖ ^ 2 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
      have h1 := neg_le_abs ⟪dttL2 ψ τ, h2Deriv2L P.L ψ₀⟫_ℝ
      have h2 := abs_real_inner_le_norm (dttL2 ψ τ) (h2Deriv2L P.L ψ₀)
      nlinarith [sq_nonneg (‖dttL2 ψ τ‖ - ‖h2Deriv2L P.L ψ₀‖)]
    have hψtt := norm_dttL2_ψ_sq_le_energyStar hA1 φ ψ w hτ0
    have hmul : g τ * (-⟪dttL2 ψ τ, h2Deriv2L P.L ψ₀⟫_ℝ) ≤ (g τ / P.ρ₂) * Y τ := by
      have hlin : (1 / 2 : ℝ) * (‖dttL2 ψ τ‖ ^ 2 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) ≤ Y τ / P.ρ₂ := by
        dsimp only [Y]; rw [le_div_iff₀ P.hρ₂]
        have hψtt' : P.ρ₂ * ‖dttL2 ψ τ‖ ^ 2 ≤ 2 * energyStar P g φ ψ w τ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ P.hρ₂, mul_comm] at hψtt; exact hψtt
        linarith
      exact (mul_le_mul_of_nonneg_left (hcs.trans hlin) (hA1.nonneg τ hτ0)).trans_eq (by ring)
    rw [energyStarDeriv_def]; linarith
  have hFt_le : F t ≤ F 0 := hF_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hF0 : F 0 = Y 0 := by
    dsimp only [F, μ]
    rw [intervalIntegral.integral_same, neg_zero, zero_div, Real.exp_zero, one_mul]
  have hYt : Y t ≤ Real.exp (kernelMass g / P.ρ₂) * Y 0 := by
    have hmul := mul_le_mul_of_nonneg_left (hFt_le.trans_eq hF0)
      (Real.exp_pos ((∫ s in (0 : ℝ)..t, g s) / P.ρ₂)).le
    have hcancel : Real.exp ((∫ s in (0 : ℝ)..t, g s) / P.ρ₂) * F t = Y t := by
      dsimp only [F, μ]; rw [← mul_assoc, ← Real.exp_add]
      have h0 : (∫ s in (0 : ℝ)..t, g s) / P.ρ₂ + -(∫ s in (0 : ℝ)..t, g s) / P.ρ₂ = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_le : Real.exp ((∫ s in (0 : ℝ)..t, g s) / P.ρ₂) ≤
        Real.exp (kernelMass g / P.ρ₂) :=
      Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (integral_kernel_le_kernelMass hA1 ht) P.hρ₂.le)
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_le
      (by dsimp only [Y]; linarith [energyStar_nonneg hA1 φ ψ w le_rfl,
        mul_nonneg (half_pos P.hρ₂).le (sq_nonneg ‖h2Deriv2L P.L ψ₀‖)]))
  have hY0_le : Y 0 ≤ max 1 (P.ρ₂ / 2) * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
    dsimp only [Y]
    linarith [mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (P.ρ₂ / 2))
      (energyStar_nonneg hA1 φ ψ w le_rfl),
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (P.ρ₂ / 2))
      (sq_nonneg ‖h2Deriv2L P.L ψ₀‖)]
  have hEt_le : energyStar P g φ ψ w t ≤ Y t := by
    dsimp only [Y]; linarith [mul_nonneg (half_pos P.hρ₂).le (sq_nonneg ‖h2Deriv2L P.L ψ₀‖)]
  calc energyStar P g φ ψ w t ≤ Y t := hEt_le
    _ ≤ Real.exp (kernelMass g / P.ρ₂) * Y 0 := hYt
    _ ≤ c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
        dsimp only [c]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY0_le (Real.exp_pos _).le

/-- **Lemma 5.1 (Part 2)** (`\label{l5s2}`, `\label{e6s2}`, `main.tex:833-835`):
uniform second-order energy bound `E_*(t) ≤ c (E_*(0) + ‖ψ_{0xx}‖²)` for all `t ≥ 0`. -/
theorem energyStar_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ₀ : SpaceH2 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L} {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt) :
    ∃ c > 0, ∀ t ≥ 0,
      energyStar P g φ ψ w t ≤ c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
  obtain ⟨c, hc, h⟩ := energyStar_le_uniform hA1
  exact ⟨c, hc, h hDiff⟩

/-! ### 3. Lemma 5.2 (`\label{l6s2}`, `\label{e7s2}`): Fractional Hölder Memory Bounds -/

/-- **Lemma 5.2 (General `0 < σ < 1`, Uniform-Constant Form)** (`\label{l6s2}`, `main.tex:838-840`):
uniform constant `c > 0` depending only on `P, g`. -/
theorem memoryConv_dtH1_le_rpow_mul_rpow_uniform {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) :
    ∃ c > 0, ∀ {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
      {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L},
      IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt →
      ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∀ t ≥ 0,
        memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
          (c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) *
              ∫ s in (0 : ℝ)..t, (g s) ^ (1 - σ)) ^ ((p - 1) / (p + σ - 1)) *
            (memoryConv (fun s ↦ (g s) ^ p)
              (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t) ^ (σ / (p + σ - 1)) := by
  obtain ⟨cStar, hcStar, hEStar⟩ := energyStar_le_uniform hA1
  have hk0 : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  let c : ℝ := 8 * cStar / (P.k₂ - kernelMass g)
  refine ⟨c, by positivity, fun {ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt}
    hDiff {σ} hσ0 hσ1 t ht ↦ ?_⟩
  let M : ℝ := (2 * cStar / (P.k₂ - kernelMass g)) *
    (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2)
  have hM : 0 ≤ M := by
    dsimp only [M]; exact mul_nonneg (by positivity)
      (add_nonneg (energyStar_nonneg hA1 φ ψ w le_rfl) (sq_nonneg _))
  have hhold := memoryConv_le_rpow_mul_rpow_of_norm_sq_le hA1 hA2.p_ge_one hσ0 hσ1 ht hM
    ((h1DerivL P.L).continuous.comp_continuousOn (hDiff.cont_dt_ψ.mono Icc_subset_Ici_self))
    (fun s hs ↦ by
      calc ‖h1DerivL P.L (dtH1 ψ s)‖ ^ 2
          ≤ (2 / (P.k₂ - kernelMass g)) * energyStar P g φ ψ w s :=
            norm_h1DerivL_dtH1_ψ_sq_le_energyStar hA1 φ ψ w hs.1
        _ ≤ (2 / (P.k₂ - kernelMass g)) *
              (cStar * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hEStar hDiff s hs.1) (by positivity)
        _ = M := by dsimp only [M]; ring)
  have h4M : 4 * M = c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
    dsimp only [M, c]; ring
  rwa [h4M] at hhold

/-- **Lemma 5.2 (General `0 < σ < 1`)** (`\label{l6s2}`, `main.tex:838-840`):
fractional Hölder interpolation of `(g ∘ ψ_{xt})(t)` using `E_*(t) ≤ c (E_*(0) + ‖ψ_{0xx}‖²)`. -/
theorem memoryConv_dtH1_le_rpow_mul_rpow {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
    {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt) :
    ∃ c > 0, ∀ {σ : ℝ}, 0 < σ → σ < 1 → ∀ t ≥ 0,
      memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
        (c * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) *
            ∫ s in (0 : ℝ)..t, (g s) ^ (1 - σ)) ^ ((p - 1) / (p + σ - 1)) *
          (memoryConv (fun s ↦ (g s) ^ p)
            (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t) ^ (σ / (p + σ - 1)) := by
  obtain ⟨c, hc, h⟩ := memoryConv_dtH1_le_rpow_mul_rpow_uniform hA1 hA2
  exact ⟨c, hc, h hDiff⟩

/-- **Lemma 5.2 (`σ = 1 / 2`, Uniform-Constant Form)** (`\label{l6s2}`, `\label{e7s2}`):
uniform constant `c > 0` depending only on `(P, g, p, EStar₀_bd)` for any solution with
`E_*(0) + ‖ψ_{0xx}‖² ≤ EStar₀_bd`. -/
theorem memoryConv_dtH1_le_rpow_mul_rpow_half_uniform {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {EStar₀_bd : ℝ} (hEStar₀ : 0 ≤ EStar₀_bd) :
    ∃ c > 0, ∀ {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
      {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L},
      IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt →
      energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2 ≤ EStar₀_bd →
      ∀ t ≥ 0,
        memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
          c * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
            (memoryConv (fun s ↦ (g s) ^ p)
              (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t) ^ (1 / (2 * p - 1)) := by
  obtain ⟨cStar, hcStar, hEStar⟩ := energyStar_le_uniform hA1
  have hk0 : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  let M : ℝ := (2 * cStar / (P.k₂ - kernelMass g)) * EStar₀_bd
  have hM : 0 ≤ M := by dsimp only [M]; exact mul_nonneg (by positivity) hEStar₀
  let M₁ : ℝ := 4 * M + 1
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; linarith
  have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
  have hexp_nn : 0 ≤ (2 * p - 2) / (2 * p - 1) := div_nonneg (by linarith [hA2.p_ge_one]) hp1.le
  refine ⟨M₁ ^ ((2 * p - 2) / (2 * p - 1)), Real.rpow_pos_of_pos hM₁_pos _,
    fun {ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt} hDiff hEStar₀_le t ht ↦ ?_⟩
  have hhalf := memoryConv_le_rpow_mul_rpow_half_of_norm_sq_le hA1 hA2.p_ge_one ht hM
    ((h1DerivL P.L).continuous.comp_continuousOn (hDiff.cont_dt_ψ.mono Icc_subset_Ici_self))
    (fun s hs ↦ by
      calc ‖h1DerivL P.L (dtH1 ψ s)‖ ^ 2
          ≤ (2 / (P.k₂ - kernelMass g)) * energyStar P g φ ψ w s :=
            norm_h1DerivL_dtH1_ψ_sq_le_energyStar hA1 φ ψ w hs.1
        _ ≤ (2 / (P.k₂ - kernelMass g)) *
              (cStar * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hEStar hDiff s hs.1) (by positivity)
        _ ≤ (2 / (P.k₂ - kernelMass g)) * (cStar * EStar₀_bd) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEStar₀_le hcStar.le)
              (by positivity)
        _ = M := by dsimp only [M]; ring)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs.1) _
  have hrpow_le : (4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) ≤
      M₁ ^ ((2 * p - 2) / (2 * p - 1)) *
        (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) := by
    rw [← Real.mul_rpow hM₁_pos.le hint_nn]
    exact Real.rpow_le_rpow (mul_nonneg (by positivity) hint_nn)
      (mul_le_mul_of_nonneg_right (by dsimp only [M₁]; linarith) hint_nn) hexp_nn
  exact hhalf.trans (mul_le_mul_of_nonneg_right hrpow_le
    (Real.rpow_nonneg (memoryConv_nonneg (fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs) _) _ ht) _))

/-- **Lemma 5.2 (Specialization `σ = 1 / 2`)** (`\label{l6s2}`, `\label{e7s2}`, `main.tex:841-844`):
`(g ∘ ψ_{xt})(t) ≤ c (∫_0^t g^{1/2}(s) ds)^{(2p-2)/(2p-1)} (g^p ∘ ψ_{xt})(t)^{1/(2p-1)}`. -/
theorem memoryConv_dtH1_le_rpow_mul_rpow_half {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
    {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt) :
    ∃ c > 0, ∀ t ≥ 0,
      memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
        c * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
          (memoryConv (fun s ↦ (g s) ^ p)
            (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t) ^ (1 / (2 * p - 1)) := by
  obtain ⟨c, hc, h⟩ := memoryConv_dtH1_le_rpow_mul_rpow_half_uniform hA1 hA2
    (add_nonneg (energyStar_nonneg hA1 φ ψ w le_rfl) (sq_nonneg ‖h2Deriv2L P.L ψ₀‖))
  exact ⟨c, hc, h hDiff le_rfl⟩

/-! ### 4. Corollary 5.1 (`\label{c2s2}`) and Errata Item 4 (`main.tex:870`) -/

private lemma xi_mul_integral_rpow_half_le {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) {t : ℝ} (ht : 0 ≤ t) :
    ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤
      (g 0) ^ (2 - (1 / 2 : ℝ) - p) / (2 - (1 / 2 : ℝ) - p) := by
  have hmono : ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤
      ∫ s in (0 : ℝ)..t, ξ s * (g s) ^ (1 - (1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      (((hA1.continuousOn.mono Icc_subset_Ici_self).rpow_const
        fun _ _ ↦ Or.inr (by norm_num)).const_mul _ |>.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_xi_mul_rpow hA1 hA2 (by norm_num) le_rfl ht) fun s hs ↦ ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (hA2.xi_antitone hs.1 ht hs.2)
      (Real.rpow_nonneg (hA1.nonneg s hs.1) _)
  exact hmono.trans (intervalIntegral_xi_mul_rpow_le hA1 hA2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [hA2.p_lt_three_halves]) ht)

private lemma xi_mul_memoryConv_rpow_p_le {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {u_xt : ℝ → SpaceL2 P.L} (hu_xt_cont : ContinuousOn u_xt (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ξ t * memoryConv (fun s ↦ (g s) ^ p) u_xt t ≤ -memoryConv (kernelDeriv g) u_xt t := by
  rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  have hcont_w : ContinuousOn (fun s ↦ ‖u_xt t - u_xt s‖ ^ 2) (Icc 0 t) :=
    (continuousOn_const.sub (hu_xt_cont.mono Icc_subset_Ici_self)).norm.pow 2
  have hcont_gp : ContinuousOn (fun s ↦ (g (t - s)) ^ p) (Icc 0 t) :=
    (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).rpow_const
      fun _ _ ↦ Or.inr (by linarith [hA2.p_ge_one])
  have hneg_k_int : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s)) volume 0 t := by
    have h1 : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
      simpa only [sub_self, sub_zero] using
        ((hA1.intervalIntegrable_kernelDeriv le_rfl ht).comp_sub_left t).symm
    exact h1.neg
  refine intervalIntegral.integral_mono_on ht
    ((hcont_gp.mul hcont_w).intervalIntegrable_of_Icc ht |>.const_mul _)
    ((hneg_k_int.smul_continuousOn (uIcc_of_le ht ▸ hcont_w)).congr fun x _ ↦
      (smul_eq_mul (-kernelDeriv g (t - x)) _).trans (neg_mul _ _))
    fun s hs ↦ ?_
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have h_a2 : ξ t * (g (t - s)) ^ p ≤ -kernelDeriv g (t - s) := by
    have h1 : ξ t * (g (t - s)) ^ p ≤ ξ (t - s) * (g (t - s)) ^ p :=
      mul_le_mul_of_nonneg_right (hA2.xi_antitone hts ht (sub_le_self t hs.1))
        (Real.rpow_nonneg (hA1.nonneg _ hts) _)
    linarith [hA2.deriv_le (t - s) hts]
  have hm := mul_le_mul_of_nonneg_right h_a2 (sq_nonneg ‖u_xt t - u_xt s‖)
  rw [mul_assoc, neg_mul] at hm
  exact hm

/-- **Corollary 5.1 (Uniform-Constant Form)** (`\label{c2s2}`, `main.tex:859-879`):
uniform-in-data constants `(c, c₁)` depending only on `(P, g, ξ, p, EStar₀_bd)` for any solution
with `E_*(0) + ‖ψ_{0xx}‖² ≤ EStar₀_bd`. -/
theorem xi_mul_memoryConv_dtH1_le_uniform {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {EStar₀_bd : ℝ} (hEStar₀ : 0 ≤ EStar₀_bd) :
    ∃ c > 0, ∃ c₁ > 0, ∀ {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
      {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L},
      IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt →
      energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2 ≤ EStar₀_bd →
      ∀ t ≥ 0,
        0 ≤ -energyStarDeriv P g ψ ψ₀ t + c₁ * g t ∧
          ξ t * memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
            c * (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) ^ (1 / (2 * p - 1)) := by
  have hρ₂ := P.hρ₂
  obtain ⟨cStar, hcStar, hEStar⟩ := energyStar_le_uniform hA1
  obtain ⟨cHalf, hcHalf, hHalf⟩ := memoryConv_dtH1_le_rpow_mul_rpow_half_uniform hA1 hA2 hEStar₀
  let I₀ : ℝ := (g 0) ^ (2 - (1 / 2 : ℝ) - p) / (2 - (1 / 2 : ℝ) - p)
  have hI₀_nn : 0 ≤ I₀ :=
    div_nonneg (Real.rpow_nonneg hA1.zero_pos.le _) (by linarith [hA2.p_lt_three_halves])
  let c₁ : ℝ := ((2 * cStar / P.ρ₂ + 1) * EStar₀_bd) / 2 + 1
  have hc₁ : 0 < c₁ := by
    have h1 : 0 ≤ (2 * cStar / P.ρ₂ + 1) * EStar₀_bd := mul_nonneg (by positivity) hEStar₀
    dsimp only [c₁]; linarith
  have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
  let c : ℝ := cHalf * (I₀ + 1) ^ ((2 * p - 2) / (2 * p - 1)) * (2 : ℝ) ^ (1 / (2 * p - 1))
  refine ⟨c, by positivity, c₁, hc₁, fun {ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt}
    hDiff hEStar₀_le t ht ↦ ?_⟩
  let u_xt : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (dtH1 ψ s)
  have hu_xt_cont : ContinuousOn u_xt (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn hDiff.cont_dt_ψ
  have h_e8s2 : -memoryConv (kernelDeriv g) u_xt t ≤
      2 * (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) := by
    have hcs : -⟪dttL2 ψ t, h2Deriv2L P.L ψ₀⟫_ℝ ≤
        (1 / 2 : ℝ) * (‖dttL2 ψ t‖ ^ 2 + ‖h2Deriv2L P.L ψ₀‖ ^ 2) := by
      have h1 := neg_le_abs ⟪dttL2 ψ t, h2Deriv2L P.L ψ₀⟫_ℝ
      have h2 := abs_real_inner_le_norm (dttL2 ψ t) (h2Deriv2L P.L ψ₀)
      nlinarith [sq_nonneg (‖dttL2 ψ t‖ - ‖h2Deriv2L P.L ψ₀‖)]
    have hψtt : ‖dttL2 ψ t‖ ^ 2 ≤ (2 * cStar / P.ρ₂) * EStar₀_bd := by
      calc ‖dttL2 ψ t‖ ^ 2
          ≤ (2 / P.ρ₂) * energyStar P g φ ψ w t := norm_dttL2_ψ_sq_le_energyStar hA1 φ ψ w ht
        _ ≤ (2 / P.ρ₂) * (cStar * (energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hEStar hDiff t ht) (by positivity)
        _ ≤ (2 / P.ρ₂) * (cStar * EStar₀_bd) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEStar₀_le hcStar.le)
              (by positivity)
        _ = (2 * cStar / P.ρ₂) * EStar₀_bd := by ring
    have hc1_bound : ‖dttL2 ψ t‖ ^ 2 + ‖h2Deriv2L P.L ψ₀‖ ^ 2 ≤ 2 * c₁ := by
      have hsub : 2 * c₁ - (2 * cStar / P.ρ₂ + 1) * EStar₀_bd = 2 := by dsimp only [c₁]; ring
      have hψ0 : ‖h2Deriv2L P.L ψ₀‖ ^ 2 ≤ EStar₀_bd := by
        linarith [energyStar_nonneg hA1 φ ψ w le_rfl, hEStar₀_le]
      linarith
    have hgt := hA1.nonneg t ht
    have hgt_term := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hc1_bound (by positivity))) hgt
    have hgrad_nn : 0 ≤ g t * ‖u_xt t‖ ^ 2 := mul_nonneg hgt (sq_nonneg _)
    rw [energyStarDeriv_def]; dsimp only [u_xt] at hgrad_nn ⊢; linarith
  have h_mc_nn : 0 ≤ -memoryConv (kernelDeriv g) u_xt t := by
    rw [memoryConv_def, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦ by
      have hkn := hA1.kernelDeriv_nonpos (sub_nonneg.mpr hs.2)
      nlinarith [sq_nonneg ‖u_xt t - u_xt s‖]
  have h_rhs_nn : 0 ≤ -energyStarDeriv P g ψ ψ₀ t + c₁ * g t := by linarith
  refine ⟨h_rhs_nn, ?_⟩
  have hξt := hA2.xi_pos t ht
  have h_split_xi : ξ t =
      (ξ t) ^ ((2 * p - 2) / (2 * p - 1)) * (ξ t) ^ (1 / (2 * p - 1)) := by
    rw [← Real.rpow_add hξt]
    have he : (2 * p - 2) / (2 * p - 1) + 1 / (2 * p - 1) = 1 := by
      rw [← add_div]; exact (div_eq_one_iff_eq hp1.ne').mpr (by ring)
    rw [he, Real.rpow_one]
  have h_int1 : ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤ I₀ + 1 :=
    (xi_mul_integral_rpow_half_le hA1 hA2 ht).trans (by dsimp only [I₀]; linarith)
  have h_int2 : ξ t * memoryConv (fun s ↦ (g s) ^ p) u_xt t ≤
      -memoryConv (kernelDeriv g) u_xt t :=
    xi_mul_memoryConv_rpow_p_le hA1 hA2 hu_xt_cont ht
  have hint_g12_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs.1) _
  have hmc_gp_nn : 0 ≤ memoryConv (fun s ↦ (g s) ^ p) u_xt t :=
    memoryConv_nonneg (fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs) _) _ ht
  have hp1_le : (ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) ≤
      (I₀ + 1) ^ ((2 * p - 2) / (2 * p - 1)) :=
    Real.rpow_le_rpow (mul_nonneg hξt.le hint_g12_nn) h_int1
      (div_nonneg (by linarith [hA2.p_ge_one]) hp1.le)
  have hp2_le : (ξ t * memoryConv (fun s ↦ (g s) ^ p) u_xt t) ^ (1 / (2 * p - 1)) ≤
      (2 : ℝ) ^ (1 / (2 * p - 1)) *
        (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) ^ (1 / (2 * p - 1)) := by
    rw [← Real.mul_rpow (by positivity) h_rhs_nn]
    exact Real.rpow_le_rpow (mul_nonneg hξt.le hmc_gp_nn) (h_int2.trans h_e8s2)
      (div_nonneg zero_le_one hp1.le)
  calc ξ t * memoryConv g u_xt t
      ≤ ξ t * (cHalf * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
          (memoryConv (fun s ↦ (g s) ^ p) u_xt t) ^ (1 / (2 * p - 1))) :=
        mul_le_mul_of_nonneg_left (hHalf hDiff hEStar₀_le t ht) hξt.le
    _ = ((ξ t) ^ ((2 * p - 2) / (2 * p - 1)) * (ξ t) ^ (1 / (2 * p - 1))) *
          (cHalf * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
            (memoryConv (fun s ↦ (g s) ^ p) u_xt t) ^ (1 / (2 * p - 1))) := by
        rw [← h_split_xi]
    _ = cHalf * ((ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1))) *
          ((ξ t * memoryConv (fun s ↦ (g s) ^ p) u_xt t) ^ (1 / (2 * p - 1))) := by
        rw [Real.mul_rpow hξt.le hint_g12_nn, Real.mul_rpow hξt.le hmc_gp_nn]; ring
    _ ≤ cHalf * ((I₀ + 1) ^ ((2 * p - 2) / (2 * p - 1))) *
          ((2 : ℝ) ^ (1 / (2 * p - 1)) *
            (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) ^ (1 / (2 * p - 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1_le hcHalf.le) hp2_le
          (Real.rpow_nonneg (mul_nonneg hξt.le hmc_gp_nn) _)
          (mul_nonneg hcHalf.le (Real.rpow_nonneg (by positivity) _))
    _ = c * (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) ^ (1 / (2 * p - 1)) := by
        dsimp only [c]; ring

/-- **Corollary 5.1** (`\label{c2s2}`, `main.tex:859-879`):
`ξ(t) (g ∘ ψ_{xt})(t) ≤ c (-E_*'(t) + c₁ g(t))^{1 / (2 p - 1)}` for all `t ≥ 0`. -/
theorem xi_mul_memoryConv_dtH1_le {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {ψ₀ : SpaceH2 P.L} {φ ψ w : ℝ → SpaceH2 P.L}
    {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L}
    (hDiff : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt) :
    ∃ c > 0, ∃ c₁ > 0, ∀ t ≥ 0,
      0 ≤ -energyStarDeriv P g ψ ψ₀ t + c₁ * g t ∧
        ξ t * memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t ≤
          c * (-energyStarDeriv P g ψ ψ₀ t + c₁ * g t) ^ (1 / (2 * p - 1)) := by
  obtain ⟨c, hc, c₁, hc₁, h⟩ := xi_mul_memoryConv_dtH1_le_uniform hA1 hA2
    (add_nonneg (energyStar_nonneg hA1 φ ψ w le_rfl) (sq_nonneg ‖h2Deriv2L P.L ψ₀‖))
  exact ⟨c, hc, c₁, hc₁, h hDiff le_rfl⟩

private lemma scalar_memory_abs_sq_le {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_int : IntervalIntegrable K volume 0 t)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 t)) (hw_nn : ∀ s ∈ Icc 0 t, 0 ≤ w s) :
    (∫ s in (0 : ℝ)..t, K (t - s) * w s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, K s) * (∫ s in (0 : ℝ)..t, K (t - s) * (w s) ^ 2) := by
  have hKt_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hK_int.comp_sub_left t).symm
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hKw_int : IntervalIntegrable (fun s ↦ K (t - s) * w s) volume 0 t :=
    (hKt_int.smul_continuousOn (huc ▸ hw_cont)).congr fun _ _ ↦ smul_eq_mul _ _
  have hKw2_int : IntervalIntegrable (fun s ↦ K (t - s) * (w s) ^ 2) volume 0 t :=
    (hKt_int.smul_continuousOn (huc ▸ hw_cont.pow 2)).congr fun _ _ ↦ smul_eq_mul _ _
  have hKt_nn : ∀ s ∈ Icc 0 t, 0 ≤ K (t - s) := fun s hs ↦
    hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  let A := ∫ s in (0 : ℝ)..t, K (t - s)
  let B := ∫ s in (0 : ℝ)..t, K (t - s) * w s
  let C := ∫ s in (0 : ℝ)..t, K (t - s) * (w s) ^ 2
  have hA_eq : A = ∫ s in (0 : ℝ)..t, K s := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) K t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg ht hKt_nn
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (hw_nn s hs)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := fun r ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, K (t - s) * (w s - r) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (sq_nonneg _)
    have hexp : (fun s ↦ K (t - s) * (w s - r) ^ 2) =
        fun s ↦ (K (t - s) * (w s) ^ 2 - (2 * r) * (K (t - s) * w s)) + r ^ 2 * K (t - s) :=
      funext fun _ ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hKw2_int.sub (hKw_int.const_mul (2 * r)))
      (hKt_int.const_mul (r ^ 2)), intervalIntegral.integral_sub hKw2_int
      (hKw_int.const_mul (2 * r)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  rw [← hA_eq]; change B ^ 2 ≤ A * C
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
      have hq := hquad ((C + 1) / (2 * B)); rw [← hA0] at hq
      have hc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [ne_of_gt hB_pos]
      linarith
    rw [hB0, ← hA0]; simp
  · have hmul := mul_le_mul_of_nonneg_left (hquad (B / A)) hA_nn
    have hsimp : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
      field_simp [ne_of_gt hA_pos]; ring
    linarith

private lemma young_sixth_kinetic {ρ₁ ε X Y : ℝ} (hρ₁ : 0 < ρ₁) (hε : 0 < ε) :
    X * Y ≤ (ε / 6) * ρ₁ * X ^ 2 + (3 / (2 * ε * ρ₁)) * Y ^ 2 := by
  have hsq : 0 ≤ (ε * ρ₁ * X - 3 * Y) ^ 2 := sq_nonneg _
  have h1 : (ε / 6) * ρ₁ * X ^ 2 + (3 / (2 * ε * ρ₁)) * Y ^ 2 =
      ((ε * ρ₁ * X) ^ 2 + (3 * Y) ^ 2) / (6 * ε * ρ₁) := by
    field_simp [hρ₁.ne', hε.ne']; ring
  rw [h1, le_div_iff₀ (by positivity)]; nlinarith

private lemma coupling_split_inner {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ : ℝ → SpaceH2 P.L}
    (hψ_diff : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0))
    (hdt_ψ_cont : ContinuousOn (dtH1 ψ) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    let Gt := ∫ s in (0 : ℝ)..t, g s
    let φ_t := h1ValL P.L (dtH1 φ t)
    let ψ_xt := h1DerivL P.L (dtH1 ψ t)
    let u_x : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))
    let u_xt : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (dtH1 ψ s)
    (P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) * ⟪φ_t, ψ_xt⟫_ℝ =
      ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
        ⟪φ_t, ∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)⟫_ℝ +
      ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) * g t * ⟪φ_t, u_x t - u_x 0⟫_ℝ -
      ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
        ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ := by
  intro Gt φ_t ψ_xt u_x u_xt
  have ht_nn : 0 ≤ t := ht.le
  have hGt_pos : 0 < Gt := hA1.integral_pos_of_pos ht
  have hu_x_cont : ContinuousOn u_x (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn hψ_diff.continuousOn
  have hu_xt_cont : ContinuousOn u_xt (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn hdt_ψ_cont
  have hcont_g : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
    hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2
  have hGt_smul : Gt • ψ_xt =
      (∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)) +
        ∫ s in (0 : ℝ)..t, g (t - s) • u_xt s := by
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    have hconst : (∫ s in (0 : ℝ)..t, g (t - s) • u_xt t) = Gt • u_xt t := by
      rw [intervalIntegral.integral_smul_const, hsub]
    have hi_sub : IntervalIntegrable (fun s ↦ g (t - s) • (u_xt t - u_xt s)) volume 0 t :=
      (hcont_g.smul (continuousOn_const.sub (hu_xt_cont.mono Icc_subset_Ici_self))
        ).intervalIntegrable_of_Icc ht_nn
    have hi2 : IntervalIntegrable (fun s ↦ g (t - s) • u_xt s) volume 0 t :=
      (hcont_g.smul (hu_xt_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht_nn
    rw [← intervalIntegral.integral_add hi_sub hi2,
      show (fun x ↦ g (t - x) • (u_xt t - u_xt x) + g (t - x) • u_xt x) =
        fun s ↦ g (t - s) • u_xt t from funext fun x ↦ by rw [smul_sub, sub_add_cancel], hconst]
  have hk_sub_int : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using
      ((hA1.intervalIntegrable_kernelDeriv le_rfl ht_nn).comp_sub_left t).symm
  have h_ibp : ∫ s in (0 : ℝ)..t, g (t - s) * ⟪φ_t, u_xt s⟫_ℝ =
      g t * ⟪φ_t, u_x t - u_x 0⟫_ℝ -
        ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ := by
    let Φ : ℝ → ℝ := fun s ↦ ⟪φ_t, u_x s⟫_ℝ
    let Φ' : ℝ → ℝ := fun s ↦ ⟪φ_t, u_xt s⟫_ℝ
    have hΦ_cont : ContinuousOn Φ (uIcc 0 t) := by
      rw [uIcc_of_le ht_nn]; exact continuousOn_const.inner (hu_x_cont.mono Icc_subset_Ici_self)
    have hΦ'_int : IntervalIntegrable Φ' volume 0 t :=
      (continuousOn_const.inner
        (hu_xt_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht_nn
    have hdΦ : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivAt Φ (Φ' s) s := by
      rw [min_eq_left ht_nn, max_eq_right ht_nn]; intro s hs
      have hd1 : HasDerivAt (fun τ ↦ h2ToH1L P.L (ψ τ)) (dtH1 ψ s) s := by
        have hd0 := ((hψ_diff s hs.1.le).differentiableAt (Ici_mem_nhds hs.1)).hasDerivAt
        rwa [show deriv (fun τ ↦ h2ToH1L P.L (ψ τ)) s = dtH1 ψ s by
          rw [dtH1_def, ← derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]] at hd0
      exact (innerSL ℝ φ_t).hasFDerivAt.comp_hasDerivAt s
        ((h1DerivL P.L).hasFDerivAt.comp_hasDerivAt s hd1)
    have hg_cont : ContinuousOn (fun s ↦ g (t - s)) (uIcc 0 t) := by
      rw [uIcc_of_le ht_nn]; exact hcont_g
    have hdg : ∀ s ∈ Ioo (min 0 t) (max 0 t),
        HasDerivAt (fun r ↦ g (t - r)) (-kernelDeriv g (t - s)) s := by
      rw [min_eq_left ht_nn, max_eq_right ht_nn]; intro s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have h0 : HasDerivAt (fun r ↦ g (t - r)) (deriv g (t - s) * (-1)) s :=
        (hA1.differentiableAt_of_pos hts).hasDerivAt.comp s ((hasDerivAt_id s).const_sub t)
      rw [kernelDeriv_eq_deriv_of_pos g hts]; exact h0.congr_deriv (by ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg_cont hΦ_cont hdg hdΦ hk_sub_int.neg hΦ'_int
    let Ig := ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s)
    have hftc : g 0 = g t - Ig := by
      have h1 := hA1.integral_kernelDeriv_eq_sub le_rfl ht_nn
      have h2 := intervalIntegral.integral_comp_sub_left (kernelDeriv g) t (a := 0) (b := t)
      rw [sub_self, sub_zero] at h2; dsimp only [Ig]; linarith
    have hint_diff : Ig * Φ t - (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * Φ s) =
        ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * (Φ t - Φ s) := by
      have hcm : (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * Φ t) = Ig * Φ t := by
        rw [intervalIntegral.integral_mul_const]
      rw [← hcm, ← intervalIntegral.integral_sub (hk_sub_int.mul_const _)
        ((hk_sub_int.smul_continuousOn hΦ_cont).congr fun _ _ ↦ smul_eq_mul _ _)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    change ∫ s in (0 : ℝ)..t, g (t - s) * Φ' s = _
    rw [hibp, sub_zero, sub_self, hftc]
    have hneg_int : (∫ s in (0 : ℝ)..t, -kernelDeriv g (t - s) * Φ s) =
        -(∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * Φ s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hneg_int, show (g t - Ig) * Φ t - g t * Φ 0 -
        -(∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * Φ s) =
        g t * (Φ t - Φ 0) - (Ig * Φ t - ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * Φ s) by ring,
      hint_diff]
    dsimp only [Φ]; rw [inner_sub_right]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [inner_sub_right]
  have h1 : Gt * ⟪φ_t, ψ_xt⟫_ℝ =
      ⟪φ_t, ∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)⟫_ℝ +
        ∫ s in (0 : ℝ)..t, g (t - s) * ⟪φ_t, u_xt s⟫_ℝ := by
    rw [← inner_smul_right, hGt_smul, inner_add_right]; congr 1
    have hsm_int : IntervalIntegrable (fun s ↦ g (t - s) • u_xt s) volume 0 t :=
      (hcont_g.smul (hu_xt_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht_nn
    have hclm := ((innerSL ℝ φ_t).intervalIntegral_comp_comm hsm_int).symm
    change innerSL ℝ φ_t _ = _; rw [hclm]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [innerSL_apply_apply, inner_smul_right]
  have hdiv : (P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) * ⟪φ_t, ψ_xt⟫_ℝ =
      ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) * (Gt * ⟪φ_t, ψ_xt⟫_ℝ) := by field_simp [hGt_pos.ne']
  rw [hdiv, h1, h_ibp]; ring

private lemma coupling_term1_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ : ℝ → SpaceH2 P.L}
    (hdt_ψ_cont : ContinuousOn (dtH1 ψ) (Ici 0)) {G₀ ε t : ℝ} (hG₀ : 0 < G₀)
    (hGt_ge : G₀ ≤ ∫ s in (0 : ℝ)..t, g s) (hε : 0 < ε) (ht_nn : 0 ≤ t) :
    let Gt := ∫ s in (0 : ℝ)..t, g s
    let φ_t := h1ValL P.L (dtH1 φ t)
    let u_xt : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (dtH1 ψ s)
    let κ := |P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂|
    let c₁ := 3 * (κ / G₀) ^ 2 * kernelMass g / (2 * P.ρ₁)
    ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
        ⟪φ_t, ∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)⟫_ℝ ≤
      (ε / 6) * P.ρ₁ * ‖φ_t‖ ^ 2 + (c₁ / ε) * memoryConv g u_xt t := by
  intro Gt φ_t u_xt κ c₁
  have hGt_pos : 0 < Gt := lt_of_lt_of_le hG₀ hGt_ge
  have hκ_div : |(P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt| ≤ κ / G₀ := by
    rw [abs_div, abs_of_pos hGt_pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hG₀ hGt_ge
  have hy_nn : (0 : ℝ) ≤ 3 / (2 * ε * P.ρ₁) := by have := P.hρ₁; positivity
  have habs : ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
      ⟪φ_t, ∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)⟫_ℝ ≤
      ‖φ_t‖ * ((κ / G₀) * ‖∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)‖) := by
    calc _ ≤ |(P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt| *
            |⟪φ_t, ∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (κ / G₀) * (‖φ_t‖ * ‖∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)‖) :=
          mul_le_mul hκ_div (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcs := norm_intervalIntegral_memory_sq_le ht_nn (fun s hs ↦ hA1.nonneg s hs.1)
    (hA1.intervalIntegrable_Icc le_rfl ht_nn)
    ((h1DerivL P.L).continuous.comp_continuousOn (hdt_ψ_cont.mono Icc_subset_Ici_self))
  have hsq : ((κ / G₀) * ‖∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)‖) ^ 2 ≤
      (κ / G₀) ^ 2 * kernelMass g * memoryConv g u_xt t := by
    rw [mul_pow]
    calc (κ / G₀) ^ 2 * ‖∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)‖ ^ 2
        ≤ (κ / G₀) ^ 2 * (Gt * memoryConv g u_xt t) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (κ / G₀) ^ 2 * (kernelMass g * memoryConv g u_xt t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (integral_kernel_le_kernelMass hA1 ht_nn)
            (memoryConv_nonneg hA1.nonneg u_xt ht_nn)) (sq_nonneg _)
      _ = _ := by ring
  have hy := young_sixth_kinetic P.hρ₁ hε (X := ‖φ_t‖)
    (Y := (κ / G₀) * ‖∫ s in (0 : ℝ)..t, g (t - s) • (u_xt t - u_xt s)‖)
  have hc1_eq : (3 / (2 * ε * P.ρ₁)) * ((κ / G₀) ^ 2 * kernelMass g * memoryConv g u_xt t) =
      (c₁ / ε) * memoryConv g u_xt t := by dsimp only [c₁]; ring
  linarith [habs, hy, mul_le_mul_of_nonneg_left hsq hy_nn, hc1_eq]

private lemma coupling_term2_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ w : ℝ → SpaceH2 P.L}
    (hE_mono : ∀ t ≥ 0,
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0)
    {G₀ ε t : ℝ} (hG₀ : 0 < G₀) (hGt_ge : G₀ ≤ ∫ s in (0 : ℝ)..t, g s)
    (hε : 0 < ε) (ht_nn : 0 ≤ t) :
    let Gt := ∫ s in (0 : ℝ)..t, g s
    let φ_t := h1ValL P.L (dtH1 φ t)
    let u_x : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))
    let κ := |P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂|
    let E₀ := energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
      (fun τ ↦ h2ToH1L P.L (w τ)) 0
    let c₂ := 3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀ / (2 * P.ρ₁)
    ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) * g t * ⟪φ_t, u_x t - u_x 0⟫_ℝ ≤
      (ε / 6) * P.ρ₁ * ‖φ_t‖ ^ 2 + (c₂ / ε) * g t := by
  intro Gt φ_t u_x κ E₀ c₂
  have hGt_pos : 0 < Gt := lt_of_lt_of_le hG₀ hGt_ge
  have hκ_div : |(P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt| ≤ κ / G₀ := by
    rw [abs_div, abs_of_pos hGt_pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hG₀ hGt_ge
  have hk0 : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  have hy_nn : (0 : ℝ) ≤ 3 / (2 * ε * P.ρ₁) := by have := P.hρ₁; positivity
  have hgt := hA1.nonneg t ht_nn
  have habs : ((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) * g t * ⟪φ_t, u_x t - u_x 0⟫_ℝ ≤
      ‖φ_t‖ * ((κ / G₀) * g t * ‖u_x t - u_x 0‖) := by
    calc _ ≤ |((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) * g t| * |⟪φ_t, u_x t - u_x 0⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((κ / G₀) * g t) * (‖φ_t‖ * ‖u_x t - u_x 0‖) := by
          rw [abs_mul, abs_of_nonneg hgt]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hκ_div hgt)
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hux_bd : ∀ s ≥ 0, ‖u_x s‖ ^ 2 ≤ (2 / (P.k₂ - kernelMass g)) * E₀ := fun s hs ↦ by
    have hEs := hE_mono s hs
    have hkc : P.k₂ - kernelMass g ≤ P.k₂ - ∫ r in (0 : ℝ)..s, g r := by
      linarith [integral_kernel_le_kernelMass hA1 hs]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0, mul_comm]
    have hE_def : energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) s ≥ (1 / 2 : ℝ) * (P.k₂ - kernelMass g) * ‖u_x s‖ ^ 2 := by
      rw [energy_def]
      have hmem := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (h2ToH1L P.L (ψ r))) hs
      have h1 : (1 / 2 : ℝ) * (P.k₂ - kernelMass g) * ‖u_x s‖ ^ 2 ≤
          (1 / 2 : ℝ) * (P.k₂ - ∫ r in (0 : ℝ)..s, g r) * ‖u_x s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkc (by positivity)) (sq_nonneg _)
      dsimp only [u_x] at h1 ⊢
      linarith [mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (fun τ ↦ h2ToH1L P.L (φ τ)) s‖),
        mul_nonneg P.hρ₂.le (sq_nonneg ‖dtL2 (fun τ ↦ h2ToH1L P.L (ψ τ)) s‖),
        mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (fun τ ↦ h2ToH1L P.L (w τ)) s‖),
        mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (h2ToH1L P.L (w s)) -
          P.l • h1ValL P.L (h2ToH1L P.L (φ s))‖),
        mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (h2ToH1L P.L (φ s)) +
          h1ValL P.L (h2ToH1L P.L (ψ s)) + P.l • h1ValL P.L (h2ToH1L P.L (w s))‖)]
    dsimp only [E₀]; linarith
  have hdiff_sq : ‖u_x t - u_x 0‖ ^ 2 ≤ (8 / (P.k₂ - kernelMass g)) * E₀ := by
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u_x t) (u_x 0)) 2
    have h2sq : (‖u_x t‖ + ‖u_x 0‖) ^ 2 ≤ 2 * (‖u_x t‖ ^ 2 + ‖u_x 0‖ ^ 2) := by
      linarith [sq_nonneg (‖u_x t‖ - ‖u_x 0‖)]
    have ht0 := hux_bd t ht_nn; have h00 := hux_bd 0 le_rfl
    linarith [show 2 * ((2 / (P.k₂ - kernelMass g)) * E₀ + (2 / (P.k₂ - kernelMass g)) * E₀) =
      (8 / (P.k₂ - kernelMass g)) * E₀ by ring]
  have hgt_sq : (g t) ^ 2 ≤ g 0 * g t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hA1.antitone le_rfl ht_nn ht_nn) hgt
  have hsq : ((κ / G₀) * g t * ‖u_x t - u_x 0‖) ^ 2 ≤
      (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀ * g t := by
    have h0 : 0 ≤ (κ / G₀) ^ 2 * (g 0 * g t) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hA1.zero_pos.le hgt)
    rw [mul_pow, mul_pow]
    calc (κ / G₀) ^ 2 * (g t) ^ 2 * ‖u_x t - u_x 0‖ ^ 2
        ≤ (κ / G₀) ^ 2 * (g 0 * g t) * ((8 / (P.k₂ - kernelMass g)) * E₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgt_sq (sq_nonneg _)) hdiff_sq (sq_nonneg _) h0
      _ = _ := by ring
  have hy := young_sixth_kinetic P.hρ₁ hε (X := ‖φ_t‖) (Y := (κ / G₀) * g t * ‖u_x t - u_x 0‖)
  have hc2_eq : (3 / (2 * ε * P.ρ₁)) *
      ((κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀ * g t) = (c₂ / ε) * g t := by
    dsimp only [c₂]; ring
  linarith [habs, hy, mul_le_mul_of_nonneg_left hsq hy_nn, hc2_eq]

private lemma coupling_term3_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ : ℝ → SpaceH2 P.L}
    (hψ_diff : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0))
    {G₀ ε t : ℝ} (hG₀ : 0 < G₀) (hGt_ge : G₀ ≤ ∫ s in (0 : ℝ)..t, g s)
    (hε : 0 < ε) (ht_nn : 0 ≤ t) :
    let Gt := ∫ s in (0 : ℝ)..t, g s
    let φ_t := h1ValL P.L (dtH1 φ t)
    let u_x : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))
    let κ := |P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂|
    let c₃ := 3 * (κ / G₀) ^ 2 * (2 * g 0) / (2 * P.ρ₁);
    -(((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
        ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ) ≤
      (ε / 6) * P.ρ₁ * ‖φ_t‖ ^ 2 +
        (c₃ / ε) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) := by
  intro Gt φ_t u_x κ c₃
  have hGt_pos : 0 < Gt := lt_of_lt_of_le hG₀ hGt_ge
  have hκ_div : |(P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt| ≤ κ / G₀ := by
    rw [abs_div, abs_of_pos hGt_pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hG₀ hGt_ge
  have hy_nn : (0 : ℝ) ≤ 3 / (2 * ε * P.ρ₁) := by have := P.hρ₁; positivity
  let K : ℝ → ℝ := fun r ↦ -kernelDeriv g r
  have hK_nn : ∀ r ∈ Icc 0 t, 0 ≤ K r := fun r hr ↦ neg_nonneg.mpr (hA1.kernelDeriv_nonpos hr.1)
  have hK_int : IntervalIntegrable K volume 0 t :=
    (hA1.intervalIntegrable_kernelDeriv le_rfl ht_nn).neg
  have hk_sub_int : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using
      ((hA1.intervalIntegrable_kernelDeriv le_rfl ht_nn).comp_sub_left t).symm
  have hK_sub_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t := hk_sub_int.neg
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht_nn
  have hdiff_cont : ContinuousOn (fun s ↦ u_x t - u_x s) (Icc 0 t) :=
    continuousOn_const.sub ((h1DerivL P.L).continuous.comp_continuousOn
      (hψ_diff.continuousOn.mono Icc_subset_Ici_self))
  have hint_abs : |∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ| ≤
      ‖φ_t‖ * ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖ := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht_nn).trans
      (intervalIntegral.integral_mono_on ht_nn ?_ ?_ fun s hs ↦ ?_)
    · exact ((hk_sub_int.smul_continuousOn (huc ▸ (continuousOn_const.inner hdiff_cont)))
        |>.congr fun _ _ ↦ smul_eq_mul _ _).norm
    · exact ((hK_sub_int.smul_continuousOn (huc ▸ hdiff_cont.norm))
        |>.congr fun _ _ ↦ smul_eq_mul _ _).const_mul _
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonpos (hA1.kernelDeriv_nonpos (sub_nonneg.mpr hs.2))]
      have h1 : |⟪φ_t, u_x t - u_x s⟫_ℝ| ≤ ‖φ_t‖ * ‖u_x t - u_x s‖ := abs_real_inner_le_norm _ _
      have h2 := mul_le_mul_of_nonneg_left h1
        (hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩)
      dsimp only [K]; linarith
  have habs : -(((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
      ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ) ≤
      ‖φ_t‖ * ((κ / G₀) * ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖) := by
    calc _ ≤ |((P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt) *
            ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ| := neg_le_abs _
      _ = |(P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) / Gt| *
            |∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ⟪φ_t, u_x t - u_x s⟫_ℝ| := abs_mul _ _
      _ ≤ (κ / G₀) * (‖φ_t‖ * ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖) :=
          mul_le_mul hκ_div hint_abs (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcs := scalar_memory_abs_sq_le ht_nn hK_nn hK_int hdiff_cont.norm (fun _ _ ↦ norm_nonneg _)
  have hK_int_le : ∫ s in (0 : ℝ)..t, K s ≤ g 0 := by
    dsimp only [K]; rw [intervalIntegral.integral_neg, hA1.integral_kernelDeriv_eq_sub le_rfl ht_nn]
    linarith [hA1.nonneg t ht_nn]
  have hmc_K_le : ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖ ^ 2 ≤
      2 * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) := by
    rw [energyDeriv_def, memoryConv_def]
    have hneg : (∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖ ^ 2) =
        -(∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖u_x t - u_x s‖ ^ 2) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [K]; ring
    have hgrad_nn : 0 ≤ g t * ‖u_x t‖ ^ 2 := mul_nonneg (hA1.nonneg t ht_nn) (sq_nonneg _)
    dsimp only [u_x] at hneg hgrad_nn; linarith
  have hmc_K_nn : 0 ≤ ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht_nn fun s hs ↦
      mul_nonneg (hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩) (sq_nonneg _)
  have hsq : ((κ / G₀) * ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖) ^ 2 ≤
      (κ / G₀) ^ 2 * (2 * g 0) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) := by
    rw [mul_pow]
    calc (κ / G₀) ^ 2 * (∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖) ^ 2
        ≤ (κ / G₀) ^ 2 * ((∫ s in (0 : ℝ)..t, K s) *
            (∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (κ / G₀) ^ 2 * (g 0 * (2 * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hK_int_le hmc_K_le hmc_K_nn hA1.zero_pos.le)
            (sq_nonneg _)
      _ = _ := by ring
  have hy := young_sixth_kinetic P.hρ₁ hε (X := ‖φ_t‖)
    (Y := (κ / G₀) * ∫ s in (0 : ℝ)..t, K (t - s) * ‖u_x t - u_x s‖)
  have hc3_eq : (3 / (2 * ε * P.ρ₁)) *
      ((κ / G₀) ^ 2 * (2 * g 0) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t)) =
      (c₃ / ε) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) := by dsimp only [c₃]; ring
  linarith [habs, hy, mul_le_mul_of_nonneg_left hsq hy_nn, hc3_eq]

/-- **Lemma 5.3 (Uniform-Constant Form)** (`\label{l1s5}`, `\label{e2s5}`, `main.tex:881-904`):
for any `t₀ > 0` and uniform energy bound `E₀_bd ≥ 0`, there exists `c > 0` depending only on
`(P, g, t₀, E₀_bd)` such that for every solution with `E(0) ≤ E₀_bd`, `ε > 0`, and `t ≥ t₀`,
`(ρ₁ k₂ / k₁ - ρ₂) ⟪φ_t(t), ψ_{xt}(t)⟫ ≤ ε E(t) + (c / ε) ((g ∘ ψ_{xt})(t) - E'(t) + g(t))`.
(Corrects the typographical `k₂ / k₂` in `main.tex:889` to `k₂ / k₁`.) -/
theorem coupling_inner_dt_phi_deriv_dt_psi_le_uniform {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {E₀_bd : ℝ} (hE₀_bd : 0 ≤ E₀_bd) :
    ∃ c > 0, ∀ {φ ψ w : ℝ → SpaceH2 P.L},
      DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (φ τ)) (Ici 0) →
      DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0) →
      ContinuousOn (dtH1 ψ) (Ici 0) →
      (∀ t ≥ 0,
        energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
        energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)) 0) →
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
      ∀ {ε : ℝ}, 0 < ε → ∀ t ≥ t₀,
        (P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) *
            ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ ≤
          ε * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
              (fun τ ↦ h2ToH1L P.L (w τ)) t +
            (c / ε) * (memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t -
              energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t + g t) := by
  let G₀ : ℝ := ∫ s in (0 : ℝ)..t₀, g s
  have hG₀ : 0 < G₀ := hA1.integral_pos_of_pos ht₀
  let κ : ℝ := |P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂|
  let c₁ : ℝ := 3 * (κ / G₀) ^ 2 * kernelMass g / (2 * P.ρ₁)
  let c₂_bd : ℝ := 3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀_bd / (2 * P.ρ₁)
  let c₃ : ℝ := 3 * (κ / G₀) ^ 2 * (2 * g 0) / (2 * P.ρ₁)
  let c : ℝ := max (c₁ + c₂_bd + c₃) 1
  refine ⟨c, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun {φ ψ w} hφ_diff hψ_diff hdt_ψ_cont hE_mono hE₀_le {ε} hε t ht ↦ ?_⟩
  let E₀ : ℝ := energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
    (fun τ ↦ h2ToH1L P.L (w τ)) 0
  let c₂ : ℝ := 3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀ / (2 * P.ρ₁)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have ht_nn : 0 ≤ t := ht_pos.le
  have hGt_ge : G₀ ≤ ∫ s in (0 : ℝ)..t, g s := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hA1.intervalIntegrable_Icc le_rfl ht₀.le) (hA1.intervalIntegrable_Icc ht₀.le ht)
    have htail : 0 ≤ ∫ s in t₀..t, g s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ hA1.nonneg s (le_trans ht₀.le hs.1)
    dsimp only [G₀]; linarith
  have h_split := coupling_split_inner hA1 (φ := φ) hψ_diff hdt_ψ_cont ht_pos
  have hT1 := coupling_term1_le hA1 (φ := φ) hdt_ψ_cont hG₀ hGt_ge hε ht_nn
  have hT2 := coupling_term2_le hA1 hE_mono hG₀ hGt_ge hε ht_nn
  have hT3 := coupling_term3_le hA1 (φ := φ) hψ_diff hG₀ hGt_ge hε ht_nn
  have hkin_le : 3 * ((ε / 6) * P.ρ₁ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2) ≤
      ε * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) t := by
    rw [energy_def, dtL2_comp_h2ToH1L hφ_diff ht_nn]
    have hkc := le_of_lt (kernel_coeff_pos hA1 ht_nn)
    have hmem := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) ht_nn
    have hrest : 0 ≤ P.ρ₂ * ‖dtL2 (fun τ ↦ h2ToH1L P.L (ψ τ)) t‖ ^ 2 +
        P.ρ₁ * ‖dtL2 (fun τ ↦ h2ToH1L P.L (w τ)) t‖ ^ 2 +
        (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
        P.k₃ * ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h1ValL P.L (h2ToH1L P.L (φ t))‖ ^ 2 +
        P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h1ValL P.L (h2ToH1L P.L (ψ t)) +
          P.l • h1ValL P.L (h2ToH1L P.L (w t))‖ ^ 2 +
        memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
      linarith [mul_nonneg P.hρ₂.le (sq_nonneg ‖dtL2 (fun τ ↦ h2ToH1L P.L (ψ τ)) t‖),
        mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 (fun τ ↦ h2ToH1L P.L (w τ)) t‖),
        mul_nonneg hkc (sq_nonneg ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖),
        mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (h2ToH1L P.L (w t)) -
          P.l • h1ValL P.L (h2ToH1L P.L (φ t))‖),
        mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (h2ToH1L P.L (φ t)) +
          h1ValL P.L (h2ToH1L P.L (ψ t)) + P.l • h1ValL P.L (h2ToH1L P.L (w t))‖)]
    nlinarith [sq_nonneg ‖h1ValL P.L (dtH1 φ t)‖, P.hρ₁]
  have hdiss_le : (c₁ / ε) * memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t +
      (c₂ / ε) * g t + (c₃ / ε) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) ≤
      (c / ε) * (memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t -
        energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t + g t) := by
    have hM_nn := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (dtH1 ψ s)) ht_nn
    have hEd_nn : 0 ≤ -energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t :=
      neg_nonneg.mpr (energyDeriv_nonpos hA1 _ ht_nn)
    have hgt_nn : 0 ≤ g t := hA1.nonneg t ht_nn
    have hc₁_nn : 0 ≤ c₁ := by have := P.hρ₁; have := hA1.kernelMass_nonneg; positivity
    have hc₂_bd_nn : 0 ≤ c₂_bd := by
      have := P.hρ₁; have := hA1.zero_pos; have := sub_pos.mpr hA1.kernelMass_lt
      dsimp only [c₂_bd]; positivity
    have hc₂_le_bd : c₂ ≤ c₂_bd := by
      have := P.hρ₁; have := hA1.zero_pos; have := sub_pos.mpr hA1.kernelMass_lt
      have hcoef :
          0 ≤ 3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) / (2 * P.ρ₁) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hE₀_le hcoef
      dsimp only [c₂, c₂_bd]
      linarith only [hmul,
        show (3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) / (2 * P.ρ₁)) * E₀ =
          3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀ / (2 * P.ρ₁) by ring,
        show (3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) / (2 * P.ρ₁)) * E₀_bd =
          3 * (κ / G₀) ^ 2 * g 0 * (8 / (P.k₂ - kernelMass g)) * E₀_bd / (2 * P.ρ₁) by ring]
    have hc₃_nn : 0 ≤ c₃ := by have := P.hρ₁; have := hA1.zero_pos; positivity
    have hc1_le : c₁ ≤ c := (by linarith : c₁ ≤ c₁ + c₂_bd + c₃).trans (le_max_left _ _)
    have hc2_le : c₂ ≤ c :=
      hc₂_le_bd.trans ((by linarith : c₂_bd ≤ c₁ + c₂_bd + c₃).trans (le_max_left _ _))
    have hc3_le : c₃ ≤ c := (by linarith : c₃ ≤ c₁ + c₂_bd + c₃).trans (le_max_left _ _)
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hε.le) hM_nn
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2_le hε.le) hgt_nn
    have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc3_le hε.le) hEd_nn
    linarith
  have hcomb : (P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) *
      ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ ≤
      ((ε / 6) * P.ρ₁ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (c₁ / ε) * memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t) +
      ((ε / 6) * P.ρ₁ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 + (c₂ / ε) * g t) +
      ((ε / 6) * P.ρ₁ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (c₃ / ε) * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t)) := by
    rw [h_split]; linarith [hT1, hT2, hT3]
  linarith [hcomb, hkin_le, hdiss_le]

/-- **Lemma 5.3** (`\label{l1s5}`, `\label{e2s5}`, `main.tex:881-904`):
for any `t₀ > 0`, there exists `c > 0` (independent of `t` and `ε`) such that for all `ε > 0`
and all `t ≥ t₀`:
`(ρ₁ k₂ / k₁ - ρ₂) ⟪φ_t(t), ψ_{xt}(t)⟫ ≤ ε E(t) + (c / ε) ((g ∘ ψ_{xt})(t) - E'(t) + g(t))`.
(Corrects the typographical `k₂ / k₂` in `main.tex:889` to `k₂ / k₁`.) -/
theorem coupling_inner_dt_phi_deriv_dt_psi_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ w : ℝ → SpaceH2 P.L}
    (hφ_diff : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (φ τ)) (Ici 0))
    (hψ_diff : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0))
    (hdt_ψ_cont : ContinuousOn (dtH1 ψ) (Ici 0))
    (hE_mono : ∀ t ≥ 0,
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ∀ t ≥ t₀,
      (P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂) *
          ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ ≤
        ε * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
            (fun τ ↦ h2ToH1L P.L (w τ)) t +
          (c / ε) * (memoryConv g (fun s ↦ h1DerivL P.L (dtH1 ψ s)) t -
            energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t + g t) := by
  obtain ⟨c, hc, h⟩ := coupling_inner_dt_phi_deriv_dt_psi_le_uniform hA1 ht₀
    (energy_nonneg hA1 (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
      (fun τ ↦ h2ToH1L P.L (w τ)) le_rfl)
  exact ⟨c, hc, h hφ_diff hψ_diff hdt_ψ_cont hE_mono le_rfl⟩

end Papers.arxiv_2102_12590
end
