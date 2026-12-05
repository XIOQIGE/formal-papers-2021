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

public import Papers.arxiv_2102_12590.Spaces

/-!
# Weak and Strong Solutions and Energies for the Viscoelastic Bresse System

This module defines the viscoelastic memory convolution quadratic form `(g ∘ v)(t)`, time-derivative
operators `dtL2`, `dtH1`, `dttL2`, the weak and strong solution predicates `IsWeakSolution` and
`IsStrongSolution` for the Bresse PDE system `(P)` (`\label{p1}`, Theorem `\label{t1s2}`, Section 5
of `arXiv:2102.12590v1`), the projection `IsStrongSolution.toIsWeakSolution`, and the first- and
second-order energy functionals `energy` (`\label{e1s2}`) and `energyStar` (`\label{p2}`).

## Main declarations

- `Papers.«arxiv-2102.12590».memoryConv`: viscoelastic convolution quadratic form `(g ∘ v)(t)`.
- `Papers.«arxiv-2102.12590».IsWeakSolution`, `Papers.«arxiv-2102.12590».IsStrongSolution`,
  `Papers.«arxiv-2102.12590».IsStrongSolution.toIsWeakSolution`.
- `Papers.«arxiv-2102.12590».energy`, `Papers.«arxiv-2102.12590».energyStar`,
  `Papers.«arxiv-2102.12590».energy_nonneg`, `Papers.«arxiv-2102.12590».energyStar_nonneg`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-- Viscoelastic memory convolution quadratic form `(g ∘ v)(t)` (`\label{e1s2}`):
`(g ∘ v)(t) = ∫ s in 0..t, g (t - s) * ‖v t - v s‖_{L²(0, L)} ^ 2`. -/
noncomputable def memoryConv {L : ℝ} (g : ℝ → ℝ) (v : ℝ → SpaceL2 L) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, g (t - s) * ‖v t - v s‖ ^ 2

lemma memoryConv_def {L : ℝ} (g : ℝ → ℝ) (v : ℝ → SpaceL2 L) (t : ℝ) :
    memoryConv g v t = ∫ s in (0 : ℝ)..t, g (t - s) * ‖v t - v s‖ ^ 2 := by rfl

@[simp]
lemma memoryConv_zero {L : ℝ} (g : ℝ → ℝ) (v : ℝ → SpaceL2 L) :
    memoryConv g v 0 = 0 := by
  simp [memoryConv]

/-- Non-negativity `(g ∘ v)(t) ≥ 0` for `t ≥ 0` when `g ≥ 0` on `[0, ∞)`. -/
theorem memoryConv_nonneg {L : ℝ} {g : ℝ → ℝ} (hg : ∀ s ≥ 0, 0 ≤ g s)
    (v : ℝ → SpaceL2 L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ memoryConv g v t :=
  intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hg (t - s) (sub_nonneg.mpr hs.2)) (sq_nonneg _)

/-- Right-sided `L²(0, L)` time derivative `∂_t u(t)` of an `H¹(0, L)`-valued trajectory on
`[0, ∞)`. -/
noncomputable def dtL2 {L : ℝ} (u : ℝ → SpaceH1 L) (t : ℝ) : SpaceL2 L :=
  derivWithin (fun τ ↦ h1ValL L (u τ)) (Ici 0) t

lemma dtL2_def {L : ℝ} (u : ℝ → SpaceH1 L) (t : ℝ) :
    dtL2 u t = derivWithin (fun τ ↦ h1ValL L (u τ)) (Ici 0) t := by rfl

/-- Right-sided `H¹(0, L)` time derivative `∂_t u(t)` of an `H²(0, L)`-valued trajectory on
`[0, ∞)`. -/
noncomputable def dtH1 {L : ℝ} (u : ℝ → SpaceH2 L) (t : ℝ) : SpaceH1 L :=
  derivWithin (fun τ ↦ h2ToH1L L (u τ)) (Ici 0) t

lemma dtH1_def {L : ℝ} (u : ℝ → SpaceH2 L) (t : ℝ) :
    dtH1 u t = derivWithin (fun τ ↦ h2ToH1L L (u τ)) (Ici 0) t := by rfl

/-- Right-sided second `L²(0, L)` time derivative `∂_tt u(t)` of an `H²(0, L)`-valued trajectory
on `[0, ∞)`. -/
noncomputable def dttL2 {L : ℝ} (u : ℝ → SpaceH2 L) (t : ℝ) : SpaceL2 L :=
  dtL2 (dtH1 u) t

lemma dttL2_def {L : ℝ} (u : ℝ → SpaceH2 L) (t : ℝ) :
    dttL2 u t = dtL2 (dtH1 u) t := by rfl

/-- Weak solution `(φ, ψ, w)` of the mean-zero viscoelastic Bresse system `(P)` (`\label{p1}`,
Theorem `\label{t1s2}`) on `[0, ∞)` with initial data `(φ₀, φ₁) ∈ H¹_0 × L²` and
`(ψ₀, ψ₁), (w₀, w₁) ∈ H¹_* × L²_*`. -/
structure IsWeakSolution (P : BresseParams) (g : ℝ → ℝ)
    (φ₀ : SpaceH1 P.L) (φ₁ : SpaceL2 P.L)
    (ψ₀ : SpaceH1 P.L) (ψ₁ : SpaceL2 P.L)
    (w₀ : SpaceH1 P.L) (w₁ : SpaceL2 P.L)
    (φ ψ w : ℝ → SpaceH1 P.L) : Prop where
  /-- Dirichlet boundary membership `φ(t) ∈ H¹_0(0, L)` for `t ≥ 0`. -/
  mem_φ : ∀ t ≥ 0, φ t ∈ DirichletH1 P.L
  /-- Mean-zero membership `ψ(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_ψ : ∀ t ≥ 0, ψ t ∈ MeanZeroH1 P.L
  /-- Mean-zero membership `w(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_w : ∀ t ≥ 0, w t ∈ MeanZeroH1 P.L
  /-- Continuity `φ ∈ C(ℝ_+; H¹_0(0, L))`. -/
  cont_φ : ContinuousOn φ (Ici 0)
  /-- Continuity `ψ ∈ C(ℝ_+; H¹_*(0, L))`. -/
  cont_ψ : ContinuousOn ψ (Ici 0)
  /-- Continuity `w ∈ C(ℝ_+; H¹_*(0, L))`. -/
  cont_w : ContinuousOn w (Ici 0)
  /-- Differentiability of `φ` in `L²(0, L)` on `[0, ∞)`. -/
  diff_φ : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (φ t)) (Ici 0)
  /-- Differentiability of `ψ` in `L²(0, L)` on `[0, ∞)`. -/
  diff_ψ : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (ψ t)) (Ici 0)
  /-- Differentiability of `w` in `L²(0, L)` on `[0, ∞)`. -/
  diff_w : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (w t)) (Ici 0)
  /-- Continuity `φ_t ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dt_φ : ContinuousOn (dtL2 φ) (Ici 0)
  /-- Continuity `ψ_t ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dt_ψ : ContinuousOn (dtL2 ψ) (Ici 0)
  /-- Continuity `w_t ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dt_w : ContinuousOn (dtL2 w) (Ici 0)
  /-- Mean-zero velocity `ψ_t(t) ∈ L²_*(0, L)` for `t ≥ 0`. -/
  mem_dt_ψ : ∀ t ≥ 0, dtL2 ψ t ∈ MeanZeroL2 P.L
  /-- Mean-zero velocity `w_t(t) ∈ L²_*(0, L)` for `t ≥ 0`. -/
  mem_dt_w : ∀ t ≥ 0, dtL2 w t ∈ MeanZeroL2 P.L
  /-- Variational form of the first equation of `(P)` against `v ∈ H¹_0(0, L)`. -/
  weak_pde1 : ∀ v ∈ DirichletH1 P.L, ∀ t ≥ 0,
    HasDerivWithinAt (fun τ ↦ P.ρ₁ * ⟪dtL2 φ τ, h1ValL P.L v⟫_ℝ)
      (-P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
          h1DerivL P.L v⟫_ℝ +
        P.l * P.k₃ * ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), h1ValL P.L v⟫_ℝ)
      (Ici 0) t
  /-- Variational form of the second equation of `(P)` against `v ∈ H¹_*(0, L)`. -/
  weak_pde2 : ∀ v ∈ MeanZeroH1 P.L, ∀ t ≥ 0,
    HasDerivWithinAt (fun τ ↦ P.ρ₂ * ⟪dtL2 ψ τ, h1ValL P.L v⟫_ℝ)
      (-P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L v⟫_ℝ -
        P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
          h1ValL P.L v⟫_ℝ +
        ∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ)
      (Ici 0) t
  /-- Variational form of the third equation of `(P)` against `v ∈ H¹_*(0, L)`. -/
  weak_pde3 : ∀ v ∈ MeanZeroH1 P.L, ∀ t ≥ 0,
    HasDerivWithinAt (fun τ ↦ P.ρ₁ * ⟪dtL2 w τ, h1ValL P.L v⟫_ℝ)
      (-P.k₃ * ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), h1DerivL P.L v⟫_ℝ -
        P.l * P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
          h1ValL P.L v⟫_ℝ)
      (Ici 0) t
  /-- Initial displacement `φ(0) = φ₀`. -/
  ic_φ : φ 0 = φ₀
  /-- Initial velocity `φ_t(0) = φ₁`. -/
  ic_φt : dtL2 φ 0 = φ₁
  /-- Initial shear angle `ψ(0) = ψ₀`. -/
  ic_ψ : ψ 0 = ψ₀
  /-- Initial shear angular velocity `ψ_t(0) = ψ₁`. -/
  ic_ψt : dtL2 ψ 0 = ψ₁
  /-- Initial longitudinal displacement `w(0) = w₀`. -/
  ic_w : w 0 = w₀
  /-- Initial longitudinal velocity `w_t(0) = w₁`. -/
  ic_wt : dtL2 w 0 = w₁

/-- Strong solution `(φ, ψ, w)` of the mean-zero viscoelastic Bresse system `(P)` (`\label{p1}`,
Theorem `\label{t1s2}` and Section 5) on `[0, ∞)` with initial data
`(φ₀, φ₁) ∈ (H² ∩ H¹_0) × H¹_0` and `(ψ₀, ψ₁), (w₀, w₁) ∈ (H²_* ∩ H¹_*) × H¹_*`. -/
structure IsStrongSolution (P : BresseParams) (g : ℝ → ℝ)
    (φ₀ : SpaceH2 P.L) (φ₁ : SpaceH1 P.L)
    (ψ₀ : SpaceH2 P.L) (ψ₁ : SpaceH1 P.L)
    (w₀ : SpaceH2 P.L) (w₁ : SpaceH1 P.L)
    (φ ψ w : ℝ → SpaceH2 P.L) : Prop where
  /-- Regularity and Dirichlet boundary condition `φ(t) ∈ H²(0, L) ∩ H¹_0(0, L)` for `t ≥ 0`. -/
  mem_φ : ∀ t ≥ 0, φ t ∈ DirichletH2 P.L
  /-- Regularity and Neumann/mean-zero conditions `ψ(t) ∈ H²_*(0, L) ∩ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_ψ : ∀ t ≥ 0, ψ t ∈ MeanZeroNeumannH2 P.L
  /-- Regularity and Neumann/mean-zero conditions `w(t) ∈ H²_*(0, L) ∩ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_w : ∀ t ≥ 0, w t ∈ MeanZeroNeumannH2 P.L
  /-- Continuity `φ ∈ C(ℝ_+; H²(0, L))`. -/
  cont_φ : ContinuousOn φ (Ici 0)
  /-- Continuity `ψ ∈ C(ℝ_+; H²(0, L))`. -/
  cont_ψ : ContinuousOn ψ (Ici 0)
  /-- Continuity `w ∈ C(ℝ_+; H²(0, L))`. -/
  cont_w : ContinuousOn w (Ici 0)
  /-- Differentiability of `φ` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_φ : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (φ t)) (Ici 0)
  /-- Differentiability of `ψ` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_ψ : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (ψ t)) (Ici 0)
  /-- Differentiability of `w` in `H¹(0, L)` on `[0, ∞)`. -/
  diff_w : DifferentiableOn ℝ (fun t ↦ h2ToH1L P.L (w t)) (Ici 0)
  /-- Continuity `φ_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_φ : ContinuousOn (dtH1 φ) (Ici 0)
  /-- Continuity `ψ_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_ψ : ContinuousOn (dtH1 ψ) (Ici 0)
  /-- Continuity `w_t ∈ C(ℝ_+; H¹(0, L))`. -/
  cont_dt_w : ContinuousOn (dtH1 w) (Ici 0)
  /-- Dirichlet boundary membership `φ_t(t) ∈ H¹_0(0, L)` for `t ≥ 0`. -/
  mem_dt_φ : ∀ t ≥ 0, dtH1 φ t ∈ DirichletH1 P.L
  /-- Mean-zero membership `ψ_t(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dt_ψ : ∀ t ≥ 0, dtH1 ψ t ∈ MeanZeroH1 P.L
  /-- Mean-zero membership `w_t(t) ∈ H¹_*(0, L)` for `t ≥ 0`. -/
  mem_dt_w : ∀ t ≥ 0, dtH1 w t ∈ MeanZeroH1 P.L
  /-- Second differentiability of `φ` in `L²(0, L)` on `[0, ∞)`. -/
  diff2_φ : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (dtH1 φ t)) (Ici 0)
  /-- Second differentiability of `ψ` in `L²(0, L)` on `[0, ∞)`. -/
  diff2_ψ : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (dtH1 ψ t)) (Ici 0)
  /-- Second differentiability of `w` in `L²(0, L)` on `[0, ∞)`. -/
  diff2_w : DifferentiableOn ℝ (fun t ↦ h1ValL P.L (dtH1 w t)) (Ici 0)
  /-- Continuity `φ_tt ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dtt_φ : ContinuousOn (dttL2 φ) (Ici 0)
  /-- Continuity `ψ_tt ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dtt_ψ : ContinuousOn (dttL2 ψ) (Ici 0)
  /-- Continuity `w_tt ∈ C(ℝ_+; L²(0, L))`. -/
  cont_dtt_w : ContinuousOn (dttL2 w) (Ici 0)
  /-- First PDE of `(P)` in `L²(0, L)` for all `t ≥ 0`. -/
  pde1 : ∀ t ≥ 0,
    P.ρ₁ • dttL2 φ t -
      P.k₁ • (h2Deriv2L P.L (φ t) + h1DerivL P.L (h2ToH1L P.L (ψ t)) +
        P.l • h1DerivL P.L (h2ToH1L P.L (w t))) -
      (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)) = 0
  /-- Second PDE of `(P)` in `L²(0, L)` for all `t ≥ 0`. -/
  pde2 : ∀ t ≥ 0,
    P.ρ₂ • dttL2 ψ t - P.k₂ • h2Deriv2L P.L (ψ t) +
      P.k₁ • (h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) + P.l • h2ValL P.L (w t)) +
      (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s)) = 0
  /-- Third PDE of `(P)` in `L²(0, L)` for all `t ≥ 0`. -/
  pde3 : ∀ t ≥ 0,
    P.ρ₁ • dttL2 w t -
      P.k₃ • (h2Deriv2L P.L (w t) - P.l • h1DerivL P.L (h2ToH1L P.L (φ t))) +
      (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
        P.l • h2ValL P.L (w t)) = 0
  /-- Initial displacement `φ(0) = φ₀`. -/
  ic_φ : φ 0 = φ₀
  /-- Initial velocity `φ_t(0) = φ₁`. -/
  ic_φt : dtH1 φ 0 = φ₁
  /-- Initial shear angle `ψ(0) = ψ₀`. -/
  ic_ψ : ψ 0 = ψ₀
  /-- Initial shear angular velocity `ψ_t(0) = ψ₁`. -/
  ic_ψt : dtH1 ψ 0 = ψ₁
  /-- Initial longitudinal displacement `w(0) = w₀`. -/
  ic_w : w 0 = w₀
  /-- Initial longitudinal velocity `w_t(0) = w₁`. -/
  ic_wt : dtH1 w 0 = w₁

/-- Compatibility `dtL2 (h2ToH1L L ∘ u) t = h1ValL L (dtH1 u t)` for `H¹`-differentiable
`H²`-trajectories on `[0, ∞)`. -/
theorem dtL2_comp_h2ToH1L {L : ℝ} {u : ℝ → SpaceH2 L}
    (hdiff : DifferentiableOn ℝ (fun τ ↦ h2ToH1L L (u τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    dtL2 (fun τ ↦ h2ToH1L L (u τ)) t = h1ValL L (dtH1 u t) := by
  rw [dtL2_def, dtH1_def]
  have hd : HasDerivWithinAt (fun τ ↦ h1ValL L (h2ToH1L L (u τ)))
      (h1ValL L (derivWithin (fun τ ↦ h2ToH1L L (u τ)) (Ici 0) t)) (Ici 0) t :=
    (h1ValL L).hasFDerivAt.comp_hasDerivWithinAt t (hdiff t ht).hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma hasDerivWithinAt_inner_const_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {f' : E} (w : E) {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ ⟪f τ, w⟫_ℝ) ⟪f', w⟫_ℝ s t := by
  have h0 := (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t hf
  refine (h0.congr (fun τ _ ↦ ?_) ?_).congr_deriv ?_
  · rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  · rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  · rw [innerSL_apply_apply, real_inner_comm]

/-- Every strong solution `(φ, ψ, w)` of `(P)` projects to a weak solution under `h2ToH1L P.L`
when `g` is continuous on `[0, ∞)`. -/
theorem IsStrongSolution.toIsWeakSolution {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    IsWeakSolution P g
      (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
      (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁)
      (h2ToH1L P.L w₀) (h1ValL P.L w₁)
      (fun t ↦ h2ToH1L P.L (φ t))
      (fun t ↦ h2ToH1L P.L (ψ t))
      (fun t ↦ h2ToH1L P.L (w t)) := by
  have hdt_φ : ∀ t ≥ 0, dtL2 (fun τ ↦ h2ToH1L P.L (φ τ)) t = h1ValL P.L (dtH1 φ t) :=
    fun t ht ↦ dtL2_comp_h2ToH1L hS.diff_φ ht
  have hdt_ψ : ∀ t ≥ 0, dtL2 (fun τ ↦ h2ToH1L P.L (ψ τ)) t = h1ValL P.L (dtH1 ψ t) :=
    fun t ht ↦ dtL2_comp_h2ToH1L hS.diff_ψ ht
  have hdt_w : ∀ t ≥ 0, dtL2 (fun τ ↦ h2ToH1L P.L (w τ)) t = h1ValL P.L (dtH1 w t) :=
    fun t ht ↦ dtL2_comp_h2ToH1L hS.diff_w ht
  refine
    { mem_φ := fun t ht ↦ mem_dirichletH2_iff.mp (hS.mem_φ t ht)
      mem_ψ := fun t ht ↦ (mem_meanZeroNeumannH2_iff.mp (hS.mem_ψ t ht)).2
      mem_w := fun t ht ↦ (mem_meanZeroNeumannH2_iff.mp (hS.mem_w t ht)).2
      cont_φ := (h2ToH1L P.L).continuous.comp_continuousOn hS.cont_φ
      cont_ψ := (h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ
      cont_w := (h2ToH1L P.L).continuous.comp_continuousOn hS.cont_w
      diff_φ := fun t ht ↦
        ((h1ValL P.L).differentiableAt.comp_differentiableWithinAt t (hS.diff_φ t ht))
      diff_ψ := fun t ht ↦
        ((h1ValL P.L).differentiableAt.comp_differentiableWithinAt t (hS.diff_ψ t ht))
      diff_w := fun t ht ↦
        ((h1ValL P.L).differentiableAt.comp_differentiableWithinAt t (hS.diff_w t ht))
      cont_dt_φ := ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_φ).congr
        fun t ht ↦ hdt_φ t ht
      cont_dt_ψ := ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_ψ).congr
        fun t ht ↦ hdt_ψ t ht
      cont_dt_w := ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_w).congr
        fun t ht ↦ hdt_w t ht
      mem_dt_ψ := fun t ht ↦ hdt_ψ t ht ▸ mem_meanZeroH1_iff.mp (hS.mem_dt_ψ t ht)
      mem_dt_w := fun t ht ↦ hdt_w t ht ▸ mem_meanZeroH1_iff.mp (hS.mem_dt_w t ht)
      weak_pde1 := fun v hv t ht ↦ ?_
      weak_pde2 := fun v hv t ht ↦ ?_
      weak_pde3 := fun v hv t ht ↦ ?_
      ic_φ := congrArg (h2ToH1L P.L) hS.ic_φ
      ic_φt := (hdt_φ 0 le_rfl).trans (congrArg (h1ValL P.L) hS.ic_φt)
      ic_ψ := congrArg (h2ToH1L P.L) hS.ic_ψ
      ic_ψt := (hdt_ψ 0 le_rfl).trans (congrArg (h1ValL P.L) hS.ic_ψt)
      ic_w := congrArg (h2ToH1L P.L) hS.ic_w
      ic_wt := (hdt_w 0 le_rfl).trans (congrArg (h1ValL P.L) hS.ic_wt) }
  · have hd : HasDerivWithinAt (fun τ ↦ P.ρ₁ * ⟪h1ValL P.L (dtH1 φ τ), h1ValL P.L v⟫_ℝ)
        (P.ρ₁ * ⟪dttL2 φ t, h1ValL P.L v⟫_ℝ) (Ici 0) t := by
      have hd0 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 φ τ)) (dttL2 φ t) (Ici 0) t := by
        rw [dttL2_def, dtL2_def]
        exact (hS.diff2_φ t ht).hasDerivWithinAt
      simpa using (hasDerivWithinAt_inner_const_right (h1ValL P.L v) hd0).const_mul P.ρ₁
    refine (hd.congr (fun τ hτ ↦ by rw [hdt_φ τ hτ]) (by rw [hdt_φ t ht])).congr_deriv ?_
    have hpde := congrArg (fun u ↦ ⟪u, h1ValL P.L v⟫_ℝ) (hS.pde1 t ht)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
      RCLike.conj_to_real] at hpde
    have hibp_φ : ⟪h2Deriv2L P.L (φ t), h1ValL P.L v⟫_ℝ =
        -⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1DerivL P.L v⟫_ℝ := by
      rw [← h1DerivL_h2DerivH1L, inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL _ hv,
        h1ValL_h2DerivH1L]
    have hibp_ψ : ⟪h1DerivL P.L (h2ToH1L P.L (ψ t)), h1ValL P.L v⟫_ℝ =
        -⟪h1ValL P.L (h2ToH1L P.L (ψ t)), h1DerivL P.L v⟫_ℝ :=
      inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL _ hv
    have hibp_w : ⟪h1DerivL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ =
        -⟪h1ValL P.L (h2ToH1L P.L (w t)), h1DerivL P.L v⟫_ℝ :=
      inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL _ hv
    rw [hibp_φ] at hpde
    have hsum : ⟪h1DerivL P.L (h2ToH1L P.L (φ t)) + h1ValL P.L (h2ToH1L P.L (ψ t)) +
          P.l • h1ValL P.L (h2ToH1L P.L (w t)), h1DerivL P.L v⟫_ℝ =
        ⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1DerivL P.L v⟫_ℝ -
          ⟪h1DerivL P.L (h2ToH1L P.L (ψ t)), h1ValL P.L v⟫_ℝ -
          P.l * ⟪h1DerivL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ := by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hibp_ψ, hibp_w]
      ring
    have hdiff_wφ : ⟪h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h1ValL P.L (h2ToH1L P.L (φ t)),
          h1ValL P.L v⟫_ℝ =
        ⟪h1DerivL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ -
          P.l * ⟪h2ValL P.L (φ t), h1ValL P.L v⟫_ℝ := by
      rw [h2ValL_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hpde' : P.ρ₁ * ⟪dttL2 φ t, h1ValL P.L v⟫_ℝ =
        P.k₁ * (-⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1DerivL P.L v⟫_ℝ +
          ⟪h1DerivL P.L (h2ToH1L P.L (ψ t)), h1ValL P.L v⟫_ℝ +
          P.l * ⟪h1DerivL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ) +
        (P.l * P.k₃) * (⟪h1DerivL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ -
          P.l * ⟪h2ValL P.L (φ t), h1ValL P.L v⟫_ℝ) := by linarith
    rw [hpde', hsum, hdiff_wφ]
    ring
  · have hd : HasDerivWithinAt (fun τ ↦ P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ τ), h1ValL P.L v⟫_ℝ)
        (P.ρ₂ * ⟪dttL2 ψ t, h1ValL P.L v⟫_ℝ) (Ici 0) t := by
      have hd0 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 ψ τ)) (dttL2 ψ t) (Ici 0) t := by
        rw [dttL2_def, dtL2_def]
        exact (hS.diff2_ψ t ht).hasDerivWithinAt
      simpa using (hasDerivWithinAt_inner_const_right (h1ValL P.L v) hd0).const_mul P.ρ₂
    refine (hd.congr (fun τ hτ ↦ by rw [hdt_ψ τ hτ]) (by rw [hdt_ψ t ht])).congr_deriv ?_
    have hpde := congrArg (fun u ↦ ⟪u, h1ValL P.L v⟫_ℝ) (hS.pde2 t ht)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
      RCLike.conj_to_real] at hpde
    have hibp_ψ : ∀ s ≥ 0, ⟪h2Deriv2L P.L (ψ s), h1ValL P.L v⟫_ℝ =
        -⟪h1DerivL P.L (h2ToH1L P.L (ψ s)), h1DerivL P.L v⟫_ℝ := by
      intro s hs
      have hzψ : h2DerivH1L P.L (ψ s) ∈ DirichletH1 P.L :=
        mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_ψ s hs)).1
      have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL v hzψ
      rw [h1ValL_h2DerivH1L, h1DerivL_h2DerivH1L] at h
      rw [real_inner_comm (h1ValL P.L v), real_inner_comm (h1DerivL P.L v)]
      linarith
    have hmem_int : ⟪∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s), h1ValL P.L v⟫_ℝ =
        -∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (h2ToH1L P.L (ψ s)), h1DerivL P.L v⟫_ℝ := by
      have hcont_int : ContinuousOn (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ s)) (Icc 0 t) := by
        refine ContinuousOn.smul (f := fun s ↦ g (t - s)) (g := fun s ↦ h2Deriv2L P.L (ψ s)) ?_
          ((h2Deriv2L P.L).continuous.comp_continuousOn (hS.cont_ψ.mono Icc_subset_Ici_self))
        exact hg.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ sub_nonneg.mpr hs.2
      have hclm := ((innerSL ℝ (h1ValL P.L v)).intervalIntegral_comp_comm
        (hcont_int.intervalIntegrable_of_Icc (μ := volume) ht)).symm
      rw [real_inner_comm, ← innerSL_apply_apply ℝ, hclm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (h2Deriv2L P.L (ψ s)),
        hibp_ψ s hs.1]
      ring
    rw [hibp_ψ t ht, hmem_int] at hpde
    have hsum : ⟪h1DerivL P.L (h2ToH1L P.L (φ t)) + h1ValL P.L (h2ToH1L P.L (ψ t)) +
          P.l • h1ValL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ =
        ⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ +
          ⟪h2ValL P.L (ψ t), h1ValL P.L v⟫_ℝ +
          P.l * ⟪h2ValL P.L (w t), h1ValL P.L v⟫_ℝ := by
      rw [h2ValL_apply, h2ValL_apply, inner_add_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
    have hpde' : P.ρ₂ * ⟪dttL2 ψ t, h1ValL P.L v⟫_ℝ =
        P.k₂ * (-⟪h1DerivL P.L (h2ToH1L P.L (ψ t)), h1DerivL P.L v⟫_ℝ) -
        P.k₁ * (⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ +
          ⟪h2ValL P.L (ψ t), h1ValL P.L v⟫_ℝ + P.l * ⟪h2ValL P.L (w t), h1ValL P.L v⟫_ℝ) +
        (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (h2ToH1L P.L (ψ s)), h1DerivL P.L v⟫_ℝ) := by
      linarith
    rw [hpde', hsum]
    ring
  · have hd : HasDerivWithinAt (fun τ ↦ P.ρ₁ * ⟪h1ValL P.L (dtH1 w τ), h1ValL P.L v⟫_ℝ)
        (P.ρ₁ * ⟪dttL2 w t, h1ValL P.L v⟫_ℝ) (Ici 0) t := by
      have hd0 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 w τ)) (dttL2 w t) (Ici 0) t := by
        rw [dttL2_def, dtL2_def]
        exact (hS.diff2_w t ht).hasDerivWithinAt
      simpa using (hasDerivWithinAt_inner_const_right (h1ValL P.L v) hd0).const_mul P.ρ₁
    refine (hd.congr (fun τ hτ ↦ by rw [hdt_w τ hτ]) (by rw [hdt_w t ht])).congr_deriv ?_
    have hpde := congrArg (fun u ↦ ⟪u, h1ValL P.L v⟫_ℝ) (hS.pde3 t ht)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
      RCLike.conj_to_real] at hpde
    let z : SpaceH1 P.L := h2DerivH1L P.L (w t) - P.l • h2ToH1L P.L (φ t)
    have hz : z ∈ DirichletH1 P.L :=
      Submodule.sub_mem _ (mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_w t ht)).1)
        (Submodule.smul_mem _ P.l (mem_dirichletH2_iff.mp (hS.mem_φ t ht)))
    have hibp : ⟪h2Deriv2L P.L (w t) - P.l • h1DerivL P.L (h2ToH1L P.L (φ t)),
        h1ValL P.L v⟫_ℝ =
        -⟪h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h1ValL P.L (h2ToH1L P.L (φ t)),
          h1DerivL P.L v⟫_ℝ := by
      have h1 : h1DerivL P.L z = h2Deriv2L P.L (w t) - P.l • h1DerivL P.L (h2ToH1L P.L (φ t)) := by
        rw [map_sub, map_smul, h1DerivL_h2DerivH1L]
      have h2 : h1ValL P.L z = h1DerivL P.L (h2ToH1L P.L (w t)) -
          P.l • h1ValL P.L (h2ToH1L P.L (φ t)) := by
        rw [map_sub, map_smul, h1ValL_h2DerivH1L]
      have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL v hz
      rw [h1, h2] at h
      rw [real_inner_comm (h1ValL P.L v), real_inner_comm (h1DerivL P.L v)]
      linarith
    have hstep : ⟪h2Deriv2L P.L (w t), h1ValL P.L v⟫_ℝ -
        P.l * ⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ =
        -⟪h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h1ValL P.L (h2ToH1L P.L (φ t)),
          h1DerivL P.L v⟫_ℝ := by
      simpa [inner_sub_left, inner_smul_left] using hibp
    have hsum : ⟪h1DerivL P.L (h2ToH1L P.L (φ t)) + h1ValL P.L (h2ToH1L P.L (ψ t)) +
          P.l • h1ValL P.L (h2ToH1L P.L (w t)), h1ValL P.L v⟫_ℝ =
        ⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ +
          ⟪h2ValL P.L (ψ t), h1ValL P.L v⟫_ℝ +
          P.l * ⟪h2ValL P.L (w t), h1ValL P.L v⟫_ℝ := by
      rw [h2ValL_apply, h2ValL_apply, inner_add_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
    have hpde' : P.ρ₁ * ⟪dttL2 w t, h1ValL P.L v⟫_ℝ =
        P.k₃ * (⟪h2Deriv2L P.L (w t), h1ValL P.L v⟫_ℝ -
          P.l * ⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ) -
        (P.l * P.k₁) * (⟪h1DerivL P.L (h2ToH1L P.L (φ t)), h1ValL P.L v⟫_ℝ +
          ⟪h2ValL P.L (ψ t), h1ValL P.L v⟫_ℝ + P.l * ⟪h2ValL P.L (w t), h1ValL P.L v⟫_ℝ) := by
      linarith
    rw [hpde', hstep, hsum]
    ring

/-- First-order energy functional `E(t)` (`\label{e1s2}`):
`E(t) = (1/2) [ρ₁ ‖φ_t‖² + ρ₂ ‖ψ_t‖² + ρ₁ ‖w_t‖² + (k₂ - ∫_0^t g(s) ds) ‖ψ_x‖² +
  k₃ ‖w_x - l φ‖² + k₁ ‖φ_x + ψ + l w‖²] + (1/2)(g ∘ ψ_x)(t)`. -/
noncomputable def energy (P : BresseParams) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (P.ρ₁ * ‖dtL2 φ t‖ ^ 2 +
      P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 +
      P.ρ₁ * ‖dtL2 w t‖ ^ 2 +
      (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
      P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
      P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2) +
    (1 / 2 : ℝ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t

lemma energy_def (P : BresseParams) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    energy P g φ ψ w t =
      (1 / 2 : ℝ) *
        (P.ρ₁ * ‖dtL2 φ t‖ ^ 2 +
          P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 +
          P.ρ₁ * ‖dtL2 w t‖ ^ 2 +
          (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
          P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
          P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2) +
        (1 / 2 : ℝ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t := by rfl

/-- Second-order energy functional `E_*(t)` associated to the time-differentiated system `(P_*)`
(Section 5, `\label{p2}`). -/
noncomputable def energyStar (P : BresseParams) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH2 P.L) (t : ℝ) : ℝ :=
  energy P g (dtH1 φ) (dtH1 ψ) (dtH1 w) t

lemma energyStar_def (P : BresseParams) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH2 P.L) (t : ℝ) :
    energyStar P g φ ψ w t = energy P g (dtH1 φ) (dtH1 ψ) (dtH1 w) t := by rfl

/-- Compatibility `energy P g (h2ToH1L ∘ φ) (h2ToH1L ∘ ψ) (h2ToH1L ∘ w) t` for strong solutions. -/
theorem energy_comp_h2ToH1L {P : BresseParams} (g : ℝ → ℝ)
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hφ : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (φ τ)) (Ici 0))
    (hψ : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0))
    (hw : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (w τ)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) t =
      (1 / 2 : ℝ) *
        (P.ρ₁ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
          P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
          P.ρ₁ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
          (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
          P.k₃ * ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
          P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
            P.l • h2ValL P.L (w t)‖ ^ 2) +
        (1 / 2 : ℝ) * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
  rw [energy_def, dtL2_comp_h2ToH1L hφ ht, dtL2_comp_h2ToH1L hψ ht, dtL2_comp_h2ToH1L hw ht,
    h2ValL_apply, h2ValL_apply, h2ValL_apply]

/-- Upper bound `∫_0^t g(s) ds ≤ g₀` for `t ≥ 0` under `(A1)`. -/
theorem integral_kernel_le_kernelMass {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, g s) ≤ kernelMass g := by
  rw [intervalIntegral.integral_of_le ht, kernelMass_def]
  exact setIntegral_mono_set hA1.integrable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hA1.nonneg s (le_of_lt hs))
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

/-- Strict positivity `k₂ - ∫_0^t g(s) ds > 0` for `t ≥ 0` under `(A1)`. -/
theorem kernel_coeff_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) :
    0 < P.k₂ - ∫ s in (0 : ℝ)..t, g s := by
  linarith [integral_kernel_le_kernelMass hA1 ht, hA1.kernelMass_lt]

/-- Non-negativity `E(t) ≥ 0` of the first-order energy for `t ≥ 0` under `(A1)`. -/
theorem energy_nonneg {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (φ ψ w : ℝ → SpaceH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ energy P g φ ψ w t := by
  rw [energy_def]
  have hkc := le_of_lt (kernel_coeff_pos hA1 ht)
  have a1 : 0 ≤ P.ρ₁ * ‖dtL2 φ t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₁) (sq_nonneg _)
  have a2 : 0 ≤ P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₂) (sq_nonneg _)
  have a3 : 0 ≤ P.ρ₁ * ‖dtL2 w t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₁) (sq_nonneg _)
  have a4 : 0 ≤ (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 :=
    mul_nonneg hkc (sq_nonneg _)
  have a5 : 0 ≤ P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 :=
    mul_nonneg (le_of_lt P.hk₃) (sq_nonneg _)
  have a6 : 0 ≤ P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 :=
    mul_nonneg (le_of_lt P.hk₁) (sq_nonneg _)
  have a7 := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (ψ s)) ht
  linarith

/-- Non-negativity `E_*(t) ≥ 0` of the second-order energy for `t ≥ 0` under `(A1)`. -/
theorem energyStar_nonneg {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (φ ψ w : ℝ → SpaceH2 P.L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ energyStar P g φ ψ w t := by
  rw [energyStar_def]
  exact energy_nonneg hA1 (dtH1 φ) (dtH1 ψ) (dtH1 w) ht

/-- Energy dissipation rate `-(1 / 2) g(t) ‖ψ_x(t)‖² + (1 / 2) (g' ∘ ψ_x)(t)` (`\label{e2s2}`). -/
noncomputable def energyDeriv (P : BresseParams) (g : ℝ → ℝ)
    (ψ : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
    (1 / 2 : ℝ) * memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t

lemma energyDeriv_def (P : BresseParams) (g : ℝ → ℝ)
    (ψ : ℝ → SpaceH1 P.L) (t : ℝ) :
    energyDeriv P g ψ t =
      -(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (1 / 2 : ℝ) * memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t := by rfl

/-- Non-positivity `energyDeriv P g ψ t ≤ 0` for `t ≥ 0` under `(A1)` (`\label{e2s2}`). -/
theorem energyDeriv_nonpos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (ψ : ℝ → SpaceH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    energyDeriv P g ψ t ≤ 0 := by
  rw [energyDeriv_def, memoryConv_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * g t * ‖h1DerivL P.L (ψ t)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (hA1.nonneg t ht)) (sq_nonneg _)
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, (-kernelDeriv g (t - s)) * ‖h1DerivL P.L (ψ t) -
      h1DerivL P.L (ψ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (neg_nonneg.mpr (hA1.kernelDeriv_nonpos (sub_nonneg.mpr hs.2))) (sq_nonneg _)
  have h3 : (∫ s in (0 : ℝ)..t, (-kernelDeriv g (t - s)) * ‖h1DerivL P.L (ψ t) -
      h1DerivL P.L (ψ s)‖ ^ 2) =
      -(∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖h1DerivL P.L (ψ t) -
        h1DerivL P.L (ψ s)‖ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

end Papers.arxiv_2102_12590
end
