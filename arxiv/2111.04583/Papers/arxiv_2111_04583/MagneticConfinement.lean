module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.ExternalPotential
public import PaperLib.Analysis.ODE.NonautonomousFlow

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Magnetic Confinement and Unique Global Characteristic Trajectories

This module formalizes Section 3.1–3.2 of Jang, Strain, and Wong (`arXiv:2111.04583`), proving
constancy of axisymmetric Vlasov solutions along characteristics, properties of the self-consistent
magnetic potential $\psi(t, r)$, characteristic speed and momentum bounds, canonical angular
momentum conservation, and plasma confinement for both prototype infinite potentials and smooth
truncated time-dependent potentials under standard Lean axioms (global trajectory existence and
uniqueness continue in `MomentumSupportBounds.lean`).

## Main declarations

- `Papers.«arxiv-2111.04583».IsCharacteristicOn`,
  `Papers.«arxiv-2111.04583».vlasov_const_along_characteristic`:
  characteristic ODE curve predicate and constancy of Vlasov solutions along characteristics.
- `Papers.«arxiv-2111.04583».selfMagPotential`,
  `Papers.«arxiv-2111.04583».derivWithin_mul_selfMagPotential`,
  `Papers.«arxiv-2111.04583».mul_derivWithin_selfMagPotential_time`,
  `Papers.«arxiv-2111.04583».abs_mul_selfMagPotential_le`:
  self-consistent magnetic potential $\psi(t, r)$, radial recovery of $B$, Maxwell time-derivative
  identity, and exponential $L^\infty$ bound.
- `Papers.«arxiv-2111.04583».hasDerivWithinAt_norm_momentum_sq`,
  `Papers.«arxiv-2111.04583».characteristic_momentum_bound`,
  `Papers.«arxiv-2111.04583».characteristic_momentum_bound_four`:
  cancellation of magnetic/centrifugal/Coriolis work and a priori momentum growth bounds.
- `Papers.«arxiv-2111.04583».canonical_angular_momentum_identity`,
  `Papers.«arxiv-2111.04583».magnetic_confinement_prototype`,
  `Papers.«arxiv-2111.04583».magnetic_confinement_csc`,
  `Papers.«arxiv-2111.04583».magnetic_confinement_truncated`:
  canonical angular momentum integral law and magnetic confinement away from $\partial\Omega$.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\label{characteristics}`, `\label{magpotentialeq}`, `\label{potential assumption at mid}`,
  `\label{Vbound}`, `\label{magconfi}`, `\label{magconfi2}`:
  Section 3 characteristic ODEs, velocity bounds, and confinement estimates.

## Formalization notes

- In `\eqref{magconfi2}` (`mainNoColors.tex:1074, 1160`), inverting $\csc \le C_s$ ($C_s \ge 1$)
  yields boundary margin $\frac{r_2 - r_1}{\pi} \arcsin(C_s^{-1})$ rather than $\arcsin(C_s)$
  (`magnetic_confinement_csc`).
- In `\eqref{boundsEB}` (`mainNoColors.tex:1066`), the radial electric field bound $E_{r,\max}$
  from Proposition 2.1 scales linearly in $|\lambda|$ while $\tilde{C}$ scales quadratically in
  $|\lambda|$ when $E_\theta^0 = B^0 = E_\theta^b = 0$, so the combined amplitude
  $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ (`totalFieldAmp`) is used.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Characteristic ODE curves and constancy of Vlasov solutions -/

private lemma hasDerivWithinAt_integral_Icc {a b c x : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hc : c ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ y in c..s, g y) (g x) (Icc a b) x := by
  let gExt : ℝ → ℝ := fun y ↦ g (projIcc a b hab y)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun y ↦ (projIcc a b hab y).2
  have hprim : HasDerivAt (fun s ↦ ∫ y in c..s, gExt y) (g x) x := by
    simpa only [gExt, projIcc_of_mem hab hx] using (hgExt.integral_hasStrictDerivAt c x).hasDerivAt
  have hEq : ∀ s ∈ Icc a b, (∫ y in c..s, g y) = ∫ y in c..s, gExt y := fun s hs ↦
    intervalIntegral.integral_congr fun y hy ↦ by
      simp only [gExt, projIcc_of_mem hab (uIcc_subset_Icc hc hs hy)]
  exact hprim.hasDerivWithinAt.congr hEq (hEq x hx)

private lemma eq_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {g : ℝ → E} (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) s)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : g y = g x := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ ↦ by simp) (convex_Icc a b) hx hy
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {a b u v : ℝ} {g g' : ℝ → ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hg : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hg' : ContinuousOn g' (Icc a b)) :
    (∫ y in u..v, g' y) = g v - g u := by
  have hab : a ≤ b := hu.1.trans hu.2
  have hconst : ∀ s ∈ Icc a b, HasDerivWithinAt (fun y ↦ g y - ∫ z in u..y, g' z) 0 (Icc a b) s :=
    fun s hs ↦ by
      have hsub := (hg s hs).sub (hasDerivWithinAt_integral_Icc hab hu hg' hs)
      rw [sub_self] at hsub
      exact hsub
  have heq := eq_of_hasDerivWithinAt_zero hconst hu hv
  simp only [intervalIntegral.integral_same, sub_zero] at heq
  linarith

private lemma hasDerivWithinAt_vec2_coord {a b τ : ℝ} {P : ℝ → Vec2} {v : Vec2} (i : Fin 2)
    (hd : HasDerivWithinAt P v (Icc a b) τ) :
    HasDerivWithinAt (fun u ↦ P u i) (v i) (Icc a b) τ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : Vec2 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivWithinAt τ hd

private lemma contDiffOn_one_partials_Icc {T r₁ r₂ : ℝ} (hT : 0 < T) (hr : r₁ < r₂)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ g τ q.2) (Icc 0 T) q.1)
        (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt (fun τ ↦ g τ r)
          (derivWithin (fun τ ↦ g τ r) (Icc 0 T) t) (Icc 0 T) t) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun y ↦ g q.1 y) (Icc r₁ r₂) q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt (fun y ↦ g t y)
          (derivWithin (fun y ↦ g t y) (Icc r₁ r₂) r) (Icc r₁ r₂) r) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc r₁ r₂
  have hUS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hr)
  have hcontL : ContinuousOn (fderivWithin ℝ (uncurry g) S) S :=
    hg.continuousOn_fderivWithin hUS le_rfl
  have hdiff : ∀ q ∈ S, HasFDerivWithinAt (uncurry g) (fderivWithin ℝ (uncurry g) S q) S q :=
    fun q hq ↦ (hg.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hdt : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ g τ r) (fderivWithin ℝ (uncurry g) S (t, r) (1, 0)) (Icc 0 T) t :=
    fun t ht r hr_mem ↦ by
      have hin : HasDerivWithinAt (fun τ : ℝ ↦ (τ, r)) (1, 0) (Icc 0 T) t :=
        (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) r)
      have hmaps : MapsTo (fun τ : ℝ ↦ (τ, r)) (Icc 0 T) S := fun τ hτ ↦ ⟨hτ, hr_mem⟩
      exact (hdiff (t, r) ⟨ht, hr_mem⟩).comp_hasDerivWithinAt t hin hmaps
  have hdr : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun y ↦ g t y) (fderivWithin ℝ (uncurry g) S (t, r) (0, 1)) (Icc r₁ r₂) r :=
    fun t ht r hr_mem ↦ by
      have hin : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) (Icc r₁ r₂) r :=
        (hasDerivWithinAt_const r (Icc r₁ r₂) t).prodMk (hasDerivWithinAt_id r (Icc r₁ r₂))
      have hmaps : MapsTo (fun y : ℝ ↦ (t, y)) (Icc r₁ r₂) S := fun y hy ↦ ⟨ht, hy⟩
      exact (hdiff (t, r) ⟨ht, hr_mem⟩).comp_hasDerivWithinAt r hin hmaps
  have heqt : ∀ q ∈ S,
      derivWithin (fun τ ↦ g τ q.2) (Icc 0 T) q.1 = fderivWithin ℝ (uncurry g) S q (1, 0) :=
    fun q hq ↦ (hdt q.1 hq.1 q.2 hq.2).derivWithin (uniqueDiffOn_Icc hT q.1 hq.1)
  have heqr : ∀ q ∈ S,
      derivWithin (fun y ↦ g q.1 y) (Icc r₁ r₂) q.2 = fderivWithin ℝ (uncurry g) S q (0, 1) :=
    fun q hq ↦ (hdr q.1 hq.1 q.2 hq.2).derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hcontL
      |>.congr heqt,
    fun t ht r hr_mem ↦ heqt (t, r) ⟨ht, hr_mem⟩ ▸ hdt t ht r hr_mem,
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hcontL
      |>.congr heqr,
    fun t ht r hr_mem ↦ heqr (t, r) ⟨ht, hr_mem⟩ ▸ hdr t ht r hr_mem⟩

/-- Classical characteristic curve `(R, P)` on `[a, b]` solving the cylindrical relativistic
characteristic ODEs `R'(s) = relVelR (P s)` and
`P'(s) = (radialForce ..., angularForce ...)` inside `[r₁, r₂] × ℝ²` under fields
`(Er, Eθ, Bbar)`. -/
def IsCharacteristicOn (r₁ r₂ a b : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) (P : ℝ → Vec2) : Prop :=
  ∀ s ∈ Icc a b,
    R s ∈ Icc r₁ r₂ ∧
    HasDerivWithinAt R (relVelR (P s)) (Icc a b) s ∧
    HasDerivWithinAt P
      (vec2 (radialForce (Er s (R s)) (Bbar s (R s)) (R s) (P s))
        (angularForce (Eθ s (R s)) (Bbar s (R s)) (R s) (P s)))
      (Icc a b) s

theorem isCharacteristicOn_def (r₁ r₂ a b : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) (P : ℝ → Vec2) :
    IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P =
      (∀ s ∈ Icc a b,
        R s ∈ Icc r₁ r₂ ∧
        HasDerivWithinAt R (relVelR (P s)) (Icc a b) s ∧
        HasDerivWithinAt P
          (vec2 (radialForce (Er s (R s)) (Bbar s (R s)) (R s) (P s))
            (angularForce (Eθ s (R s)) (Bbar s (R s)) (R s) (P s)))
          (Icc a b) s) := rfl

@[simp, grind =]
theorem isCharacteristicOn_iff {r₁ r₂ a b : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2} :
    IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P ↔
      ∀ s ∈ Icc a b,
        R s ∈ Icc r₁ r₂ ∧
        HasDerivWithinAt R (relVelR (P s)) (Icc a b) s ∧
        HasDerivWithinAt P
          (vec2 (radialForce (Er s (R s)) (Bbar s (R s)) (R s) (P s))
            (angularForce (Eθ s (R s)) (Bbar s (R s)) (R s) (P s)))
          (Icc a b) s := Iff.rfl

theorem IsCharacteristicOn.mono {r₁ r₂ a b c d : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2} (h : IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P)
    (hsub : Icc c d ⊆ Icc a b) :
    IsCharacteristicOn r₁ r₂ c d Er Eθ Bbar R P :=
  fun s hs ↦ ⟨(h s (hsub hs)).1, (h s (hsub hs)).2.1.mono hsub, (h s (hsub hs)).2.2.mono hsub⟩

theorem IsCharacteristicOn.continuousOn_R {r₁ r₂ a b : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2} (h : IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P) :
    ContinuousOn R (Icc a b) :=
  fun s hs ↦ (h s hs).2.1.continuousWithinAt

theorem IsCharacteristicOn.continuousOn_P {r₁ r₂ a b : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2} (h : IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P) :
    ContinuousOn P (Icc a b) :=
  fun s hs ↦ (h s hs).2.2.continuousWithinAt

/-- Every classical $C^1$ solution of the axisymmetric relativistic Vlasov equation is constant
along any characteristic curve on `[a, b] ⊆ [0, T]`. -/
theorem vlasov_const_along_characteristic {r₁ r₂ T a b : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr : r₁ < r₂) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hchar : IsCharacteristicOn r₁ r₂ a b Er Eθ (fun t r ↦ B t r + Bext t r) R P) :
    ∀ s ∈ Icc a b, f s (R s) (P s) = f a (R a) (P a) := by
  intro s hs
  rcases eq_or_lt_of_le hab with rfl | _
  · rw [le_antisymm hs.2 hs.1]
  have ha0 : a ∈ Icc 0 T := hsub (left_mem_Icc.mpr hab)
  have hb0 : b ∈ Icc 0 T := hsub (right_mem_Icc.mpr hab)
  have hT : 0 < T := by linarith [ha0.1, hb0.2]
  rw [isVlasovSolutionOn_def] at hvlasov
  obtain ⟨hf_c1, hpde⟩ := hvlasov
  let S : Set (ℝ × ℝ × Vec2) := Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ
  let F : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f z.1 z.2.1 z.2.2
  refine eq_of_hasDerivWithinAt_zero (g := fun τ ↦ f τ (R τ) (P τ))
    (fun τ hτ ↦ ?_) (left_mem_Icc.mpr hab) hs
  have hτ0 : τ ∈ Icc 0 T := hsub hτ
  obtain ⟨hRτ, hdR, hdP⟩ := hchar τ hτ
  have hzS : (τ, R τ, P τ) ∈ S := ⟨hτ0, hRτ, mem_univ _⟩
  let L := fderivWithin ℝ F S (τ, R τ, P τ)
  have hFL : HasFDerivWithinAt F L S (τ, R τ, P τ) :=
    (hf_c1.differentiableOn (by simp) _ hzS).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun u : ℝ ↦ (u, R u, P u))
      (1, relVelR (P τ),
        vec2 (radialForce (Er τ (R τ)) (B τ (R τ) + Bext τ (R τ)) (R τ) (P τ))
          (angularForce (Eθ τ (R τ)) (B τ (R τ) + Bext τ (R τ)) (R τ) (P τ))) (Icc a b) τ :=
    (hasDerivWithinAt_id τ (Icc a b)).prodMk (hdR.prodMk hdP)
  have hmaps_c : MapsTo (fun u : ℝ ↦ (u, R u, P u)) (Icc a b) S :=
    fun u hu ↦ ⟨hsub hu, (hchar u hu).1, mem_univ _⟩
  have hcomp := hFL.comp_hasDerivWithinAt τ hcurve hmaps_c
  have hLt : derivWithin (fun u ↦ f u (R τ) (P τ)) (Icc 0 T) τ = L (1, 0, 0) := by
    have hin : HasDerivWithinAt (fun u : ℝ ↦ (u, R τ, P τ)) (1, 0, 0) (Icc 0 T) τ :=
      (hasDerivWithinAt_id τ (Icc 0 T)).prodMk (hasDerivWithinAt_const τ (Icc 0 T) (R τ, P τ))
    have hmaps : MapsTo (fun u : ℝ ↦ (u, R τ, P τ)) (Icc 0 T) S :=
      fun u hu ↦ ⟨hu, hRτ, mem_univ _⟩
    exact (hFL.comp_hasDerivWithinAt τ hin hmaps).derivWithin (uniqueDiffOn_Icc hT τ hτ0)
  have hLr : derivWithin (fun y ↦ f τ y (P τ)) (Icc r₁ r₂) (R τ) = L (0, 1, 0) := by
    have hin : HasDerivWithinAt (fun y : ℝ ↦ (τ, y, P τ)) (0, 1, 0) (Icc r₁ r₂) (R τ) :=
      (hasDerivWithinAt_const (R τ) (Icc r₁ r₂) τ).prodMk
        ((hasDerivWithinAt_id (R τ) (Icc r₁ r₂)).prodMk
          (hasDerivWithinAt_const (R τ) (Icc r₁ r₂) (P τ)))
    have hmaps : MapsTo (fun y : ℝ ↦ (τ, y, P τ)) (Icc r₁ r₂) S :=
      fun y hy ↦ ⟨hτ0, hy, mem_univ _⟩
    exact (hFL.comp_hasDerivWithinAt (R τ) hin hmaps).derivWithin (uniqueDiffOn_Icc hr (R τ) hRτ)
  have hLp : ∀ v : Vec2, fderiv ℝ (fun q : Vec2 ↦ f τ (R τ) q) (P τ) v = L (0, 0, v) := by
    let ι : Vec2 →L[ℝ] ℝ × ℝ × Vec2 :=
      (0 : Vec2 →L[ℝ] ℝ).prod ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2))
    have hin : HasFDerivAt (fun q : Vec2 ↦ (τ, R τ, q)) ι (P τ) :=
      (hasFDerivAt_const τ (P τ)).prodMk ((hasFDerivAt_const (R τ) (P τ)).prodMk (hasFDerivAt_id _))
    have hmaps : MapsTo (fun q : Vec2 ↦ (τ, R τ, q)) univ S := fun _ _ ↦ ⟨hτ0, hRτ, mem_univ _⟩
    have hq : HasFDerivAt (fun q : Vec2 ↦ f τ (R τ) q) (L.comp ι) (P τ) := by
      rw [← hasFDerivWithinAt_univ]
      exact hFL.comp (P τ) hin.hasFDerivWithinAt hmaps
    intro v
    simpa [ι] using DFunLike.congr_fun hq.fderiv v
  let Fr := radialForce (Er τ (R τ)) (B τ (R τ) + Bext τ (R τ)) (R τ) (P τ)
  let Fθ := angularForce (Eθ τ (R τ)) (B τ (R τ) + Bext τ (R τ)) (R τ) (P τ)
  have hdecomp : (1, relVelR (P τ), vec2 Fr Fθ) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : Vec2)) +
      relVelR (P τ) • ((0 : ℝ), (1 : ℝ), (0 : Vec2)) +
      Fr • ((0 : ℝ), (0 : ℝ), vec2 1 0) +
      Fθ • ((0 : ℝ), (0 : ℝ), vec2 0 1) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    ext i; fin_cases i <;> simp [vec2_ofLp_zero, vec2_ofLp_one]
  have hval : L (1, relVelR (P τ), vec2 Fr Fθ) = 0 := by
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, one_mul, ← hLt, ← hLr, ← hLp (vec2 1 0), ← hLp (vec2 0 1)]
    exact hpde τ hτ0 (R τ) hRτ (P τ)
  exact hval ▸ hcomp

/-! ### 2. Self-consistent magnetic potential and Maxwell identities -/

/-- Self-consistent magnetic potential $\psi(t, r) = \frac{1}{r} \int_{r_m}^r y B(t, y)\,dy$
normalized to vanish at the median radius $r_m = (r_1 + r_2) / 2$. -/
def selfMagPotential (r₁ r₂ : ℝ) (B : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (1 / r) * ∫ y in medianRadius r₁ r₂..r, y * B t y

theorem selfMagPotential_def (r₁ r₂ : ℝ) (B : ℝ → ℝ → ℝ) (t r : ℝ) :
    selfMagPotential r₁ r₂ B t r =
      (1 / r) * ∫ y in medianRadius r₁ r₂..r, y * B t y := rfl

@[simp, grind =]
theorem selfMagPotential_apply (r₁ r₂ : ℝ) (B : ℝ → ℝ → ℝ) (t r : ℝ) :
    selfMagPotential r₁ r₂ B t r =
      (1 / r) * ∫ y in medianRadius r₁ r₂..r, y * B t y := rfl

/-- Normalization $\psi(t, r_m) = 0$ at the median radius $r_m$. -/
theorem selfMagPotential_medianRadius (r₁ r₂ : ℝ) (B : ℝ → ℝ → ℝ) (t : ℝ) :
    selfMagPotential r₁ r₂ B t (medianRadius r₁ r₂) = 0 := by
  rw [selfMagPotential_apply, intervalIntegral.integral_same, mul_zero]

theorem mul_selfMagPotential_eq_integral {r₁ r₂ : ℝ} (B : ℝ → ℝ → ℝ) (t : ℝ)
    {r : ℝ} (hr0 : r ≠ 0) :
    r * selfMagPotential r₁ r₂ B t r = ∫ y in medianRadius r₁ r₂..r, y * B t y := by
  rw [selfMagPotential_apply, ← mul_assoc, mul_one_div_cancel hr0, one_mul]

/-- Radial recovery identity $\frac{1}{r} \partial_r (r \psi(t, r)) = B(t, r)$ on $[r_1, r_2]$. -/
theorem derivWithin_mul_selfMagPotential {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {B : ℝ → ℝ → ℝ} {t r : ℝ} (hB : ContinuousOn (fun y ↦ B t y) (Icc r₁ r₂))
    (hr_mem : r ∈ Icc r₁ r₂) :
    (1 / r) * derivWithin (fun s ↦ s * selfMagPotential r₁ r₂ B t s) (Icc r₁ r₂) r = B t r := by
  have hrm : medianRadius r₁ r₂ ∈ Icc r₁ r₂ := by
    rw [medianRadius_apply]; constructor <;> linarith
  have hprim := hasDerivWithinAt_integral_Icc hr.le hrm (continuousOn_id.mul hB) hr_mem
  have hcongr : HasDerivWithinAt (fun s ↦ s * selfMagPotential r₁ r₂ B t s)
      (r * B t r) (Icc r₁ r₂) r :=
    hprim.congr (fun s hs ↦ mul_selfMagPotential_eq_integral B t (hr₁.trans_le hs.1).ne')
      (mul_selfMagPotential_eq_integral B t (hr₁.trans_le hr_mem.1).ne')
  rw [hcongr.derivWithin (uniqueDiffOn_Icc hr r hr_mem)]
  have hr0 : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  field_simp [hr0]

private lemma hasDerivWithinAt_selfMagPotential_along {r₁ r₂ T a b : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {τ R' : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hsub : Icc a b ⊆ Icc 0 T)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hR_mem : ∀ u ∈ Icc a b, R u ∈ Icc r₁ r₂) (hτ : τ ∈ Icc a b)
    (hdR : HasDerivWithinAt R R' (Icc a b) τ) :
    HasDerivWithinAt (fun u ↦ R u * selfMagPotential r₁ r₂ B u (R u))
      (R τ * B τ (R τ) * R' +
        (medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) - R τ * Eθ τ (R τ))) (Icc a b) τ := by
  rw [isMaxwellSolutionOn_def] at hmax
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, hFaraday⟩ := hmax
  obtain ⟨hBt_cont, hBt_hd, _, _⟩ := contDiffOn_one_partials_Icc hT hr hB_c1
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2 * Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_snd.mul hEθ_c1
  obtain ⟨_, _, hrEθ_r_cont, hrEθ_r_hd⟩ :=
    contDiffOn_one_partials_Icc (g := fun t r ↦ r * Eθ t r) hT hr hrEθ_c1
  have hrm : medianRadius r₁ r₂ ∈ Icc r₁ r₂ := by
    rw [medianRadius_apply]; constructor <;> linarith
  let F : ℝ → ℝ → ℝ := fun y u ↦ y * B u y
  let Ft : ℝ → ℝ → ℝ := fun y u ↦ y * derivWithin (fun v ↦ B v y) (Icc 0 T) u
  have hswap_maps : MapsTo Prod.swap (Icc r₁ r₂ ×ˢ Icc 0 T) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hF_ab : ContinuousOn (uncurry F) (Icc r₁ r₂ ×ˢ Icc a b) :=
    (continuousOn_fst.mul (hB_c1.continuousOn.comp continuous_swap.continuousOn hswap_maps)).mono
      (prod_mono_right hsub)
  have hFt_ab : ContinuousOn (uncurry Ft) (Icc r₁ r₂ ×ˢ Icc a b) :=
    (continuousOn_fst.mul (hBt_cont.comp continuous_swap.continuousOn hswap_maps)).mono
      (prod_mono_right hsub)
  have hleib_ab := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_ab hFt_ab
    (fun y hy u hu ↦ ((hBt_hd u (hsub hu) y hy).const_mul y).mono hsub)
    hrm hτ (eventually_nhdsWithin_of_forall hR_mem) hdR
  have hint_eq : (∫ y in medianRadius r₁ r₂..(R τ), Ft y τ) =
      medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) - R τ * Eθ τ (R τ) := by
    have hτ0 : τ ∈ Icc 0 T := hsub hτ
    have hcongr : (∫ y in medianRadius r₁ r₂..(R τ), Ft y τ) =
        ∫ y in medianRadius r₁ r₂..(R τ), -(derivWithin (fun s ↦ s * Eθ τ s) (Icc r₁ r₂) y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy_mem : y ∈ Icc r₁ r₂ := uIcc_subset_Icc hrm (hR_mem τ hτ) hy
      have hy0 : y ≠ 0 := (hr₁.trans_le hy_mem.1).ne'
      dsimp only [Ft]
      rw [hFaraday τ hτ0 y hy_mem]
      field_simp [hy0]
    have hslice_maps : MapsTo (fun y : ℝ ↦ (τ, y)) (Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      fun _ hy ↦ ⟨hτ0, hy⟩
    rw [hcongr, intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivWithinAt_Icc hrm (hR_mem τ hτ) (hrEθ_r_hd τ hτ0)
        (hrEθ_r_cont.comp (continuousOn_const.prodMk continuousOn_id) hslice_maps)]
    ring
  rw [hint_eq] at hleib_ab
  exact hleib_ab.congr
    (fun u hu ↦ mul_selfMagPotential_eq_integral B u (hr₁.trans_le (hR_mem u hu).1).ne')
    (mul_selfMagPotential_eq_integral B τ (hr₁.trans_le (hR_mem τ hτ).1).ne')

/-- Time-derivative identity $r \partial_t \psi(t, r) = r_m E_\theta(t, r_m) - r E_\theta(t, r)$
under Maxwell's Faraday law $\partial_t B = -\frac{1}{r}\partial_r(r E_\theta)$. -/
theorem mul_derivWithin_selfMagPotential_time {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    r * derivWithin (fun τ ↦ selfMagPotential r₁ r₂ B τ r) (Icc 0 T) t =
      medianRadius r₁ r₂ * Eθ t (medianRadius r₁ r₂) - r * Eθ t r := by
  have hd := hasDerivWithinAt_selfMagPotential_along hr₁ hr hT Subset.rfl hmax
    (fun _ _ ↦ hr_mem) ht (hasDerivWithinAt_const t (Icc 0 T) r)
  simp only [mul_zero, zero_add] at hd
  have hr0 : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  have hd_div : HasDerivWithinAt (fun τ ↦ selfMagPotential r₁ r₂ B τ r)
      ((1 / r) * (medianRadius r₁ r₂ * Eθ t (medianRadius r₁ r₂) - r * Eθ t r)) (Icc 0 T) t := by
    simpa [← mul_assoc, mul_inv_cancel₀ hr0] using hd.const_mul (1 / r)
  rw [hd_div.derivWithin (uniqueDiffOn_Icc hT t ht), ← mul_assoc, mul_one_div_cancel hr0, one_mul]

/-- Uniform bound $|r \psi(t, r)| \le \tilde{C} e^{C t} \frac{(r_2 + r_m)(r_2 - r_1)}{4}$ for all
$r \in [r_1, r_2]$ when $|B(t, y)| \le \tilde{C} e^{C t}$ on $[r_1, r_2]$. -/
theorem abs_mul_selfMagPotential_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {B : ℝ → ℝ → ℝ} {C Ctilde t r : ℝ}
    (hB_bound : ∀ y ∈ Icc r₁ r₂, |B t y| ≤ Ctilde * Real.exp (C * t))
    (hr_mem : r ∈ Icc r₁ r₂) :
    |r * selfMagPotential r₁ r₂ B t r| ≤
      Ctilde * Real.exp (C * t) * ((r₂ + medianRadius r₁ r₂) * (r₂ - r₁) / 4) := by
  let M : ℝ := Ctilde * Real.exp (C * t)
  have hrm : medianRadius r₁ r₂ ∈ Icc r₁ r₂ := by
    rw [medianRadius_apply]; constructor <;> linarith
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hB_bound (medianRadius r₁ r₂) hrm)
  rw [mul_selfMagPotential_eq_integral B t (hr₁.trans_le hr_mem.1).ne', ← Real.norm_eq_abs]
  have hstep : ‖∫ y in medianRadius r₁ r₂..r, y * B t y‖ ≤
      M * |r ^ 2 - medianRadius r₁ r₂ ^ 2| / 2 := by
    have hlin_hd : ∀ y : ℝ, HasDerivAt (fun z ↦ M * z ^ 2 / 2) (M * y) y := fun y ↦ by
      convert (((hasDerivAt_pow 2 y).const_mul M).div_const 2) using 1; ring
    have hint_My : ∀ u v : ℝ, IntervalIntegrable (fun y ↦ M * y) volume u v :=
      fun u v ↦ Continuous.intervalIntegrable (by fun_prop) u v
    have hmon : ∀ {u v : ℝ}, u ∈ Icc r₁ r₂ → v ∈ Icc r₁ r₂ → u ≤ v →
        ‖∫ y in u..v, y * B t y‖ ≤ M * (v ^ 2 - u ^ 2) / 2 := fun {u v} hu hv huv ↦ by
      have hb : ‖∫ y in u..v, y * B t y‖ ≤ ∫ y in u..v, M * y :=
        intervalIntegral.norm_integral_le_of_norm_le huv
          (Filter.Eventually.of_forall fun y hy ↦ by
            have hy_mem : y ∈ Icc r₁ r₂ := ⟨hu.1.trans hy.1.le, hy.2.trans hv.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr₁.le.trans hy_mem.1)]
            exact (mul_le_mul_of_nonneg_left (hB_bound y hy_mem)
              (hr₁.le.trans hy_mem.1)).trans_eq (mul_comm y M))
          (hint_My u v)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hlin_hd y) (hint_My u v)] at hb
      linarith
    rcases le_total (medianRadius r₁ r₂) r with hle | hge
    · have hsq : 0 ≤ r ^ 2 - medianRadius r₁ r₂ ^ 2 :=
        sub_nonneg.mpr (sq_le_sq' (by linarith [hrm.1, hr_mem.1]) hle)
      rw [abs_of_nonneg hsq]; exact hmon hrm hr_mem hle
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hsq : r ^ 2 - medianRadius r₁ r₂ ^ 2 ≤ 0 :=
        sub_nonpos.mpr (sq_le_sq' (by linarith [hrm.1, hr_mem.1]) hge)
      rw [abs_of_nonpos hsq]; linarith [hmon hr_mem hrm hge]
  have hdiff_sq : |r ^ 2 - medianRadius r₁ r₂ ^ 2| ≤
      (r₂ + medianRadius r₁ r₂) * ((r₂ - r₁) / 2) := by
    have hfac : r ^ 2 - medianRadius r₁ r₂ ^ 2 =
        (r + medianRadius r₁ r₂) * (r - medianRadius r₁ r₂) := by ring
    have habs_sub : |r - medianRadius r₁ r₂| ≤ (r₂ - r₁) / 2 := by
      rw [medianRadius_apply, abs_le]
      exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
    rw [hfac, abs_mul, abs_of_nonneg (by linarith [hr_mem.1, hrm.1])]
    exact mul_le_mul (by linarith [hr_mem.2]) habs_sub (abs_nonneg _) (by linarith [hrm.1])
  calc ‖∫ y in medianRadius r₁ r₂..r, y * B t y‖
      ≤ M * |r ^ 2 - medianRadius r₁ r₂ ^ 2| / 2 := hstep
    _ ≤ M * ((r₂ + medianRadius r₁ r₂) * ((r₂ - r₁) / 2)) / 2 := by gcongr
    _ = M * ((r₂ + medianRadius r₁ r₂) * (r₂ - r₁) / 4) := by ring

/-! ### 3. Characteristic speed and momentum growth bounds -/

/-- Exact cancellation of magnetic, centrifugal, and Coriolis work along any characteristic curve:
$\frac{d}{d\tau} \|P(\tau)\|^2 = 2 (P_r(\tau) E_r(\tau, R(\tau)) +
P_\theta(\tau) E_\theta(\tau, R(\tau)))$. -/
theorem hasDerivWithinAt_norm_momentum_sq {r₁ r₂ a b : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hchar : IsCharacteristicOn r₁ r₂ a b Er Eθ Bbar R P)
    {τ : ℝ} (hτ : τ ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ‖P u‖ ^ 2)
      (2 * (P τ 0 * Er τ (R τ) + P τ 1 * Eθ τ (R τ))) (Icc a b) τ := by
  have hdP := (hchar τ hτ).2.2
  have hd0 := hasDerivWithinAt_vec2_coord 0 hdP
  have hd1 := hasDerivWithinAt_vec2_coord 1 hdP
  rw [vec2_ofLp_zero] at hd0
  rw [vec2_ofLp_one] at hd1
  have hsq : HasDerivWithinAt (fun u ↦ (P u 0) ^ 2 + (P u 1) ^ 2)
      (2 * P τ 0 * radialForce (Er τ (R τ)) (Bbar τ (R τ)) (R τ) (P τ) +
        2 * P τ 1 * angularForce (Eθ τ (R τ)) (Bbar τ (R τ)) (R τ) (P τ)) (Icc a b) τ := by
    convert (hd0.pow 2).add (hd1.pow 2) using 1; ring
  have hcancel : 2 * P τ 0 * radialForce (Er τ (R τ)) (Bbar τ (R τ)) (R τ) (P τ) +
      2 * P τ 1 * angularForce (Eθ τ (R τ)) (Bbar τ (R τ)) (R τ) (P τ) =
      2 * (P τ 0 * Er τ (R τ) + P τ 1 * Eθ τ (R τ)) := by
    rw [radialForce_apply, angularForce_apply, relVelR_apply, relVelTheta_apply]
    ring
  rw [hcancel] at hsq
  exact hsq.congr (fun u _ ↦ norm_sq_eq_coords (P u)) (norm_sq_eq_coords (P τ))

/-- Characteristic momentum bound $\|P(\tau)\| \le \frac{2 \tilde{C}}{C} (e^{C s} - 1) + \|P(0)\|$
for all $\tau \in [0, s]$ when $\|\vec{E}(\tau, R(\tau))\| \le \tilde{C} e^{C \tau}$. -/
theorem characteristic_momentum_bound {r₁ r₂ s C Ctilde : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hs : 0 ≤ s) (hC : 0 < C) (hCt : 0 ≤ Ctilde)
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ Bbar R P)
    (hE : ∀ τ ∈ Icc 0 s,
      Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) ≤ Ctilde * Real.exp (C * τ)) :
    ∀ τ ∈ Icc 0 s, ‖P τ‖ ≤ 2 * Ctilde * (Real.exp (C * s) - 1) / C + ‖P 0‖ := by
  have hcont : ContinuousOn (fun τ ↦ ‖P τ‖) (Icc 0 s) := continuous_norm.comp_continuousOn
    hchar.continuousOn_P
  obtain ⟨τm, hτm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hcont
  let Mp : ℝ := ‖P τm‖
  have hMp_nn : 0 ≤ Mp := norm_nonneg _
  let φ : ℝ → ℝ := fun τ ↦ ‖P τ‖ ^ 2 - (2 * Ctilde * Mp / C) * Real.exp (C * τ)
  have hφ_cont : ContinuousOn φ (Icc 0 τm) :=
    ((hcont.mono (Icc_subset_Icc_right hτm.2)).pow 2).sub
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn)
  have hφ_hd : ∀ τ ∈ Ioo 0 τm, HasDerivAt φ
      (2 * (P τ 0 * Er τ (R τ) + P τ 1 * Eθ τ (R τ)) -
        2 * Ctilde * Mp * Real.exp (C * τ)) τ := fun τ hτ ↦ by
    have hτ_mem : τ ∈ Icc 0 s := ⟨hτ.1.le, hτ.2.le.trans hτm.2⟩
    have hd1 := (hasDerivWithinAt_norm_momentum_sq hchar hτ_mem).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le hτm.2))
    have hd2 : HasDerivAt (fun u ↦ (2 * Ctilde * Mp / C) * Real.exp (C * u))
        (2 * Ctilde * Mp * Real.exp (C * τ)) τ := by
      have hc : HasDerivAt (fun u ↦ C * u) C τ := by simpa using (hasDerivAt_id τ).const_mul C
      convert (hc.exp.const_mul (2 * Ctilde * Mp / C)) using 1
      field_simp [hC.ne']
    exact hd1.sub hd2
  have hφ_anti : AntitoneOn φ (Icc 0 τm) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τm) hφ_cont ?_ ?_
    · rw [interior_Icc]; exact fun τ hτ ↦ (hφ_hd τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [(hφ_hd τ hτ).deriv]
      have hτ_mem : τ ∈ Icc 0 s := ⟨hτ.1.le, hτ.2.le.trans hτm.2⟩
      have hcs : P τ 0 * Er τ (R τ) + P τ 1 * Eθ τ (R τ) ≤
          ‖P τ‖ * Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) := by
        have hin := real_inner_le_norm (P τ) (vec2 (Er τ (R τ)) (Eθ τ (R τ)))
        rwa [inner_vec2_eq, vec2_ofLp_zero, vec2_ofLp_one, norm_vec2] at hin
      have hprod : ‖P τ‖ * Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) ≤
          Mp * (Ctilde * Real.exp (C * τ)) :=
        mul_le_mul (hmax hτ_mem) (hE τ hτ_mem) (Real.sqrt_nonneg _) hMp_nn
      linarith
  have hφ_le := hφ_anti (left_mem_Icc.mpr hτm.1) (right_mem_Icc.mpr hτm.1) hτm.1
  dsimp only [φ] at hφ_le
  rw [mul_zero, Real.exp_zero, mul_one] at hφ_le
  let Bval : ℝ := 2 * Ctilde * (Real.exp (C * s) - 1) / C
  have hexp_ge : 1 ≤ Real.exp (C * s) := Real.one_le_exp (mul_nonneg hC.le hs)
  have hB_nn : 0 ≤ Bval := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hexp_ge)) hC.le
  have hexp_τm : Real.exp (C * τm) ≤ Real.exp (C * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτm.2 hC.le)
  have hquad : Mp ^ 2 ≤ ‖P 0‖ ^ 2 + Mp * Bval := by
    have h1 : (2 * Ctilde * Mp / C) * (Real.exp (C * τm) - 1) ≤ Mp * Bval := by
      dsimp only [Bval]
      have heq : (2 * Ctilde * Mp / C) * (Real.exp (C * τm) - 1) =
          Mp * (2 * Ctilde * (Real.exp (C * τm) - 1) / C) := by ring
      rw [heq]; gcongr
    linarith
  have hsq_le : (Mp - Bval / 2) ^ 2 ≤ (‖P 0‖ + Bval / 2) ^ 2 := by
    have hp0 : 0 ≤ ‖P 0‖ * Bval := mul_nonneg (norm_nonneg _) hB_nn
    nlinarith
  have habs : Mp - Bval / 2 ≤ ‖P 0‖ + Bval / 2 :=
    (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  intro τ hτ
  have hle : ‖P τ‖ ≤ Mp := hmax hτ
  linarith

/-- Simplified characteristic momentum bound $\|P(\tau)\| \le \|P(0)\| + \frac{4 \tilde{C}}{C}
e^{C s}$ on $[0, s]$. -/
theorem characteristic_momentum_bound_four {r₁ r₂ s C Ctilde : ℝ} {Er Eθ Bbar : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hs : 0 ≤ s) (hC : 0 < C) (hCt : 0 ≤ Ctilde)
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ Bbar R P)
    (hE : ∀ τ ∈ Icc 0 s,
      Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) ≤ Ctilde * Real.exp (C * τ)) :
    ∀ τ ∈ Icc 0 s, ‖P τ‖ ≤ ‖P 0‖ + 4 * Ctilde * Real.exp (C * s) / C := by
  intro τ hτ
  have h1 := characteristic_momentum_bound hs hC hCt hchar hE τ hτ
  have hexp : 0 < Real.exp (C * s) := Real.exp_pos _
  have hdiff : 2 * Ctilde * (Real.exp (C * s) - 1) / C ≤ 4 * Ctilde * Real.exp (C * s) / C := by
    refine div_le_div_of_nonneg_right ?_ hC.le
    nlinarith
  linarith

/-! ### 4. Canonical angular momentum identity and magnetic confinement -/

/-- Canonical angular momentum integral identity along any characteristic remaining in
$(r_1 + \delta, r_2 - \delta)$ on $[0, s]$. -/
theorem canonical_angular_momentum_identity {r₁ r₂ T δ s : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B ψext : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr₁ : 0 < r₁) (hδ : 0 ≤ δ) (hδ_lt : δ < (r₂ - r₁) / 2)
    (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hψ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ψext q.1 q.2)
      (Icc 0 T ×ˢ Ioo (r₁ + δ) (r₂ - δ)))
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ
      (fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r) R P)
    (hR_in : ∀ τ ∈ Icc 0 s, R τ ∈ Ioo (r₁ + δ) (r₂ - δ)) :
    R s * P s 1 + R s * (selfMagPotential r₁ r₂ B s (R s) + ψext s (R s)) =
      R 0 * P 0 1 + R 0 * (selfMagPotential r₁ r₂ B 0 (R 0) + ψext 0 (R 0)) +
        ∫ τ in (0 : ℝ)..s,
          (medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) +
            R τ * derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ) := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  have hr : r₁ < r₂ := by linarith
  have hT : 0 < T := hs_pos.trans_le hsT
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hsT
  let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ioo (r₁ + δ) (r₂ - δ)
  have hUU : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc hT).prod isOpen_Ioo.uniqueDiffOn
  let H : ℝ × ℝ → ℝ := fun q ↦ q.2 * ψext q.1 q.2
  have hH_c1 : ContDiffOn ℝ 1 H U := contDiffOn_snd.mul hψ_c1
  have hψL_cont : ContinuousOn (fderivWithin ℝ (uncurry ψext) U) U :=
    hψ_c1.continuousOn_fderivWithin hUU le_rfl
  let g : ℝ → ℝ := fun τ ↦ R τ * P τ 1 + R τ * selfMagPotential r₁ r₂ B τ (R τ) + H (τ, R τ)
  let g' : ℝ → ℝ := fun τ ↦
    medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) +
      R τ * derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ
  have hψt_eq : ∀ τ ∈ Icc 0 s,
      derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ =
        fderivWithin ℝ (uncurry ψext) U (τ, R τ) (1, 0) := fun τ hτ ↦ by
    have hq : (τ, R τ) ∈ U := ⟨hsub hτ, hR_in τ hτ⟩
    have hF := (hψ_c1.differentiableOn (by simp) _ hq).hasFDerivWithinAt
    have hin : HasDerivWithinAt (fun u : ℝ ↦ (u, R τ)) (1, 0) (Icc 0 T) τ :=
      (hasDerivWithinAt_id τ (Icc 0 T)).prodMk (hasDerivWithinAt_const τ (Icc 0 T) (R τ))
    have hmaps : MapsTo (fun u : ℝ ↦ (u, R τ)) (Icc 0 T) U := fun u hu ↦ ⟨hu, hR_in τ hτ⟩
    exact (hF.comp_hasDerivWithinAt τ hin hmaps).derivWithin (uniqueDiffOn_Icc hT τ (hsub hτ))
  have hg'_cont : ContinuousOn g' (Icc 0 s) := by
    rw [isMaxwellSolutionOn_def] at hmax
    have hrm : medianRadius r₁ r₂ ∈ Icc r₁ r₂ := by
      rw [medianRadius_apply]; constructor <;> linarith
    have hmaps1 : MapsTo (fun τ : ℝ ↦ (τ, medianRadius r₁ r₂)) (Icc 0 s)
        (Icc 0 T ×ˢ Icc r₁ r₂) := fun τ hτ ↦ ⟨hsub hτ, hrm⟩
    have h1 : ContinuousOn (fun τ ↦ medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂)) (Icc 0 s) :=
      continuousOn_const.mul (hmax.2.1.continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) hmaps1)
    have hmaps2 : MapsTo (fun τ : ℝ ↦ (τ, R τ)) (Icc 0 s) U :=
      fun τ hτ ↦ ⟨hsub hτ, hR_in τ hτ⟩
    have h2 : ContinuousOn (fun τ ↦ fderivWithin ℝ (uncurry ψext) U (τ, R τ) (1, 0)) (Icc 0 s) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hψL_cont.comp (continuousOn_id.prodMk hchar.continuousOn_R) hmaps2)
    exact h1.add (hchar.continuousOn_R.mul (h2.congr fun τ hτ ↦ hψt_eq τ hτ))
  have hg_hd : ∀ τ ∈ Icc 0 s, HasDerivWithinAt g (g' τ) (Icc 0 s) τ := fun τ hτ ↦ by
    obtain ⟨hR_Icc, hdR, hdP⟩ := hchar τ hτ
    have hR_pos : 0 < R τ := hr₁.trans_le hR_Icc.1
    have hdP1 := hasDerivWithinAt_vec2_coord 1 hdP
    have hd1 := hdR.mul hdP1
    have hd2 := hasDerivWithinAt_selfMagPotential_along hr₁ hr hT hsub hmax
      (fun u hu ↦ (hchar u hu).1) hτ hdR
    have hq : (τ, R τ) ∈ U := ⟨hsub hτ, hR_in τ hτ⟩
    let LH := fderivWithin ℝ H U (τ, R τ)
    have hHL : HasFDerivWithinAt H LH U (τ, R τ) :=
      (hH_c1.differentiableOn (by simp) _ hq).hasFDerivWithinAt
    have hmaps_c : MapsTo (fun u : ℝ ↦ (u, R u)) (Icc 0 s) U :=
      fun u hu ↦ ⟨hsub hu, hR_in u hu⟩
    have hd3 : HasDerivWithinAt (H ∘ fun u : ℝ ↦ (u, R u)) (LH (1, relVelR (P τ))) (Icc 0 s) τ :=
      hHL.comp_hasDerivWithinAt τ ((hasDerivWithinAt_id τ (Icc 0 s)).prodMk hdR) hmaps_c
    have hLH_t : LH (1, 0) = R τ * derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ := by
      have hin : HasDerivWithinAt (fun u : ℝ ↦ (u, R τ)) (1, 0) (Icc 0 T) τ :=
        (hasDerivWithinAt_id τ (Icc 0 T)).prodMk (hasDerivWithinAt_const τ (Icc 0 T) (R τ))
      have hmaps_t : MapsTo (fun u : ℝ ↦ (u, R τ)) (Icc 0 T) U := fun u hu ↦ ⟨hu, hR_in τ hτ⟩
      have hdH_comp : HasDerivWithinAt (H ∘ fun u : ℝ ↦ (u, R τ)) (LH (1, 0)) (Icc 0 T) τ :=
        hHL.comp_hasDerivWithinAt τ hin hmaps_t
      have hdH_t := hdH_comp.derivWithin (uniqueDiffOn_Icc hT τ (hsub hτ))
      have hFψ := (hψ_c1.differentiableOn (by simp) _ hq).hasFDerivWithinAt
      have hdψ_t : HasDerivWithinAt (uncurry ψext ∘ fun u : ℝ ↦ (u, R τ))
          (fderivWithin ℝ (uncurry ψext) U (τ, R τ) (1, 0)) (Icc 0 T) τ :=
        hFψ.comp_hasDerivWithinAt τ hin hmaps_t
      have hmul := (hdψ_t.const_mul (R τ)).derivWithin (uniqueDiffOn_Icc hT τ (hsub hτ))
      rw [hψt_eq τ hτ]; exact hdH_t.symm.trans hmul
    have hLH_r : LH (0, 1) = derivWithin (fun y ↦ y * ψext τ y) (Icc r₁ r₂) (R τ) := by
      have hin : HasDerivWithinAt (fun y : ℝ ↦ (τ, y)) (0, 1) (Ioo (r₁ + δ) (r₂ - δ)) (R τ) :=
        (hasDerivWithinAt_const (R τ) _ τ).prodMk (hasDerivWithinAt_id (R τ) _)
      have hmaps_r : MapsTo (fun y : ℝ ↦ (τ, y)) (Ioo (r₁ + δ) (r₂ - δ)) U :=
        fun y hy ↦ ⟨hsub hτ, hy⟩
      have hd_comp : HasDerivWithinAt (H ∘ fun y : ℝ ↦ (τ, y)) (LH (0, 1))
          (Ioo (r₁ + δ) (r₂ - δ)) (R τ) :=
        hHL.comp_hasDerivWithinAt (R τ) hin hmaps_r
      have hd_at : HasDerivAt (fun y ↦ y * ψext τ y) (LH (0, 1)) (R τ) :=
        hd_comp.hasDerivAt (Ioo_mem_nhds (hR_in τ hτ).1 (hR_in τ hτ).2)
      exact (hd_at.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr (R τ) hR_Icc)).symm
    have hLH_split : LH (1, relVelR (P τ)) =
        R τ * derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ +
          relVelR (P τ) * derivWithin (fun y ↦ y * ψext τ y) (Icc r₁ r₂) (R τ) := by
      have heq : ((1 : ℝ), relVelR (P τ)) =
          (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + relVelR (P τ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hLH_t, hLH_r]
    rw [hLH_split] at hd3
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    dsimp only [g']
    rw [vec2_ofLp_one, angularForce_eq_div_lorentzFactor, externalMagField_apply, relVelR_apply]
    have hγ : MeasureTheory.lorentzFactor (P τ) ≠ 0 := (MeasureTheory.lorentzFactor_pos _).ne'
    field_simp [hR_pos.ne', hγ]
    ring
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc
    (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0) hg_hd hg'_cont
  dsimp only [g, H, g'] at hint
  linarith

/-- Core potential-growth estimate $|R(s) \psi_{\mathrm{base}}(R(s))| \le
|R(0) \psi_{\mathrm{base}}(R(0))| + K e^{C s}$ along any characteristic on $[0, s]$ where
$\psi_{\mathrm{ext}} = \psi_{\mathrm{base}}$ at endpoints and $\partial_t \psi_{\mathrm{ext}} = 0$
on $[0, s)$. -/
private lemma abs_mul_basePotential_le_of_characteristic {r₁ r₂ T δ M₀ C Ctilde s : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr₁ : 0 < r₁) (hδ : 0 ≤ δ) (hδ_lt : δ < (r₂ - r₁) / 2)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hC : 0 < C) (hCt : 0 ≤ Ctilde) (hM₀ : 0 ≤ M₀)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEB : ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤ Ctilde * Real.exp (C * τ) ∧
        |B τ r| ≤ Ctilde * Real.exp (C * τ))
    (hψ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ψext q.1 q.2)
      (Icc 0 T ×ˢ Ioo (r₁ + δ) (r₂ - δ)))
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ
      (fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r) R P)
    (hR_in : ∀ τ ∈ Icc 0 s, R τ ∈ Ioo (r₁ + δ) (r₂ - δ))
    (hP0 : ‖P 0‖ ≤ M₀)
    (hψ_end0 : ψext 0 (R 0) = ψbase (R 0)) (hψ_ends : ψext s (R s) = ψbase (R s))
    (hψ_dt0 : ∀ τ ∈ Ico 0 s, derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ = 0) :
    |R s * ψbase (R s)| ≤
      |R 0 * ψbase (R 0)| + confinementConstK r₁ r₂ M₀ C Ctilde * Real.exp (C * s) := by
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hw : 0 ≤ r₂ - r₁ := (sub_pos.mpr hr).le
  have hrm_pos : 0 < medianRadius r₁ r₂ := by rw [medianRadius_apply]; linarith
  have hrm_mem : medianRadius r₁ r₂ ∈ Icc r₁ r₂ := by
    rw [medianRadius_apply]; constructor <;> linarith
  have hexp_ge : 1 ≤ Real.exp (C * s) := Real.one_le_exp (mul_nonneg hC.le hs0)
  have hcam := canonical_angular_momentum_identity hr₁ hδ hδ_lt hs0 hsT hmax hψ_c1 hchar hR_in
  rw [hψ_end0, hψ_ends] at hcam
  have hint_eq : (∫ τ in (0 : ℝ)..s,
      (medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) +
        R τ * derivWithin (fun u ↦ ψext u (R τ)) (Icc 0 T) τ)) =
      ∫ τ in (0 : ℝ)..s, medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with τ hne hτ
    rw [uIoc_of_le hs0] at hτ
    rw [hψ_dt0 τ ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hne⟩, mul_zero, add_zero]
  rw [hint_eq] at hcam
  have hR0_mem : R 0 ∈ Icc r₁ r₂ := (hchar 0 (left_mem_Icc.mpr hs0)).1
  have hRs_mem : R s ∈ Icc r₁ r₂ := (hchar s (right_mem_Icc.mpr hs0)).1
  have hself0 : |R 0 * selfMagPotential r₁ r₂ B 0 (R 0)| ≤
      Ctilde * Real.exp (C * s) * ((r₂ + medianRadius r₁ r₂) * (r₂ - r₁) / 4) := by
    refine (abs_mul_selfMagPotential_le hr₁ hr
      (fun y hy ↦ (hEB 0 (left_mem_Icc.mpr hs0) y hy).2) hR0_mem).trans ?_
    rw [mul_zero, Real.exp_zero, mul_one]
    have hfac : 0 ≤ (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) / 4 := by positivity
    have h1 : Ctilde * 1 ≤ Ctilde * Real.exp (C * s) := mul_le_mul_of_nonneg_left hexp_ge hCt
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 hfac
  have hselfs : |R s * selfMagPotential r₁ r₂ B s (R s)| ≤
      Ctilde * Real.exp (C * s) * ((r₂ + medianRadius r₁ r₂) * (r₂ - r₁) / 4) :=
    abs_mul_selfMagPotential_le hr₁ hr (fun y hy ↦ (hEB s (right_mem_Icc.mpr hs0) y hy).2) hRs_mem
  have hPs_le : ‖P s‖ ≤ 2 * Ctilde * (Real.exp (C * s) - 1) / C + ‖P 0‖ :=
    characteristic_momentum_bound hs0 hC hCt hchar
      (fun τ hτ ↦ (hEB τ hτ (R τ) (hchar τ hτ).1).1) s (right_mem_Icc.mpr hs0)
  have hmom_diff : |R 0 * P 0 1 - R s * P s 1| ≤
      ((2 * r₂ - r₁) * (2 * Ctilde / C + M₀) + r₂ * M₀) * Real.exp (C * s) := by
    have hsplit : R 0 * P 0 1 - R s * P s 1 =
        (R 0 - R s) * P s 1 + R 0 * (P 0 1 - P s 1) := by ring
    have hRdiff : |R 0 - R s| ≤ r₂ - r₁ := by
      rw [abs_le]; exact ⟨by linarith [hR0_mem.1, hRs_mem.2], by linarith [hR0_mem.2, hRs_mem.1]⟩
    have h1 : |R 0 * P 0 1 - R s * P s 1| ≤ (2 * r₂ - r₁) * ‖P s‖ + r₂ * ‖P 0‖ := by
      rw [hsplit]
      have ha : |(R 0 - R s) * P s 1| ≤ (r₂ - r₁) * ‖P s‖ := by
        rw [abs_mul]; exact mul_le_mul hRdiff (abs_coord_one_le_norm _) (abs_nonneg _) hw
      have hb : |R 0 * (P 0 1 - P s 1)| ≤ r₂ * (‖P 0‖ + ‖P s‖) := by
        rw [abs_mul, abs_of_pos (hr₁.trans_le hR0_mem.1)]
        exact mul_le_mul hR0_mem.2
          ((abs_sub _ _).trans (add_le_add (abs_coord_one_le_norm _) (abs_coord_one_le_norm _)))
          (abs_nonneg _) hr₂.le
      linarith [abs_add_le ((R 0 - R s) * P s 1) (R 0 * (P 0 1 - P s 1))]
    have hexp_pos : 0 < Real.exp (C * s) := Real.exp_pos _
    have hPs_exp : ‖P s‖ ≤ (2 * Ctilde / C + M₀) * Real.exp (C * s) := by
      have hsub1 : 2 * Ctilde * (Real.exp (C * s) - 1) / C ≤
          (2 * Ctilde / C) * Real.exp (C * s) := by
        rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hC.le; nlinarith
      have hp0_exp : ‖P 0‖ ≤ M₀ * Real.exp (C * s) := by nlinarith
      linarith
    have hp0_exp : ‖P 0‖ ≤ M₀ * Real.exp (C * s) := by nlinarith
    have h2r : 0 ≤ 2 * r₂ - r₁ := by linarith
    calc |R 0 * P 0 1 - R s * P s 1|
        ≤ (2 * r₂ - r₁) * ‖P s‖ + r₂ * ‖P 0‖ := h1
      _ ≤ (2 * r₂ - r₁) * ((2 * Ctilde / C + M₀) * Real.exp (C * s)) +
            r₂ * (M₀ * Real.exp (C * s)) :=
          add_le_add (mul_le_mul_of_nonneg_left hPs_exp h2r)
            (mul_le_mul_of_nonneg_left hp0_exp hr₂.le)
      _ = ((2 * r₂ - r₁) * (2 * Ctilde / C + M₀) + r₂ * M₀) * Real.exp (C * s) := by ring
  have hint_bound : |∫ τ in (0 : ℝ)..s, medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂)| ≤
      (Ctilde * medianRadius r₁ r₂ / C) * Real.exp (C * s) := by
    rw [← Real.norm_eq_abs]
    let gMaj : ℝ → ℝ := fun τ ↦ medianRadius r₁ r₂ * (Ctilde * Real.exp (C * τ))
    have hexp_hd : ∀ τ : ℝ, HasDerivAt
        (fun u ↦ (Ctilde * medianRadius r₁ r₂ / C) * Real.exp (C * u)) (gMaj τ) τ := fun τ ↦ by
      dsimp only [gMaj]
      have hc : HasDerivAt (fun u ↦ C * u) C τ := by simpa using (hasDerivAt_id τ).const_mul C
      convert hc.exp.const_mul (Ctilde * medianRadius r₁ r₂ / C) using 1
      field_simp [hC.ne']
    have hint_gMaj : IntervalIntegrable gMaj volume 0 s :=
      Continuous.intervalIntegrable (by dsimp only [gMaj]; fun_prop) 0 s
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂)) (g := gMaj) hs0
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        have hEθ_le : |Eθ τ (medianRadius r₁ r₂)| ≤ Ctilde * Real.exp (C * τ) := by
          have hsq : |Eθ τ (medianRadius r₁ r₂)| ≤
              Real.sqrt (Er τ (medianRadius r₁ r₂) ^ 2 + Eθ τ (medianRadius r₁ r₂) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Er τ (medianRadius r₁ r₂))])
          exact hsq.trans (hEB τ ⟨hτ.1.le, hτ.2⟩ _ hrm_mem).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrm_pos]
        exact mul_le_mul_of_nonneg_left hEθ_le hrm_pos.le)
      hint_gMaj
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hexp_hd τ) hint_gMaj,
      mul_zero, Real.exp_zero, mul_one] at hbnd
    have hnn : 0 ≤ Ctilde * medianRadius r₁ r₂ / C := by positivity
    linarith
  have hrearr : R s * ψbase (R s) =
      R 0 * ψbase (R 0) + (R 0 * P 0 1 - R s * P s 1) +
        R 0 * selfMagPotential r₁ r₂ B 0 (R 0) + -(R s * selfMagPotential r₁ r₂ B s (R s)) +
        ∫ τ in (0 : ℝ)..s, medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂) := by linarith
  have habs_sum : |R s * ψbase (R s)| ≤
      |R 0 * ψbase (R 0)| + |R 0 * P 0 1 - R s * P s 1| +
        |R 0 * selfMagPotential r₁ r₂ B 0 (R 0)| + |R s * selfMagPotential r₁ r₂ B s (R s)| +
        |∫ τ in (0 : ℝ)..s, medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂)| := by
    rw [hrearr]
    linarith [abs_add_le (R 0 * ψbase (R 0) + (R 0 * P 0 1 - R s * P s 1) +
        R 0 * selfMagPotential r₁ r₂ B 0 (R 0) + -(R s * selfMagPotential r₁ r₂ B s (R s)))
        (∫ τ in (0 : ℝ)..s, medianRadius r₁ r₂ * Eθ τ (medianRadius r₁ r₂)),
      abs_add_le (R 0 * ψbase (R 0) + (R 0 * P 0 1 - R s * P s 1) +
        R 0 * selfMagPotential r₁ r₂ B 0 (R 0)) (-(R s * selfMagPotential r₁ r₂ B s (R s))),
      abs_add_le (R 0 * ψbase (R 0) + (R 0 * P 0 1 - R s * P s 1))
        (R 0 * selfMagPotential r₁ r₂ B 0 (R 0)),
      abs_add_le (R 0 * ψbase (R 0)) (R 0 * P 0 1 - R s * P s 1),
      abs_neg (R s * selfMagPotential r₁ r₂ B s (R s))]
  rw [confinementConstK_apply]
  linarith

private lemma mem_confinementRegion_and_dist {r₁ r₂ δ δ₀ M₀ C Ctilde s r : ℝ}
    {ψbase : ℝ → ℝ} (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ_lt : δ < (r₂ - r₁) / 2)
    (hψ : IsBasePotential r₁ r₂ δ ψbase) (hr_in : r ∈ Ioo (r₁ + δ) (r₂ - δ))
    (hthresh : |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde s) (θ : ℝ) :
    r • radialUnit θ ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s ∧
      δ < setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s)
        (frontier (annulus r₁ r₂)) ∧
      setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s) (frontier (annulus r₁ r₂)) ≤
        Metric.infDist (r • radialUnit θ) (frontier (annulus r₁ r₂)) := by
  have hr_pos : 0 < r := by linarith [hr_in.1]
  have hnorm_x : ‖r • radialUnit θ‖ = r := by
    rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hmem : r • radialUnit θ ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s := by
    rw [mem_confinementRegion_iff, mem_annulus_iff, hnorm_x]
    exact ⟨⟨by linarith [hr_in.1], by linarith [hr_in.2]⟩, hr_in, hthresh⟩
  obtain ⟨η, hη_pos, hmargin⟩ := infDist_potentialSublevel_gt hr₁ hδ hδ_lt hψ
    (confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde s)
  have hsd_gt : δ < setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s)
      (frontier (annulus r₁ r₂)) := by
    rw [setDist_apply]
    have hnonempty : ((fun x ↦ Metric.infDist x (frontier (annulus r₁ r₂))) ''
        confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s).Nonempty :=
      ⟨Metric.infDist (r • radialUnit θ) (frontier (annulus r₁ r₂)),
        ⟨r • radialUnit θ, hmem, rfl⟩⟩
    have hge := le_csInf hnonempty fun _ ⟨x, hx, hy⟩ ↦ by rw [← hy]; exact hmargin x hx
    linarith
  have hsd_le : setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s)
      (frontier (annulus r₁ r₂)) ≤
      Metric.infDist (r • radialUnit θ) (frontier (annulus r₁ r₂)) := by
    rw [setDist_apply]
    exact csInf_le ⟨0, fun _ ⟨x, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg⟩
      ⟨r • radialUnit θ, hmem, rfl⟩
  exact ⟨hmem, hsd_gt, hsd_le⟩

/-- **Magnetic confinement for prototype infinite potentials**: any characteristic starting in
$[r_1 + \delta_0, r_2 - \delta_0] \times \overline{B}(0, M_0)$ under the prototype potential
$\psi_{\mathrm{base}}$ remains inside $U_{\delta_0}(s)$ at distance strictly greater than $\delta$
from $\partial\Omega$. -/
theorem magnetic_confinement_prototype {r₁ r₂ T δ δ₀ M₀ C Ctilde s : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hC : 0 < C) (hCt : 0 ≤ Ctilde) (hM₀ : 0 ≤ M₀)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEB : ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤ Ctilde * Real.exp (C * τ) ∧
        |B τ r| ≤ Ctilde * Real.exp (C * τ))
    (hψ : IsBasePotential r₁ r₂ δ ψbase)
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ
      (fun t r ↦ B t r + externalMagField r₁ r₂ (fun _ y ↦ ψbase y) t r) R P)
    (hR_in : ∀ τ ∈ Icc 0 s, R τ ∈ Ioo (r₁ + δ) (r₂ - δ))
    (hR0 : R 0 ∈ Icc (r₁ + δ₀) (r₂ - δ₀)) (hP0 : ‖P 0‖ ≤ M₀) (θ : ℝ) :
    (R s) • radialUnit θ ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s ∧
      δ < setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s)
        (frontier (annulus r₁ r₂)) ∧
      setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde s) (frontier (annulus r₁ r₂)) ≤
        Metric.infDist ((R s) • radialUnit θ) (frontier (annulus r₁ r₂)) := by
  have hδ_lt : δ < (r₂ - r₁) / 2 := hδ₀.trans hδ₀_lt
  have hψ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ψbase q.2) (Icc 0 T ×ˢ Ioo (r₁ + δ) (r₂ - δ)) :=
    (hψ.1.of_le (by norm_num)).comp contDiffOn_snd fun _ hq ↦ hq.2
  have hprod := abs_mul_basePotential_le_of_characteristic hr₁ hδ.le hδ_lt hs0 hsT hC hCt hM₀
    hmax hEB hψ_c1 hchar hR_in hP0 rfl rfl fun _ _ ↦ by simp
  have hRs_in := hR_in s (right_mem_Icc.mpr hs0)
  have hRs_pos : 0 < R s := by linarith [hRs_in.1]
  have hR0_pos : 0 < R 0 := by linarith [hR0.1]
  have hI₀_sub : Icc (r₁ + δ₀) (r₂ - δ₀) ⊆ Ioo (r₁ + δ) (r₂ - δ) :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsup0 : |ψbase (R 0)| ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
    le_supNormIcc_of_continuousOn (hψ.1.continuousOn.mono hI₀_sub) hR0
  have hR0_ψ : |R 0 * ψbase (R 0)| ≤ r₂ * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by
    rw [abs_mul, abs_of_pos hR0_pos]
    exact mul_le_mul (by linarith [hR0.2]) hsup0 (abs_nonneg _) (by linarith)
  have hRs_ψ : r₁ * |ψbase (R s)| ≤
      r₂ * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
        confinementConstK r₁ r₂ M₀ C Ctilde * Real.exp (C * s) := by
    have h1 : r₁ * |ψbase (R s)| ≤ |R s * ψbase (R s)| := by
      rw [abs_mul, abs_of_pos hRs_pos]
      exact mul_le_mul_of_nonneg_right (by linarith [hRs_in.1]) (abs_nonneg _)
    linarith
  have hthresh : |ψbase (R s)| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde s := by
    rw [confinementThreshold_apply]
    have hdiv := (le_div_iff₀' hr₁).mpr hRs_ψ
    linarith [show (r₂ * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
        confinementConstK r₁ r₂ M₀ C Ctilde * Real.exp (C * s)) / r₁ =
      (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
        (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * s) by ring]
  exact mem_confinementRegion_and_dist hr₁ hδ hδ_lt hψ hRs_in hthresh θ

/-- **Explicit cosecant magnetic confinement**: for the prototype potential
$\psi_{\mathrm{base}}(r) = \csc(\frac{\pi}{r_2 - r_1}(r - r_1)) - 1$, every characteristic starting
in $[r_1 + \delta_0, r_2 - \delta_0] \times \overline{B}(0, M_0)$ maintains boundary distance at
least $\frac{r_2 - r_1}{\pi} \arcsin(C_s^{-1}) > 0$. -/
theorem magnetic_confinement_csc {r₁ r₂ T δ₀ M₀ C Ctilde s : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr₁ : 0 < r₁) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hC : 0 < C) (hCt : 0 ≤ Ctilde) (hM₀ : 0 ≤ M₀)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEB : ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤ Ctilde * Real.exp (C * τ) ∧
        |B τ r| ≤ Ctilde * Real.exp (C * τ))
    (hchar : IsCharacteristicOn r₁ r₂ 0 s Er Eθ
      (fun t r ↦ B t r + externalMagField r₁ r₂ (fun _ y ↦ cscBasePotential r₁ r₂ y) t r) R P)
    (hR_in : ∀ τ ∈ Icc 0 s, R τ ∈ Ioo r₁ r₂)
    (hR0 : R 0 ∈ Icc (r₁ + δ₀) (r₂ - δ₀)) (hP0 : ‖P 0‖ ≤ M₀) (θ : ℝ) :
    let Cs := 1 + (r₂ / r₁) * |cscBasePotential r₁ r₂ (r₂ - δ₀)| +
      (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * s)
    1 ≤ Cs ∧
      0 < ((r₂ - r₁) / Real.pi) * Real.arcsin Cs⁻¹ ∧
      ((r₂ - r₁) / Real.pi) * Real.arcsin Cs⁻¹ ≤
        Metric.infDist ((R s) • radialUnit θ) (frontier (annulus r₁ r₂)) := by
  intro Cs
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hw : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcsc_eq : cscBasePotential r₁ r₂ = shiftedCscBasePotential r₁ r₂ 0 := by
    ext y; rw [cscBasePotential_apply, shiftedCscBasePotential_apply]; ring_nf
  have hbase0 : IsBasePotential r₁ r₂ 0 (cscBasePotential r₁ r₂) := by
    simpa [← hcsc_eq] using
      isBasePotential_shiftedCscBasePotential (r₁ := r₁) (r₂ := r₂) (δ := 0) (by linarith)
  have hψ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ cscBasePotential r₁ r₂ q.2)
      (Icc 0 T ×ˢ Ioo (r₁ + 0) (r₂ - 0)) :=
    (hbase0.1.of_le (by norm_num)).comp contDiffOn_snd fun _ hq ↦ hq.2
  have hR_in0 : ∀ τ ∈ Icc 0 s, R τ ∈ Ioo (r₁ + 0) (r₂ - 0) := by simpa using hR_in
  have hprod := abs_mul_basePotential_le_of_characteristic hr₁ le_rfl (by linarith) hs0 hsT
    hC hCt hM₀ hmax hEB hψ_c1 hchar hR_in0 hP0 rfl rfl fun _ _ ↦ by simp
  have hcsc_nn : ∀ y ∈ Ioo r₁ r₂, 0 ≤ cscBasePotential r₁ r₂ y := fun y hy ↦ by
    have hyr : 0 < y - r₁ := sub_pos.mpr hy.1
    have harg : Real.pi / (r₂ - r₁) * (y - r₁) ∈ Ioo 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      calc Real.pi / (r₂ - r₁) * (y - r₁) < Real.pi / (r₂ - r₁) * (r₂ - r₁) := by
            gcongr; linarith [hy.2]
        _ = Real.pi := div_mul_cancel₀ _ hw.ne'
    have hsin_pos : 0 < Real.sin (Real.pi / (r₂ - r₁) * (y - r₁)) :=
      Real.sin_pos_of_mem_Ioo harg
    rw [cscBasePotential_apply]; linarith [(one_le_inv₀ hsin_pos).mpr (Real.sin_le_one _)]
  have hR0_le : |cscBasePotential r₁ r₂ (R 0)| ≤ |cscBasePotential r₁ r₂ (r₂ - δ₀)| := by
    have hR0_in : R 0 ∈ Ioo r₁ r₂ := ⟨by linarith [hR0.1], by linarith [hR0.2]⟩
    have hr2d_in : r₂ - δ₀ ∈ Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (hcsc_nn _ hR0_in), abs_of_nonneg (hcsc_nn _ hr2d_in),
      cscBasePotential_apply, cscBasePotential_apply]
    let α₀ : ℝ := Real.pi / (r₂ - r₁) * δ₀
    let α : ℝ := Real.pi / (r₂ - r₁) * (R 0 - r₁)
    have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
    have hα₀_lt : α₀ < Real.pi / 2 := by
      dsimp only [α₀]
      calc Real.pi / (r₂ - r₁) * δ₀ < Real.pi / (r₂ - r₁) * ((r₂ - r₁) / 2) := by gcongr
        _ = Real.pi / 2 := by field_simp [hw.ne']
    have hα_ge : α₀ ≤ α := by dsimp only [α₀, α]; gcongr; linarith [hR0.1]
    have h1 : Real.pi / (r₂ - r₁) * (r₂ - δ₀ - r₁) = Real.pi - α₀ := by
      dsimp only [α₀]; field_simp [hw.ne']; ring
    have hα_le : α ≤ Real.pi - α₀ := by rw [← h1]; dsimp only [α]; gcongr; linarith [hR0.2]
    have hsin_le : Real.sin α₀ ≤ Real.sin α := by
      rcases le_total α (Real.pi / 2) with hhalf | hhalf
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hα_ge
      · rw [← Real.sin_pi_sub α]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [h1, Real.sin_pi_sub]
    linarith [inv_anti₀ (Real.sin_pos_of_mem_Ioo ⟨hα₀_pos, by linarith⟩) hsin_le]
  have hK_nn : 0 ≤ confinementConstK r₁ r₂ M₀ C Ctilde := by
    rw [confinementConstK_apply, medianRadius_apply]
    have : 0 ≤ 2 * r₂ - r₁ := by linarith
    have : 0 ≤ r₂ - r₁ := hw.le
    positivity
  have hCs_ge1 : 1 ≤ Cs := by
    dsimp only [Cs]
    have h1 : 0 ≤ (r₂ / r₁) * |cscBasePotential r₁ r₂ (r₂ - δ₀)| := by positivity
    have h2 : 0 ≤ (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * s) := by positivity
    linarith
  have hRs_in := hR_in s (right_mem_Icc.mpr hs0)
  have hRs_csc_le : cscBasePotential r₁ r₂ (R s) ≤ Cs - 1 := by
    have hR0_pos : 0 < R 0 := by linarith [hR0.1]
    have hRs_pos : 0 < R s := hr₁.trans hRs_in.1
    have h1 : r₁ * |cscBasePotential r₁ r₂ (R s)| ≤ |R s * cscBasePotential r₁ r₂ (R s)| := by
      rw [abs_mul, abs_of_pos hRs_pos]; exact mul_le_mul_of_nonneg_right hRs_in.1.le (abs_nonneg _)
    have h2 : |R 0 * cscBasePotential r₁ r₂ (R 0)| ≤ r₂ * |cscBasePotential r₁ r₂ (r₂ - δ₀)| := by
      rw [abs_mul, abs_of_pos hR0_pos]
      exact mul_le_mul (by linarith [hR0.2]) hR0_le (abs_nonneg _) hr₂.le
    have h3 : r₁ * cscBasePotential r₁ r₂ (R s) ≤
        r₂ * |cscBasePotential r₁ r₂ (r₂ - δ₀)| +
          confinementConstK r₁ r₂ M₀ C Ctilde * Real.exp (C * s) := by
      rw [abs_of_nonneg (hcsc_nn _ hRs_in)] at h1; linarith
    have hdiv := (le_div_iff₀' hr₁).mpr h3
    dsimp only [Cs]
    linarith [show (r₂ * |cscBasePotential r₁ r₂ (r₂ - δ₀)| +
        confinementConstK r₁ r₂ M₀ C Ctilde * Real.exp (C * s)) / r₁ =
      (r₂ / r₁) * |cscBasePotential r₁ r₂ (r₂ - δ₀)| +
        (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * s) by ring]
  let β : ℝ := Real.pi / (r₂ - r₁) * (R s - r₁)
  have hβ_in : β ∈ Ioo 0 Real.pi := by
    have hRs_sub : 0 < R s - r₁ := sub_pos.mpr hRs_in.1
    dsimp only [β]
    refine ⟨by positivity, ?_⟩
    calc Real.pi / (r₂ - r₁) * (R s - r₁) < Real.pi / (r₂ - r₁) * (r₂ - r₁) := by
          gcongr; linarith [hRs_in.2]
      _ = Real.pi := div_mul_cancel₀ _ hw.ne'
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_mem_Ioo hβ_in
  have hCs_pos : 0 < Cs := zero_lt_one.trans_le hCs_ge1
  have hinv_le : Cs⁻¹ ≤ Real.sin β := by
    have h1 : (Real.sin β)⁻¹ ≤ Cs := by
      rw [cscBasePotential_apply] at hRs_csc_le; dsimp only [β]; linarith
    have h2 := inv_anti₀ (inv_pos.mpr hsinβ_pos) h1
    rwa [inv_inv] at h2
  have harcsin_le : Real.arcsin Cs⁻¹ ≤ min β (Real.pi - β) := by
    refine (Real.arcsin_le_arcsin hinv_le).trans_eq ?_
    rcases le_total β (Real.pi / 2) with hhalf | hhalf
    · rw [min_eq_left (by linarith), Real.arcsin_sin (by linarith [hβ_in.1]) hhalf]
    · rw [min_eq_right (by linarith), ← Real.sin_pi_sub β,
        Real.arcsin_sin (by linarith [hβ_in.2]) (by linarith)]
  have harcsin_pos : 0 < Real.arcsin Cs⁻¹ := Real.arcsin_pos.mpr (inv_pos.mpr hCs_pos)
  have hnorm_x : ‖(R s) • radialUnit θ‖ = R s := by
    rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg (hr₁.trans hRs_in.1).le]
  have hx_ann : (R s) • radialUnit θ ∈ annulus r₁ r₂ := by
    rw [mem_annulus_iff, hnorm_x]; exact hRs_in
  refine ⟨hCs_ge1, by positivity, ?_⟩
  rw [infDist_frontier_annulus hr₁ hr hx_ann, hnorm_x, le_min_iff]
  constructor
  · calc ((r₂ - r₁) / Real.pi) * Real.arcsin Cs⁻¹
        ≤ ((r₂ - r₁) / Real.pi) * β := by gcongr; exact harcsin_le.trans (min_le_left _ _)
      _ = R s - r₁ := by dsimp only [β]; field_simp [hw.ne', hpi_pos.ne']
  · calc ((r₂ - r₁) / Real.pi) * Real.arcsin Cs⁻¹
        ≤ ((r₂ - r₁) / Real.pi) * (Real.pi - β) := by
          gcongr; exact harcsin_le.trans (min_le_right _ _)
      _ = r₂ - R s := by dsimp only [β]; field_simp [hw.ne', hpi_pos.ne']; ring

private lemma totalFieldAmp_nonneg_of_pos {r₁ r₂ lam : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hrmass : 0 ≤ radialMassL1 r₁ r₂ f₀ := by
    rw [radialMassL1_apply]
    exact intervalIntegral.integral_nonneg hr.le fun r hr_mem ↦
      MeasureTheory.integral_nonneg fun p ↦ mul_nonneg (hr₁.le.trans hr_mem.1) (abs_nonneg _)
  have hrenergy : 0 ≤ radialEnergyL1 r₁ r₂ f₀ := by
    rw [radialEnergyL1_apply]
    exact intervalIntegral.integral_nonneg hr.le fun r hr_mem ↦
      MeasureTheory.integral_nonneg fun p ↦
        mul_nonneg (mul_nonneg (hr₁.le.trans hr_mem.1) (MeasureTheory.lorentzFactor_pos p).le)
          (abs_nonneg _)
  have hrfb : 0 ≤ radialFieldBound r₁ r₂ lam f₀ := by rw [radialFieldBound_apply]; positivity
  have hEθ : 0 ≤ supNormIcc Eθ₀ r₁ r₂ := supNormIcc_nonneg hr.le
  have hB₀ : 0 ≤ supNormIcc B₀ r₁ r₂ := supNormIcc_nonneg hr.le
  have hEb : 0 ≤ boundarySupNorm r₁ r₂ Eb t := boundarySupNorm_nonneg r₁ r₂ Eb ht
  rw [totalFieldAmp_apply, fieldGrowthAmp_apply]
  positivity

/-- **Magnetic confinement for smooth truncated time-dependent potentials**: along any
characteristic starting in $[r_1 + \delta_0, r_2 - \delta_0] \times \overline{B}(0, M_0)$ under
$B_{\mathrm{ext}} = \frac{1}{r}\partial_r(r \psi_{\mathrm{ext}})$ (`IsExternalPotential`), the
trajectory remains inside the active time-independent region where
$\psi_{\mathrm{ext}}(\tau, R(\tau)) = \psi_{\mathrm{base}}(R(\tau))$ and
$\partial_t \psi_{\mathrm{ext}}(\tau, R(\tau)) = 0$, hence stays in $U_{\delta_0}(s)$ at distance
strictly greater than $\delta$ from $\partial\Omega$. -/
theorem magnetic_confinement_truncated {r₁ r₂ T δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    {ψbase : ℝ → ℝ} {ψext : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 ≤ T) (hM₀ : 0 ≤ M₀)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
            Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
        |B τ r| ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
            Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hchar : IsCharacteristicOn r₁ r₂ 0 T Er Eθ
      (fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r) R P)
    (hR0 : R 0 ∈ Icc (r₁ + δ₀) (r₂ - δ₀)) (hP0 : ‖P 0‖ ≤ M₀) :
    ∀ s ∈ Icc 0 T, ∀ θ : ℝ,
      R s ∈ Ioo (r₁ + δ) (r₂ - δ) ∧
      ψext s (R s) = ψbase (R s) ∧
      (R s) • radialUnit θ ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase
        (fieldGrowthRate r₁ r₂ Eb s) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) s ∧
      δ < setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase
        (fieldGrowthRate r₁ r₂ Eb s) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) s)
        (frontier (annulus r₁ r₂)) ∧
      setDist (confinementRegion r₁ r₂ δ δ₀ M₀ ψbase
        (fieldGrowthRate r₁ r₂ Eb s) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s) s)
        (frontier (annulus r₁ r₂)) ≤
        Metric.infDist ((R s) • radialUnit θ) (frontier (annulus r₁ r₂)) := by
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hw : 0 ≤ r₂ - r₁ := (sub_pos.mpr hr).le
  have hδ_lt : δ < (r₂ - r₁) / 2 := hδ₀.trans hδ₀_lt
  rw [isExternalPotential_iff] at hψext
  obtain ⟨hψbase, hψext_c2, hactive⟩ := hψext
  let Cfn : ℝ → ℝ := fieldGrowthRate r₁ r₂ Eb
  let Ctfn : ℝ → ℝ := totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb
  let thresh : ℝ → ℝ := fun u ↦ confinementThreshold r₁ r₂ δ₀ M₀ ψbase (Cfn u) (Ctfn u) u
  have hI₀_sub : Icc (r₁ + δ₀) (r₂ - δ₀) ⊆ Ioo (r₁ + δ) (r₂ - δ) :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsup0 : |ψbase (R 0)| ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
    le_supNormIcc_of_continuousOn (hψbase.1.continuousOn.mono hI₀_sub) hR0
  have hsup_nn : 0 ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := (abs_nonneg _).trans hsup0
  have hψ_c1_T : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ψext q.1 q.2)
      (Icc 0 T ×ˢ Ioo (r₁ + δ) (r₂ - δ)) :=
    (hψext_c2.of_le (by norm_num)).mono fun _ hq ↦
      ⟨hq.1.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hdt_eq_Ici : ∀ τ ∈ Ico 0 T, ∀ r,
      derivWithin (fun u ↦ ψext u r) (Ici 0) τ =
        derivWithin (fun u ↦ ψext u r) (Icc 0 T) τ := fun τ hτ r ↦ by
    have hnhds : Icc 0 T =ᶠ[𝓝 τ] Ici 0 := by
      filter_upwards [Iio_mem_nhds hτ.2] with u hu
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.mp hu).le⟩⟩
    exact (derivWithin_congr_set hnhds).symm
  have hK_nn : ∀ u ≥ 0, 0 ≤ confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) := fun u hu ↦ by
    have hCu : 0 < Cfn u := fieldGrowthRate_pos hr₁ hr Eb hu
    have hCtu : 0 ≤ Ctfn u := totalFieldAmp_nonneg_of_pos hr₁ hr f₀ Eθ₀ B₀ Eb hu
    rw [confinementConstK_apply, medianRadius_apply]
    have : 0 ≤ 2 * r₂ - r₁ := by linarith
    positivity
  let G : Set ℝ := {t ∈ Icc 0 T |
    ∀ τ ∈ Icc 0 t, R τ ∈ Ioo (r₁ + δ) (r₂ - δ) ∧ |ψbase (R τ)| ≤ thresh τ}
  have h0_mem : (0 : ℝ) ∈ G := by
    refine ⟨left_mem_Icc.mpr hT, fun τ hτ ↦ ?_⟩
    rw [le_antisymm hτ.2 hτ.1]
    refine ⟨hI₀_sub hR0, ?_⟩
    have hone : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr hr.le
    have hK0 := hK_nn 0 le_rfl
    dsimp only [thresh]
    rw [confinementThreshold_apply]
    have hexp0 : 0 ≤ (confinementConstK r₁ r₂ M₀ (Cfn 0) (Ctfn 0) / r₁) * Real.exp (Cfn 0 * 0) :=
      by positivity
    calc |ψbase (R 0)| ≤ 1 * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by linarith
      _ ≤ (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
          mul_le_mul_of_nonneg_right hone hsup_nn
      _ ≤ _ := le_add_of_nonneg_right hexp0
  have hbound_at : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc t T,
      (∀ τ ∈ Icc 0 t, R τ ∈ Ioo (r₁ + δ) (r₂ - δ)) →
      (∀ τ ∈ Ico 0 t, |ψbase (R τ)| ≤ thresh τ) →
      R t * |ψbase (R t)| ≤ r₁ * thresh u := by
    intro t ht u hu hR_in_t hact_t
    have hu0 : u ∈ Icc 0 T := ⟨ht.1.trans hu.1, hu.2⟩
    have hCu : 0 < Cfn u := fieldGrowthRate_pos hr₁ hr Eb hu0.1
    have hCtu : 0 ≤ Ctfn u := totalFieldAmp_nonneg_of_pos hr₁ hr f₀ Eθ₀ B₀ Eb hu0.1
    have hψ_end0 : ψext 0 (R 0) = ψbase (R 0) :=
      (hactive 0 le_rfl (R 0) (h0_mem.2 0 ⟨le_rfl, le_rfl⟩).1 (h0_mem.2 0 ⟨le_rfl, le_rfl⟩).2).1
    have hψ_endt : ψext t (R t) = ψbase (R t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hψ_end0
      · have hmaps_ext : MapsTo (fun τ : ℝ ↦ (τ, R τ)) (Icc 0 t) (Ici 0 ×ˢ Icc r₁ r₂) :=
          fun τ hτ ↦ ⟨hτ.1, (hchar τ ⟨hτ.1, hτ.2.trans ht.2⟩).1⟩
        have hc1 : ContinuousOn (fun τ ↦ ψext τ (R τ)) (Icc 0 t) :=
          hψext_c2.continuousOn.comp
            (continuousOn_id.prodMk (hchar.continuousOn_R.mono (Icc_subset_Icc_right ht.2)))
            hmaps_ext
        have hc2 : ContinuousOn (fun τ ↦ ψbase (R τ)) (Icc 0 t) :=
          hψbase.1.continuousOn.comp (hchar.continuousOn_R.mono (Icc_subset_Icc_right ht.2))
            hR_in_t
        have hev : (fun τ ↦ ψext τ (R τ)) =ᶠ[𝓝[<] t] (fun τ ↦ ψbase (R τ)) := by
          filter_upwards [Ico_mem_nhdsLT ht_pos] with τ hτ
          exact (hactive τ hτ.1 (R τ) (hR_in_t τ (Ico_subset_Icc_self hτ)) (hact_t τ hτ)).1
        exact tendsto_nhds_unique (((hc1 t (right_mem_Icc.mpr ht.1)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLT ht_pos)).congr' hev)
          ((hc2 t (right_mem_Icc.mpr ht.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT ht_pos))
    have hdt0 : ∀ τ ∈ Ico 0 t, derivWithin (fun v ↦ ψext v (R τ)) (Icc 0 T) τ = 0 := fun τ hτ ↦ by
      rw [← hdt_eq_Ici τ ⟨hτ.1, hτ.2.trans_le ht.2⟩ (R τ)]
      exact (hactive τ hτ.1 (R τ) (hR_in_t τ ⟨hτ.1, hτ.2.le⟩) (hact_t τ hτ)).2
    have hprod := abs_mul_basePotential_le_of_characteristic hr₁ hδ.le hδ_lt ht.1 ht.2 hCu hCtu
      hM₀ hmax (fun τ hτ r hr_mem ↦ hEB u hu0 τ ⟨hτ.1, hτ.2.trans hu.1⟩ r hr_mem) hψ_c1_T
      (hchar.mono (Icc_subset_Icc_right ht.2)) hR_in_t hP0 hψ_end0 hψ_endt hdt0
    have hR0_pos : 0 < R 0 := by linarith [hR0.1]
    have hRt_pos : 0 < R t := by linarith [(hR_in_t t (right_mem_Icc.mpr ht.1)).1]
    have hR0_ψ : |R 0 * ψbase (R 0)| ≤ r₂ * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by
      rw [abs_mul, abs_of_pos hR0_pos]
      exact mul_le_mul (by linarith [hR0.2]) hsup0 (abs_nonneg _) hr₂.le
    have hK_le : confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) * Real.exp (Cfn u * t) ≤
        confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) * Real.exp (Cfn u * u) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hCu.le)) (hK_nn u hu0.1)
    rw [abs_mul, abs_of_pos hRt_pos] at hprod
    dsimp only [thresh]
    rw [confinementThreshold_apply]
    have hrhs : r₁ * ((r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
        (confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) / r₁) * Real.exp (Cfn u * u)) =
        r₂ * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
          confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) * Real.exp (Cfn u * u) := by
      field_simp [hr₁.ne']
    linarith
  have hG_bdd : BddAbove G := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup G
  have htStar_mem_Icc : tStar ∈ Icc 0 T :=
    ⟨le_csSup hG_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
  have hIco_tStar : ∀ τ ∈ Ico 0 tStar, R τ ∈ Ioo (r₁ + δ) (r₂ - δ) ∧ |ψbase (R τ)| ≤ thresh τ :=
    fun τ hτ ↦ by
      obtain ⟨t, htG, hlt⟩ := (lt_csSup_iff hG_bdd ⟨0, h0_mem⟩).mp hτ.2
      exact htG.2 τ ⟨hτ.1, hlt.le⟩
  obtain ⟨ηT, _, _, hmarginT⟩ := exists_radial_margin_of_isBasePotential hδ_lt hψbase (thresh T)
  have htStar_in_G : tStar ∈ G := by
    rcases eq_or_lt_of_le htStar_mem_Icc.1 with h0eq | htStar_pos
    · exact h0eq ▸ h0_mem
    · have hR_tStar : R tStar ∈ Ioo (r₁ + δ) (r₂ - δ) := by
        have hcol : ∀ τ ∈ Ico 0 tStar, R τ ∈ Icc (r₁ + δ + ηT) (r₂ - δ - ηT) := fun τ hτ ↦ by
          have hb := hbound_at τ ⟨hτ.1, hτ.2.le.trans htStar_mem_Icc.2⟩ T
            ⟨hτ.2.le.trans htStar_mem_Icc.2, le_rfl⟩
            (fun v hv ↦ (hIco_tStar v ⟨hv.1, hv.2.trans_lt hτ.2⟩).1)
            (fun v hv ↦ (hIco_tStar v ⟨hv.1, hv.2.trans hτ.2⟩).2)
          have hRτ_in := (hIco_tStar τ hτ).1
          have h1 : r₁ * |ψbase (R τ)| ≤ R τ * |ψbase (R τ)| :=
            mul_le_mul_of_nonneg_right (by linarith [hRτ_in.1]) (abs_nonneg _)
          exact hmarginT (R τ) hRτ_in (le_of_mul_le_mul_left (h1.trans hb) hr₁)
        have hIcc_lt : Icc 0 T ∈ 𝓝[<] tStar :=
          Filter.mem_of_superset (Icc_mem_nhdsLT htStar_pos)
            fun _ hu ↦ ⟨hu.1, hu.2.trans htStar_mem_Icc.2⟩
        have htlim : Tendsto R (𝓝[<] tStar) (𝓝 (R tStar)) :=
          (hchar.continuousOn_R tStar htStar_mem_Icc).mono_of_mem_nhdsWithin hIcc_lt
        have hmem_closed : R tStar ∈ Icc (r₁ + δ + ηT) (r₂ - δ - ηT) :=
          isClosed_Icc.mem_of_tendsto htlim
            (Filter.Eventually.mono (Ico_mem_nhdsLT htStar_pos) hcol)
        exact ⟨by linarith [hmem_closed.1], by linarith [hmem_closed.2]⟩
      have hR_all : ∀ τ ∈ Icc 0 tStar, R τ ∈ Ioo (r₁ + δ) (r₂ - δ) := fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.2 with rfl | hlt
        · exact hR_tStar
        · exact (hIco_tStar τ ⟨hτ.1, hlt⟩).1
      have hb_self := hbound_at tStar htStar_mem_Icc tStar ⟨le_rfl, htStar_mem_Icc.2⟩
        hR_all fun τ hτ ↦ (hIco_tStar τ hτ).2
      have hle_self : |ψbase (R tStar)| ≤ thresh tStar := by
        have h1 : r₁ * |ψbase (R tStar)| ≤ R tStar * |ψbase (R tStar)| :=
          mul_le_mul_of_nonneg_right (by linarith [hR_tStar.1]) (abs_nonneg _)
        exact le_of_mul_le_mul_left (h1.trans hb_self) hr₁
      refine ⟨htStar_mem_Icc, fun τ hτ ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact ⟨hR_tStar, hle_self⟩
      · exact hIco_tStar τ ⟨hτ.1, hlt⟩
  have hR_lip1 : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |R y - R x| ≤ |y - x| := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (fun τ hτ ↦ (hchar τ hτ).2.1)
        (fun τ _ ↦ by rw [Real.norm_eq_abs]; exact abs_relVelR_le_one (P τ))
        (convex_Icc 0 T) hx hy
  have htStar_eq_T : tStar = T := by
    by_contra hne
    have hlt_T : tStar < T := lt_of_le_of_ne htStar_mem_Icc.2 hne
    let rStar : ℝ := R tStar
    have hrStar_in : rStar ∈ Ioo (r₁ + δ) (r₂ - δ) :=
      (htStar_in_G.2 tStar (right_mem_Icc.mpr htStar_mem_Icc.1)).1
    let η₁ : ℝ := min (rStar - (r₁ + δ)) ((r₂ - δ) - rStar) / 2
    have hη₁_pos : 0 < η₁ := half_pos (lt_min (sub_pos.mpr hrStar_in.1) (sub_pos.mpr hrStar_in.2))
    have hbox_sub : Icc (rStar - η₁) (rStar + η₁) ⊆ Ioo (r₁ + δ) (r₂ - δ) := fun y hy ↦ by
      have h1 : η₁ ≤ (rStar - (r₁ + δ)) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : η₁ ≤ ((r₂ - δ) - rStar) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hR_in_box : ∀ u ∈ Icc tStar (min T (tStar + η₁)), R u ∈ Icc (rStar - η₁) (rStar + η₁) :=
      fun u hu ↦ by
        have hlip := hR_lip1 tStar htStar_mem_Icc u
          ⟨htStar_mem_Icc.1.trans hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_le] at hlip
        have hle_η₁ : u - tStar ≤ η₁ := by linarith [hu.2, min_le_right T (tStar + η₁)]
        exact ⟨by linarith [hlip.1], by linarith [hlip.2]⟩
    by_cases hgap : 0 < M₀ ∨ ψbase rStar ≠ 0
    · have hex_γ : ∃ γ₀ > 0, ∀ u ∈ Icc tStar T, |ψbase rStar| + γ₀ ≤ thresh u := by
        have hslack : ∀ u ∈ Icc tStar T, (r₁ + δ) * |ψbase rStar| ≤ r₁ * thresh u := fun u hu ↦ by
          have hb := hbound_at tStar htStar_mem_Icc u hu
            (fun τ hτ ↦ (htStar_in_G.2 τ hτ).1)
            (fun τ hτ ↦ (htStar_in_G.2 τ ⟨hτ.1, hτ.2.le⟩).2)
          exact (mul_le_mul_of_nonneg_right hrStar_in.1.le (abs_nonneg _)).trans hb
        rcases hgap with hM₀_pos | hψ_ne
        · refine ⟨(δ / (r₁ + δ)) * ((r₂ * M₀) / r₁), by positivity, fun u hu ↦ ?_⟩
          have hu0 : 0 ≤ u := htStar_mem_Icc.1.trans hu.1
          have hCu : 0 < Cfn u := fieldGrowthRate_pos hr₁ hr Eb hu0
          have hCtu : 0 ≤ Ctfn u := totalFieldAmp_nonneg_of_pos hr₁ hr f₀ Eθ₀ B₀ Eb hu0
          have hthresh_ge : (r₂ * M₀) / r₁ ≤ thresh u := by
            dsimp only [thresh]
            rw [confinementThreshold_apply]
            have hK_ge : r₂ * M₀ ≤ confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) := by
              rw [confinementConstK_apply, medianRadius_apply]
              have : 0 ≤ 2 * r₂ - r₁ := by linarith
              have h1 : 0 ≤ (Ctfn u / 2) * (r₂ + (r₁ + r₂) / 2) * (r₂ - r₁) := by positivity
              have h2 : 0 ≤ (2 * r₂ - r₁) * (2 * Ctfn u / Cfn u + M₀) := by positivity
              have h3 : 0 ≤ Ctfn u * ((r₁ + r₂) / 2) / Cfn u := by positivity
              linarith
            have hprod_ge : (r₂ * M₀) / r₁ ≤
                (confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) / r₁) * Real.exp (Cfn u * u) := by
              calc (r₂ * M₀) / r₁ = ((r₂ * M₀) / r₁) * 1 := (mul_one _).symm
                _ ≤ (confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) / r₁) * Real.exp (Cfn u * u) :=
                    mul_le_mul (div_le_div_of_nonneg_right hK_ge hr₁.le)
                      (Real.one_le_exp (mul_nonneg hCu.le hu0)) zero_le_one
                      (div_nonneg (hK_nn u hu0) hr₁.le)
            have h0_ge : 0 ≤ (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by positivity
            linarith
          have hr1d : 0 < r₁ + δ := by linarith
          have hle1 : |ψbase rStar| ≤ (r₁ / (r₁ + δ)) * thresh u := by
            rw [div_mul_eq_mul_div, le_div_iff₀' hr1d]; exact hslack u hu
          have hle2 : (δ / (r₁ + δ)) * ((r₂ * M₀) / r₁) ≤ (δ / (r₁ + δ)) * thresh u :=
            mul_le_mul_of_nonneg_left hthresh_ge (by positivity)
          have hsum_id : (r₁ / (r₁ + δ)) * thresh u + (δ / (r₁ + δ)) * thresh u = thresh u := by
            field_simp [hr1d.ne']
          linarith
        · have habs_pos : 0 < |ψbase rStar| := abs_pos.mpr hψ_ne
          refine ⟨(δ / r₁) * |ψbase rStar|, by positivity, fun u hu ↦ ?_⟩
          have hdiv := (div_le_iff₀' hr₁).mpr (hslack u hu)
          have hid : ((r₁ + δ) * |ψbase rStar|) / r₁ =
              |ψbase rStar| + (δ / r₁) * |ψbase rStar| := by field_simp [hr₁.ne']
          linarith
      obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := hex_γ
      have hcont_ψR : ContinuousWithinAt (fun u ↦ |ψbase (R u)|)
          (Icc tStar (min T (tStar + η₁))) tStar := by
        have hsub_T : Icc tStar (min T (tStar + η₁)) ⊆ Icc 0 T :=
          fun u hu ↦ ⟨htStar_mem_Icc.1.trans hu.1, hu.2.trans (min_le_left _ _)⟩
        exact (hψbase.1.continuousOn.abs.comp (hchar.continuousOn_R.mono hsub_T)
          fun u hu ↦ hbox_sub (hR_in_box u hu)) tStar
          (left_mem_Icc.mpr (le_min hlt_T.le (by linarith)))
      rw [Metric.continuousWithinAt_iff] at hcont_ψR
      obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hcont_ψR γ₀ hγ₀_pos
      let step : ℝ := min η₁ (ε₂ / 2)
      have hstep_pos : 0 < step := lt_min hη₁_pos (half_pos hε₂_pos)
      let tNext : ℝ := min T (tStar + step)
      have htNext_gt : tStar < tNext := lt_min hlt_T (by linarith)
      have htNext_in_G : tNext ∈ G := by
        refine ⟨⟨htStar_mem_Icc.1.trans htNext_gt.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
        rcases le_or_gt u tStar with hle | hgt
        · exact htStar_in_G.2 u ⟨hu.1, hle⟩
        · have hle_η : tStar + step ≤ tStar + η₁ := by
            dsimp only [step]; linarith [min_le_left η₁ (ε₂ / 2)]
          have hu_Icc : u ∈ Icc tStar (min T (tStar + η₁)) :=
            ⟨hgt.le, hu.2.trans (min_le_min_left T hle_η)⟩
          have hdist : dist u tStar < ε₂ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
            have : tNext ≤ tStar + ε₂ / 2 := by
              dsimp only [tNext, step]
              linarith [min_le_right T (tStar + step), min_le_right η₁ (ε₂ / 2)]
            linarith [hu.2]
          have hclose := hε₂ hu_Icc hdist
          rw [Real.dist_eq] at hclose
          refine ⟨hbox_sub (hR_in_box u hu_Icc), ?_⟩
          have hbd := hγ₀ u ⟨hgt.le, hu.2.trans (min_le_left _ _)⟩
          linarith [(abs_lt.mp hclose).2]
      exact not_lt_of_ge (le_csSup hG_bdd htNext_in_G) htNext_gt
    · push Not at hgap
      have hM₀_eq : M₀ = 0 := le_antisymm hgap.1 hM₀
      have hP0_zero : ‖P 0‖ = 0 := le_antisymm (hP0.trans_eq hM₀_eq) (norm_nonneg _)
      have hψ_rStar : ψbase rStar = 0 := hgap.2
      have hbox_lt : rStar - η₁ < rStar + η₁ := by linarith
      have hψ_box_c1 : ContDiffOn ℝ 1 ψbase (Icc (rStar - η₁) (rStar + η₁)) :=
        (hψbase.1.of_le (by norm_num)).mono hbox_sub
      have hd_cont : ContinuousOn (derivWithin ψbase (Icc (rStar - η₁) (rStar + η₁)))
          (Icc (rStar - η₁) (rStar + η₁)) :=
        ((contDiffOn_succ_iff_derivWithin (n := 0)
          (uniqueDiffOn_Icc hbox_lt)).mp hψ_box_c1).2.2.continuousOn
      obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
      let L₁ : ℝ := max Mψ 0 + 1
      have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; positivity
      have hψ_lip : ∀ y ∈ Icc (rStar - η₁) (rStar + η₁), |ψbase y| ≤ L₁ * |y - rStar| :=
        fun y hy ↦ by
          have hrStar_box : rStar ∈ Icc (rStar - η₁) (rStar + η₁) := ⟨by linarith, by linarith⟩
          have hd_hd : ∀ z ∈ Icc (rStar - η₁) (rStar + η₁),
              HasDerivWithinAt ψbase (derivWithin ψbase (Icc (rStar - η₁) (rStar + η₁)) z)
                (Icc (rStar - η₁) (rStar + η₁)) z :=
            fun z hz ↦ (hψ_box_c1.differentiableOn (by simp) z hz).hasDerivWithinAt
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L₁) hd_hd
            (fun z hz ↦ (hMψ z hz).trans ((le_max_left _ _).trans (by dsimp only [L₁]; linarith)))
            (convex_Icc _ _) hrStar_box hy
          simpa only [hψ_rStar, sub_zero, Real.norm_eq_abs] using hmv
      let step : ℝ := min η₁ (1 / (2 * L₁))
      have hstep_pos : 0 < step := lt_min hη₁_pos (by positivity)
      let tNext : ℝ := min T (tStar + step)
      have htNext_gt : tStar < tNext := lt_min hlt_T (by linarith)
      have htNext_in_G : tNext ∈ G := by
        refine ⟨⟨htStar_mem_Icc.1.trans htNext_gt.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
        rcases le_or_gt u tStar with hle | hgt
        · exact htStar_in_G.2 u ⟨hu.1, hle⟩
        · have hu_T : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
          have hle_η : tStar + step ≤ tStar + η₁ := by
            dsimp only [step]; linarith [min_le_left η₁ (1 / (2 * L₁))]
          have hu_Icc : u ∈ Icc tStar (min T (tStar + η₁)) :=
            ⟨hgt.le, hu.2.trans (min_le_min_left T hle_η)⟩
          have hRu_box := hR_in_box u hu_Icc
          refine ⟨hbox_sub hRu_box, ?_⟩
          have hCu : 0 < Cfn u := fieldGrowthRate_pos hr₁ hr Eb hu.1
          have hCtu : 0 ≤ Ctfn u := totalFieldAmp_nonneg_of_pos hr₁ hr f₀ Eθ₀ B₀ Eb hu.1
          let Pmax_u : ℝ := 4 * Ctfn u * Real.exp (Cfn u * u) / Cfn u
          have hPv_le : ∀ v ∈ Icc tStar u, |relVelR (P v)| ≤ Pmax_u := fun v hv ↦ by
            have hp_bd := characteristic_momentum_bound_four hu.1 hCu hCtu
              (hchar.mono (Icc_subset_Icc_right hu_T.2))
              (fun τ hτ ↦ (hEB u hu_T τ hτ (R τ) (hchar τ ⟨hτ.1, hτ.2.trans hu_T.2⟩).1).1)
              v ⟨htStar_mem_Icc.1.trans hv.1, hv.2⟩
            rw [hP0_zero, zero_add] at hp_bd
            have hvel_le_p : |relVelR (P v)| ≤ ‖P v‖ := by
              rw [relVelR_apply, abs_div, abs_of_pos (MeasureTheory.lorentzFactor_pos (P v))]
              exact (div_le_self (abs_nonneg _) (MeasureTheory.one_le_lorentzFactor (P v))).trans
                (abs_coord_zero_le_norm (P v))
            exact hvel_le_p.trans hp_bd
          have hRu_diff : |R u - rStar| ≤ Pmax_u * (u - tStar) := by
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (s := Icc tStar u) (C := Pmax_u)
              (fun v hv ↦ ((hchar v ⟨htStar_mem_Icc.1.trans hv.1, hv.2.trans hu_T.2⟩).2.1).mono
                fun w hw ↦ ⟨htStar_mem_Icc.1.trans hw.1, hw.2.trans hu_T.2⟩)
              (fun v hv ↦ by rw [Real.norm_eq_abs]; exact hPv_le v hv)
              (convex_Icc tStar u) (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le)
            simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt)] using hmv
          have h2 : u - tStar ≤ 1 / (2 * L₁) := by
            have : tNext ≤ tStar + 1 / (2 * L₁) := by
              dsimp only [tNext, step]
              linarith [min_le_right T (tStar + step), min_le_right η₁ (1 / (2 * L₁))]
            linarith [hu.2]
          have hPmax_nn : 0 ≤ Pmax_u := by dsimp only [Pmax_u]; positivity
          have hψ_le_half : |ψbase (R u)| ≤ (2 * Ctfn u / Cfn u) * Real.exp (Cfn u * u) := by
            calc |ψbase (R u)| ≤ L₁ * |R u - rStar| := hψ_lip (R u) hRu_box
              _ ≤ L₁ * (Pmax_u * (u - tStar)) := mul_le_mul_of_nonneg_left hRu_diff hL₁_pos.le
              _ ≤ L₁ * (Pmax_u * (1 / (2 * L₁))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hPmax_nn) hL₁_pos.le
              _ = Pmax_u / 2 := by field_simp [hL₁_pos.ne']
              _ = (2 * Ctfn u / Cfn u) * Real.exp (Cfn u * u) := by dsimp only [Pmax_u]; ring
          dsimp only [thresh]
          rw [confinementThreshold_apply]
          have hK_ge : r₁ * (2 * Ctfn u / Cfn u) ≤ confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) := by
            rw [confinementConstK_apply, medianRadius_apply]
            have h1 : 0 ≤ (Ctfn u / 2) * (r₂ + (r₁ + r₂) / 2) * (r₂ - r₁) := by positivity
            have h2 : 0 ≤ Ctfn u * ((r₁ + r₂) / 2) / Cfn u := by positivity
            have h3 : r₁ ≤ 2 * r₂ - r₁ := by linarith
            have h4 : 0 ≤ 2 * Ctfn u / Cfn u := by positivity
            nlinarith
          have hdiv_ge : 2 * Ctfn u / Cfn u ≤
              confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) / r₁ :=
            (le_div_iff₀' hr₁).mpr hK_ge
          have hterm_ge : (2 * Ctfn u / Cfn u) * Real.exp (Cfn u * u) ≤
              (confinementConstK r₁ r₂ M₀ (Cfn u) (Ctfn u) / r₁) * Real.exp (Cfn u * u) :=
            mul_le_mul_of_nonneg_right hdiv_ge (Real.exp_pos _).le
          have h0_nn : 0 ≤ (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by positivity
          linarith
      exact not_lt_of_ge (le_csSup hG_bdd htNext_in_G) htNext_gt
  have hT_in_G : T ∈ G := htStar_eq_T ▸ htStar_in_G
  intro s hs θ
  obtain ⟨hRs_in, hRs_thresh⟩ := hT_in_G.2 s hs
  have hψ_eq : ψext s (R s) = ψbase (R s) := (hactive s hs.1 (R s) hRs_in hRs_thresh).1
  obtain ⟨hmem, hsd_gt, hsd_le⟩ :=
    mem_confinementRegion_and_dist hr₁ hδ hδ_lt hψbase hRs_in hRs_thresh θ
  exact ⟨hRs_in, hψ_eq, hmem, hsd_gt, hsd_le⟩

end Papers.arxiv_2111_04583

