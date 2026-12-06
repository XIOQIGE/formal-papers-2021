module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.WaveDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Energy Balance and Shock-Front Energy Dissipation

Energy balance for smooth 3D motions of a uniform stretch-limited elastic string (`eq:energy`)
and mechanical energy dissipation across a classical shock front (Proposition 3.5, `p:diss`).

## Main declarations

- `Papers.arxiv_2102_07600.kineticEnergy3D`,
  `Papers.arxiv_2102_07600.storedEnergy3D`,
  `Papers.arxiv_2102_07600.power3D`,
  `Papers.arxiv_2102_07600.smooth_energy_balance`: energy balance `K'(t) + E'(t) = P(t)`
  for smooth 3D motions of a uniform stretch-limited elastic string with `N > η`.
- `Papers.arxiv_2102_07600.segmentKineticEnergy`,
  `Papers.arxiv_2102_07600.segmentStoredEnergy`,
  `Papers.arxiv_2102_07600.segmentTotalEnergy`,
  `Papers.arxiv_2102_07600.segmentPower`,
  `Papers.arxiv_2102_07600.heatPower`,
  `Papers.arxiv_2102_07600.dissipation_energy_balance`: Proposition 3.5 showing
  `K'(t) + E'(t) = P(t) + Q(t)` with `Q(t) < 0` for classical shock solutions.

## Source correspondence

- Smooth 3D energy balance: `LongMotionSLStrings2.tex`,
  Section 2.2 (`eq:energy`), using `storedEnergyDensity` (mutually exclusive
  threshold `N ≤ N₁` vs `N > N₁` matching continuity at `N = N₁`) and zero body force `f = 0`.
- Energy dissipation across the shock front:
  `LongMotionSLStrings2.tex`, Section 3.3, Proposition 3.5 (`p:diss`).

## Formalization Notes

None.
-/

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2102_07600

public section

/-! ### 1. Smooth-Motion 3D Energy Balance (Section 2.2, `eq:energy`) -/

/-- Kinetic energy `K(t) = ∫_a^b (γ / 2) |r_t(s, t)|^2 ds` of the material segment `[a, b]`
for a 3D string motion with mass per unit reference length `γ` and velocity field `rt`. -/
noncomputable def kineticEnergy3D (γ a b : ℝ)
    (rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ s in a..b, (γ / 2) * ‖rt (s, t)‖ ^ 2

/-- Unfolding lemma for `kineticEnergy3D`. -/
theorem kineticEnergy3D_def (γ a b : ℝ) (rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    kineticEnergy3D γ a b rt t = ∫ s in a..b, (γ / 2) * ‖rt (s, t)‖ ^ 2 := (rfl)

/-- Stored energy `E(t) = ∫_a^b W(N(s, t), ν(s, t)) ds` of the material segment `[a, b]`
for a stretch-limited elastic string with stiffness `E` and inextensibility threshold `N₁`. -/
noncomputable def storedEnergy3D (E N₁ a b : ℝ) (N ν : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, storedEnergyDensity E N₁ (N (s, t)) (ν (s, t))

/-- Unfolding lemma for `storedEnergy3D`. -/
theorem storedEnergy3D_def (E N₁ a b : ℝ) (N ν : ℝ × ℝ → ℝ) (t : ℝ) :
    storedEnergy3D E N₁ a b N ν t =
      ∫ s in a..b, storedEnergyDensity E N₁ (N (s, t)) (ν (s, t)) := (rfl)

/-- Power `P(t) = ⟨n(b, t), r_t(b, t)⟩ - ⟨n(a, t), r_t(a, t)⟩` exerted by the tensile
contact forces on the material segment `[a, b]`. -/
noncomputable def power3D (a b : ℝ) (n rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ⟪n (b, t), rt (b, t)⟫_ℝ - ⟪n (a, t), rt (a, t)⟫_ℝ

/-- Unfolding lemma for `power3D`. -/
theorem power3D_def (a b : ℝ) (n rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    power3D a b n rt t = ⟪n (b, t), rt (b, t)⟫_ℝ - ⟪n (a, t), rt (a, t)⟫_ℝ := (rfl)

private theorem rect_uniqueDiffOn {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    UniqueDiffOn ℝ (Set.Icc a b ×ˢ Set.Icc 0 T) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)

private theorem rect_mixed_fderivWithin_symm {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : ContDiffOn ℝ 2 r (Set.Icc a b ×ˢ Set.Icc 0 T)) :
    ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      fderivWithin ℝ (fun p ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) p (1, 0))
          (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1) =
        fderivWithin ℝ (fun p ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) p (0, 1))
          (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0) := by
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  let Ω : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo 0 T
  have hR_uniq : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hT
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ r R) R :=
    (h2 ▸ hr).fderivWithin hR_uniq (by norm_num)
  let rs : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ fderivWithin ℝ r R p (1, 0)
  let rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ fderivWithin ℝ r R p (0, 1)
  have hrs_c1 : ContDiffOn ℝ 1 rs R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).contDiff
      |>.comp_contDiffOn hfd_c1
  have hrt_c1 : ContDiffOn ℝ 1 rt R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((0 : ℝ), (1 : ℝ))).contDiff
      |>.comp_contDiffOn hfd_c1
  have hrs_st_cont : ContinuousOn (fun p ↦ fderivWithin ℝ rs R p (0, 1)) R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((0 : ℝ), (1 : ℝ))).continuous
      |>.comp_continuousOn (hrs_c1.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hrt_ts_cont : ContinuousOn (fun p ↦ fderivWithin ℝ rt R p (1, 0)) R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).continuous
      |>.comp_continuousOn (hrt_c1.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩ_sub : Ω ⊆ R := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hfd_eq_on_Ω : ∀ p ∈ Ω, fderivWithin ℝ r R p = fderiv ℝ r p := fun p hp ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ_open.mem_nhds hp) hΩ_sub)
  have hfd_Ω_c1 : ContDiffOn ℝ 1 (fderiv ℝ r) Ω :=
    (hfd_c1.mono hΩ_sub).congr fun p hp ↦ (hfd_eq_on_Ω p hp).symm
  have h_on_Ω : ∀ p ∈ Ω, fderivWithin ℝ rs R p (0, 1) = fderivWithin ℝ rt R p (1, 0) := by
    intro p hp
    have hp_Ω : Ω ∈ 𝓝 p := hΩ_open.mem_nhds hp
    have hp_R : R ∈ 𝓝 p := Filter.mem_of_superset hp_Ω hΩ_sub
    have hr_at : ContDiffAt ℝ 2 r p := (hr.mono hΩ_sub).contDiffAt hp_Ω
    have hsymm : IsSymmSndFDerivAt ℝ r p := hr_at.isSymmSndFDerivAt (by simp)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ r) p :=
      (hfd_Ω_c1.differentiableOn one_ne_zero p hp).differentiableAt hp_Ω
    have hrs_ev : rs =ᶠ[𝓝 p] fun y ↦ fderiv ℝ r y (1, 0) := by
      filter_upwards [hp_Ω] with y hy
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L (1, 0))
        (hfd_eq_on_Ω y hy)
    have hrt_ev : rt =ᶠ[𝓝 p] fun y ↦ fderiv ℝ r y (0, 1) := by
      filter_upwards [hp_Ω] with y hy
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L (0, 1))
        (hfd_eq_on_Ω y hy)
    have hst : fderivWithin ℝ rs R p (0, 1) = fderiv ℝ (fderiv ℝ r) p (0, 1) (1, 0) := by
      rw [fderivWithin_of_mem_nhds hp_R, hrs_ev.fderiv_eq]
      have hc := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hfd_at.hasFDerivAt
      simpa [Function.comp_def] using congrArg
        (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L (0, 1)) hc.fderiv
    have hts : fderivWithin ℝ rt R p (1, 0) = fderiv ℝ (fderiv ℝ r) p (1, 0) (0, 1) := by
      rw [fderivWithin_of_mem_nhds hp_R, hrt_ev.fderiv_eq]
      have hc := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hfd_at.hasFDerivAt
      simpa [Function.comp_def] using congrArg
        (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L (1, 0)) hc.fderiv
    rw [hst, hts, hsymm.eq (0, 1) (1, 0)]
  have hcl : closure Ω = R := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hT.ne]
  intro q hq
  have hq_cl : q ∈ closure Ω := hcl.symm ▸ hq
  have _ : (𝓝[Ω] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq_cl
  have h1 : Tendsto (fun p ↦ fderivWithin ℝ rs R p (0, 1)) (𝓝[Ω] q)
      (nhds (fderivWithin ℝ rs R q (0, 1))) :=
    (hrs_st_cont q hq).mono_left (nhdsWithin_mono q hΩ_sub)
  have h2 : Tendsto (fun p ↦ fderivWithin ℝ rt R p (1, 0)) (𝓝[Ω] q)
      (nhds (fderivWithin ℝ rt R q (1, 0))) :=
    (hrt_ts_cont q hq).mono_left (nhdsWithin_mono q hΩ_sub)
  exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall h_on_Ω)) h2

private theorem smooth_stored_force_eq {E N₁ η a b T : ℝ}
    (hE : 0 < E) (hη : 0 ≤ η) (hab : a < b) (hT : 0 < T)
    {r n : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {N ν : ℝ × ℝ → ℝ}
    (hr_smooth : ContDiffOn ℝ 2 r (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hn_smooth : ContDiffOn ℝ 1 n (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hν_eq : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      ν q = ‖fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0)‖)
    (hν_pos : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, 0 < ν q)
    (hn_eq : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      n q = (N q / ν q) • fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0))
    (hN_gt : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, η < N q)
    (hconst_le : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, N q ≤ N₁ → ν q = N q / E)
    (hconst_ge : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, N₁ ≤ N q → ν q = N₁ / E) :
    ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      E * ⟪fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0),
          fderivWithin ℝ (fun p ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) p (1, 0))
            (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1)⟫_ℝ =
        ⟪n q, fderivWithin ℝ (fun p ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) p (1, 0))
          (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1)⟫_ℝ := by
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  let rs : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ fderivWithin ℝ r R p (1, 0)
  have hR_uniq : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hT
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ r R) R :=
    (h2 ▸ hr_smooth).fderivWithin hR_uniq (by norm_num)
  have hrs_c1 : ContDiffOn ℝ 1 rs R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).contDiff
      |>.comp_contDiffOn hfd_c1
  have hN_cont : ContinuousOn N R := by
    have h_inner_cont : ContinuousOn (fun p ↦ ⟪n p, rs p⟫_ℝ) R :=
      continuous_inner.comp_continuousOn (hn_smooth.continuousOn.prodMk hrs_c1.continuousOn)
    have hν_cont : ContinuousOn ν R :=
      (continuous_norm.comp_continuousOn hrs_c1.continuousOn).congr fun p hp ↦ hν_eq p hp
    have hdiv_cont : ContinuousOn (fun p ↦ ⟪n p, rs p⟫_ℝ / ν p) R :=
      h_inner_cont.div hν_cont fun p hp ↦ (hν_pos p hp).ne'
    refine hdiv_cont.congr fun p hp ↦ ?_
    have hν_ne : ν p ≠ 0 := (hν_pos p hp).ne'
    dsimp only
    rw [hn_eq p hp, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hν_eq p hp]
    field_simp [hν_ne]
  intro q hq
  by_cases hle : N q ≤ N₁
  · have hN_pos : 0 < N q := lt_of_le_of_lt hη (hN_gt q hq)
    have hratio : N q / ν q = E := by
      rw [hconst_le q hq hle]
      field_simp [hN_pos.ne', hE.ne']
    rw [hn_eq q hq, hratio, real_inner_smul_left]
  · have hlt : N₁ < N q := lt_of_not_ge hle
    have hev_gt : ∀ᶠ p in 𝓝[R] q, N₁ < N p :=
      (hN_cont q hq).eventually (Ioi_mem_nhds hlt)
    have hev_norm : (fun p ↦ ‖rs p‖ ^ 2) =ᶠ[𝓝[R] q] fun _ ↦ (N₁ / E) ^ 2 := by
      filter_upwards [eventually_mem_nhdsWithin, hev_gt] with p hp hNp
      rw [← hν_eq p hp, hconst_ge p hp hNp.le]
    have hderiv_zero : HasFDerivWithinAt (fun p ↦ ‖rs p‖ ^ 2) 0 R q :=
      (hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ × ℝ) ((N₁ / E) ^ 2) q R).congr_of_eventuallyEq
        hev_norm (by rw [← hν_eq q hq, hconst_ge q hq hlt.le])
    have hrs_diff : DifferentiableWithinAt ℝ rs R q :=
      hrs_c1.differentiableOn one_ne_zero q hq
    have hderiv_inner : HasFDerivWithinAt (fun p ↦ ‖rs p‖ ^ 2)
        (2 • (innerSL ℝ (rs q)).comp (fderivWithin ℝ rs R q)) R q :=
      hrs_diff.hasFDerivWithinAt.norm_sq
    have hfd_eq : 2 • (innerSL ℝ (rs q)).comp (fderivWithin ℝ rs R q) = 0 :=
      (hderiv_inner.fderivWithin (hR_uniq q hq)).symm.trans
        (hderiv_zero.fderivWithin (hR_uniq q hq))
    have happ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) hfd_eq
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at happ
    have hzero : ⟪rs q, fderivWithin ℝ rs R q (0, 1)⟫_ℝ = 0 := by linarith
    rw [hn_eq q hq, real_inner_smul_left, hzero, mul_zero, mul_zero]

/-- Smooth-motion 3D energy balance: for any `C²` string motion `r` and `C¹` contact force `n` on
`[a, b] × [0, T]` satisfying the stretch-limited constitutive law with `N > η` and the equation of
motion `γ r_{tt} = n_s`, the sum of kinetic and stored energy satisfies `K'(t) + E'(t) = P(t)` for
every `t ∈ [0, T]`. -/
theorem smooth_energy_balance {γ E N₁ η a b T : ℝ}
    (hE : 0 < E) (hη : 0 ≤ η) (hab : a < b) (hT : 0 < T)
    {r n : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {N ν : ℝ × ℝ → ℝ}
    (hr_smooth : ContDiffOn ℝ 2 r (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hn_smooth : ContDiffOn ℝ 1 n (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hν_eq : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      ν q = ‖fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0)‖)
    (hν_pos : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, 0 < ν q)
    (hn_eq : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      n q = (N q / ν q) • fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0))
    (hN_gt : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, η < N q)
    (hconst_le : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, N q ≤ N₁ → ν q = N q / E)
    (hconst_ge : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T, N₁ ≤ N q → ν q = N₁ / E)
    (hmotion : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc 0 T,
      γ • fderivWithin ℝ (fun p ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) p (0, 1))
          (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1) =
        fderivWithin ℝ n (Set.Icc a b ×ˢ Set.Icc 0 T) q (1, 0)) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun τ ↦ kineticEnergy3D γ a b
            (fun q ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1)) τ +
          storedEnergy3D E N₁ a b N ν τ)
        (power3D a b n
          (fun q ↦ fderivWithin ℝ r (Set.Icc a b ×ˢ Set.Icc 0 T) q (0, 1)) t)
        (Set.Icc 0 T) t := by
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  let rs : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ r R q (1, 0)
  let rt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ r R q (0, 1)
  let rst : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ rs R q (0, 1)
  let rts : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ rt R q (1, 0)
  let rtt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ rt R q (0, 1)
  let ns : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ fderivWithin ℝ n R q (1, 0)
  have hR_uniq : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hT
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ r R) R :=
    (h2 ▸ hr_smooth).fderivWithin hR_uniq (by norm_num)
  have hrs_c1 : ContDiffOn ℝ 1 rs R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).contDiff
      |>.comp_contDiffOn hfd_c1
  have hrt_c1 : ContDiffOn ℝ 1 rt R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((0 : ℝ), (1 : ℝ))).contDiff
      |>.comp_contDiffOn hfd_c1
  have hrst_cont : ContinuousOn rst R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((0 : ℝ), (1 : ℝ))).continuous
      |>.comp_continuousOn (hrs_c1.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hrts_cont : ContinuousOn rts R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).continuous
      |>.comp_continuousOn (hrt_c1.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hrtt_cont : ContinuousOn rtt R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((0 : ℝ), (1 : ℝ))).continuous
      |>.comp_continuousOn (hrt_c1.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hns_cont : ContinuousOn ns R :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ((1 : ℝ), (0 : ℝ))).continuous
      |>.comp_continuousOn (hn_smooth.fderivWithin (m := 0) hR_uniq (by norm_num)).continuousOn
  have hsymm : ∀ q ∈ R, rst q = rts q := rect_mixed_fderivWithin_symm hab hT hr_smooth
  have hforce : ∀ q ∈ R, E * ⟪rs q, rst q⟫_ℝ = ⟪n q, rst q⟫_ℝ :=
    smooth_stored_force_eq hE hη hab hT hr_smooth hn_smooth hν_eq hν_pos hn_eq hN_gt
      hconst_le hconst_ge
  have hslice_t_rt : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ rt (s, τ)) (rtt (s, t)) (Set.Icc 0 T) t := by
    intro s hs t ht
    have hmaps : MapsTo (fun τ ↦ (s, τ)) (Set.Icc 0 T) R := fun τ hτ ↦ ⟨hs, hτ⟩
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 T) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 T) s).prodMk (hasDerivWithinAt_id t (Set.Icc 0 T))
    exact (hrt_c1.differentiableOn one_ne_zero (s, t) ⟨hs, ht⟩)
      |>.hasFDerivWithinAt.comp_hasDerivWithinAt t hline hmaps
  have hslice_t_rs : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ rs (s, τ)) (rst (s, t)) (Set.Icc 0 T) t := by
    intro s hs t ht
    have hmaps : MapsTo (fun τ ↦ (s, τ)) (Set.Icc 0 T) R := fun τ hτ ↦ ⟨hs, hτ⟩
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 T) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 T) s).prodMk (hasDerivWithinAt_id t (Set.Icc 0 T))
    exact (hrs_c1.differentiableOn one_ne_zero (s, t) ⟨hs, ht⟩)
      |>.hasFDerivWithinAt.comp_hasDerivWithinAt t hline hmaps
  have hF_K_cont : ContinuousOn (Function.uncurry fun s t ↦ (γ / 2) * ‖rt (s, t)‖ ^ 2) R :=
    continuousOn_const.mul ((continuous_norm.comp_continuousOn hrt_c1.continuousOn).pow 2)
  have hFt_K_cont : ContinuousOn (Function.uncurry fun s t ↦ γ * ⟪rt (s, t), rtt (s, t)⟫_ℝ) R :=
    continuousOn_const.mul
      (continuous_inner.comp_continuousOn (hrt_c1.continuousOn.prodMk hrtt_cont))
  have hF_E_cont : ContinuousOn (Function.uncurry fun s t ↦ (E / 2) * ‖rs (s, t)‖ ^ 2) R :=
    continuousOn_const.mul ((continuous_norm.comp_continuousOn hrs_c1.continuousOn).pow 2)
  have hFt_E_cont : ContinuousOn (Function.uncurry fun s t ↦ E * ⟪rs (s, t), rst (s, t)⟫_ℝ) R :=
    continuousOn_const.mul
      (continuous_inner.comp_continuousOn (hrs_c1.continuousOn.prodMk hrst_cont))
  have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have hstored_eq : ∀ τ ∈ Set.Icc 0 T,
      storedEnergy3D E N₁ a b N ν τ = ∫ s in a..b, (E / 2) * ‖rs (s, τ)‖ ^ 2 := by
    intro τ hτ
    rw [storedEnergy3D_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hq : (s, τ) ∈ R := ⟨hs, hτ⟩
    by_cases hle : N (s, τ) ≤ N₁
    · rw [storedEnergyDensity_of_le _ _ _ _ hle, hν_eq (s, τ) hq]
    · have hlt : N₁ < N (s, τ) := lt_of_not_ge hle
      rw [storedEnergyDensity_of_gt _ _ _ _ hlt, ← hconst_ge (s, τ) hq hlt.le, hν_eq (s, τ) hq]
  intro t ht
  have hK_deriv : HasDerivWithinAt (kineticEnergy3D γ a b rt)
      (∫ s in a..b, γ * ⟪rt (s, t), rtt (s, t)⟫_ℝ) (Set.Icc 0 T) t := by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      hF_K_cont hFt_K_cont
      (fun s hs τ hτ ↦ by
        have hd := ((hslice_t_rt s hs τ hτ).norm_sq).const_mul (γ / 2)
        exact hd.congr_deriv (by ring))
      ⟨le_rfl, hab.le⟩ ht (Eventually.of_forall fun _ ↦ hb_mem)
      (hasDerivWithinAt_const t (Set.Icc 0 T) b)
    refine (hleib.congr (fun τ _ ↦ (kineticEnergy3D_def γ a b rt τ).symm)
      (kineticEnergy3D_def γ a b rt t).symm).congr_deriv ?_
    simp
  have hE_deriv : HasDerivWithinAt (storedEnergy3D E N₁ a b N ν)
      (∫ s in a..b, E * ⟪rs (s, t), rst (s, t)⟫_ℝ) (Set.Icc 0 T) t := by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      hF_E_cont hFt_E_cont
      (fun s hs τ hτ ↦ by
        have hd := ((hslice_t_rs s hs τ hτ).norm_sq).const_mul (E / 2)
        exact hd.congr_deriv (by ring))
      ⟨le_rfl, hab.le⟩ ht (Eventually.of_forall fun _ ↦ hb_mem)
      (hasDerivWithinAt_const t (Set.Icc 0 T) b)
    refine (hleib.congr (fun τ hτ ↦ hstored_eq τ hτ)
      (hstored_eq t ht)).congr_deriv ?_
    simp
  have hsum := hK_deriv.add hE_deriv
  refine hsum.congr_deriv ?_
  have hint1 : IntervalIntegrable (fun s ↦ γ * ⟪rt (s, t), rtt (s, t)⟫_ℝ)
      MeasureTheory.volume a b :=
    ((intervalIntegral.continuousOn_slice_left hFt_K_cont ht).mono
      (Set.uIcc_of_le hab.le ▸ Subset.rfl)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ E * ⟪rs (s, t), rst (s, t)⟫_ℝ)
      MeasureTheory.volume a b :=
    ((intervalIntegral.continuousOn_slice_left hFt_E_cont ht).mono
      (Set.uIcc_of_le hab.le ▸ Subset.rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add hint1 hint2]
  have hcongr : Set.EqOn
      (fun s ↦ γ * ⟪rt (s, t), rtt (s, t)⟫_ℝ + E * ⟪rs (s, t), rst (s, t)⟫_ℝ)
      (fun s ↦ ⟪n (s, t), rts (s, t)⟫_ℝ + ⟪ns (s, t), rt (s, t)⟫_ℝ)
      (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab.le] at hs
    have hq : (s, t) ∈ R := ⟨hs, ht⟩
    have hm : γ • rtt (s, t) = ns (s, t) := hmotion (s, t) hq
    have h1 : γ * ⟪rt (s, t), rtt (s, t)⟫_ℝ = ⟪ns (s, t), rt (s, t)⟫_ℝ := by
      rw [← real_inner_smul_right, hm, real_inner_comm]
    have h2' : E * ⟪rs (s, t), rst (s, t)⟫_ℝ = ⟪n (s, t), rts (s, t)⟫_ℝ := by
      rw [hforce (s, t) hq, hsymm (s, t) hq]
    dsimp only
    rw [h1, h2', add_comm]
  rw [intervalIntegral.integral_congr hcongr]
  have h_prod_cont : ContinuousOn (fun s ↦ ⟪n (s, t), rt (s, t)⟫_ℝ) (Set.Icc a b) :=
    continuous_inner.comp_continuousOn
      ((hn_smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, ht⟩).prodMk
        (hrt_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, ht⟩))
  have h_prod_deriv : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun x ↦ ⟪n (x, t), rt (x, t)⟫_ℝ)
        (⟪n (s, t), rts (s, t)⟫_ℝ + ⟪ns (s, t), rt (s, t)⟫_ℝ) s := by
    intro s hs
    have hs_nhds : Set.Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hs_mem : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have hmaps : MapsTo (fun x ↦ (x, t)) (Set.Icc a b) R := fun x hx ↦ ⟨hx, ht⟩
    have hline : HasDerivWithinAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc a b) s :=
      (hasDerivWithinAt_id s (Set.Icc a b)).prodMk (hasDerivWithinAt_const s (Set.Icc a b) t)
    have hn_d : HasDerivAt (fun x ↦ n (x, t)) (ns (s, t)) s :=
      (((hn_smooth.differentiableOn one_ne_zero (s, t) ⟨hs_mem, ht⟩)
        |>.hasFDerivWithinAt.comp_hasDerivWithinAt s hline hmaps).hasDerivAt
        hs_nhds).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hrt_d : HasDerivAt (fun x ↦ rt (x, t)) (rts (s, t)) s :=
      (((hrt_c1.differentiableOn one_ne_zero (s, t) ⟨hs_mem, ht⟩)
        |>.hasFDerivWithinAt.comp_hasDerivWithinAt s hline hmaps).hasDerivAt
        hs_nhds).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hn_d.inner ℝ hrt_d
  have h_int_cont : ContinuousOn
      (fun s ↦ ⟪n (s, t), rts (s, t)⟫_ℝ + ⟪ns (s, t), rt (s, t)⟫_ℝ) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s ↦ ⟪n (s, t), rts (s, t)⟫_ℝ) (Set.Icc a b) :=
      continuous_inner.comp_continuousOn
        ((hn_smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ht⟩).prodMk
          (hrts_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht⟩))
    have h2 : ContinuousOn (fun s ↦ ⟪ns (s, t), rt (s, t)⟫_ℝ) (Set.Icc a b) :=
      continuous_inner.comp_continuousOn
        ((hns_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht⟩).prodMk
          (hrt_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ht⟩))
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le h_prod_cont h_prod_deriv
    (h_int_cont.mono (Set.uIcc_of_le hab.le ▸ Subset.rfl)).intervalIntegrable, power3D_def]

/-! ### 2. Energy Dissipation Across the Shock Front (Section 3.3, Proposition 3.5) -/

/-- Kinetic energy `K(t) = ∫_{σ(t)}^b (1 / 2) (χ_t(s, t))^2 ds` of the material segment
`[a, b]` (since `χ_t = 0` on `[a, σ(t))`) in normalized units `γ = E = 1`. -/
noncomputable def segmentKineticEnergy (b : ℝ) (σ : ℝ → ℝ) (T : ℝ)
    (χ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (σ t)..b, (1 / 2 : ℝ) * (partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t)) ^ 2

/-- Unfolding lemma for `segmentKineticEnergy`. -/
theorem segmentKineticEnergy_def (b : ℝ) (σ : ℝ → ℝ) (T : ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) :
    segmentKineticEnergy b σ T χ t =
      ∫ s in (σ t)..b, (1 / 2 : ℝ) * (partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t)) ^ 2 :=
  (rfl)

/-- Stored energy `E(t) = ∫_a^{σ(t)} (1 / 2) N₁^2 ds + ∫_{σ(t)}^b (1 / 2) N(s, t)^2 ds`
of the material segment `[a, b]` in normalized units `γ = E = 1`. -/
noncomputable def segmentStoredEnergy (p : StringParams) (a b : ℝ) (σ : ℝ → ℝ)
    (N : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ _ in a..(σ t), (1 / 2 : ℝ) * p.N₁ ^ 2) + ∫ s in (σ t)..b, (1 / 2 : ℝ) * (N (s, t)) ^ 2

/-- Unfolding lemma for `segmentStoredEnergy`. -/
theorem segmentStoredEnergy_def (p : StringParams) (a b : ℝ) (σ : ℝ → ℝ)
    (N : ℝ × ℝ → ℝ) (t : ℝ) :
    segmentStoredEnergy p a b σ N t =
      (∫ _ in a..(σ t), (1 / 2 : ℝ) * p.N₁ ^ 2) +
        ∫ s in (σ t)..b, (1 / 2 : ℝ) * (N (s, t)) ^ 2 :=
  (rfl)

/-- Total mechanical energy `K(t) + E(t)` of the material segment `[a, b]`. -/
noncomputable def segmentTotalEnergy (p : StringParams) (a b : ℝ) (σ : ℝ → ℝ) (T : ℝ)
    (χ N : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  segmentKineticEnergy b σ T χ t + segmentStoredEnergy p a b σ N t

/-- Unfolding lemma for `segmentTotalEnergy`. -/
theorem segmentTotalEnergy_def (p : StringParams) (a b : ℝ) (σ : ℝ → ℝ) (T : ℝ)
    (χ N : ℝ × ℝ → ℝ) (t : ℝ) :
    segmentTotalEnergy p a b σ T χ N t =
      segmentKineticEnergy b σ T χ t + segmentStoredEnergy p a b σ N t := (rfl)

/-- Total power `P(t) = N(b, t) χ_t(b, t)` exerted by the tensile forces on `[a, b]`
(since `χ_t(a, t) = 0` on the inextensible segment `[0, σ(t))`). -/
noncomputable def segmentPower (σ : ℝ → ℝ) (T : ℝ) (χ N : ℝ × ℝ → ℝ) (b t : ℝ) : ℝ :=
  N (b, t) * partialT (extensibleRegion σ (Set.Icc 0 T)) χ (b, t)

/-- Unfolding lemma for `segmentPower`. -/
theorem segmentPower_def (σ : ℝ → ℝ) (T : ℝ) (χ N : ℝ × ℝ → ℝ) (b t : ℝ) :
    segmentPower σ T χ N b t =
      N (b, t) * partialT (extensibleRegion σ (Set.Icc 0 T)) χ (b, t) := (rfl)

/-- Total heat power `Q(t) = -(σ'(t) / 2) (N₁ - N(σ(t)^+, t))^2 ((σ'(t))^2 - 1)`
dissipated across the shock front `σ(t)`. -/
noncomputable def heatPower (p : StringParams) (σ : ℝ → ℝ) (T : ℝ)
    (N : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  -(derivWithin σ (Set.Icc 0 T) t / 2) * (p.N₁ - N (σ t, t)) ^ 2 *
    ((derivWithin σ (Set.Icc 0 T) t) ^ 2 - 1)

/-- Unfolding lemma for `heatPower`. -/
theorem heatPower_def (p : StringParams) (σ : ℝ → ℝ) (T : ℝ) (N : ℝ × ℝ → ℝ) (t : ℝ) :
    heatPower p σ T N t =
      -(derivWithin σ (Set.Icc 0 T) t / 2) * (p.N₁ - N (σ t, t)) ^ 2 *
        ((derivWithin σ (Set.Icc 0 T) t) ^ 2 - 1) := (rfl)

namespace IsShockSolutionOn

/-- For any classical shock solution on `[0, T]` and `a ∈ (0, σ(t))` on `[0, T]`, the
configuration `χ(a, ·)` is constant on `[0, T]` and the inextensible-region temporal partial
derivative `∂_t χ(a, t)` vanishes. -/
theorem partialT_inextensible_eq_zero {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T a : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (ha : 0 < a) (hσ_gt : ∀ t ∈ Set.Icc 0 T, a < σ t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    partialT (inextensibleRegion σ (Set.Icc 0 T)) χ (a, t) = 0 ∧
      HasDerivWithinAt (fun τ ↦ χ (a, τ)) 0 (Set.Icc 0 T) t := by
  have hconst_time : HasDerivWithinAt (fun τ ↦ χ (a, τ)) 0 (Set.Icc 0 T) t := by
    refine (hasDerivWithinAt_const t (Set.Icc 0 T) (p.N₁ * a)).congr ?_ ?_
    · intro τ hτ
      exact hsol.hχ_inext τ hτ a ⟨ha.le, (hσ_gt τ hτ).le⟩
    · exact hsol.hχ_inext t ht a ⟨ha.le, (hσ_gt t ht).le⟩
  have hσ_cont : ContinuousOn σ (Set.Icc 0 T) := hsol.hσ_smooth.continuousOn
  have hgap : ∀ᶠ τ in 𝓝[Set.Icc 0 T] t, (σ t + a) / 2 < σ τ :=
    (hσ_cont t ht).eventually (Ioi_mem_nhds (by linarith [hσ_gt t ht]))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgap
  obtain ⟨δ, hδ_pos, hδ⟩ := hgap
  let U : Set (ℝ × ℝ) :=
    Set.Ioo (a / 2) ((σ t + a) / 2) ×ˢ (Set.Icc 0 T ∩ Set.Ioo (t - δ) (t + δ))
  have ha_mem : a ∈ Set.Ioo (a / 2) ((σ t + a) / 2) :=
    ⟨by linarith, by linarith [hσ_gt t ht]⟩
  have ht_mem : t ∈ Set.Icc 0 T ∩ Set.Ioo (t - δ) (t + δ) :=
    ⟨ht, by linarith, by linarith⟩
  have hU_sub : U ⊆ inextensibleRegion σ (Set.Icc 0 T) := by
    rintro ⟨x, τ⟩ ⟨hx, hτ, hτ_ball⟩
    rw [mem_inextensibleRegion]
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ_ball.1], by linarith [hτ_ball.2]⟩
    have hσ_lb := hδ hdist hτ
    exact ⟨hτ, by linarith [hx.1], by linarith [hx.2]⟩
  have hU_uniq : UniqueDiffWithinAt ℝ U (a, t) := by
    have h1 : UniqueDiffWithinAt ℝ (Set.Ioo (a / 2) ((σ t + a) / 2)) a :=
      isOpen_Ioo.uniqueDiffWithinAt ha_mem
    have hIcc_uniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t :=
      uniqueDiffOn_Icc hsol.hT_pos t ht
    have h_nhds_le : 𝓝[Set.Icc 0 T] t ≤ 𝓝[Set.Icc 0 T ∩ Set.Ioo (t - δ) (t + δ)] t :=
      nhdsWithin_le_iff.mpr (inter_mem_nhdsWithin (Set.Icc 0 T)
        (Ioo_mem_nhds (by linarith) (by linarith)))
    have h2 : UniqueDiffWithinAt ℝ (Set.Icc 0 T ∩ Set.Ioo (t - δ) (t + δ)) t :=
      hIcc_uniq.mono_nhds h_nhds_le
    exact h1.prod h2
  have hInext_uniq : UniqueDiffWithinAt ℝ (inextensibleRegion σ (Set.Icc 0 T)) (a, t) :=
    hU_uniq.mono hU_sub
  have hev_eq : (fun q : ℝ × ℝ ↦ p.N₁ * q.1) =ᶠ[𝓝[inextensibleRegion σ (Set.Icc 0 T)] (a, t)]
      χ :=
    eventually_nhdsWithin_of_forall fun ⟨x, τ⟩ hI ↦ by
      rw [mem_inextensibleRegion] at hI
      exact (hsol.hχ_inext τ hI.1 x hI.2).symm
  have hlin_fd : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ p.N₁ * q.1)
      (p.N₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) (inextensibleRegion σ (Set.Icc 0 T)) (a, t) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul p.N₁).hasFDerivWithinAt
  have hχ_fd : HasFDerivWithinAt χ (p.N₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (inextensibleRegion σ (Set.Icc 0 T)) (a, t) :=
    hlin_fd.congr_of_eventuallyEq hev_eq.symm (hsol.hχ_inext t ht a ⟨ha.le, (hσ_gt t ht).le⟩)
  refine ⟨?_, hconst_time⟩
  rw [partialT_def, hχ_fd.fderivWithin hInext_uniq]
  simp

/-- Power balance identity `N(b, t) χ_t(b, t) - N(a, t) χ_t(a, t) = segmentPower σ T χ N b t`
when `a ∈ (0, σ(t))`. -/
theorem segmentPower_eq_sub_inextensible {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T a b : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (ha : 0 < a) (hσ_gt : ∀ t ∈ Set.Icc 0 T, a < σ t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    N (b, t) * partialT (extensibleRegion σ (Set.Icc 0 T)) χ (b, t) -
        N (a, t) * partialT (inextensibleRegion σ (Set.Icc 0 T)) χ (a, t) =
      segmentPower σ T χ N b t := by
  rw [(hsol.partialT_inextensible_eq_zero ha hσ_gt ht).1, mul_zero, sub_zero, segmentPower_def]

/-- Rankine–Hugoniot factorization of the heat dissipation rate: for `a ∈ [0, σ(t))`,
`-Q(t) = (σ'(t) / 2) (N₁ - N(σ(t)^+, t)) (N(a, t) - N₁)`. -/
theorem neg_heatPower_eq_rankineHugoniot {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T a : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (ha : 0 ≤ a) (hσ_gt : ∀ t ∈ Set.Icc 0 T, a < σ t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    -heatPower p σ T N t =
      (derivWithin σ (Set.Icc 0 T) t / 2) * (p.N₁ - N (σ t, t)) * (N (a, t) - p.N₁) := by
  rw [heatPower_def, hsol.hN_inext t ht a ⟨ha, hσ_gt t ht⟩]
  ring

end IsShockSolutionOn

/-- Proposition 3.5 (`p:diss`, `LongMotionSLStrings2.tex:1121-1136`): mechanical energy
dissipation across a shock front; for any classical shock solution `(χ, N)` on `[0, T]` with shock
front `σ` and any material segment `[a, b] ⊂ (0, ∞)` satisfying `a < σ(t) < b` for all
`t ∈ [0, T]`, the total mechanical energy satisfies `K'(t) + E'(t) = P(t) + Q(t)` with
`P(t) = N(b, t) χ_t(b, t) - N(a, t) χ_t(a, t) = N(b, t) χ_t(b, t)` and `Q(t) < 0`. -/
theorem dissipation_energy_balance {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T a b : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (ha : 0 < a) (hσ_in : ∀ t ∈ Set.Icc 0 T, a < σ t ∧ σ t < b) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (segmentTotalEnergy p a b σ T χ N)
        (segmentPower σ T χ N b t + heatPower p σ T N t) (Set.Icc 0 T) t ∧
      (N (b, t) * partialT (extensibleRegion σ (Set.Icc 0 T)) χ (b, t) -
        N (a, t) * partialT (inextensibleRegion σ (Set.Icc 0 T)) χ (a, t) =
          segmentPower σ T χ N b t ∧
        HasDerivWithinAt (fun τ ↦ χ (a, τ)) 0 (Set.Icc 0 T) t) ∧
      heatPower p σ T N t < 0 := by
  let bar : ℝ × ℝ → ℝ := barChi χ₀ χ₁ σ₀
  have hbar2 : ContDiff ℝ 2 bar := contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ bar) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  let u : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ bar q (0, 1)
  let v : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ bar q (1, 0)
  have hu_c1 : ContDiff ℝ 1 u :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1
  have hv_c1 : ContDiff ℝ 1 v :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1
  let ut : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u q (0, 1)
  let us : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u q (1, 0)
  let vt : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ v q (0, 1)
  let vs : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ v q (1, 0)
  have hut_cont : Continuous ut :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hu_c1.fderiv_right (m := 0) le_rfl).continuous)
  have hus_cont : Continuous us :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hu_c1.fderiv_right (m := 0) le_rfl).continuous)
  have hvt_cont : Continuous vt :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hv_c1.fderiv_right (m := 0) le_rfl).continuous)
  have hvs_cont : Continuous vs :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hv_c1.fderiv_right (m := 0) le_rfl).continuous)
  have hwave_uv : ∀ s t : ℝ, ut (s, t) = vs (s, t) := fun s t ↦
    barChi_wave_fderiv hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁ s t
  have hsymm_uv : ∀ s t : ℝ, us (s, t) = vt (s, t) := fun s t ↦
    fderiv_fderiv_barChi_zero_one_one_zero hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁
  have hK_eq : ∀ t ∈ Set.Icc 0 T,
      segmentKineticEnergy b σ T χ t = ∫ s in (σ t)..b, (1 / 2 : ℝ) * u (s, t) ^ 2 := by
    intro t ht
    rw [segmentKineticEnergy_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (hσ_in t ht).2.le] at hs
    have hq : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨ht, hs.1⟩
    rw [hsol.partialT_eq_barChi hq]
  have hE_ex_eq : ∀ t ∈ Set.Icc 0 T,
      (∫ s in (σ t)..b, (1 / 2 : ℝ) * (N (s, t)) ^ 2) =
        ∫ s in (σ t)..b, (1 / 2 : ℝ) * v (s, t) ^ 2 := by
    intro t ht
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (hσ_in t ht).2.le] at hs
    have hq : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨ht, hs.1⟩
    rw [hsol.hN_eq (s, t) hq, hsol.partialS_eq_barChi hq]
  have hu_t_deriv : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * u (s, τ) ^ 2)
        (u (s, t) * ut (s, t)) (Set.Icc 0 T) t := by
    intro s _ t _
    have hline : HasDerivAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hud : HasDerivAt (fun τ ↦ u (s, τ)) (ut (s, t)) t := by
      simpa [Function.comp_def] using
        ((hu_c1.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t hline)
    have hsq := ((hud.pow 2).const_mul (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Icc 0 T)
    exact hsq.congr_deriv (by simp; ring)
  have hv_t_deriv : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * v (s, τ) ^ 2)
        (v (s, t) * vt (s, t)) (Set.Icc 0 T) t := by
    intro s _ t _
    have hline : HasDerivAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hvd : HasDerivAt (fun τ ↦ v (s, τ)) (vt (s, t)) t := by
      simpa [Function.comp_def] using
        ((hv_c1.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t hline)
    have hsq := ((hvd.pow 2).const_mul (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Icc 0 T)
    exact hsq.congr_deriv (by simp; ring)
  have hFu_cont : ContinuousOn (Function.uncurry fun s t ↦ (1 / 2 : ℝ) * u (s, t) ^ 2)
      (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (continuous_const.mul (hu_c1.continuous.pow 2)).continuousOn
  have hFut_cont : ContinuousOn (Function.uncurry fun s t ↦ u (s, t) * ut (s, t))
      (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (hu_c1.continuous.mul hut_cont).continuousOn
  have hFv_cont : ContinuousOn (Function.uncurry fun s t ↦ (1 / 2 : ℝ) * v (s, t) ^ 2)
      (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (continuous_const.mul (hv_c1.continuous.pow 2)).continuousOn
  have hFvt_cont : ContinuousOn (Function.uncurry fun s t ↦ v (s, t) * vt (s, t))
      (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (hv_c1.continuous.mul hvt_cont).continuousOn
  intro t ht
  have hσt := hσ_in t ht
  have hb_mem : b ∈ Set.Icc a b := ⟨hσt.1.le.trans hσt.2.le, le_rfl⟩
  have hσ_mem_nhds : ∀ᶠ τ in 𝓝[Set.Icc 0 T] t, σ τ ∈ Set.Icc a b := by
    filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    exact ⟨(hσ_in τ hτ).1.le, (hσ_in τ hτ).2.le⟩
  have hσ_deriv : HasDerivWithinAt σ (derivWithin σ (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
    ((hsol.hσ_smooth.of_le (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hK_deriv : HasDerivWithinAt (segmentKineticEnergy b σ T χ)
      (-((1 / 2 : ℝ) * u (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
        ∫ s in (σ t)..b, u (s, t) * ut (s, t)) (Set.Icc 0 T) t := by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
      hFu_cont hFut_cont hu_t_deriv hb_mem ht hσ_mem_nhds hσ_deriv
    exact hleib.congr (fun τ hτ ↦ hK_eq τ hτ) (hK_eq t ht)
  have hE_in_deriv : HasDerivWithinAt (fun τ ↦ ∫ _ in a..(σ τ), (1 / 2 : ℝ) * p.N₁ ^ 2)
      (derivWithin σ (Set.Icc 0 T) t * ((1 / 2 : ℝ) * p.N₁ ^ 2)) (Set.Icc 0 T) t := by
    have hlin := (hσ_deriv.sub_const a).mul_const ((1 / 2 : ℝ) * p.N₁ ^ 2)
    refine hlin.congr (fun τ _ ↦ ?_) ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  have hE_ex_deriv : HasDerivWithinAt (fun τ ↦ ∫ s in (σ τ)..b, (1 / 2 : ℝ) * (N (s, τ)) ^ 2)
      (-((1 / 2 : ℝ) * v (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
        ∫ s in (σ t)..b, v (s, t) * vt (s, t)) (Set.Icc 0 T) t := by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
      hFv_cont hFvt_cont hv_t_deriv hb_mem ht hσ_mem_nhds hσ_deriv
    exact hleib.congr (fun τ hτ ↦ hE_ex_eq τ hτ) (hE_ex_eq t ht)
  have htot_deriv : HasDerivWithinAt (segmentTotalEnergy p a b σ T χ N)
      (segmentPower σ T χ N b t + heatPower p σ T N t) (Set.Icc 0 T) t := by
    have hsum := hK_deriv.add (hE_in_deriv.add hE_ex_deriv)
    refine (hsum.congr (fun τ _ ↦ rfl) rfl).congr_deriv ?_
    have hint_u : IntervalIntegrable (fun s ↦ u (s, t) * ut (s, t))
        MeasureTheory.volume (σ t) b :=
      (hu_c1.continuous.mul hut_cont).comp
        (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _
    have hint_v : IntervalIntegrable (fun s ↦ v (s, t) * vt (s, t))
        MeasureTheory.volume (σ t) b :=
      (hv_c1.continuous.mul hvt_cont).comp
        (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _
    have hadd_int : (∫ s in (σ t)..b, u (s, t) * ut (s, t)) +
        (∫ s in (σ t)..b, v (s, t) * vt (s, t)) =
        u (b, t) * v (b, t) - u (σ t, t) * v (σ t, t) := by
      rw [← intervalIntegral.integral_add hint_u hint_v]
      have hcongr : Set.EqOn (fun s ↦ u (s, t) * ut (s, t) + v (s, t) * vt (s, t))
          (fun s ↦ us (s, t) * v (s, t) + u (s, t) * vs (s, t)) (Set.uIcc (σ t) b) := by
        intro s _
        dsimp only
        rw [hwave_uv s t, hsymm_uv s t]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ u (s, t) * v (s, t)) (fun s _ ↦ ?_) ?_
      · have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
        have hus_d : HasDerivAt (fun x ↦ u (x, t)) (us (s, t)) s := by
          simpa [Function.comp_def] using
            ((hu_c1.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s hline)
        have hvs_d : HasDerivAt (fun x ↦ v (x, t)) (vs (s, t)) s := by
          simpa [Function.comp_def] using
            ((hv_c1.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s hline)
        exact hus_d.mul hvs_d
      · exact ((hus_cont.mul hv_c1.continuous).add (hu_c1.continuous.mul hvs_cont)).comp
          (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _
    have hq_b : (b, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨ht, hσt.2.le⟩
    have hq_σ : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨ht, le_rfl⟩
    have hub : u (b, t) = partialT (extensibleRegion σ (Set.Icc 0 T)) χ (b, t) :=
      (hsol.partialT_eq_barChi hq_b).symm
    have hvb : v (b, t) = N (b, t) := by
      rw [hsol.hN_eq (b, t) hq_b, hsol.partialS_eq_barChi hq_b]
    have hvσ : v (σ t, t) = N (σ t, t) := by
      rw [hsol.hN_eq (σ t, t) hq_σ, hsol.partialS_eq_barChi hq_σ]
    have huσ : u (σ t, t) = derivWithin σ (Set.Icc 0 T) t * (p.N₁ - N (σ t, t)) := by
      have hne : p.N₁ - N (σ t, t) ≠ 0 :=
        sub_ne_zero.mpr (hsol.hN_bounds (σ t, t) hq_σ).2.ne'
      have hd := hsol.hσ_deriv t ht
      rw [hsol.partialT_eq_barChi hq_σ] at hd
      change derivWithin σ (Set.Icc 0 T) t = u (σ t, t) / (p.N₁ - N (σ t, t)) at hd
      rw [hd]
      field_simp [hne]
    calc (-((1 / 2 : ℝ) * u (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
            ∫ s in (σ t)..b, u (s, t) * ut (s, t)) +
          (derivWithin σ (Set.Icc 0 T) t * ((1 / 2 : ℝ) * p.N₁ ^ 2) +
            (-((1 / 2 : ℝ) * v (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
              ∫ s in (σ t)..b, v (s, t) * vt (s, t)))
        = -((1 / 2 : ℝ) * u (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
            derivWithin σ (Set.Icc 0 T) t * ((1 / 2 : ℝ) * p.N₁ ^ 2) -
            (1 / 2 : ℝ) * v (σ t, t) ^ 2 * derivWithin σ (Set.Icc 0 T) t +
            ((∫ s in (σ t)..b, u (s, t) * ut (s, t)) +
              ∫ s in (σ t)..b, v (s, t) * vt (s, t)) := by ring
      _ = -((1 / 2 : ℝ) * u (σ t, t) ^ 2) * derivWithin σ (Set.Icc 0 T) t +
            derivWithin σ (Set.Icc 0 T) t * ((1 / 2 : ℝ) * p.N₁ ^ 2) -
            (1 / 2 : ℝ) * v (σ t, t) ^ 2 * derivWithin σ (Set.Icc 0 T) t +
            (u (b, t) * v (b, t) - u (σ t, t) * v (σ t, t)) := by rw [hadd_int]
      _ = segmentPower σ T χ N b t + heatPower p σ T N t := by
          rw [segmentPower_def, heatPower_def, hub, hvb, hvσ, huσ]
          ring
  have hQ_neg : heatPower p σ T N t < 0 := by
    rw [heatPower_def]
    have hq_σ : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨ht, le_rfl⟩
    have hσ'_gt : 1 < derivWithin σ (Set.Icc 0 T) t := hsol.hσ_deriv_gt_one t ht
    have hσ'_pos : 0 < derivWithin σ (Set.Icc 0 T) t / 2 := by linarith
    have hsq_pos : 0 < (p.N₁ - N (σ t, t)) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (hsol.hN_bounds (σ t, t) hq_σ).2)
    have hspeed_sq : 0 < (derivWithin σ (Set.Icc 0 T) t) ^ 2 - 1 := by nlinarith
    have hprod : 0 < (derivWithin σ (Set.Icc 0 T) t / 2) * (p.N₁ - N (σ t, t)) ^ 2 *
        ((derivWithin σ (Set.Icc 0 T) t) ^ 2 - 1) :=
      mul_pos (mul_pos hσ'_pos hsq_pos) hspeed_sq
    linarith
  have hinext := hsol.partialT_inextensible_eq_zero ha (fun τ hτ ↦ (hσ_in τ hτ).1) ht
  refine ⟨htot_deriv, ⟨?_, hinext.2⟩, hQ_neg⟩
  exact hsol.segmentPower_eq_sub_inextensible ha (fun τ hτ ↦ (hσ_in τ hτ).1) ht

/-! ### 3. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `smooth_energy_balance`: uniform constant-velocity motion
`r(s, t) = (s + t) e₀` on `[0, 1] × [0, 1]`. -/
theorem smooth_energy_balance_nonvacuous :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun τ ↦ kineticEnergy3D 1 0 1 (fun q ↦ fderivWithin ℝ
            (fun p : ℝ × ℝ ↦ (p.1 + p.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1) q (0, 1)) τ +
          storedEnergy3D 1 2 0 1 (fun _ ↦ 1) (fun _ ↦ 1) τ)
        (power3D 0 1 (fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (fun q ↦ fderivWithin ℝ
            (fun p : ℝ × ℝ ↦ (p.1 + p.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1) q (0, 1)) t)
        (Set.Icc 0 1) t := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let R : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  let r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ (p.1 + p.2) • e₀
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₀
  have hR : UniqueDiffOn ℝ R := rect_uniqueDiffOn one_pos one_pos
  have hr_fd : ∀ q ∈ R, fderivWithin ℝ r R q = L := fun q hq ↦
    (((hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))).smul_const e₀).hasFDerivWithinAt
      |>.fderivWithin (hR q hq)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  refine smooth_energy_balance (η := (1 / 2 : ℝ)) one_pos (by norm_num) one_pos one_pos
    ((contDiff_fst.add contDiff_snd).smul contDiff_const).contDiffOn
    contDiff_const.contDiffOn
    (fun q hq ↦ by change 1 = ‖fderivWithin ℝ r R q (1, 0)‖; rw [hr_fd q hq]; simp [L, he₀_norm])
    (fun _ _ ↦ one_pos)
    (fun q hq ↦ by change e₀ = (1 / 1 : ℝ) • fderivWithin ℝ r R q (1, 0); rw [hr_fd q hq]; simp [L])
    (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ h ↦ absurd h (by norm_num))
    (fun q hq ↦ ?_)
  have hrt_const : Set.EqOn (fun p ↦ fderivWithin ℝ r R p (0, 1)) (fun _ ↦ e₀) R := fun p hp ↦ by
    dsimp only; rw [hr_fd p hp]; simp [L]
  change (1 : ℝ) • fderivWithin ℝ (fun p ↦ fderivWithin ℝ r R p (0, 1)) R q (0, 1) =
    fderivWithin ℝ (fun _ ↦ e₀) R q (1, 0)
  rw [fderivWithin_congr hrt_const (hrt_const hq),
    (hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ × ℝ) e₀ q R).fderivWithin (hR q hq)]
  simp

/-- Non-vacuity witness for `dissipation_energy_balance`: piecewise-linear shock solution on
`[0, 1]` with `σ(t) = 1 + 2 t` and segment `[1 / 2, 4]`. -/
theorem dissipation_energy_balance_nonvacuous :
    ∃ (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ T a b : ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ ∧ 0 < a ∧
        (∀ t ∈ Set.Icc 0 T, a < σ t ∧ σ t < b) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (segmentTotalEnergy p a b σ T χ N)
            (segmentPower σ T χ N b t + heatPower p σ T N t) (Set.Icc 0 T) t ∧
          heatPower p σ T N t < 0 := by
  let p := StringParams.exampleZeroZeta
  let χ₀ := simpleInitialChi0 p 1
  let χ₁ := simpleInitialChi1 1 (fun _ ↦ (2 : ℝ))
  let N₀ := simpleInitialN0 p 1 (fun _ ↦ (2 : ℝ))
  let σ : ℝ → ℝ := fun t ↦ 1 + 2 * t
  let χ : ℝ × ℝ → ℝ := fun q ↦ if q.1 ≤ 1 + 2 * q.2 then 2 * q.1 else q.1 + 2 * q.2 + 1
  let N : ℝ × ℝ → ℝ := fun q ↦ if q.1 < 1 + 2 * q.2 then 5 else 1
  let E : Set (ℝ × ℝ) := extensibleRegion σ (Set.Icc 0 1)
  have hσ_c2 : ContDiffOn ℝ 2 σ (Set.Icc 0 1) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hE_uniq : UniqueDiffOn ℝ E :=
    uniqueDiffOn_extensibleRegion one_pos (hσ_c2.of_le (by norm_num))
  have hχ_ext : Set.EqOn χ (fun q : ℝ × ℝ ↦ q.1 + 2 * q.2 + 1) E := fun ⟨s, t⟩ hq ↦ by
    rw [mem_extensibleRegion] at hq
    dsimp only [χ, σ] at hq ⊢; split_ifs <;> [linarith; rfl]
  have hN_ext : Set.EqOn N (fun _ ↦ (1 : ℝ)) E := fun ⟨s, t⟩ hq ↦ by
    rw [mem_extensibleRegion] at hq; simp [N, σ, not_lt.mpr hq.2]
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hχ_fd : ∀ q ∈ E, fderivWithin ℝ χ E q = L := fun q hq ↦ by
    have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 + 2 * r.2 + 1) L q :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_smul (2 : ℝ))).add_const 1
    rw [fderivWithin_congr hχ_ext (hχ_ext hq)]
    exact hfd.hasFDerivWithinAt.fderivWithin (hE_uniq q hq)
  have hS_ext : Set.EqOn (partialS E χ) (fun _ ↦ (1 : ℝ)) E := fun q hq ↦ by
    rw [partialS_def, hχ_fd q hq]; simp [L]
  have hT_ext : Set.EqOn (partialT E χ) (fun _ ↦ (2 : ℝ)) E := fun q hq ↦ by
    rw [partialT_def, hχ_fd q hq]; simp [L]
  have hσ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin σ (Set.Icc 0 1) t = 2 := fun t ht ↦
    ((((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add 1).congr_deriv
      (by ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  have hsol : IsShockSolutionOn p χ₀ χ₁ N₀ 1 1 χ N σ :=
    { hT_pos := one_pos
      hχ_cont := (Continuous.if_le (continuous_const.mul continuous_fst)
          ((continuous_fst.add (continuous_const.mul continuous_snd)).add continuous_const)
          continuous_fst (continuous_const.add (continuous_const.mul continuous_snd))
          fun q h ↦ by
            change 2 * q.1 = q.1 + 2 * q.2 + 1
            change q.1 = 1 + 2 * q.2 at h
            linarith).continuousOn
      hσ_smooth := hσ_c2
      hσ_zero := by simp [σ]
      hσ_ge := fun t ht ↦ by dsimp [σ]; linarith [ht.1]
      hχ_smooth := ((contDiff_fst.add (contDiff_const.mul contDiff_snd)).add
        contDiff_const).contDiffOn.congr hχ_ext
      hN_smooth := contDiff_const.contDiffOn.congr hN_ext
      hN_eq := fun q hq ↦ by rw [hN_ext hq, hS_ext hq]
      hN_bounds := fun q hq ↦ by rw [hN_ext hq]; norm_num [p]
      hχ_front := fun t ht ↦ by
        rw [hχ_ext (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)]; simp [p, σ]; ring
      hσ_deriv := fun t ht ↦ by
        have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        rw [hσ_d t ht, hT_ext hq, hN_ext hq]; norm_num [p]
      hσ_deriv_gt_one := fun t ht ↦ by rw [hσ_d t ht]; norm_num
      hχ_inext := fun t _ s hs ↦ by simp [χ, p, σ, hs.2]
      hN_inext := fun t ht s hs ↦ by
        have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        rw [hN_ext hq, hσ_d t ht]
        simp [N, σ, p, hs.2]; norm_num
      hwave := fun q hq ↦ by
        rw [partialT_congrOn hT_ext hq, partialS_congrOn hS_ext hq, partialT_def, partialS_def,
          (hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ × ℝ) (2 : ℝ) q E).fderivWithin (hE_uniq q hq),
          (hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ × ℝ) (1 : ℝ) q E).fderivWithin (hE_uniq q hq)]
        simp
      hbc_inf := fun t ht ↦ (tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (σ t)] with s hs
        rw [hS_ext (mem_extensibleRegion.mpr ⟨ht, hs⟩)]; simp [p])
      hinit_χ := fun s hs ↦ by
        dsimp [χ₀, χ]; rw [simpleInitialChi0_def]; simp [p]; split_ifs <;> linarith
      hinit_χt := fun s hs ↦ by
        have hq : (s, (0 : ℝ)) ∈ E := mem_extensibleRegion.mpr ⟨⟨le_rfl, zero_le_one⟩, by simpa [σ]⟩
        rw [hT_ext hq]; dsimp [χ₁]; rw [simpleInitialChi1_def]; simp [not_lt.mpr hs] }
  have hσ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) < σ t ∧ σ t < 4 := fun t ht ↦
    ⟨by dsimp [σ]; linarith [ht.1], by dsimp [σ]; linarith [ht.2]⟩
  have hdiss := dissipation_energy_balance hsol (by norm_num) hσ_in
  exact ⟨p, χ₀, χ₁, N₀, 1, 1, 1 / 2, 4, χ, N, σ, hsol, by norm_num, hσ_in,
    fun t ht ↦ ⟨(hdiss t ht).1, (hdiss t ht).2.2⟩⟩

end

end Papers.arxiv_2102_07600
