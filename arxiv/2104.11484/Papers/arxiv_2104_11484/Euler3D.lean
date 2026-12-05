/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongho Chae, In-Jee Jeong, "Preservation of log-Hölder coefficients of the vorticity in the
transport equation", arXiv:2104.11484, https://arxiv.org/abs/2104.11484, DOI:
https://doi.org/10.1016/j.jde.2022.11.017. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import Papers.arxiv_2104_11484.Transport

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preservation of Log-Hölder Coefficients in the 3D Incompressible Euler Equations

Formalization of Theorem 1.3 (`\eqref{eq:3D-Euler}`, `\eqref{th2aaa}`) and Section 2's proof of
Theorem 1.3 from Dongho Chae and In-Jee Jeong, *Preservation of log-Hölder coefficients of the
vorticity in the transport equation* (`arXiv:2104.11484`, J. Differential Equations, 2023):

1. **Lagrangian and singular-locus PDE formulations of 3D Euler vorticity (`\eqref{eq:3D-Euler}`)**:
   `Papers.arxiv_2104_11484.IsLagrangianEuler3DVorticityOn` models Lagrangian/Duhamel solutions
   $(u, \omega)$ of $\nabla \cdot u = 0$, $\nabla \times u = \omega$, and
   $$\omega(\varphi(x, t), t) = \omega_0(x)
     + \int_0^t ((\omega \cdot \nabla) u)(\varphi(x, \tau), \tau)\,d\tau$$
   on `EuclideanSpace ℝ (Fin 3)` directly using `TauCeti.PDE.IsClassicalDivergenceFreeOn`,
   `TauCeti.PDE.spatialCurl`, and `TauCeti.PDE.directionalConvection`, without requiring $\omega$
   to be $C^1$. `Papers.arxiv_2104_11484.IsEuler3DVorticityOn` models continuous solutions of the
   3D Euler vorticity PDE $\partial_t \omega + (u \cdot \nabla)\omega = (\omega \cdot \nabla) u$
   away from a singular set $S \subseteq \mathbb{R} \times \mathbb{R}^3$, and
   `Papers.arxiv_2104_11484.vorticity3D_along_particleFlow_eq` /
   `Papers.arxiv_2104_11484.IsEuler3DVorticityOn.toLagrangian` derive the Duhamel identity for
   all $x_0 \in \mathbb{R}^3$ whenever regular trajectories start from a dense set.
2. **Pointwise curl and vortex-stretching difference bounds**:
   `Papers.arxiv_2104_11484.norm_spatialCurl_le_two_mul_norm_fderiv` proves the sharp bound
   $\|\nabla \times v(x)\| \le 2 \|D v(x)\|$ in Euclidean operator norm, and
   `Papers.arxiv_2104_11484.norm_vortexStretching_sub_le` establishes the bilinear difference
   estimate
   $$\|(\omega \cdot \nabla) u(x) - (\omega \cdot \nabla) u(y)\|
     \le 2 (\|D u(x)\| + \|D u(y)\|) \|D u(x) - D u(y)\|.$$
3. **Theorem 1.3 (`\eqref{th2aaa}`) — Preservation of log-Hölder coefficients in 3D Euler**:
   Under a locally uniform integrable domination of the vortex-stretching product log-Hölder
   quotient along trajectories near $x_0$ (retaining the $\|D u(\varphi(x, \tau))\| +
   \|D u(\varphi(x_0, \tau))\|$ factor to preserve non-degeneracy and justify the
   dominated-convergence interchange of $\lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}$ with
   $\int_0^t \cdots d\tau$ in `\eqref{vorr}`), `logHolderCoeff_euler3D_lagrangian_eq` and
   `logHolderCoeff_euler3D_eq` prove
   $$[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
     = [\omega_0]_{(\log(1/s))^{-\gamma}; x_0},$$
   and `iSup_logHolderCoeff_euler3D_lagrangian_eq` / `iSup_logHolderCoeff_euler3D_eq` establish
   global spatial supremum conservation.

## Main declarations

* `Papers.arxiv_2104_11484.IsLagrangianEuler3DVorticityOn`,
  `Papers.arxiv_2104_11484.IsEuler3DVorticityOn`,
  `Papers.arxiv_2104_11484.vorticity3D_along_particleFlow_eq`,
  `Papers.arxiv_2104_11484.IsEuler3DVorticityOn.toLagrangian`
* `Papers.arxiv_2104_11484.norm_spatialCurl_le_two_mul_norm_fderiv`
* `Papers.arxiv_2104_11484.norm_vortexStretching_sub_le`
* `Papers.arxiv_2104_11484.tendsto_logHolderModulus_ratio_zero_of_lt`
* `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_eq`

## Source correspondence

* `main.tex`:
  * ``: `IsLagrangianEuler3DVorticityOn`, `IsEuler3DVorticityOn`.
  * Section 2, Proof of Theorem 1.3 (``, ``, lines 450–489):
    `vorticity3D_along_particleFlow_eq`, `norm_spatialCurl_le_two_mul_norm_fderiv`,
    `norm_vortexStretching_sub_le`, `tendsto_logHolderModulus_ratio_zero_of_lt`.
  * Theorem 1.3 (`` and spatial supremum corollary):
    `logHolderCoeff_euler3D_lagrangian_eq`, `iSup_logHolderCoeff_euler3D_lagrangian_eq`,
    `logHolderCoeff_euler3D_eq`, `iSup_logHolderCoeff_euler3D_eq`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies noted in Theorem 1.3
(the spatial dimension typo $\mathbb{R}^n$ for $\mathbb{R}^3$, quantifier scope of $x_0$, and
dominated-convergence control for the limit–integral interchange in `\eqref{vorr}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_11484

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. 3D incompressible Euler vorticity formulations -/

section Euler3DDefs

/-- A Lagrangian (Duhamel) solution $(u, \omega)$ of the 3D incompressible Euler vorticity
equations on $\mathbb{R}^3 \times [0, b]$ with $L^1$-Carathéodory–Lipschitz velocity $u$:
at every $t \in [0, b]$, $u(t, \cdot)$ is divergence-free with curl $\omega(t, \cdot)$, the
vortex-stretching integrand along each particle trajectory is interval-integrable on $[0, b]$, and
$$\omega(\varphi(x, t), t) = \omega_0(x)
  + \int_0^t ((\omega \cdot \nabla) u)(\varphi(x, \tau), \tau)\,d\tau$$
holds without requiring $\omega$ to be $C^1$. -/
def IsLagrangianEuler3DVorticityOn (ω₀ : E₃ → E₃) (b : ℝ) {L : ℝ → ℝ}
    (u : ℝ → E₃ → E₃) (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (ω : ℝ → E₃ → E₃) : Prop :=
  (∀ t ∈ Icc 0 b,
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
    ∀ x : E₃, TauCeti.PDE.spatialCurl (u t) x = ω t x) ∧
  (∀ x : E₃, IntervalIntegrable
    (fun τ ↦ TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ))
    volume 0 b) ∧
  ∀ t ∈ Icc 0 b, ∀ x : E₃,
    ω t (particleFlow hu x t) =
      ω₀ x + ∫ τ in (0 : ℝ)..t,
        TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ)

theorem isLagrangianEuler3DVorticityOn_def (ω₀ : E₃ → E₃) (b : ℝ) {L : ℝ → ℝ}
    (u : ℝ → E₃ → E₃) (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (ω : ℝ → E₃ → E₃) :
    IsLagrangianEuler3DVorticityOn ω₀ b u hu ω =
      ((∀ t ∈ Icc 0 b,
          TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
          ∀ x : E₃, TauCeti.PDE.spatialCurl (u t) x = ω t x) ∧
        (∀ x : E₃, IntervalIntegrable
          (fun τ ↦ TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ))
          volume 0 b) ∧
        ∀ t ∈ Icc 0 b, ∀ x : E₃,
          ω t (particleFlow hu x t) =
            ω₀ x + ∫ τ in (0 : ℝ)..t,
              TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ)) := rfl

/-- A solution $(u, \omega)$ of the 3D incompressible Euler vorticity PDE on
$\mathbb{R}^3 \times [0, T)$ away from a singular set $S \subseteq \mathbb{R} \times \mathbb{R}^3$:
$$\partial_t \omega + (u \cdot \nabla) \omega = (\omega \cdot \nabla) u \quad \text{off } S,
  \qquad \nabla \cdot u = 0, \qquad \nabla \times u = \omega, \qquad \omega(\cdot, 0) = \omega_0,$$
with $\omega$ continuous on $[0, T) \times \mathbb{R}^3$ and $C^1$ at every point of
$((0, T) \times \mathbb{R}^3) \setminus S$. Taking $S = \emptyset$ recovers everywhere-$C^1$
classical solutions, while nonempty $S$ admits rough log-Hölder vorticities. -/
def IsEuler3DVorticityOn (ω₀ : E₃ → E₃) (T : ℝ) (S : Set (ℝ × E₃))
    (u : ℝ → E₃ → E₃) (ω : ℝ → E₃ → E₃) : Prop :=
  0 < T ∧
  (∀ x, ω 0 x = ω₀ x) ∧
  ContinuousOn (Function.uncurry ω) (Ico 0 T ×ˢ univ) ∧
  (∀ p ∈ (Ioo 0 T ×ˢ univ) \ S, ContDiffAt ℝ 1 (Function.uncurry ω) p) ∧
  (∀ t ∈ Ico 0 T,
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
    ∀ x : E₃, TauCeti.PDE.spatialCurl (u t) x = ω t x) ∧
  (∀ t ∈ Ioo 0 T, ∀ x : E₃, (t, x) ∉ S →
    fderiv ℝ (Function.uncurry ω) (t, x) (1, u t x) =
      TauCeti.PDE.directionalConvection (ω t) (u t) x)

theorem isEuler3DVorticityOn_def (ω₀ : E₃ → E₃) (T : ℝ) (S : Set (ℝ × E₃))
    (u : ℝ → E₃ → E₃) (ω : ℝ → E₃ → E₃) :
    IsEuler3DVorticityOn ω₀ T S u ω =
      (0 < T ∧ (∀ x, ω 0 x = ω₀ x) ∧
        ContinuousOn (Function.uncurry ω) (Ico 0 T ×ˢ univ) ∧
        (∀ p ∈ (Ioo 0 T ×ˢ univ) \ S, ContDiffAt ℝ 1 (Function.uncurry ω) p) ∧
        (∀ t ∈ Ico 0 T,
          TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
          ∀ x : E₃, TauCeti.PDE.spatialCurl (u t) x = ω t x) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : E₃, (t, x) ∉ S →
          fderiv ℝ (Function.uncurry ω) (t, x) (1, u t x) =
            TauCeti.PDE.directionalConvection (ω t) (u t) x)) := rfl

/-- **Lagrangian integral representation of 3D Euler vorticity:**
along particle trajectories $\varphi(\alpha, t)$ of an $L^1$-Carathéodory–Lipschitz velocity
field $u$ on $[0, b]$ ($b < T$) with jointly continuous $D_x u$ on $[0, b] \times \mathbb{R}^3$
and a dense set of initial points whose trajectories avoid the singular set $S$ on $(0, b]$,
$$\omega(\varphi(\alpha, t), t) = \omega_0(\alpha)
  + \int_0^t ((\omega \cdot \nabla) u)(\varphi(\alpha, \tau), \tau)\,d\tau$$
holds for every $\alpha \in \mathbb{R}^3$ and $t \in [0, b]$. -/
theorem vorticity3D_along_particleFlow_eq {ω₀ : E₃ → E₃} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × E₃)} {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 b ×ˢ univ))
    (heuler : IsEuler3DVorticityOn ω₀ T S u ω)
    (hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    (x₀ : E₃) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ω t (particleFlow hu x₀ t) =
      ω₀ x₀ + ∫ τ in (0 : ℝ)..t,
        TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ) := by
  have hreg : ∀ x : E₃, (∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S) →
      ω t (particleFlow hu x t) =
        ω₀ x + ∫ τ in (0 : ℝ)..t,
          TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ) := by
    intro x hx_reg
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [heuler.2.1]
    let φ : ℝ → E₃ := particleFlow hu x
    let g : ℝ → E₃ := fun s ↦ ω s (φ s)
    let rhs : ℝ → E₃ := fun s ↦ TauCeti.PDE.directionalConvection (ω s) (u s) (φ s)
    have hg_cont : ContinuousOn g (Icc 0 b) := by
      refine heuler.2.2.1.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x)) ?_
      intro s hs; exact ⟨⟨hs.1, hs.2.trans_lt hbT⟩, mem_univ _⟩
    have hrhs_cont : ContinuousOn rhs (Icc 0 b) := by
      have hdu_path : ContinuousOn (fun s ↦ fderiv ℝ (u s) (φ s)) (Icc 0 b) :=
        hdu_cont.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x))
          (fun s hs ↦ ⟨hs, mem_univ _⟩)
      simpa only [rhs, TauCeti.PDE.directionalConvection_apply] using hdu_path.clm_apply hg_cont
    have hI_rhs : IntervalIntegrable rhs volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hrhs_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
    have hG_eq : ∀ a ∈ Ioo 0 t, ∫ τ in a..t, rhs τ = g t - g a := by
      intro a ha
      have hat : a ≤ t := ha.2.le
      have hsub_0b : uIcc a t ⊆ uIcc 0 b := by
        rw [uIcc_of_le hat, uIcc_of_le hu.le]
        exact Icc_subset_Icc ha.1.le ht.2
      have hφ_ac : AbsolutelyContinuousOnInterval φ a t :=
        (hu.absolutelyContinuousOnInterval_forwardSol x).mono hsub_0b
      have hid_ac : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) a t :=
        (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
      have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, φ s)) a t :=
        hid_ac.prodMk hφ_ac
      have hω_c1 : ∀ p ∈ (fun s ↦ (s, φ s)) '' uIcc a t,
          ContDiffAt ℝ 1 (Function.uncurry ω) p := by
        rintro _ ⟨s, hs, rfl⟩
        rw [uIcc_of_le hat] at hs
        have hs_Ioc : s ∈ Ioc 0 b := ⟨ha.1.trans_le hs.1, hs.2.trans ht.2⟩
        have hsT : s ∈ Ioo 0 T := ⟨hs_Ioc.1, hs_Ioc.2.trans_lt hbT⟩
        exact heuler.2.2.2.1 (s, φ s) ⟨⟨hsT, mem_univ _⟩, hx_reg s hs_Ioc⟩
      have hg_ac : AbsolutelyContinuousOnInterval g a t := hγ_ac.comp_of_contDiffAt hω_c1
      have hg_deriv : ∀ᵐ s : ℝ, s ∈ uIoc a t → HasDerivAt g (rhs s) s := by
        have hae := (ae_restrict_iff' measurableSet_Icc).mp (hu.ae_hasDerivAt_forwardSol x)
        filter_upwards [hae] with s hs_ae hs_mem
        rw [uIoc_of_le hat] at hs_mem
        have hs_Ioc : s ∈ Ioc 0 b := ⟨ha.1.trans hs_mem.1, hs_mem.2.trans ht.2⟩
        have hs_0b : s ∈ Icc 0 b := Ioc_subset_Icc_self hs_Ioc
        have hsT : s ∈ Ioo 0 T := ⟨hs_Ioc.1, hs_Ioc.2.trans_lt hbT⟩
        have hnotS : (s, φ s) ∉ S := hx_reg s hs_Ioc
        have hdiff : DifferentiableAt ℝ (Function.uncurry ω) (s, φ s) :=
          (heuler.2.2.2.1 (s, φ s) ⟨⟨hsT, mem_univ _⟩, hnotS⟩).differentiableAt one_ne_zero
        have hpde := heuler.2.2.2.2.2 s hsT (φ s) hnotS
        have hpair : HasDerivAt (fun r ↦ (r, φ r)) (1, u s (φ s)) s :=
          (hasDerivAt_id s).prodMk (hs_ae hs_0b)
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hpair
        rw [hpde] at hcomp
        exact hcomp
      exact hg_ac.integral_eq_sub_of_ae_hasDerivAt hg_deriv
    have hG_tend_lhs : Tendsto (fun a : ℝ ↦ ∫ τ in a..t, rhs τ) (𝓝[>] 0)
        (𝓝 (∫ τ in (0 : ℝ)..t, rhs τ)) := by
      have h_ac : AbsolutelyContinuousOnInterval (fun a : ℝ ↦ ∫ τ in t..a, rhs τ) 0 t :=
        hI_rhs.absolutelyContinuousOnInterval_intervalIntegral' right_mem_uIcc
      have hcont_pos : ContinuousOn (fun a : ℝ ↦ ∫ τ in t..a, rhs τ) (Icc 0 t) := by
        have hc := h_ac.continuousOn
        rwa [uIcc_of_le ht.1] at hc
      have h0 : -(∫ τ in t..(0 : ℝ), rhs τ) = ∫ τ in (0 : ℝ)..t, rhs τ := by
        rw [intervalIntegral.integral_symm, neg_neg]
      have hcw : ContinuousWithinAt (fun a : ℝ ↦ -(∫ τ in t..a, rhs τ)) (Ioo 0 t) 0 :=
        (hcont_pos.neg 0 (left_mem_Icc.mpr ht.1)).mono Ioo_subset_Icc_self
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT ht_pos, h0] at hcw
      refine hcw.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with a _
      rw [intervalIntegral.integral_symm, neg_neg]
    have hG_tend_rhs : Tendsto (fun a : ℝ ↦ g t - g a) (𝓝[>] 0) (𝓝 (g t - ω₀ x)) := by
      have h0 : g 0 = ω₀ x := by simp [g, φ, heuler.2.1]
      have hcw : ContinuousWithinAt g (Ioo 0 t) 0 :=
        (hg_cont 0 (left_mem_Icc.mpr hu.le)).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT ht_pos, h0] at hcw
      exact tendsto_const_nhds.sub hcw
    have hev : (fun a : ℝ ↦ ∫ τ in a..t, rhs τ) =ᶠ[𝓝[>] 0] fun a : ℝ ↦ g t - g a := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with a ha
      exact hG_eq a ha
    have hlim : (∫ τ in (0 : ℝ)..t, rhs τ) = g t - ω₀ x :=
      tendsto_nhds_unique (hG_tend_lhs.congr' hev) hG_tend_rhs
    calc g t = ω₀ x + (g t - ω₀ x) := by abel
      _ = ω₀ x + ∫ τ in (0 : ℝ)..t, rhs τ := by rw [← hlim]
  let F : ℝ × E₃ → E₃ := fun p ↦
    TauCeti.PDE.directionalConvection (ω p.1) (u p.1) (particleFlow hu p.2 p.1)
  have hF_cont : ContinuousOn F (Icc 0 b ×ˢ univ) := by
    have hφ_joint := continuousOn_particleFlow_uncurry hu
    have hmap : ContinuousOn (fun p : ℝ × E₃ ↦ (p.1, particleFlow hu p.2 p.1))
        (Icc 0 b ×ˢ univ) := continuousOn_fst.prodMk hφ_joint
    have hdu_joint : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) (particleFlow hu p.2 p.1))
        (Icc 0 b ×ˢ univ) := hdu_cont.comp hmap (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have hω_joint : ContinuousOn (fun p : ℝ × E₃ ↦ ω p.1 (particleFlow hu p.2 p.1))
        (Icc 0 b ×ˢ univ) :=
      heuler.2.2.1.comp hmap (fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt hbT⟩, mem_univ _⟩)
    simpa only [F, TauCeti.PDE.directionalConvection_apply] using hdu_joint.clm_apply hω_joint
  have hint_cont : Continuous (fun x : E₃ ↦ ∫ τ in (0 : ℝ)..t, F (τ, x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : Set (ℝ × E₃) := Icc 0 t ×ˢ closedBall x 1
    have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK_sub : K ⊆ Icc 0 b ×ˢ univ := fun p hp ↦ ⟨Icc_subset_Icc_right ht.2 hp.1, mem_univ _⟩
    have huc := Metric.uniformContinuousOn_iff.mp
      (hK_compact.uniformContinuousOn_of_continuous (hF_cont.mono hK_sub))
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (t + 1)) (div_pos hε ht1)
    refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun y hy ↦ ?_⟩
    have hy_cb : y ∈ closedBall x 1 :=
      mem_closedBall.mpr ((lt_of_lt_of_le hy (min_le_left _ _)).le)
    have hy_δ : dist y x < δ := lt_of_lt_of_le hy (min_le_right _ _)
    have hI_y : IntervalIntegrable (fun τ ↦ F (τ, y)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun τ hτ ↦ ⟨Icc_subset_Icc_right ht.2 hτ, mem_univ _⟩)).integrableOn_Icc)
    have hI_x : IntervalIntegrable (fun τ ↦ F (τ, x)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun τ hτ ↦ ⟨Icc_subset_Icc_right ht.2 hτ, mem_univ _⟩)).integrableOn_Icc)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hI_y hI_x]
    have hbound : ∀ τ ∈ uIoc 0 t, ‖F (τ, y) - F (τ, x)‖ ≤ ε / (t + 1) := by
      intro τ hτ
      rw [uIoc_of_le ht.1] at hτ
      have hτ_Icc : τ ∈ Icc 0 t := Ioc_subset_Icc_self hτ
      have hdist_p : dist (τ, y) (τ, x) < δ := by
        simpa [Prod.dist_eq, dist_self] using hy_δ
      have h1 := hδ (τ, y) ⟨hτ_Icc, hy_cb⟩ (τ, x) ⟨hτ_Icc, mem_closedBall_self zero_le_one⟩ hdist_p
      simpa [dist_eq_norm] using h1.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_nonneg ht.1] at hle
    calc ‖∫ τ in (0 : ℝ)..t, (F (τ, y) - F (τ, x))‖
      _ ≤ ε / (t + 1) * t := hle
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ ht1]
          nlinarith
  have hωt_cont : Continuous (fun y : E₃ ↦ ω t y) :=
    heuler.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y ↦ ⟨⟨ht.1, ht.2.trans_lt hbT⟩, mem_univ y⟩)
  have hlhs_cont : Continuous (fun x : E₃ ↦ ω t (particleFlow hu x t)) :=
    hωt_cont.comp (continuous_particleFlow_left hu ht)
  have hω₀_cont : Continuous ω₀ := by
    have h0 : ω₀ = fun x ↦ ω 0 x := funext fun x ↦ (heuler.2.1 x).symm
    rw [h0]
    exact heuler.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x ↦ ⟨⟨le_rfl, heuler.1⟩, mem_univ x⟩)
  have hrhs_cont : Continuous (fun x : E₃ ↦ ω₀ x + ∫ τ in (0 : ℝ)..t, F (τ, x)) :=
    hω₀_cont.add hint_cont
  have hclosed : IsClosed
      {x : E₃ | ω t (particleFlow hu x t) = ω₀ x + ∫ τ in (0 : ℝ)..t, F (τ, x)} :=
    isClosed_eq hlhs_cont hrhs_cont
  have huniv : univ ⊆
      {x : E₃ | ω t (particleFlow hu x t) = ω₀ x + ∫ τ in (0 : ℝ)..t, F (τ, x)} := by
    rw [← hdense.closure_eq, ← hclosed.closure_eq]
    exact closure_mono hreg
  exact huniv (mem_univ x₀)

/-- Any 3D Euler vorticity PDE solution away from a singular set $S$ with jointly continuous
$D_x u$ on $[0, b] \times \mathbb{R}^3$ and dense regular initial points satisfies the Lagrangian
3D Euler vorticity formulation on $[0, b]$ ($b < T$). -/
theorem IsEuler3DVorticityOn.toLagrangian {ω₀ : E₃ → E₃} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × E₃)} {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (heuler : IsEuler3DVorticityOn ω₀ T S u ω)
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 b ×ˢ univ))
    (hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S}) :
    IsLagrangianEuler3DVorticityOn ω₀ b u hu ω := by
  refine ⟨fun t ht ↦ heuler.2.2.2.2.1 t ⟨ht.1, ht.2.trans_lt hbT⟩, fun x ↦ ?_,
    fun _ ht x ↦ vorticity3D_along_particleFlow_eq hu hbT hdu_cont heuler hdense x ht⟩
  have hdu_path : ContinuousOn (fun τ ↦ fderiv ℝ (u τ) (particleFlow hu x τ)) (Icc 0 b) :=
    hdu_cont.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x))
      (fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
  have hω_path : ContinuousOn (fun τ ↦ ω τ (particleFlow hu x τ)) (Icc 0 b) :=
    heuler.2.2.1.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x))
      (fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans_lt hbT⟩, mem_univ _⟩)
  have hcont : ContinuousOn
      (fun τ ↦ TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ)) (Icc 0 b) := by
    simpa only [TauCeti.PDE.directionalConvection_apply] using hdu_path.clm_apply hω_path
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr hcont.integrableOn_Icc

end Euler3DDefs

/-! ### 2. Curl-to-gradient bound and vortex-stretching difference estimate -/

section CurlBounds

/-- **Curl-to-gradient norm bound in 3D:** for any Fréchet differentiable vector field
$v : \mathbb{R}^3 \to \mathbb{R}^3$,
$$\|\nabla \times v(x)\| \le 2 \|D v(x)\|.$$
The constant $2$ is sharp, as realized by a rigid rotation $v(y) = (-y_1, y_0, 0)$ with
$\|D v(x)\| = 1$ and $\|\nabla \times v(x)\| = 2$. -/
theorem norm_spatialCurl_le_two_mul_norm_fderiv {v : E₃ → E₃} {x : E₃}
    (hv : DifferentiableAt ℝ v x) :
    ‖TauCeti.PDE.spatialCurl v x‖ ≤ 2 * ‖fderiv ℝ v x‖ := by
  set w : E₃ := TauCeti.PDE.spatialCurl v x
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let A : E₃ →L[ℝ] E₃ := fderiv ℝ v x
  have hEntry : ∀ i j : Fin 3,
      PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ v y i) x =
        (A (EuclideanSpace.single j (1 : ℝ))) i := fun i j ↦ by
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    have hcomp : (fun y : E₃ ↦ v y i) = (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ) ∘ v := rfl
    rw [hcomp, fderiv_comp x (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ).differentiableAt hv,
      ContinuousLinearMap.fderiv]
    rfl
  have hskew : ∀ a b : E₃,
      ⟪A a, b⟫_ℝ - ⟪A b, a⟫_ℝ = ⟪w, TauCeti.PDE.crossVec3 a b⟫_ℝ := by
    intro a b
    have hA_expand : ∀ p q : E₃,
        ⟪A p, q⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, p j * q i * (A (EuclideanSpace.single j 1)) i := by
      intro p q
      have hp : p = ∑ j : Fin 3, p j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hp]
      rw [map_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hA_expand a b, hA_expand b a, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.crossVec3_apply_one,
      TauCeti.PDE.crossVec3_apply_two]
    have hw0 : w 0 = (A (EuclideanSpace.single 1 1)) 2 - (A (EuclideanSpace.single 2 1)) 1 := by
      simp [w, TauCeti.PDE.spatialCurl_apply_zero, hEntry]
    have hw1 : w 1 = (A (EuclideanSpace.single 2 1)) 0 - (A (EuclideanSpace.single 0 1)) 2 := by
      simp [w, TauCeti.PDE.spatialCurl_apply_one, hEntry]
    have hw2 : w 2 = (A (EuclideanSpace.single 0 1)) 1 - (A (EuclideanSpace.single 1 1)) 0 := by
      simp [w, TauCeti.PDE.spatialCurl_apply_two, hEntry]
    rw [hw0, hw1, hw2]
    ring
  let e0 : E₃ := EuclideanSpace.single 0 1
  let e1 : E₃ := EuclideanSpace.single 1 1
  obtain ⟨u, hu_ne, hu_orth⟩ : ∃ u : E₃, u ≠ 0 ∧ ⟪w, u⟫_ℝ = 0 := by
    by_cases h0 : TauCeti.PDE.crossVec3 e0 w ≠ 0
    · exact ⟨TauCeti.PDE.crossVec3 e0 w, h0, TauCeti.PDE.inner_right_crossVec3 e0 w⟩
    · push Not at h0
      refine ⟨e1, by
        intro h; have := congrArg (fun z : E₃ ↦ z 1) h; simp [e1] at this, ?_⟩
      have hw1 : w 1 = 0 := by
        have h := congrArg (fun z : E₃ ↦ z 2) h0
        simpa [e0, TauCeti.PDE.crossVec3_apply_two] using h
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e1, hw1]
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let a : E₃ := ‖u‖⁻¹ • u
  have hna : ‖a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu_pos.ne']
  have ha_orth : ⟪w, a⟫_ℝ = 0 := by
    rw [inner_smul_right, hu_orth, mul_zero]
  let b : E₃ := ‖w‖⁻¹ • TauCeti.PDE.crossVec3 w a
  have hcross_norm : ‖TauCeti.PDE.crossVec3 w a‖ = ‖w‖ := by
    have hlag := TauCeti.PDE.norm_crossVec3_sq_add_inner_sq w a
    rw [ha_orth, hna, one_pow, mul_one, zero_pow two_ne_zero, add_zero] at hlag
    nlinarith [norm_nonneg (TauCeti.PDE.crossVec3 w a), norm_nonneg w]
  have hnb : ‖b‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, hcross_norm, inv_mul_cancel₀ hnw_pos.ne']
  have hab_inner : ⟪w, TauCeti.PDE.crossVec3 a b⟫_ℝ = ‖w‖ := by
    have htriple : ⟪w, TauCeti.PDE.crossVec3 a (TauCeti.PDE.crossVec3 w a)⟫_ℝ =
        ‖TauCeti.PDE.crossVec3 w a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        TauCeti.PDE.crossVec3_apply_zero, TauCeti.PDE.crossVec3_apply_one,
        TauCeti.PDE.crossVec3_apply_two]
      ring
    rw [show TauCeti.PDE.crossVec3 a b = ‖w‖⁻¹ • TauCeti.PDE.crossVec3 a (TauCeti.PDE.crossVec3 w a)
      from TauCeti.PDE.crossVec3_smul_right _ _ _, inner_smul_right, htriple, hcross_norm, sq,
      ← mul_assoc, inv_mul_cancel₀ hnw_pos.ne', one_mul]
  have hab := hskew a b
  rw [hab_inner] at hab
  have h1 : ⟪A a, b⟫_ℝ ≤ ‖A‖ := by
    calc ⟪A a, b⟫_ℝ ≤ |⟪A a, b⟫_ℝ| := le_abs_self _
      _ ≤ ‖A a‖ * ‖b‖ := abs_real_inner_le_norm (A a) b
      _ ≤ (‖A‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (A.le_opNorm a) (norm_nonneg b)
      _ = ‖A‖ := by rw [hna, hnb, mul_one, mul_one]
  have h2 : -⟪A b, a⟫_ℝ ≤ ‖A‖ := by
    calc -⟪A b, a⟫_ℝ ≤ |⟪A b, a⟫_ℝ| := neg_le_abs _
      _ ≤ ‖A b‖ * ‖a‖ := abs_real_inner_le_norm (A b) a
      _ ≤ (‖A‖ * ‖b‖) * ‖a‖ := mul_le_mul_of_nonneg_right (A.le_opNorm b) (norm_nonneg a)
      _ = ‖A‖ := by rw [hnb, hna, mul_one, mul_one]
  linarith

/-- **Bilinear difference estimate for the 3D vortex-stretching term:** if $u$ is differentiable
at $x$ and $y$ with $\omega = \nabla \times u$, then
$$\|(\omega \cdot \nabla) u(x) - (\omega \cdot \nabla) u(y)\|
  \le 2 (\|D u(x)\| + \|D u(y)\|) \|D u(x) - D u(y)\|.$$ -/
theorem norm_vortexStretching_sub_le {u ω : E₃ → E₃} {x y : E₃}
    (hux : DifferentiableAt ℝ u x) (huy : DifferentiableAt ℝ u y)
    (hωx : ω x = TauCeti.PDE.spatialCurl u x) (hωy : ω y = TauCeti.PDE.spatialCurl u y) :
    ‖TauCeti.PDE.directionalConvection ω u x - TauCeti.PDE.directionalConvection ω u y‖ ≤
      2 * (‖fderiv ℝ u x‖ + ‖fderiv ℝ u y‖) * ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  have hcurl_sub : ‖ω x - ω y‖ ≤ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
    let v : E₃ → E₃ := fun z ↦ u (z + x) - u (z + y)
    have hshift_x : HasFDerivAt (fun z : E₃ ↦ z + x) (ContinuousLinearMap.id ℝ E₃) 0 := by
      simpa using (hasFDerivAt_id (0 : E₃)).add_const x
    have hshift_y : HasFDerivAt (fun z : E₃ ↦ z + y) (ContinuousLinearMap.id ℝ E₃) 0 := by
      simpa using (hasFDerivAt_id (0 : E₃)).add_const y
    have hux0 : HasFDerivAt (fun z : E₃ ↦ u (z + x)) (fderiv ℝ u x) 0 := by
      have h := (show HasFDerivAt u (fderiv ℝ u x) ((0 : E₃) + x) by
        simpa only [zero_add] using hux.hasFDerivAt).comp (0 : E₃) hshift_x
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
    have huy0 : HasFDerivAt (fun z : E₃ ↦ u (z + y)) (fderiv ℝ u y) 0 := by
      have h := (show HasFDerivAt u (fderiv ℝ u y) ((0 : E₃) + y) by
        simpa only [zero_add] using huy.hasFDerivAt).comp (0 : E₃) hshift_y
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
    have hv_has : HasFDerivAt v (fderiv ℝ u x - fderiv ℝ u y) 0 := hux0.sub huy0
    have hv : DifferentiableAt ℝ v 0 := hv_has.differentiableAt
    have hfderiv_v : fderiv ℝ v 0 = fderiv ℝ u x - fderiv ℝ u y := hv_has.fderiv
    have hcurl_v : TauCeti.PDE.spatialCurl v 0 = ω x - ω y := by
      have hEntry_of : ∀ (w : E₃ → E₃) (z : E₃), DifferentiableAt ℝ w z →
          ∀ i j : Fin 3,
            PaperLib.Analysis.PDE.partialDeriv j (fun p ↦ w p i) z =
              (fderiv ℝ w z (EuclideanSpace.single j (1 : ℝ))) i := by
        intro w z hw i j
        rw [PaperLib.Analysis.PDE.partialDeriv_apply]
        have hcomp : (fun p : E₃ ↦ w p i) = (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ) ∘ w := rfl
        rw [hcomp, fderiv_comp z (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ).differentiableAt hw,
          ContinuousLinearMap.fderiv]
        rfl
      have hEntry_v : ∀ i j : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ v z i) 0 =
            PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ u z i) x -
              PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ u z i) y := fun i j ↦ by
        rw [hEntry_of v 0 hv i j, hEntry_of u x hux i j, hEntry_of u y huy i j, hfderiv_v]
        simp
      rw [hωx, hωy]
      ext k
      fin_cases k <;>
        simp [TauCeti.PDE.spatialCurl_apply_zero, TauCeti.PDE.spatialCurl_apply_one,
          TauCeti.PDE.spatialCurl_apply_two, hEntry_v] <;> ring
    rw [← hcurl_v, ← hfderiv_v]
    exact norm_spatialCurl_le_two_mul_norm_fderiv hv
  have hωx_bd : ‖ω x‖ ≤ 2 * ‖fderiv ℝ u x‖ := by
    rw [hωx]; exact norm_spatialCurl_le_two_mul_norm_fderiv hux
  rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply]
  have hsplit : fderiv ℝ u x (ω x) - fderiv ℝ u y (ω y) =
      (fderiv ℝ u x - fderiv ℝ u y) (ω x) + fderiv ℝ u y (ω x - ω y) := by
    simp [map_sub]
  calc ‖fderiv ℝ u x (ω x) - fderiv ℝ u y (ω y)‖
    _ = ‖(fderiv ℝ u x - fderiv ℝ u y) (ω x) + fderiv ℝ u y (ω x - ω y)‖ := by rw [hsplit]
    _ ≤ ‖(fderiv ℝ u x - fderiv ℝ u y) (ω x)‖ + ‖fderiv ℝ u y (ω x - ω y)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ u x - fderiv ℝ u y‖ * ‖ω x‖ + ‖fderiv ℝ u y‖ * ‖ω x - ω y‖ :=
        add_le_add ((fderiv ℝ u x - fderiv ℝ u y).le_opNorm _) ((fderiv ℝ u y).le_opNorm _)
    _ ≤ ‖fderiv ℝ u x - fderiv ℝ u y‖ * (2 * ‖fderiv ℝ u x‖) +
          ‖fderiv ℝ u y‖ * (2 * ‖fderiv ℝ u x - fderiv ℝ u y‖) := by
        gcongr
    _ = 2 * (‖fderiv ℝ u x‖ + ‖fderiv ℝ u y‖) * ‖fderiv ℝ u x - fderiv ℝ u y‖ := by ring

end CurlBounds

/-! ### 3. Theorem 1.3: Preservation of log-Hölder coefficients in 3D Euler -/

section Theorem13

/-- **Vanishing of the higher-exponent log-Hölder modulus ratio along bi-Lipschitz trajectories:**
for $0 < \gamma < \gamma_1$ and a particle trajectory $\varphi(\cdot, \tau)$ of an
$L^1$-Carathéodory–Lipschitz field $u$ on $[0, b]$,
$$\frac{(\log(1 / \|\varphi(x, \tau) - \varphi(x_0, \tau)\|))^{-\gamma_1}}
       {(\log(1 / \|x - x_0\|))^{-\gamma}} \longrightarrow 0
  \qquad \text{as } x \to x_0,\; x \neq x_0.$$ -/
theorem tendsto_logHolderModulus_ratio_zero_of_lt {u : ℝ → E₃ → E₃} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {τ : ℝ} (hτ : τ ∈ Icc 0 b)
    {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁) (x₀ : E₃) :
    Tendsto
      (fun x : E₃ ↦
        logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) /
          logHolderModulus γ (dist x x₀))
      (𝓝[≠] x₀) (𝓝 0) := by
  set μ : ℝ := Real.exp (∫ s in (0 : ℝ)..τ, L s)
  have hμ_ge : 1 ≤ μ := Real.one_le_exp (integral_lipschitz_nonneg hu hτ)
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ_ge
  have hupper :
      ∀ x ∈ ball x₀ 1, dist (particleFlow hu x τ) (particleFlow hu x₀ τ) ≤ μ * dist x x₀ :=
    fun x _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact (particleFlow_biLipschitz_bounds hu hτ x x₀).2
  have hlower :
      ∀ x ∈ ball x₀ 1, dist x x₀ ≤ μ * dist (particleFlow hu x τ) (particleFlow hu x₀ τ) :=
    fun x _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := (particleFlow_biLipschitz_bounds hu hτ x x₀).1
      rw [inv_mul_le_iff₀ hμ_pos] at h1
      linarith
  have hrat1 := logHolderModulus_ratio_tendsto_one (hγ.trans hγ₁) hμ_ge zero_lt_one hupper hlower
  have hdecay : Tendsto (fun x : E₃ ↦ (Real.log (1 / dist x x₀)) ^ (-(γ₁ - γ)))
      (𝓝[≠] x₀) (𝓝 0) := by
    have hdist : Tendsto (fun x : E₃ ↦ dist x x₀) (𝓝[≠] x₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hx ↦ dist_pos.mpr hx)
    have hinv : Tendsto (fun x : E₃ ↦ 1 / dist x x₀) (𝓝[≠] x₀) atTop := by
      have h1 := tendsto_inv_nhdsGT_zero.comp hdist
      simpa only [Function.comp_def, one_div] using h1
    have hlog : Tendsto (fun x : E₃ ↦ Real.log (1 / dist x x₀)) (𝓝[≠] x₀) atTop :=
      Real.tendsto_log_atTop.comp hinv
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hγ₁)).comp hlog
  have hprod : Tendsto
      (fun x : E₃ ↦
        (logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) /
          logHolderModulus γ₁ (dist x x₀)) *
        (Real.log (1 / dist x x₀)) ^ (-(γ₁ - γ)))
      (𝓝[≠] x₀) (𝓝 0) := by
    simpa only [one_mul] using hrat1.mul hdecay
  refine hprod.congr' ?_
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨1 / 2, by norm_num, fun x hx hne ↦ ?_⟩)
  dsimp only
  have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
  have hlog_pos : 0 < Real.log (1 / dist x x₀) :=
    Real.log_pos ((one_lt_div hdx_pos).mpr (by linarith [mem_ball.mp hx]))
  have hmod1_pos : 0 < logHolderModulus γ₁ (dist x x₀) := Real.rpow_pos_of_pos hlog_pos _
  have hmod_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_pos _
  have hsplit : logHolderModulus γ₁ (dist x x₀) =
      logHolderModulus γ (dist x x₀) * (Real.log (1 / dist x x₀)) ^ (-(γ₁ - γ)) := by
    rw [logHolderModulus_def, logHolderModulus_def, ← Real.rpow_add hlog_pos]
    congr 1; ring
  rw [hsplit]
  have hpow_ne : (Real.log (1 / dist x x₀)) ^ (-(γ₁ - γ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_pos _).ne'
  field_simp [hmod_pos.ne', hpow_ne]

/-- **Preservation of pointwise log-Hölder coefficients for Lagrangian 3D Euler vorticity:**
let $(u, \omega)$ be a Lagrangian solution of the 3D incompressible Euler vorticity equations on
$\mathbb{R}^3 \times [0, b]$ with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^3))$ and $t \in [0, b]$.
Suppose $0 < \gamma < \gamma_1$, and suppose that on a ball $B_{r_0}(x_0)$ the vortex-stretching
product log-Hölder quotient
$$\frac{(\|D_x u(\tau, \varphi(x, \tau))\| + \|D_x u(\tau, \varphi(x_0, \tau))\|)
        \|D_x u(\tau, \varphi(x, \tau)) - D_x u(\tau, \varphi(x_0, \tau))\|}
       {(\log(1 / \|\varphi(x, \tau) - \varphi(x_0, \tau)\|))^{-\gamma_1}}$$
is dominated for almost every $\tau \in [0, t]$ by an integrable function $g \in L^1([0, t])$.
Then
$$[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
  = [\omega_0]_{(\log(1/s))^{-\gamma}; x_0}.$$ -/
theorem logHolderCoeff_euler3D_lagrangian_eq {ω₀ : E₃ → E₃} {b t : ℝ} {L : ℝ → ℝ}
    {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (ht : t ∈ Icc 0 b)
    (heuler : IsLagrangianEuler3DVorticityOn ω₀ b u hu ω)
    {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁) (x₀ : E₃)
    (hdom : ∃ r₀ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ) :
    logHolderCoeff γ (ω t) (particleFlow hu x₀ t) = logHolderCoeff γ ω₀ x₀ := by
  let R : E₃ → E₃ := fun x ↦
    ∫ τ in (0 : ℝ)..t, TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ)
  have hrep : (fun x ↦ ω t (particleFlow hu x t)) = ω₀ + R :=
    funext fun x ↦ heuler.2.2 t ht x
  have hR_zero : logHolderCoeff γ R x₀ = 0 := by
    obtain ⟨r₀, hr₀, g, hg_int, hg_bound⟩ := hdom
    have hg_ae : ∀ᵐ τ : ℝ, τ ∈ Icc 0 t → ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ :=
      (ae_restrict_iff' measurableSet_Icc).mp hg_bound
    set μ_b : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
    have hμ_ge : 1 ≤ μ_b := Real.one_le_exp (integral_lipschitz_nonneg hu ht)
    have hμ_pos : 0 < μ_b := zero_lt_one.trans_le hμ_ge
    set r₁ : ℝ := min r₀ (1 / (2 * μ_b * Real.exp 1))
    have hr₁_pos : 0 < r₁ := lt_min hr₀ (by positivity)
    set G : ℝ := ∫ τ in (0 : ℝ)..t, |g τ|
    have hG_nn : 0 ≤ G := by
      dsimp only [G]
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg fun _ ↦ abs_nonneg _
    have hψ_tend : Tendsto
        (fun s : ℝ ↦ logHolderModulus γ₁ (μ_b * s) / logHolderModulus γ s) (𝓝[>] 0) (𝓝 0) := by
      have hratio_same : Tendsto
          (fun s : ℝ ↦ logHolderModulus γ₁ (μ_b * s) / logHolderModulus γ₁ s) (𝓝[>] 0) (𝓝 1) := by
        have h1 := logHolderModulus_ratio_tendsto_one (X := ℝ) (Z := ℝ)
          (hγ.trans hγ₁) hμ_ge zero_lt_one (φ := fun s : ℝ ↦ μ_b * s) (x₀ := 0)
          (fun s _ ↦ by
            simp only [Real.dist_eq, sub_zero, mul_zero, abs_mul, abs_of_pos hμ_pos, le_rfl])
          (fun s _ ↦ by
            simp only [Real.dist_eq, sub_zero, mul_zero, abs_mul, abs_of_pos hμ_pos]
            have hsq : 1 ≤ μ_b * μ_b := by nlinarith
            calc |s| = 1 * |s| := (one_mul _).symm
              _ ≤ (μ_b * μ_b) * |s| := mul_le_mul_of_nonneg_right hsq (abs_nonneg s)
              _ = μ_b * (μ_b * |s|) := mul_assoc _ _ _)
        have h2 : Tendsto (fun s : ℝ ↦ logHolderModulus γ₁ (dist (μ_b * s) (μ_b * 0)) /
            logHolderModulus γ₁ (dist s 0)) (𝓝[>] 0) (𝓝 1) :=
          h1.mono_left (nhdsWithin_mono 0 fun s (hs : 0 < s) ↦ hs.ne')
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp only [Real.dist_eq, sub_zero, mul_zero, abs_of_pos hs, abs_of_pos (mul_pos hμ_pos hs)]
      have hdecay_s : Tendsto (fun s : ℝ ↦ (Real.log (1 / s)) ^ (-(γ₁ - γ))) (𝓝[>] 0) (𝓝 0) := by
        have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
          simpa only [one_div] using tendsto_inv_nhdsGT_zero
        exact (tendsto_rpow_neg_atTop (sub_pos.mpr hγ₁)).comp (Real.tendsto_log_atTop.comp hinv)
      have hprod : Tendsto
          (fun s : ℝ ↦
            (logHolderModulus γ₁ (μ_b * s) / logHolderModulus γ₁ s) *
              (Real.log (1 / s)) ^ (-(γ₁ - γ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [one_mul] using hratio_same.mul hdecay_s
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hlog_pos : 0 < Real.log (1 / s) :=
        Real.log_pos ((one_lt_div hs.1).mpr (by linarith [hs.2]))
      have hmod_pos : 0 < logHolderModulus γ s := Real.rpow_pos_of_pos hlog_pos _
      have hpow_ne : (Real.log (1 / s)) ^ (-(γ₁ - γ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hlog_pos _).ne'
      have hsplit : logHolderModulus γ₁ s =
          logHolderModulus γ s * (Real.log (1 / s)) ^ (-(γ₁ - γ)) := by
        rw [logHolderModulus_def, logHolderModulus_def, ← Real.rpow_add hlog_pos]
        congr 1; ring
      rw [hsplit]
      field_simp [hmod_pos.ne', hpow_ne]
    have hR_bound : ∀ x ∈ ball x₀ r₁, x ≠ x₀ →
        ‖R x - R x₀‖ / logHolderModulus γ (dist x x₀) ≤
          2 * G *
            (logHolderModulus γ₁ (μ_b * dist x x₀) / logHolderModulus γ (dist x x₀)) := by
      intro x hx hne
      have hxr₀ : x ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx
      have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
      have hdx_lt : dist x x₀ < 1 / (2 * μ_b * Real.exp 1) := lt_of_lt_of_le hx (min_le_right _ _)
      have hμdx_lt : μ_b * dist x x₀ < 1 / Real.exp 1 := by
        calc μ_b * dist x x₀ < μ_b * (1 / (2 * μ_b * Real.exp 1)) :=
              mul_lt_mul_of_pos_left hdx_lt hμ_pos
          _ = 1 / (2 * Real.exp 1) := by field_simp [hμ_pos.ne']
          _ < 1 / Real.exp 1 := by
              rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
      have hlog_x_pos : 0 < Real.log (1 / dist x x₀) := by
        refine Real.log_pos ?_; rw [one_lt_div hdx_pos]
        have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact hdx_lt.trans ((div_lt_one (by positivity)).mpr (by nlinarith))
      have hmod_x_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_x_pos _
      have hlog_μx_pos : 0 < Real.log (1 / (μ_b * dist x x₀)) := by
        refine Real.log_pos ?_; rw [one_lt_div (mul_pos hμ_pos hdx_pos)]
        have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact hμdx_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he)
      have hsub_uIcc : uIcc (0 : ℝ) t ⊆ uIcc 0 b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hu.le]
        exact Icc_subset_Icc_right ht.2
      have hI_x : IntervalIntegrable
          (fun τ ↦ TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ))
          volume 0 t := (heuler.2.1 x).mono_set hsub_uIcc
      have hI_x0 : IntervalIntegrable
          (fun τ ↦ TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ))
          volume 0 t := (heuler.2.1 x₀).mono_set hsub_uIcc
      have hR_sub : R x - R x₀ = ∫ τ in (0 : ℝ)..t,
          (TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ) -
            TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ)) :=
        (intervalIntegral.integral_sub hI_x hI_x0).symm
      have hpt_bd : ∀ᵐ τ : ℝ, τ ∈ Ioc 0 t →
          ‖TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ) -
            TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ)‖ ≤
            2 * |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀) := by
        filter_upwards [hg_ae] with τ hτ_ae hτ
        have hτ_Icc : τ ∈ Icc 0 t := Ioc_subset_Icc_self hτ
        have hτb : τ ∈ Icc 0 b := Icc_subset_Icc_right ht.2 hτ_Icc
        have hdiff_u := (heuler.1 τ hτb).1.differentiableOn
        have hux : DifferentiableAt ℝ (u τ) (particleFlow hu x τ) :=
          (hdiff_u _ (mem_univ _)).differentiableAt univ_mem
        have hux0 : DifferentiableAt ℝ (u τ) (particleFlow hu x₀ τ) :=
          (hdiff_u _ (mem_univ _)).differentiableAt univ_mem
        have hstretch := norm_vortexStretching_sub_le hux hux0
          ((heuler.1 τ hτb).2 (particleFlow hu x τ)).symm
          ((heuler.1 τ hτb).2 (particleFlow hu x₀ τ)).symm
        have hle_int : (∫ s in (0 : ℝ)..τ, L s) ≤ ∫ s in (0 : ℝ)..t, L s :=
          intervalIntegral.integral_mono_interval le_rfl hτ_Icc.1 hτ_Icc.2
            (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hu.ae_nonneg)
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr
              hu.integrableOn_bound).mono_set
              (by rw [uIcc_of_le hu.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
        have hbd_τ := particleFlow_biLipschitz_bounds hu hτb x x₀
        have hφ_pos : 0 < dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
          rw [dist_eq_norm]
          have h1 := hbd_τ.1
          have h2 : 0 < (Real.exp (∫ s in (0 : ℝ)..τ, L s))⁻¹ * ‖x - x₀‖ :=
            mul_pos (inv_pos.mpr (Real.exp_pos _)) (norm_sub_pos_iff.mpr hne)
          exact h2.trans_le h1
        have hφ_le : dist (particleFlow hu x τ) (particleFlow hu x₀ τ) ≤ μ_b * dist x x₀ := by
          rw [dist_eq_norm, dist_eq_norm]
          exact hbd_τ.2.trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_int) (norm_nonneg _))
        have hlog_φ_ge : Real.log (1 / (μ_b * dist x x₀)) ≤
            Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
          Real.log_le_log (by positivity)
            ((div_le_div_iff₀ (mul_pos hμ_pos hdx_pos) hφ_pos).mpr (by linarith))
        have hmod1_φ_pos :
            0 < logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
          Real.rpow_pos_of_pos (hlog_μx_pos.trans_le hlog_φ_ge) _
        have hmod1_le : logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤
            logHolderModulus γ₁ (μ_b * dist x x₀) :=
          Real.rpow_le_rpow_of_nonpos hlog_μx_pos hlog_φ_ge (neg_nonpos.mpr (hγ.trans hγ₁).le)
        have hprod_le :
            (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
              ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ ≤
              |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀) := by
          have hg1 := hτ_ae hτ_Icc x hxr₀ hne
          have hg2 :
              (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
                ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ ≤
                g τ * logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
            (div_le_iff₀ hmod1_φ_pos).mp hg1
          have hg_nn : 0 ≤ g τ := by
            have hnum_nn : 0 ≤
                (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ +
                  ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
                ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ :=
              mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            exact (div_nonneg hnum_nn hmod1_φ_pos.le).trans hg1
          calc (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
                ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖
            _ ≤ g τ * logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) := hg2
            _ ≤ |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀) := by
                rw [abs_of_nonneg hg_nn]
                exact mul_le_mul_of_nonneg_left hmod1_le hg_nn
        calc ‖TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ) -
              TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ)‖
          _ ≤ 2 * (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ +
                ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
                ‖fderiv ℝ (u τ) (particleFlow hu x τ) -
                  fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ := hstretch
          _ = 2 * ((‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ +
                ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
                ‖fderiv ℝ (u τ) (particleFlow hu x τ) -
                  fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) := by ring
          _ ≤ 2 * (|g τ| * logHolderModulus γ₁ (μ_b * dist x x₀)) := by gcongr
          _ = 2 * |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀) := by ring
      have hdom_int : IntervalIntegrable
          (fun τ ↦ 2 * |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀)) volume 0 t :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hg_int.abs).const_mul
          2).mul_const _
      have hnorm_R : ‖R x - R x₀‖ ≤ 2 * G * logHolderModulus γ₁ (μ_b * dist x x₀) := by
        rw [hR_sub]
        calc ‖∫ τ in (0 : ℝ)..t,
              (TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x τ) -
                TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu x₀ τ))‖
          _ ≤ ∫ τ in (0 : ℝ)..t, 2 * |g τ| * logHolderModulus γ₁ (μ_b * dist x x₀) :=
              intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt_bd hdom_int
          _ = (∫ τ in (0 : ℝ)..t, 2 * |g τ|) * logHolderModulus γ₁ (μ_b * dist x x₀) :=
              intervalIntegral.integral_mul_const _ _
          _ = 2 * G * logHolderModulus γ₁ (μ_b * dist x x₀) := by
              rw [intervalIntegral.integral_const_mul]
      rw [div_le_iff₀ hmod_x_pos]
      calc ‖R x - R x₀‖ ≤ 2 * G * logHolderModulus γ₁ (μ_b * dist x x₀) := hnorm_R
        _ = 2 * G * (logHolderModulus γ₁ (μ_b * dist x x₀) /
              logHolderModulus γ (dist x x₀)) * logHolderModulus γ (dist x x₀) := by
            field_simp [hmod_x_pos.ne']
    have hdist : Tendsto (fun x : E₃ ↦ dist x x₀) (𝓝[≠] x₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hx ↦ dist_pos.mpr hx)
    have hupper_tend : Tendsto
        (fun x : E₃ ↦ ENNReal.ofReal
          (2 * G * (logHolderModulus γ₁ (μ_b * dist x x₀) /
            logHolderModulus γ (dist x x₀))))
        (𝓝[≠] x₀) (𝓝 0) := by
      have hcomp : Tendsto
          (fun x : E₃ ↦ logHolderModulus γ₁ (μ_b * dist x x₀) / logHolderModulus γ (dist x x₀))
          (𝓝[≠] x₀) (𝓝 0) := by
        simpa only [Function.comp_def] using hψ_tend.comp hdist
      have h1 : Tendsto
          (fun x : E₃ ↦ 2 * G *
            (logHolderModulus γ₁ (μ_b * dist x x₀) / logHolderModulus γ (dist x x₀)))
          (𝓝[≠] x₀) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h2
    have hzero_R : Tendsto
        (fun x : E₃ ↦ ENNReal.ofReal (‖R x - R x₀‖ / logHolderModulus γ (dist x x₀)))
        (𝓝[≠] x₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
        ⟨r₁, hr₁_pos, fun x hx hne ↦ ENNReal.ofReal_le_ofReal (hR_bound x hx hne)⟩)
    have hneBot : NeBot (𝓝[≠] x₀) := by
      rw [nhdsWithin_neBot]
      intro s hs
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
      refine ⟨x₀ + (r / 2) • EuclideanSpace.single 0 (1 : ℝ), hsub ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        simp [half_lt_self hr]
      · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, smul_eq_zero]
        push Not
        refine ⟨by positivity, fun h ↦ ?_⟩
        have := congrArg (fun z : E₃ ↦ z 0) h; simp at this
    rw [logHolderCoeff_def, modulusCoeff_eq_limsup]
    exact le_antisymm hzero_R.limsup_eq.le bot_le
  have hlog_pos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ logHolderModulus γ s := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hlog : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs.1).mpr (by linarith [hs.2]))
    exact (Real.rpow_pos_of_pos hlog (-γ)).le
  have hcomp_eq : logHolderCoeff γ (fun x ↦ ω t (particleFlow hu x t)) x₀ =
      logHolderCoeff γ ω₀ x₀ := by
    rw [hrep]
    exact modulusCoeff_add_eq_of_eq_zero hlog_pos_ev hR_zero
  set μ : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
  have hμ_ge : 1 ≤ μ := Real.one_le_exp (integral_lipschitz_nonneg hu ht)
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ_ge
  let Φ : E₃ ≃ E₃ := particleFlowEquiv hu ht
  have hupper : ∀ x y : E₃, dist (Φ x) (Φ y) ≤ μ * dist x y := fun x y ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    exact (particleFlow_biLipschitz_bounds hu ht x y).2
  have hlower : ∀ x y : E₃, dist x y ≤ μ * dist (Φ x) (Φ y) := fun x y ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    have h1 := (particleFlow_biLipschitz_bounds hu ht x y).1
    rw [inv_mul_le_iff₀ hμ_pos] at h1
    linarith
  have hbilip := logHolderCoeff_comp_equiv_eq hγ hμ_ge Φ hupper hlower (ω t) x₀
  have hfun : (ω t) ∘ Φ = fun x ↦ ω t (particleFlow hu x t) := by
    ext x; simp [Φ]
  rw [hfun, hcomp_eq] at hbilip
  simpa only [Φ, particleFlowEquiv_apply] using hbilip.symm

/-- **Global spatial supremum conservation for Lagrangian 3D Euler vorticity:**
when the product domination hypothesis of `logHolderCoeff_euler3D_lagrangian_eq` holds at every
$x_0 \in \mathbb{R}^3$,
$$\sup_{x \in \mathbb{R}^3} [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}
  = \sup_{x \in \mathbb{R}^3} [\omega_0]_{(\log(1/s))^{-\gamma}; x}.$$ -/
theorem iSup_logHolderCoeff_euler3D_lagrangian_eq {ω₀ : E₃ → E₃} {b t : ℝ} {L : ℝ → ℝ}
    {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (ht : t ∈ Icc 0 b)
    (heuler : IsLagrangianEuler3DVorticityOn ω₀ b u hu ω)
    {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁)
    (hdom : ∀ x₀ : E₃, ∃ r₀ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ) :
    (⨆ x : E₃, logHolderCoeff γ (ω t) x) = ⨆ x : E₃, logHolderCoeff γ ω₀ x := by
  let Φ : E₃ ≃ E₃ := particleFlowEquiv hu ht
  calc (⨆ y : E₃, logHolderCoeff γ (ω t) y)
    _ = ⨆ x : E₃, logHolderCoeff γ (ω t) (Φ x) :=
        (Φ.iSup_comp (g := fun y ↦ logHolderCoeff γ (ω t) y)).symm
    _ = ⨆ x : E₃, logHolderCoeff γ ω₀ x := by
        refine iSup_congr fun x ↦ ?_
        simpa only [Φ, particleFlowEquiv_apply] using
          logHolderCoeff_euler3D_lagrangian_eq hu ht heuler hγ hγ₁ x (hdom x)

/-- **Preservation of pointwise log-Hölder coefficients for 3D Euler vorticity PDE solutions:**
let $(u, \omega)$ solve the 3D incompressible Euler vorticity PDE on $\mathbb{R}^3 \times [0, T)$
away from a singular set $S$, with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^3))$ ($b < T$),
jointly continuous $D_x u$ on $[0, b] \times \mathbb{R}^3$, and dense regular initial points.
Under the locally uniform integrable vortex-stretching product domination hypothesis at $x_0$,
$$[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
  = [\omega_0]_{(\log(1/s))^{-\gamma}; x_0}.$$ -/
theorem logHolderCoeff_euler3D_eq {ω₀ : E₃ → E₃} {T b t : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × E₃)} {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T) (ht : t ∈ Icc 0 b)
    (hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 b ×ˢ univ))
    (heuler : IsEuler3DVorticityOn ω₀ T S u ω)
    (hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁) (x₀ : E₃)
    (hdom : ∃ r₀ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ) :
    logHolderCoeff γ (ω t) (particleFlow hu x₀ t) = logHolderCoeff γ ω₀ x₀ :=
  logHolderCoeff_euler3D_lagrangian_eq hu ht (heuler.toLagrangian hu hbT hdu_cont hdense)
    hγ hγ₁ x₀ hdom

/-- **Global spatial supremum conservation for 3D Euler vorticity PDE solutions:**
when the product domination hypothesis of `logHolderCoeff_euler3D_eq` holds at every
$x_0 \in \mathbb{R}^3$,
$$\sup_{x \in \mathbb{R}^3} [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}
  = \sup_{x \in \mathbb{R}^3} [\omega_0]_{(\log(1/s))^{-\gamma}; x}.$$ -/
theorem iSup_logHolderCoeff_euler3D_eq {ω₀ : E₃ → E₃} {T b t : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × E₃)} {u : ℝ → E₃ → E₃} {ω : ℝ → E₃ → E₃}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T) (ht : t ∈ Icc 0 b)
    (hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 b ×ˢ univ))
    (heuler : IsEuler3DVorticityOn ω₀ T S u ω)
    (hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁)
    (hdom : ∀ x₀ : E₃, ∃ r₀ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ) :
    (⨆ x : E₃, logHolderCoeff γ (ω t) x) = ⨆ x : E₃, logHolderCoeff γ ω₀ x :=
  iSup_logHolderCoeff_euler3D_lagrangian_eq hu ht (heuler.toLagrangian hu hbT hdu_cont hdense)
    hγ hγ₁ hdom

end Theorem13

end Papers.arxiv_2104_11484
