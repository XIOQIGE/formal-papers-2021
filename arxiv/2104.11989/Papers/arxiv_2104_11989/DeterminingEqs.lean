module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastranj, "Lie symmetries of a third
   order PDE system", arXiv:2104.11989, https://arxiv.org/abs/2104.11989. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11989.SystemDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determining Equations and Initial `u₁`-Taylor Coefficient Reduction

Derives the four polynomial determining equations `(29)`–`(212)` of Reza Dastranj,
*"Lie symmetries of a third order PDE system"*, `arXiv:2104.11989` (2021), from the
infinitesimal invariance criteria `(27)`–`(28)`, and extracts the `u₁ = 0` Taylor coefficient
relations `(214)`–`(219)`, `(226)`–`(227)`, `(236)`, `(240)`–`(243)`, and `(253)`–`(256)`.

## Main declarations

- `partialX_congr_open`, `partialY_congr_open`, `partialU_congr_open`, `partialX_div`,
  `partialY_div`, `partialU_div`: open-set congruence and quotient rules for coordinate partials.
- `ThirdOrderCRSystem.F30`, `ThirdOrderCRSystem.G0`, `ThirdOrderCRSystem.G1`: `u₁ = 0` Taylor
  coefficients `F₃(x, y, u, 0)`, `G(x, y, u, 0)`, and `∂_{u₁} G(x, y, u, 0)`.
- `detEq29`, `detEq210`, `detEq211`, `detEq212`: polynomial determining equations `(29)`–`(212)`
  obtained by equating powers of `u₁₁` to zero.
- `eq214`, `eq215`, `eq217`, `eq219`, `eq216`, `eq218`: determination of all 9 first-order
  derivatives of `(ξ, τ, φ)` in terms of `initialTaylorCoeffs V p`.
- `eq226`, `eq227`, `eq236`, `eq243`, `eq256`: key second- and third-order `x`/`u`-derivative
  identities extracted from `u₁⁰`, `u₁¹`, `u₁²` coefficients of `(211)` and `(212)`.

## Source correspondence

- `LieSymm.tex`:
  - Determining equations (``, ``, ``, ``, L257–290):
    `detEq29`, `detEq210`, `detEq211`, `detEq212`.
  - First-order derivative reduction (``–``, L295–323):
    `eq214`, `eq215`, `eq217`, `eq219`, `eq216`, `eq218`.
  - Mixed and third-order `x`-derivatives (``, ``, ``,
    ``–``, ``–``, L352–359, 395–426, 463–478):
    `eq226`, `eq227`, `eq236`, `eq243`, `eq256`.

## Formalization Notes

- In `LieSymm.tex` eq. (25) (L219), the coefficient of `F₁_{xu} u₁²` is printed as `+F1_{xu}u_1^2`
  instead of `+2 F1_{xu}u_1^2`, whereas eq. (212) (L277) already carries the consistent `-6`
  coefficient `-6 * partialX (partialU S.F1) p * partialX (tauOf V) p * u₁ ^ 2` from
  `-3 τ_x u₁₁₂`. `detEq212` records this exact formula directly.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. Open-set partial derivative rules and `u₁ = 0` Taylor extraction lemmas -/

section OpenAndTaylorHelpers

theorem partialX_congr_open {Ω : Set BasePt} (hΩ : IsOpen Ω) {f g : BasePt → ℝ}
    (hfg : ∀ q ∈ Ω, f q = g q) {p : BasePt} (hp : p ∈ Ω) :
    partialX f p = partialX g p := by
  have heq : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hfg
  exact Manifold.indepPartial_congr_nhds 0 heq

theorem partialY_congr_open {Ω : Set BasePt} (hΩ : IsOpen Ω) {f g : BasePt → ℝ}
    (hfg : ∀ q ∈ Ω, f q = g q) {p : BasePt} (hp : p ∈ Ω) :
    partialY f p = partialY g p := by
  have heq : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hfg
  exact Manifold.indepPartial_congr_nhds 1 heq

theorem partialU_congr_open {Ω : Set BasePt} (hΩ : IsOpen Ω) {f g : BasePt → ℝ}
    (hfg : ∀ q ∈ Ω, f q = g q) {p : BasePt} (hp : p ∈ Ω) :
    partialU f p = partialU g p := by
  have heq : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hfg
  exact Manifold.depPartial_congr_nhds heq

lemma partialX_div {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    partialX (fun q ↦ f q / g q) p = (partialX f p * g p - f p * partialX g p) / g p ^ 2 := by
  have hinv_d : HasFDerivAt (fun q ↦ (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
  have hinv : DifferentiableAt ℝ (fun q ↦ (g q)⁻¹) p := hinv_d.differentiableAt
  have hd : partialX (fun q ↦ (g q)⁻¹) p = -partialX g p / g p ^ 2 := by
    rw [partialX_def, partialX_def, Manifold.indepPartial_eq_fderiv 0 hinv,
      Manifold.indepPartial_eq_fderiv 0 hg, hinv_d.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hrew : (fun q ↦ f q / g q) = fun q ↦ f q * (g q)⁻¹ := funext fun q ↦ div_eq_mul_inv _ _
  rw [hrew, partialX_mul hf hinv, hd]
  field_simp [hg0]
  ring

lemma partialY_div {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    partialY (fun q ↦ f q / g q) p = (partialY f p * g p - f p * partialY g p) / g p ^ 2 := by
  have hinv_d : HasFDerivAt (fun q ↦ (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
  have hinv : DifferentiableAt ℝ (fun q ↦ (g q)⁻¹) p := hinv_d.differentiableAt
  have hd : partialY (fun q ↦ (g q)⁻¹) p = -partialY g p / g p ^ 2 := by
    rw [partialY_def, partialY_def, Manifold.indepPartial_eq_fderiv 1 hinv,
      Manifold.indepPartial_eq_fderiv 1 hg, hinv_d.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hrew : (fun q ↦ f q / g q) = fun q ↦ f q * (g q)⁻¹ := funext fun q ↦ div_eq_mul_inv _ _
  rw [hrew, partialY_mul hf hinv, hd]
  field_simp [hg0]
  ring

lemma partialU_div {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    partialU (fun q ↦ f q / g q) p = (partialU f p * g p - f p * partialU g p) / g p ^ 2 := by
  have hinv_d : HasFDerivAt (fun q ↦ (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
  have hinv : DifferentiableAt ℝ (fun q ↦ (g q)⁻¹) p := hinv_d.differentiableAt
  have hd : partialU (fun q ↦ (g q)⁻¹) p = -partialU g p / g p ^ 2 := by
    rw [partialU_def, partialU_def, Manifold.depPartial_eq_fderiv hinv,
      Manifold.depPartial_eq_fderiv hg, hinv_d.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hrew : (fun q ↦ f q / g q) = fun q ↦ f q * (g q)⁻¹ := funext fun q ↦ div_eq_mul_inv _ _
  rw [hrew, partialU_mul hf hinv, hd]
  field_simp [hg0]
  ring

theorem contDiffOn_div {Ω : Set BasePt} {f g : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hg0 : ∀ p ∈ Ω, g p ≠ 0) :
    ContDiffOn ℝ ∞ (fun q ↦ f q / g q) Ω :=
  hf.div hg hg0

lemma quad_eq_zero {a b c : ℝ} (h : ∀ t : ℝ, a * t ^ 2 + b * t + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma deriv_zero_of_eq_zero {h : ℝ → ℝ} (hh : ∀ t : ℝ, h t = 0) : deriv h 0 = 0 := by
  have : h = fun _ ↦ (0 : ℝ) := funext hh
  rw [this, deriv_const]

lemma deriv2_zero_of_eq_zero {h : ℝ → ℝ} (hh : ∀ t : ℝ, h t = 0) :
    deriv (deriv h) 0 = 0 := by
  have : h = fun _ ↦ (0 : ℝ) := funext hh
  simp [this]

private lemma contDiff_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun t ↦ fderiv ℝ f t 1 := funext fun _ ↦ (fderiv_apply_one_eq_deriv).symm
  rw [heq]
  exact (hf.fderiv_right (le_refl _)).clm_apply contDiff_const

lemma deriv_zero_const_add_linear_add_sq_tail (c₀ c₁ : ℝ) {tail : ℝ → ℝ}
    (htail : DifferentiableAt ℝ tail 0) :
    deriv (fun t : ℝ ↦ c₀ + c₁ * t + tail t * t ^ 2) 0 = c₁ := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 0 := hasDerivAt_const 0 c₀
  have h1 : HasDerivAt (fun t : ℝ ↦ c₁ * t) c₁ 0 := by
    simpa using (hasDerivAt_id 0).const_mul c₁
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
    · rfl
    · norm_num
  have h2 : HasDerivAt (fun t : ℝ ↦ tail t * t ^ 2) 0 0 := by
    convert htail.hasDerivAt.mul hsq using 1
    ring
  have htot := (h0.add h1).add h2
  have heq : (fun t : ℝ ↦ c₀ + c₁ * t + tail t * t ^ 2) =
      ((fun _ : ℝ ↦ c₀) + (fun t : ℝ ↦ c₁ * t)) + (fun t : ℝ ↦ tail t * t ^ 2) := rfl
  rw [heq, htot.deriv]
  ring

lemma extract_u1_coeff1 (c₀ c₁ : ℝ) {tail : ℝ → ℝ}
    (htail : DifferentiableAt ℝ tail 0)
    (h : ∀ t : ℝ, c₀ + c₁ * t + tail t * t ^ 2 = 0) : c₁ = 0 := by
  rw [← deriv_zero_const_add_linear_add_sq_tail c₀ c₁ htail]
  exact deriv_zero_of_eq_zero h

lemma extract_u1_coeff1_fn (c₀ : ℝ) {c₁ tail : ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (htail : DifferentiableAt ℝ tail 0)
    (h : ∀ t : ℝ, c₀ + c₁ t * t + tail t * t ^ 2 = 0) : c₁ 0 = 0 := by
  have hd0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 0 := hasDerivAt_const 0 c₀
  have hd1 : HasDerivAt (fun t : ℝ ↦ c₁ t * t) (c₁ 0) 0 := by
    convert (hc₁.differentiable (by simp) 0).hasDerivAt.mul (hasDerivAt_id (0 : ℝ)) using 1
    · rfl
    · simp
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
    · rfl
    · norm_num
  have hd2 : HasDerivAt (fun t : ℝ ↦ tail t * t ^ 2) 0 0 := by
    convert htail.hasDerivAt.mul hsq using 1
    ring
  have htot := (hd0.add hd1).add hd2
  have heq : (fun t : ℝ ↦ c₀ + c₁ t * t + tail t * t ^ 2) =
      ((fun _ : ℝ ↦ c₀) + (fun t : ℝ ↦ c₁ t * t)) + (fun t : ℝ ↦ tail t * t ^ 2) := rfl
  have h0 := deriv_zero_of_eq_zero h
  rw [heq, htot.deriv] at h0
  linarith

lemma deriv2_zero_quad_add_cube_tail (c₀ c₁ : ℝ) {c₂ tail : ℝ → ℝ}
    (hc₂ : ContDiff ℝ ∞ c₂) (htail : ContDiff ℝ ∞ tail) :
    deriv (deriv (fun t : ℝ ↦ c₀ + c₁ * t + c₂ t * t ^ 2 + tail t * t ^ 3)) 0 = 2 * c₂ 0 := by
  have hc2' := contDiff_deriv_of_contDiff hc₂
  have ht' := contDiff_deriv_of_contDiff htail
  have hf1 : deriv (fun t : ℝ ↦ c₀ + c₁ * t + c₂ t * t ^ 2 + tail t * t ^ 3) =
      fun t ↦ c₁ + (2 * c₂ t + (deriv c₂ t + deriv tail t * t + 3 * tail t) * t) * t := by
    funext t
    have d0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 t := hasDerivAt_const t c₀
    have d1 : HasDerivAt (fun s : ℝ ↦ c₁ * s) c₁ t := by
      simpa using (hasDerivAt_id t).const_mul c₁
    have d2 : HasDerivAt (fun s : ℝ ↦ c₂ s * s ^ 2)
        (deriv c₂ t * t ^ 2 + c₂ t * (2 * t)) t := by
      convert (hc₂.differentiable (by simp) t).hasDerivAt.mul ((hasDerivAt_id t).pow 2) using 1
      · rfl
      · simp
    have d3 : HasDerivAt (fun s : ℝ ↦ tail s * s ^ 3)
        (deriv tail t * t ^ 3 + tail t * (3 * t ^ 2)) t := by
      convert (htail.differentiable (by simp) t).hasDerivAt.mul ((hasDerivAt_id t).pow 3) using 1
      · rfl
      · simp
    have dtot := ((d0.add d1).add d2).add d3
    have heq : (fun s : ℝ ↦ c₀ + c₁ * s + c₂ s * s ^ 2 + tail s * s ^ 3) =
        (((fun _ : ℝ ↦ c₀) + (fun s : ℝ ↦ c₁ * s)) + (fun s : ℝ ↦ c₂ s * s ^ 2)) +
          (fun s : ℝ ↦ tail s * s ^ 3) := rfl
    rw [heq, dtot.deriv]
    ring
  rw [hf1]
  have hrem : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * c₂ t +
      (deriv c₂ t + deriv tail t * t + 3 * tail t) * t) 0 := by
    exact ((hc₂.differentiable (by simp) 0).const_mul 2).add
      ((((hc2'.differentiable (by simp) 0).add
        ((ht'.differentiable (by simp) 0).mul differentiableAt_id)).add
          ((htail.differentiable (by simp) 0).const_mul 3)).mul differentiableAt_id)
  have hd0 : HasDerivAt (fun _ : ℝ ↦ c₁) 0 0 := hasDerivAt_const 0 c₁
  have hd1 : HasDerivAt (fun t : ℝ ↦
      (2 * c₂ t + (deriv c₂ t + deriv tail t * t + 3 * tail t) * t) * t) (2 * c₂ 0) 0 := by
    convert hrem.hasDerivAt.mul (hasDerivAt_id (0 : ℝ)) using 1
    · rfl
    · simp
  have htot : (fun t : ℝ ↦ c₁ +
      (2 * c₂ t + (deriv c₂ t + deriv tail t * t + 3 * tail t) * t) * t) =
      (fun _ : ℝ ↦ c₁) +
        fun t : ℝ ↦ (2 * c₂ t + (deriv c₂ t + deriv tail t * t + 3 * tail t) * t) * t := rfl
  rw [htot, (hd0.add hd1).deriv]
  ring

lemma extract_u1_coeff2 (c₀ c₁ : ℝ) {c₂ tail : ℝ → ℝ}
    (hc₂ : ContDiff ℝ ∞ c₂) (htail : ContDiff ℝ ∞ tail)
    (h : ∀ t : ℝ, c₀ + c₁ * t + c₂ t * t ^ 2 + tail t * t ^ 3 = 0) : c₂ 0 = 0 := by
  have h2 := deriv2_zero_of_eq_zero h
  rw [deriv2_zero_quad_add_cube_tail c₀ c₁ hc₂ htail] at h2
  linarith

end OpenAndTaylorHelpers

/-! ### 2. `u₁ = 0` Taylor coefficients of `F₃` and `G`, and determining equations `(29)`–`(212)` -/

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

/-- Zeroth `u₁`-Taylor coefficient `F₃₀(x, y, u) = F₃(x, y, u, 0)` (``). -/
@[expose] def F30 (p : BasePt) : ℝ := S.F3 (p, 0)

/-- Zeroth `u₁`-Taylor coefficient `G₀(x, y, u) = G(x, y, u, 0)` (``). -/
@[expose] def G0 (p : BasePt) : ℝ := S.G (p, 0)

/-- First `u₁`-Taylor coefficient `G₁(x, y, u) = ∂_{u₁} G(x, y, u, 0)` (``). -/
@[expose] noncomputable def G1 (p : BasePt) : ℝ := partialU1 S.G p 0

theorem contDiffOn_F30 : ContDiffOn ℝ ∞ S.F30 Ω :=
  ContDiffOn.comp S.contDiffOn_F3 (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ ⟨hp, trivial⟩

theorem contDiffOn_G0 : ContDiffOn ℝ ∞ S.G0 Ω :=
  ContDiffOn.comp S.contDiffOn_G (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ ⟨hp, trivial⟩

theorem contDiffOn_G1 (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.G1 Ω :=
  ContDiffOn.comp (contDiffOn_partialU1 hΩ S.contDiffOn_G) (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hp ↦ ⟨hp, trivial⟩

private lemma fderiv_baseProd_apply (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ)
    (δp : BasePt) (δu₁ : ℝ) :
    fderiv ℝ g (p, u₁) (δp, δu₁) =
      partialX (fun r ↦ g (r, u₁)) p * δp.1 0 + partialY (fun r ↦ g (r, u₁)) p * δp.1 1 +
        partialU (fun r ↦ g (r, u₁)) p * δp.2 + partialU1 g p u₁ * δu₁ := by
  have hg_at : ContDiffAt ℝ ∞ g (p, u₁) :=
    hg.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  have hd_at : DifferentiableAt ℝ g (p, u₁) := hg_at.differentiableAt (by simp)
  have hd_base : DifferentiableAt ℝ (fun r : BasePt ↦ g (r, u₁)) p :=
    hd_at.comp p (differentiableAt_id.prodMk (differentiableAt_const _))
  have ha : HasFDerivAt (fun r : BasePt ↦ g (r, u₁))
      ((fderiv ℝ g (p, u₁)).comp (ContinuousLinearMap.inl ℝ BasePt ℝ)) p :=
    hd_at.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const u₁ p))
  have hb : HasDerivAt (fun t : ℝ ↦ g (p, t)) (fderiv ℝ g (p, u₁) (0, 1)) u₁ :=
    hd_at.hasFDerivAt.comp_hasDerivAt u₁ ((hasDerivAt_const u₁ p).prodMk (hasDerivAt_id u₁))
  have hvec : (δp, δu₁) = (δp, (0 : ℝ)) + δu₁ • ((0 : BasePt), (1 : ℝ)) := by
    ext <;> simp
  have hfst : fderiv ℝ g (p, u₁) (δp, (0 : ℝ)) = fderiv ℝ (fun r : BasePt ↦ g (r, u₁)) p δp := by
    rw [ha.fderiv]; rfl
  rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm δu₁, hfst, ← hb.deriv,
    Manifold.fderiv_eq_indep_dep_sum hd_base, Fin.sum_univ_two]
  simp only [partialX_def, partialY_def, partialU_def, partialU1_def]

private lemma fderiv_firstEqJet (hΩ : IsOpen Ω) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ)
    (q : Manifold.ScalarJet3 2) (hq1 : (q.1, q.2.1) = p) (hqu1 : q.2.2.1 0 = u₁)
    (v : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ×
      (Fin 2 → Fin 2 → Fin 2 → ℝ)) :
    fderiv ℝ S.firstEqJet q v =
      v.2.2.1 1 -
        ((partialX S.F1 p * u₁ + partialX S.F2 p * u₁ ^ 2 +
            partialX (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * v.1 0 +
          (partialY S.F1 p * u₁ + partialY S.F2 p * u₁ ^ 2 +
            partialY (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * v.1 1 +
          (partialU S.F1 p * u₁ + partialU S.F2 p * u₁ ^ 2 +
            partialU (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * v.2.1 +
          (S.F1 p + 2 * S.F2 p * u₁ + partialU1 S.F3 p u₁ * u₁ ^ 3 +
            3 * S.F3 (p, u₁) * u₁ ^ 2) * v.2.2.1 0) := by
  have hF1 : ContDiffAt ℝ ∞ S.F1 p := S.contDiffOn_F1.contDiffAt (hΩ.mem_nhds hp)
  have hF2 : ContDiffAt ℝ ∞ S.F2 p := S.contDiffOn_F2.contDiffAt (hΩ.mem_nhds hp)
  have hF3 : ContDiffAt ℝ ∞ S.F3 (p, u₁) :=
    S.contDiffOn_F3.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  let baseL : Manifold.ScalarJet3 2 →L[ℝ] BasePt :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).prod
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  let u1L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  let u2L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  have hbq : baseL q = p := hq1
  have hu1q : u1L q = u₁ := hqu1
  have hq_pt : (baseL q, u1L q) = (p, u₁) := Prod.ext hq1 hqu1
  have dF1 : HasFDerivAt (fun r ↦ S.F1 (baseL r))
      ((fderiv ℝ S.F1 p).comp baseL) q := by
    have hd : HasFDerivAt S.F1 (fderiv ℝ S.F1 p) p := (hF1.differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt S.F1 (fderiv ℝ S.F1 p) (baseL q) := hbq.symm ▸ hd
    exact hd'.comp q baseL.hasFDerivAt
  have dF2 : HasFDerivAt (fun r ↦ S.F2 (baseL r))
      ((fderiv ℝ S.F2 p).comp baseL) q := by
    have hd : HasFDerivAt S.F2 (fderiv ℝ S.F2 p) p := (hF2.differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt S.F2 (fderiv ℝ S.F2 p) (baseL q) := hbq.symm ▸ hd
    exact hd'.comp q baseL.hasFDerivAt
  have dF3 : HasFDerivAt (fun r ↦ S.F3 (baseL r, u1L r))
      ((fderiv ℝ S.F3 (p, u₁)).comp (baseL.prod u1L)) q := by
    have hd : HasFDerivAt S.F3 (fderiv ℝ S.F3 (p, u₁)) (p, u₁) :=
      (hF3.differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt S.F3 (fderiv ℝ S.F3 (p, u₁)) (baseL q, u1L q) := hq_pt.symm ▸ hd
    exact hd'.comp q (baseL.hasFDerivAt.prodMk u1L.hasFDerivAt)
  have h1 : fderiv ℝ S.F1 p (v.1, v.2.1) =
      partialX S.F1 p * v.1 0 + partialY S.F1 p * v.1 1 + partialU S.F1 p * v.2.1 := by
    rw [Manifold.fderiv_eq_indep_dep_sum (hF1.differentiableAt (by simp)), Fin.sum_univ_two]
    simp only [partialX_def, partialY_def, partialU_def]
  have h2 : fderiv ℝ S.F2 p (v.1, v.2.1) =
      partialX S.F2 p * v.1 0 + partialY S.F2 p * v.1 1 + partialU S.F2 p * v.2.1 := by
    rw [Manifold.fderiv_eq_indep_dep_sum (hF2.differentiableAt (by simp)), Fin.sum_univ_two]
    simp only [partialX_def, partialY_def, partialU_def]
  have h3 : fderiv ℝ S.F3 (p, u₁) ((v.1, v.2.1), v.2.2.1 0) =
      partialX (fun r ↦ S.F3 (r, u₁)) p * v.1 0 + partialY (fun r ↦ S.F3 (r, u₁)) p * v.1 1 +
        partialU (fun r ↦ S.F3 (r, u₁)) p * v.2.1 + partialU1 S.F3 p u₁ * v.2.2.1 0 :=
    fderiv_baseProd_apply hΩ S.contDiffOn_F3 hp u₁ (v.1, v.2.1) (v.2.2.1 0)
  have hd_u1 : HasFDerivAt u1L u1L q := u1L.hasFDerivAt
  have hd_u2 : HasFDerivAt u2L u2L q := u2L.hasFDerivAt
  have hd_all := hd_u2.fun_sub
    ((dF1.fun_mul hd_u1).fun_add
      ((dF2.fun_mul (hd_u1.pow 2)).fun_add (dF3.fun_mul (hd_u1.pow 3))))
  have heq : S.firstEqJet = fun r ↦ u2L r -
      (S.F1 (baseL r) * u1L r + (S.F2 (baseL r) * u1L r ^ 2 +
        S.F3 (baseL r, u1L r) * u1L r ^ 3)) := by
    funext r
    rw [firstEqJet_def, evalF_def]
    change u2L r - (S.F1 (baseL r) * u1L r + S.F2 (baseL r) * u1L r ^ 2 +
      S.F3 (baseL r, u1L r) * u1L r ^ 3) = _
    ring
  rw [heq, hd_all.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hb_v : baseL v = (v.1, v.2.1) := rfl
  have hu1_v : u1L v = v.2.2.1 0 := rfl
  have hu2_v : u2L v = v.2.2.1 1 := rfl
  rw [hb_v, hu1_v, hu2_v, h1, h2, h3, hbq, hu1q]
  ring

private lemma fderiv_secondEqJet (hΩ : IsOpen Ω) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ)
    (q : Manifold.ScalarJet3 2) (hq1 : (q.1, q.2.1) = p) (hqu1 : q.2.2.1 0 = u₁)
    (v : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ×
      (Fin 2 → Fin 2 → Fin 2 → ℝ)) :
    fderiv ℝ S.secondEqJet q v =
      v.2.2.2.2 0 0 0 -
        (partialX (fun r ↦ S.G (r, u₁)) p * v.1 0 + partialY (fun r ↦ S.G (r, u₁)) p * v.1 1 +
          partialU (fun r ↦ S.G (r, u₁)) p * v.2.1 + partialU1 S.G p u₁ * v.2.2.1 0) := by
  have hG : ContDiffAt ℝ ∞ S.G (p, u₁) :=
    S.contDiffOn_G.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  let baseL : Manifold.ScalarJet3 2 →L[ℝ] BasePt :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).prod
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  let u1L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  let u111L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Fin 2 → ℝ) 0).comp
          ((ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) _).comp
            ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
              ((ContinuousLinearMap.snd ℝ ℝ _).comp
                (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))))
  have hq_pt : (baseL q, u1L q) = (p, u₁) := Prod.ext hq1 hqu1
  have dG : HasFDerivAt (fun r ↦ S.G (baseL r, u1L r))
      ((fderiv ℝ S.G (p, u₁)).comp (baseL.prod u1L)) q := by
    have hd : HasFDerivAt S.G (fderiv ℝ S.G (p, u₁)) (p, u₁) :=
      (hG.differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt S.G (fderiv ℝ S.G (p, u₁)) (baseL q, u1L q) := hq_pt.symm ▸ hd
    exact hd'.comp q (baseL.hasFDerivAt.prodMk u1L.hasFDerivAt)
  have hsplit : fderiv ℝ S.G (p, u₁) ((v.1, v.2.1), v.2.2.1 0) =
      partialX (fun r ↦ S.G (r, u₁)) p * v.1 0 + partialY (fun r ↦ S.G (r, u₁)) p * v.1 1 +
        partialU (fun r ↦ S.G (r, u₁)) p * v.2.1 + partialU1 S.G p u₁ * v.2.2.1 0 :=
    fderiv_baseProd_apply hΩ S.contDiffOn_G hp u₁ (v.1, v.2.1) (v.2.2.1 0)
  have heq : S.secondEqJet = fun r ↦ u111L r - S.G (baseL r, u1L r) := by
    funext r; rw [secondEqJet_def]; rfl
  have hd_sub := u111L.hasFDerivAt.fun_sub dG
  rw [heq, hd_sub.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hb_v : baseL v = (v.1, v.2.1) := rfl
  have hu1_v : u1L v = v.2.2.1 0 := rfl
  have hu111_v : u111L v = v.2.2.2.2 0 0 0 := rfl
  rw [hb_v, hu1_v, hu111_v, hsplit]

/-- Polynomial determining equation `(29)` (``, `LieSymm.tex` lines 257–265). -/
theorem detEq29 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ) :
    -partialY (xiOf V) p * u₁ + S.F1 p * partialX (xiOf V) p * u₁ +
      2 * S.F2 p * partialX (xiOf V) p * u₁ ^ 2 +
      partialU1 S.F3 p u₁ * partialX (xiOf V) p * u₁ ^ 4 +
      3 * S.F3 (p, u₁) * partialX (xiOf V) p * u₁ ^ 3 +
      S.F2 p * partialU (xiOf V) p * u₁ ^ 3 +
      partialU1 S.F3 p u₁ * partialU (xiOf V) p * u₁ ^ 5 +
      2 * S.F3 (p, u₁) * partialU (xiOf V) p * u₁ ^ 4 +
      3 * S.F3 (p, u₁) ^ 2 * partialX (tauOf V) p * u₁ ^ 5 +
      2 * S.F2 p ^ 2 * partialX (tauOf V) p * u₁ ^ 3 +
      S.F1 p ^ 2 * partialX (tauOf V) p * u₁ +
      2 * S.F3 (p, u₁) ^ 2 * partialU (tauOf V) p * u₁ ^ 6 +
      S.F2 p ^ 2 * partialU (tauOf V) p * u₁ ^ 4 -
      S.F3 (p, u₁) * partialY (tauOf V) p * u₁ ^ 3 -
      S.F2 p * partialY (tauOf V) p * u₁ ^ 2 - S.F1 p * partialY (tauOf V) p * u₁ -
      partialX S.F1 p * xiOf V p * u₁ - partialX S.F2 p * xiOf V p * u₁ ^ 2 -
      partialX (fun r ↦ S.F3 (r, u₁)) p * xiOf V p * u₁ ^ 3 -
      partialY S.F1 p * tauOf V p * u₁ - partialY S.F2 p * tauOf V p * u₁ ^ 2 -
      partialY (fun r ↦ S.F3 (r, u₁)) p * tauOf V p * u₁ ^ 3 -
      partialU S.F1 p * phiOf V p * u₁ - partialU S.F2 p * phiOf V p * u₁ ^ 2 -
      partialU (fun r ↦ S.F3 (r, u₁)) p * phiOf V p * u₁ ^ 3 -
      2 * S.F2 p * partialX (phiOf V) p * u₁ -
      partialU1 S.F3 p u₁ * partialX (phiOf V) p * u₁ ^ 3 -
      3 * S.F3 (p, u₁) * partialX (phiOf V) p * u₁ ^ 2 -
      S.F2 p * partialU (phiOf V) p * u₁ ^ 2 -
      partialU1 S.F3 p u₁ * partialU (phiOf V) p * u₁ ^ 4 -
      2 * S.F3 (p, u₁) * partialU (phiOf V) p * u₁ ^ 3 - S.F1 p * partialX (phiOf V) p +
      S.F1 p * S.F2 p * partialU (tauOf V) p * u₁ ^ 3 +
      S.F2 p * partialU1 S.F3 p u₁ * partialU (tauOf V) p * u₁ ^ 6 +
      S.F1 p * partialU1 S.F3 p u₁ * partialU (tauOf V) p * u₁ ^ 5 +
      4 * S.F1 p * S.F3 (p, u₁) * partialX (tauOf V) p * u₁ ^ 3 +
      5 * S.F2 p * S.F3 (p, u₁) * partialX (tauOf V) p * u₁ ^ 4 +
      S.F3 (p, u₁) * partialU1 S.F3 p u₁ * partialX (tauOf V) p * u₁ ^ 6 +
      3 * S.F1 p * S.F2 p * partialX (tauOf V) p * u₁ ^ 2 +
      S.F2 p * partialU1 S.F3 p u₁ * partialX (tauOf V) p * u₁ ^ 5 +
      S.F1 p * partialU1 S.F3 p u₁ * partialX (tauOf V) p * u₁ ^ 4 +
      2 * S.F1 p * S.F3 (p, u₁) * partialU (tauOf V) p * u₁ ^ 4 +
      3 * S.F2 p * S.F3 (p, u₁) * partialU (tauOf V) p * u₁ ^ 5 +
      S.F3 (p, u₁) * partialU1 S.F3 p u₁ * partialU (tauOf V) p * u₁ ^ 7 +
      partialY (phiOf V) p = 0 := by
  rw [isInfinitesimalSymmetryOn_iff] at hV
  have h1 := (hV.2 p hp u₁ 0 0 0 0).1
  rw [Manifold.ScalarPdeVectorField.prolong3Action_def,
    fderiv_firstEqJet S hΩ hp u₁ _ rfl (by simp)] at h1
  have hp1_1 : V.prolong1 (S.prolongedJet p u₁ 0 0 0 0).1 (S.prolongedJet p u₁ 0 0 0 0).2.1
      (S.prolongedJet p u₁ 0 0 0 0).2.2.1 1 = prolongPhiY V p u₁ (S.evalF p u₁) := by
    have hraw := prolong1_one_eq hV.1
      ((S.prolongedJet p u₁ 0 0 0 0).1, (S.prolongedJet p u₁ 0 0 0 0).2.1)
      (S.prolongedJet p u₁ 0 0 0 0).2.2.1
    simp only [ThirdOrderCRSystem.prolongedJet_fst, ThirdOrderCRSystem.prolongedJet_u,
      ThirdOrderCRSystem.prolongedJet_u1_zero, ThirdOrderCRSystem.prolongedJet_u1_one] at hraw
    exact hraw
  have hp1_0 : V.prolong1 (S.prolongedJet p u₁ 0 0 0 0).1 (S.prolongedJet p u₁ 0 0 0 0).2.1
      (S.prolongedJet p u₁ 0 0 0 0).2.2.1 0 = prolongPhiX V p u₁ (S.evalF p u₁) := by
    have hraw := prolong1_zero_eq hV.1
      ((S.prolongedJet p u₁ 0 0 0 0).1, (S.prolongedJet p u₁ 0 0 0 0).2.1)
      (S.prolongedJet p u₁ 0 0 0 0).2.2.1
    simp only [ThirdOrderCRSystem.prolongedJet_fst, ThirdOrderCRSystem.prolongedJet_u,
      ThirdOrderCRSystem.prolongedJet_u1_zero, ThirdOrderCRSystem.prolongedJet_u1_one] at hraw
    exact hraw
  change (V.prolong1 (S.prolongedJet p u₁ 0 0 0 0).1 (S.prolongedJet p u₁ 0 0 0 0).2.1
      (S.prolongedJet p u₁ 0 0 0 0).2.2.1 1) -
    ((partialX S.F1 p * u₁ + partialX S.F2 p * u₁ ^ 2 +
        partialX (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * xiOf V p +
      (partialY S.F1 p * u₁ + partialY S.F2 p * u₁ ^ 2 +
        partialY (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * tauOf V p +
      (partialU S.F1 p * u₁ + partialU S.F2 p * u₁ ^ 2 +
        partialU (fun r ↦ S.F3 (r, u₁)) p * u₁ ^ 3) * phiOf V p +
      (S.F1 p + 2 * S.F2 p * u₁ + partialU1 S.F3 p u₁ * u₁ ^ 3 +
        3 * S.F3 (p, u₁) * u₁ ^ 2) *
        V.prolong1 (S.prolongedJet p u₁ 0 0 0 0).1 (S.prolongedJet p u₁ 0 0 0 0).2.1
          (S.prolongedJet p u₁ 0 0 0 0).2.2.1 0) = 0 at h1
  rw [hp1_1, hp1_0, prolongPhiX_def, prolongPhiY_def, evalF_def] at h1
  linear_combination h1

private lemma detEq28_quad (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ) :
    (-3 * (partialU (xiOf V) p + S.F1 p * partialU (tauOf V) p +
      2 * S.F2 p * partialX (tauOf V) p +
      (6 * S.F3 (p, u₁) * partialX (tauOf V) p + 4 * S.F2 p * partialU (tauOf V) p) * u₁ +
      (6 * partialU1 S.F3 p u₁ * partialX (tauOf V) p +
        9 * S.F3 (p, u₁) * partialU (tauOf V) p) * u₁ ^ 2 +
      (partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p u₁ * partialX (tauOf V) p +
        7 * partialU1 S.F3 p u₁ * partialU (tauOf V) p) * u₁ ^ 3 +
      partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p u₁ * partialU (tauOf V) p * u₁ ^ 4) = 0) ∧
    (3 * partialX (partialU (phiOf V)) p - 3 * partialX (partialX (xiOf V)) p -
      3 * S.F1 p * partialX (partialX (tauOf V)) p -
      6 * partialX S.F1 p * partialX (tauOf V) p -
      9 * partialX (partialU (xiOf V)) p * u₁ + 3 * partialU (partialU (phiOf V)) p * u₁ -
      6 * partialU (partialU (xiOf V)) p * u₁ ^ 2 -
      6 * S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 2 -
      6 * partialX (fun r ↦ partialU1 S.F3 r u₁) p * partialX (tauOf V) p * u₁ ^ 3 -
      6 * partialU (fun r ↦ partialU1 S.F3 r u₁) p * partialX (tauOf V) p * u₁ ^ 4 -
      3 * partialU1 S.F3 p u₁ * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      9 * S.F3 (p, u₁) * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      6 * S.F2 p * partialX (partialX (tauOf V)) p * u₁ -
      6 * partialX (fun r ↦ partialU1 S.F3 r u₁) p * partialU (tauOf V) p * u₁ ^ 4 -
      6 * partialU (fun r ↦ partialU1 S.F3 r u₁) p * partialU (tauOf V) p * u₁ ^ 5 -
      15 * S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 2 -
      21 * S.F3 (p, u₁) * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      9 * S.F1 p * partialX (partialU (tauOf V)) p * u₁ -
      6 * partialU1 S.F3 p u₁ * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      12 * S.F3 (p, u₁) * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialU1 S.F3 p u₁ * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      9 * S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 3 -
      21 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialU (tauOf V) p * u₁ ^ 3 -
      15 * partialX S.F2 p * partialU (tauOf V) p * u₁ ^ 2 -
      12 * partialU S.F1 p * partialU (tauOf V) p * u₁ ^ 2 -
      9 * partialX S.F1 p * partialU (tauOf V) p * u₁ -
      24 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialU (tauOf V) p * u₁ ^ 4 -
      18 * partialU S.F2 p * partialU (tauOf V) p * u₁ ^ 3 -
      18 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (tauOf V) p * u₁ ^ 2 -
      12 * partialX S.F2 p * partialX (tauOf V) p * u₁ -
      21 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (tauOf V) p * u₁ ^ 3 -
      15 * partialU S.F2 p * partialX (tauOf V) p * u₁ ^ 2 -
      9 * partialU S.F1 p * partialX (tauOf V) p * u₁ = 0) ∧
    (S.G (p, u₁) * partialU (phiOf V) p - 3 * S.G (p, u₁) * partialX (xiOf V) p -
      partialU1 S.G p u₁ * partialX (phiOf V) p + partialX (partialX (partialX (phiOf V))) p -
      6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 4 -
      6 * partialX (partialU S.F2) p * partialX (tauOf V) p * u₁ ^ 3 -
      6 * partialX (partialU S.F1) p * partialX (tauOf V) p * u₁ ^ 2 -
      3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 5 -
      3 * partialU (partialU S.F2) p * partialX (tauOf V) p * u₁ ^ 4 -
      3 * partialU (partialU S.F1) p * partialX (tauOf V) p * u₁ ^ 3 -
      3 * partialX (partialX S.F1) p * partialX (tauOf V) p * u₁ -
      3 * partialX (partialX S.F2) p * partialX (tauOf V) p * u₁ ^ 2 -
      3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 3 -
      S.F3 (p, u₁) * partialX (partialX (partialX (tauOf V))) p * u₁ ^ 3 -
      S.F2 p * partialX (partialX (partialX (tauOf V))) p * u₁ ^ 2 -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p * u₁ -
      3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p * u₁ ^ 4 -
      3 * partialU S.F2 p * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      3 * partialU S.F1 p * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      3 * partialX S.F2 p * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p * u₁ -
      3 * S.F3 (p, u₁) * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * S.F2 p * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 3 -
      3 * S.F1 p * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 2 -
      3 * S.F2 p * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * S.F3 (p, u₁) * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 5 -
      3 * S.F1 p * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 3 -
      6 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p * u₁ ^ 5 -
      6 * partialU S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      6 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      6 * partialU S.F1 p * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX S.F1 p * partialX (partialU (tauOf V)) p * u₁ ^ 2 -
      S.F2 p * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 5 -
      S.F3 (p, u₁) * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 6 -
      S.F1 p * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p * u₁ ^ 6 -
      3 * partialU S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      3 * partialU S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialX S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialX S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 5 -
      6 * partialX (partialU S.F2) p * partialU (tauOf V) p * u₁ ^ 4 -
      6 * partialX (partialU S.F1) p * partialU (tauOf V) p * u₁ ^ 3 -
      3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 6 -
      3 * partialU (partialU S.F2) p * partialU (tauOf V) p * u₁ ^ 5 -
      3 * partialU (partialU S.F1) p * partialU (tauOf V) p * u₁ ^ 4 -
      3 * partialX (partialX S.F2) p * partialU (tauOf V) p * u₁ ^ 3 -
      3 * partialX (partialX S.F1) p * partialU (tauOf V) p * u₁ ^ 2 -
      3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 4 -
      partialU1 S.G p u₁ * partialU (phiOf V) p * u₁ +
      partialU1 S.G p u₁ * partialX (xiOf V) p * u₁ +
      partialU1 S.G p u₁ * partialU (xiOf V) p * u₁ ^ 2 -
      3 * S.F1 p * S.G (p, u₁) * partialX (tauOf V) p -
      4 * S.G (p, u₁) * partialU (xiOf V) p * u₁ +
      partialU (partialU (partialU (phiOf V))) p * u₁ ^ 3 +
      3 * partialX (partialX (partialU (phiOf V))) p * u₁ -
      3 * partialX (partialX (partialU (xiOf V))) p * u₁ ^ 2 -
      partialX (partialX (partialX (xiOf V))) p * u₁ -
      3 * partialX (partialU (partialU (xiOf V))) p * u₁ ^ 3 +
      3 * partialX (partialU (partialU (phiOf V))) p * u₁ ^ 2 -
      partialU (partialU (partialU (xiOf V))) p * u₁ ^ 4 +
      S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ +
      S.F3 (p, u₁) * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 4 +
      S.F2 p * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 3 +
      S.F1 p * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 2 -
      3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialX (tauOf V) p * u₁ ^ 3 -
      9 * S.F3 (p, u₁) * S.G (p, u₁) * partialX (tauOf V) p * u₁ ^ 2 -
      6 * S.F2 p * S.G (p, u₁) * partialX (tauOf V) p * u₁ -
      3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 4 +
      S.F3 (p, u₁) * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ ^ 3 +
      S.F2 p * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ ^ 2 -
      10 * S.F3 (p, u₁) * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 3 -
      7 * S.F2 p * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 2 -
      4 * S.F1 p * S.G (p, u₁) * partialU (tauOf V) p * u₁ -
      partialX (fun r ↦ S.G (r, u₁)) p * xiOf V p -
      partialY (fun r ↦ S.G (r, u₁)) p * tauOf V p -
      partialU (fun r ↦ S.G (r, u₁)) p * phiOf V p = 0) := by
  rw [isInfinitesimalSymmetryOn_iff] at hV
  refine quad_eq_zero fun u₁₁ ↦ ?_
  have h2 := (hV.2 p hp u₁ u₁₁ 0 0 0).2
  rw [Manifold.ScalarPdeVectorField.prolong3Action_def,
    fderiv_secondEqJet S hΩ hp u₁ _ rfl (by simp)] at h2
  have hsymm := S.prolongedJet_isSymm p u₁ u₁₁ 0 0 0
  have h2' : V.prolong3 (S.prolongedJet p u₁ u₁₁ 0 0 0).1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.2 0 0 0 =
      prolongPhiXXX V p u₁ (S.evalF p u₁) u₁₁ (S.rhsU12 p u₁ u₁₁) (S.G (p, u₁))
        (S.rhsU112 p u₁ u₁₁) := by
    have hraw := prolong3_zero_zero_zero_eq hV.1
      ((S.prolongedJet p u₁ u₁₁ 0 0 0).1, (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1)
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.2 hsymm
    simp only [prolongedJet_fst, prolongedJet_u, prolongedJet_u1_zero, prolongedJet_u1_one,
      prolongedJet_u2_zero_zero, prolongedJet_u2_zero_one, prolongedJet_u3_zero_zero_zero,
      prolongedJet_u3_zero_zero_one] at hraw
    exact hraw
  have h2'' : V.prolong1 (S.prolongedJet p u₁ u₁₁ 0 0 0).1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1 0 = prolongPhiX V p u₁ (S.evalF p u₁) := by
    have hraw := prolong1_zero_eq hV.1
      ((S.prolongedJet p u₁ u₁₁ 0 0 0).1, (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1)
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1
    simp only [prolongedJet_fst, prolongedJet_u, prolongedJet_u1_zero, prolongedJet_u1_one] at hraw
    exact hraw
  change (V.prolong3 (S.prolongedJet p u₁ u₁₁ 0 0 0).1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.1
      (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.2.2 0 0 0) -
      (partialX (fun r ↦ S.G (r, u₁)) p * xiOf V p +
        partialY (fun r ↦ S.G (r, u₁)) p * tauOf V p +
        partialU (fun r ↦ S.G (r, u₁)) p * phiOf V p +
        partialU1 S.G p u₁ * V.prolong1 (S.prolongedJet p u₁ u₁₁ 0 0 0).1
          (S.prolongedJet p u₁ u₁₁ 0 0 0).2.1 (S.prolongedJet p u₁ u₁₁ 0 0 0).2.2.1 0) = 0 at h2
  rw [h2', h2'', prolongPhiX_def, prolongPhiXXX_def, evalF_def, rhsU12_def, rhsU112_def] at h2
  linear_combination h2

/-- Polynomial determining equation `(210)` (``, `LieSymm.tex` lines 267–270). -/
theorem detEq210 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ) :
    partialU (xiOf V) p + S.F1 p * partialU (tauOf V) p + 2 * S.F2 p * partialX (tauOf V) p +
      (6 * S.F3 (p, u₁) * partialX (tauOf V) p + 4 * S.F2 p * partialU (tauOf V) p) * u₁ +
      (6 * partialU1 S.F3 p u₁ * partialX (tauOf V) p +
        9 * S.F3 (p, u₁) * partialU (tauOf V) p) * u₁ ^ 2 +
      (partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p u₁ * partialX (tauOf V) p +
        7 * partialU1 S.F3 p u₁ * partialU (tauOf V) p) * u₁ ^ 3 +
      partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p u₁ * partialU (tauOf V) p * u₁ ^ 4 = 0 := by
  linarith [(S.detEq28_quad hΩ hV hp u₁).1]

/-- Polynomial determining equation `(211)` (``, `LieSymm.tex` lines 272–274). -/
theorem detEq211 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ) :
    3 * partialX (partialU (phiOf V)) p - 3 * partialX (partialX (xiOf V)) p -
      3 * S.F1 p * partialX (partialX (tauOf V)) p -
      6 * partialX S.F1 p * partialX (tauOf V) p -
      9 * partialX (partialU (xiOf V)) p * u₁ + 3 * partialU (partialU (phiOf V)) p * u₁ -
      6 * partialU (partialU (xiOf V)) p * u₁ ^ 2 -
      6 * S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 2 -
      6 * partialX (fun r ↦ partialU1 S.F3 r u₁) p * partialX (tauOf V) p * u₁ ^ 3 -
      6 * partialU (fun r ↦ partialU1 S.F3 r u₁) p * partialX (tauOf V) p * u₁ ^ 4 -
      3 * partialU1 S.F3 p u₁ * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      9 * S.F3 (p, u₁) * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      6 * S.F2 p * partialX (partialX (tauOf V)) p * u₁ -
      6 * partialX (fun r ↦ partialU1 S.F3 r u₁) p * partialU (tauOf V) p * u₁ ^ 4 -
      6 * partialU (fun r ↦ partialU1 S.F3 r u₁) p * partialU (tauOf V) p * u₁ ^ 5 -
      15 * S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 2 -
      21 * S.F3 (p, u₁) * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      9 * S.F1 p * partialX (partialU (tauOf V)) p * u₁ -
      6 * partialU1 S.F3 p u₁ * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      12 * S.F3 (p, u₁) * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialU1 S.F3 p u₁ * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      9 * S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 3 -
      21 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialU (tauOf V) p * u₁ ^ 3 -
      15 * partialX S.F2 p * partialU (tauOf V) p * u₁ ^ 2 -
      12 * partialU S.F1 p * partialU (tauOf V) p * u₁ ^ 2 -
      9 * partialX S.F1 p * partialU (tauOf V) p * u₁ -
      24 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialU (tauOf V) p * u₁ ^ 4 -
      18 * partialU S.F2 p * partialU (tauOf V) p * u₁ ^ 3 -
      18 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (tauOf V) p * u₁ ^ 2 -
      12 * partialX S.F2 p * partialX (tauOf V) p * u₁ -
      21 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (tauOf V) p * u₁ ^ 3 -
      15 * partialU S.F2 p * partialX (tauOf V) p * u₁ ^ 2 -
      9 * partialU S.F1 p * partialX (tauOf V) p * u₁ = 0 :=
  (S.detEq28_quad hΩ hV hp u₁).2.1

/-- Polynomial determining equation `(212)` (``, `LieSymm.tex` lines 276–290,
with the exact `-6 * F1_xu * τ_x * u₁²` coefficient from `D_x²(F)`). -/
theorem detEq212 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (u₁ : ℝ) :
    S.G (p, u₁) * partialU (phiOf V) p - 3 * S.G (p, u₁) * partialX (xiOf V) p -
      partialU1 S.G p u₁ * partialX (phiOf V) p + partialX (partialX (partialX (phiOf V))) p -
      6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 4 -
      6 * partialX (partialU S.F2) p * partialX (tauOf V) p * u₁ ^ 3 -
      6 * partialX (partialU S.F1) p * partialX (tauOf V) p * u₁ ^ 2 -
      3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 5 -
      3 * partialU (partialU S.F2) p * partialX (tauOf V) p * u₁ ^ 4 -
      3 * partialU (partialU S.F1) p * partialX (tauOf V) p * u₁ ^ 3 -
      3 * partialX (partialX S.F1) p * partialX (tauOf V) p * u₁ -
      3 * partialX (partialX S.F2) p * partialX (tauOf V) p * u₁ ^ 2 -
      3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p * u₁ ^ 3 -
      S.F3 (p, u₁) * partialX (partialX (partialX (tauOf V))) p * u₁ ^ 3 -
      S.F2 p * partialX (partialX (partialX (tauOf V))) p * u₁ ^ 2 -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p * u₁ -
      3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p * u₁ ^ 4 -
      3 * partialU S.F2 p * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p * u₁ ^ 3 -
      3 * partialU S.F1 p * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      3 * partialX S.F2 p * partialX (partialX (tauOf V)) p * u₁ ^ 2 -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p * u₁ -
      3 * S.F3 (p, u₁) * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * S.F2 p * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 3 -
      3 * S.F1 p * partialX (partialX (partialU (tauOf V))) p * u₁ ^ 2 -
      3 * S.F2 p * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * S.F3 (p, u₁) * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 5 -
      3 * S.F1 p * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 3 -
      6 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p * u₁ ^ 5 -
      6 * partialU S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      6 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p * u₁ ^ 4 -
      6 * partialU S.F1 p * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX S.F2 p * partialX (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX S.F1 p * partialX (partialU (tauOf V)) p * u₁ ^ 2 -
      S.F2 p * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 5 -
      S.F3 (p, u₁) * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 6 -
      S.F1 p * partialU (partialU (partialU (tauOf V))) p * u₁ ^ 4 -
      3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p * u₁ ^ 6 -
      3 * partialU S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p * u₁ ^ 5 -
      3 * partialU S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialX S.F2 p * partialU (partialU (tauOf V)) p * u₁ ^ 4 -
      3 * partialX S.F1 p * partialU (partialU (tauOf V)) p * u₁ ^ 3 -
      6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 5 -
      6 * partialX (partialU S.F2) p * partialU (tauOf V) p * u₁ ^ 4 -
      6 * partialX (partialU S.F1) p * partialU (tauOf V) p * u₁ ^ 3 -
      3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 6 -
      3 * partialU (partialU S.F2) p * partialU (tauOf V) p * u₁ ^ 5 -
      3 * partialU (partialU S.F1) p * partialU (tauOf V) p * u₁ ^ 4 -
      3 * partialX (partialX S.F2) p * partialU (tauOf V) p * u₁ ^ 3 -
      3 * partialX (partialX S.F1) p * partialU (tauOf V) p * u₁ ^ 2 -
      3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p * u₁ ^ 4 -
      partialU1 S.G p u₁ * partialU (phiOf V) p * u₁ +
      partialU1 S.G p u₁ * partialX (xiOf V) p * u₁ +
      partialU1 S.G p u₁ * partialU (xiOf V) p * u₁ ^ 2 -
      3 * S.F1 p * S.G (p, u₁) * partialX (tauOf V) p -
      4 * S.G (p, u₁) * partialU (xiOf V) p * u₁ +
      partialU (partialU (partialU (phiOf V))) p * u₁ ^ 3 +
      3 * partialX (partialX (partialU (phiOf V))) p * u₁ -
      3 * partialX (partialX (partialU (xiOf V))) p * u₁ ^ 2 -
      partialX (partialX (partialX (xiOf V))) p * u₁ -
      3 * partialX (partialU (partialU (xiOf V))) p * u₁ ^ 3 +
      3 * partialX (partialU (partialU (phiOf V))) p * u₁ ^ 2 -
      partialU (partialU (partialU (xiOf V))) p * u₁ ^ 4 +
      S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ +
      S.F3 (p, u₁) * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 4 +
      S.F2 p * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 3 +
      S.F1 p * partialU1 S.G p u₁ * partialU (tauOf V) p * u₁ ^ 2 -
      3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialX (tauOf V) p * u₁ ^ 3 -
      9 * S.F3 (p, u₁) * S.G (p, u₁) * partialX (tauOf V) p * u₁ ^ 2 -
      6 * S.F2 p * S.G (p, u₁) * partialX (tauOf V) p * u₁ -
      3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 4 +
      S.F3 (p, u₁) * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ ^ 3 +
      S.F2 p * partialU1 S.G p u₁ * partialX (tauOf V) p * u₁ ^ 2 -
      10 * S.F3 (p, u₁) * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 3 -
      7 * S.F2 p * S.G (p, u₁) * partialU (tauOf V) p * u₁ ^ 2 -
      4 * S.F1 p * S.G (p, u₁) * partialU (tauOf V) p * u₁ -
      partialX (fun r ↦ S.G (r, u₁)) p * xiOf V p -
      partialY (fun r ↦ S.G (r, u₁)) p * tauOf V p -
      partialU (fun r ↦ S.G (r, u₁)) p * phiOf V p = 0 :=
  (S.detEq28_quad hΩ hV hp u₁).2.2

/-! ### 3. `u₁ = 0` Taylor extraction: equations `(214)`–`(219)`, `(226)`–`(227)`, `(236)` -/

private lemma contDiff_slice_of_prod {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ g (p, t)) :=
  contDiffOn_univ.mp (ContDiffOn.comp hg (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ ↦ ⟨hp, trivial⟩))

private lemma contDiff_slice_fderiv (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (v : BasePt × ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ fderiv ℝ g (p, t) v) := by
  have hf : ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ fderiv ℝ g q v) (Ω ×ˢ Set.univ) :=
    (hg.fderiv_of_isOpen (hΩ.prod isOpen_univ) (le_refl _)).clm_apply contDiffOn_const
  exact contDiffOn_univ.mp (ContDiffOn.comp hf (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ ↦ ⟨hp, trivial⟩))

private lemma contDiff_slice_partialX (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ partialX (fun r ↦ g (r, t)) p) := by
  have heq : (fun t : ℝ ↦ partialX (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((Pi.single 0 1, 0), 0) :=
    funext fun t ↦ by simpa using (fderiv_baseProd_apply hΩ hg hp t (Pi.single 0 1, 0) 0).symm
  rw [heq]
  exact contDiff_slice_fderiv hΩ hg hp _

private lemma contDiff_slice_partialY (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ partialY (fun r ↦ g (r, t)) p) := by
  have heq : (fun t : ℝ ↦ partialY (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((Pi.single 1 1, 0), 0) :=
    funext fun t ↦ by simpa using (fderiv_baseProd_apply hΩ hg hp t (Pi.single 1 1, 0) 0).symm
  rw [heq]
  exact contDiff_slice_fderiv hΩ hg hp _

private lemma contDiff_slice_partialU (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ partialU (fun r ↦ g (r, t)) p) := by
  have heq : (fun t : ℝ ↦ partialU (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((0, 1), 0) :=
    funext fun t ↦ by simpa using (fderiv_baseProd_apply hΩ hg hp t (0, 1) 0).symm
  rw [heq]
  exact contDiff_slice_fderiv hΩ hg hp _

/-- Equation `(214)` (``): `3 F₃₀ τ_x + 2 F₂ τ_u = 0` on `Ω`. -/
theorem eq214 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    3 * S.F30 p * partialX (tauOf V) p + 2 * S.F2 p * partialU (tauOf V) p = 0 := by
  have hF3 := contDiff_slice_of_prod S.contDiffOn_F3 hp
  have hF3u1 := contDiff_slice_of_prod (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have hF3u1u1 := contDiff_slice_of_prod
    (contDiffOn_partialU1 hΩ (contDiffOn_partialU1 hΩ S.contDiffOn_F3)) hp
  have hc1 : ContDiff ℝ ∞ (fun t : ℝ ↦
      6 * partialX (tauOf V) p * S.F3 (p, t) + 4 * S.F2 p * partialU (tauOf V) p) := by fun_prop
  have htail : ContDiff ℝ ∞ (fun t : ℝ ↦
      (6 * partialX (tauOf V) p * partialU1 S.F3 p t + 9 * partialU (tauOf V) p * S.F3 (p, t)) +
      (partialX (tauOf V) p * partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p t +
        7 * partialU (tauOf V) p * partialU1 S.F3 p t) * t +
      (partialU (tauOf V) p * partialU1 (fun r ↦ partialU1 S.F3 r.1 r.2) p t) * t ^ 2) := by
    fun_prop
  have hex := extract_u1_coeff1_fn
    (partialU (xiOf V) p + S.F1 p * partialU (tauOf V) p + 2 * S.F2 p * partialX (tauOf V) p)
    hc1 (htail.differentiable (by simp) 0) fun t ↦ by
      have ht := S.detEq210 hΩ hV hp t
      linarith [ht]
  simp only [F30]
  linarith

/-- Equation `(215)` (``): `τ_u = -(3 F₃₀ / (2 F₂)) τ_x` on `Ω`. -/
theorem eq215 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (tauOf V) p = -(3 * S.F30 p / (2 * S.F2 p)) * partialX (tauOf V) p := by
  have hF2 : S.F2 p ≠ 0 := S.F2_ne_zero p hp
  have h14 := S.eq214 hΩ hV hp
  field_simp [hF2]
  linarith

/-- Equation `(217)` (``): `ξ_u = -F₁ τ_u - 2 F₂ τ_x` on `Ω`. -/
theorem eq217 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (xiOf V) p = -S.F1 p * partialU (tauOf V) p - 2 * S.F2 p * partialX (tauOf V) p := by
  have h0 := S.detEq210 hΩ hV hp 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
  linarith

/-- Equation `(219)` (``): `φ_y = F₁ φ_x` on `Ω`. -/
theorem eq219 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (phiOf V) p = S.F1 p * partialX (phiOf V) p := by
  have h0 := S.detEq29 hΩ hV hp 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero] at h0
  linarith

/-- Equation `(216)` (``): `τ_y` in terms of `C(p)` on `Ω`. -/
theorem eq216 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (tauOf V) p =
      (2 * S.F2 p * partialX (xiOf V) p + 3 * S.F1 p * S.F2 p * partialX (tauOf V) p -
        partialX S.F2 p * xiOf V p - partialY S.F2 p * tauOf V p - partialU S.F2 p * phiOf V p -
        3 * S.F30 p * partialX (phiOf V) p - S.F2 p * partialU (phiOf V) p) / S.F2 p := by
  have hF2 : S.F2 p ≠ 0 := S.F2_ne_zero p hp
  have hF3 := contDiff_slice_of_prod S.contDiffOn_F3 hp
  have hF3x := contDiff_slice_partialX hΩ S.contDiffOn_F3 hp
  have hF3y := contDiff_slice_partialY hΩ S.contDiffOn_F3 hp
  have hF3u := contDiff_slice_partialU hΩ S.contDiffOn_F3 hp
  have hF3u1 := contDiff_slice_of_prod (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have hc2 : ContDiff ℝ ∞ (fun t : ℝ ↦
      2 * S.F2 p * partialX (xiOf V) p - S.F2 p * partialY (tauOf V) p -
        partialX S.F2 p * xiOf V p - partialY S.F2 p * tauOf V p - partialU S.F2 p * phiOf V p -
        3 * S.F3 (p, t) * partialX (phiOf V) p - S.F2 p * partialU (phiOf V) p +
        3 * S.F1 p * S.F2 p * partialX (tauOf V) p) := by fun_prop
  have htail : ContDiff ℝ ∞ (fun t : ℝ ↦
      (3 * S.F3 (p, t) * partialX (xiOf V) p + S.F2 p * partialU (xiOf V) p +
        2 * S.F2 p ^ 2 * partialX (tauOf V) p - S.F3 (p, t) * partialY (tauOf V) p -
        partialX (fun r ↦ S.F3 (r, t)) p * xiOf V p -
        partialY (fun r ↦ S.F3 (r, t)) p * tauOf V p -
        partialU (fun r ↦ S.F3 (r, t)) p * phiOf V p -
        partialU1 S.F3 p t * partialX (phiOf V) p - 2 * S.F3 (p, t) * partialU (phiOf V) p +
        S.F1 p * S.F2 p * partialU (tauOf V) p +
        4 * S.F1 p * S.F3 (p, t) * partialX (tauOf V) p) +
      (partialU1 S.F3 p t * partialX (xiOf V) p + 2 * S.F3 (p, t) * partialU (xiOf V) p +
        5 * S.F2 p * S.F3 (p, t) * partialX (tauOf V) p +
        S.F1 p * partialU1 S.F3 p t * partialX (tauOf V) p +
        2 * S.F1 p * S.F3 (p, t) * partialU (tauOf V) p +
        S.F2 p ^ 2 * partialU (tauOf V) p -
        partialU1 S.F3 p t * partialU (phiOf V) p) * t +
      (partialU1 S.F3 p t * partialU (xiOf V) p + 3 * S.F3 (p, t) ^ 2 * partialX (tauOf V) p +
        S.F1 p * partialU1 S.F3 p t * partialU (tauOf V) p +
        S.F2 p * partialU1 S.F3 p t * partialX (tauOf V) p +
        3 * S.F2 p * S.F3 (p, t) * partialU (tauOf V) p) * t ^ 2 +
      (2 * S.F3 (p, t) ^ 2 * partialU (tauOf V) p +
        S.F2 p * partialU1 S.F3 p t * partialU (tauOf V) p +
        S.F3 (p, t) * partialU1 S.F3 p t * partialX (tauOf V) p) * t ^ 3 +
      (S.F3 (p, t) * partialU1 S.F3 p t * partialU (tauOf V) p) * t ^ 4) := by
    fun_prop
  have hex := extract_u1_coeff2
    (partialY (phiOf V) p - S.F1 p * partialX (phiOf V) p)
    (-partialY (xiOf V) p + S.F1 p * partialX (xiOf V) p + S.F1 p ^ 2 * partialX (tauOf V) p -
      S.F1 p * partialY (tauOf V) p - partialX S.F1 p * xiOf V p - partialY S.F1 p * tauOf V p -
      partialU S.F1 p * phiOf V p - 2 * S.F2 p * partialX (phiOf V) p)
    hc2 htail fun t ↦ by
      have ht := S.detEq29 hΩ hV hp t
      linarith [ht]
  simp only [F30]
  field_simp [hF2]
  linarith

/-- Equation `(218)` (``): `ξ_y` in terms of `C(p)` on `Ω`. -/
theorem eq218 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (xiOf V) p =
      S.F1 p * partialX (xiOf V) p + S.F1 p ^ 2 * partialX (tauOf V) p -
        S.F1 p * partialY (tauOf V) p - partialX S.F1 p * xiOf V p -
        partialY S.F1 p * tauOf V p - partialU S.F1 p * phiOf V p -
        2 * S.F2 p * partialX (phiOf V) p := by
  have hF3 := contDiff_slice_of_prod S.contDiffOn_F3 hp
  have hF3x := contDiff_slice_partialX hΩ S.contDiffOn_F3 hp
  have hF3y := contDiff_slice_partialY hΩ S.contDiffOn_F3 hp
  have hF3u := contDiff_slice_partialU hΩ S.contDiffOn_F3 hp
  have hF3u1 := contDiff_slice_of_prod (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have htail : ContDiff ℝ ∞ (fun t : ℝ ↦
      (2 * S.F2 p * partialX (xiOf V) p - S.F2 p * partialY (tauOf V) p -
        partialX S.F2 p * xiOf V p - partialY S.F2 p * tauOf V p - partialU S.F2 p * phiOf V p -
        3 * S.F3 (p, t) * partialX (phiOf V) p - S.F2 p * partialU (phiOf V) p +
        3 * S.F1 p * S.F2 p * partialX (tauOf V) p) +
      (3 * S.F3 (p, t) * partialX (xiOf V) p + S.F2 p * partialU (xiOf V) p +
        2 * S.F2 p ^ 2 * partialX (tauOf V) p - S.F3 (p, t) * partialY (tauOf V) p -
        partialX (fun r ↦ S.F3 (r, t)) p * xiOf V p -
        partialY (fun r ↦ S.F3 (r, t)) p * tauOf V p -
        partialU (fun r ↦ S.F3 (r, t)) p * phiOf V p -
        partialU1 S.F3 p t * partialX (phiOf V) p - 2 * S.F3 (p, t) * partialU (phiOf V) p +
        S.F1 p * S.F2 p * partialU (tauOf V) p +
        4 * S.F1 p * S.F3 (p, t) * partialX (tauOf V) p) * t +
      (partialU1 S.F3 p t * partialX (xiOf V) p + 2 * S.F3 (p, t) * partialU (xiOf V) p +
        5 * S.F2 p * S.F3 (p, t) * partialX (tauOf V) p +
        S.F1 p * partialU1 S.F3 p t * partialX (tauOf V) p +
        2 * S.F1 p * S.F3 (p, t) * partialU (tauOf V) p +
        S.F2 p ^ 2 * partialU (tauOf V) p -
        partialU1 S.F3 p t * partialU (phiOf V) p) * t ^ 2 +
      (partialU1 S.F3 p t * partialU (xiOf V) p + 3 * S.F3 (p, t) ^ 2 * partialX (tauOf V) p +
        S.F1 p * partialU1 S.F3 p t * partialU (tauOf V) p +
        S.F2 p * partialU1 S.F3 p t * partialX (tauOf V) p +
        3 * S.F2 p * S.F3 (p, t) * partialU (tauOf V) p) * t ^ 3 +
      (2 * S.F3 (p, t) ^ 2 * partialU (tauOf V) p +
        S.F2 p * partialU1 S.F3 p t * partialU (tauOf V) p +
        S.F3 (p, t) * partialU1 S.F3 p t * partialX (tauOf V) p) * t ^ 4 +
      (S.F3 (p, t) * partialU1 S.F3 p t * partialU (tauOf V) p) * t ^ 5) := by
    fun_prop
  have hex := extract_u1_coeff1
    (partialY (phiOf V) p - S.F1 p * partialX (phiOf V) p)
    (-partialY (xiOf V) p + S.F1 p * partialX (xiOf V) p + S.F1 p ^ 2 * partialX (tauOf V) p -
      S.F1 p * partialY (tauOf V) p - partialX S.F1 p * xiOf V p - partialY S.F1 p * tauOf V p -
      partialU S.F1 p * phiOf V p - 2 * S.F2 p * partialX (phiOf V) p)
    (htail.differentiable (by simp) 0) fun t ↦ by
      have ht := S.detEq29 hΩ hV hp t
      linarith [ht]
  linarith

/-- Equation `(226)` / `(240)` (``, ``): `φ_xu` from `u₁⁰` in `(211)`. -/
theorem eq226 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (phiOf V)) p =
      partialX (partialX (xiOf V)) p + S.F1 p * partialX (partialX (tauOf V)) p +
        2 * partialX S.F1 p * partialX (tauOf V) p := by
  have h0 := S.detEq211 hΩ hV hp 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero] at h0
  linarith

/-- Equation `(227)` (``): `φ_uu` from `u₁¹` in `(211)`. -/
theorem eq227 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (phiOf V)) p =
      3 * partialX (partialU (xiOf V)) p + 2 * S.F2 p * partialX (partialX (tauOf V)) p +
        3 * S.F1 p * partialX (partialU (tauOf V)) p + 3 * partialU S.F1 p * partialX (tauOf V) p +
        3 * partialX S.F1 p * partialU (tauOf V) p +
        4 * partialX S.F2 p * partialX (tauOf V) p := by
  have hF3 := contDiff_slice_of_prod S.contDiffOn_F3 hp
  have hF3x := contDiff_slice_partialX hΩ S.contDiffOn_F3 hp
  have hF3u := contDiff_slice_partialU hΩ S.contDiffOn_F3 hp
  have hF3u1 := contDiff_slice_of_prod (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have hF3xu1 := contDiff_slice_partialX hΩ (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have hF3uu1 := contDiff_slice_partialU hΩ (contDiffOn_partialU1 hΩ S.contDiffOn_F3) hp
  have htail : ContDiff ℝ ∞ (fun t : ℝ ↦
      (-6 * partialU (partialU (xiOf V)) p - 6 * S.F1 p * partialU (partialU (tauOf V)) p -
        9 * S.F3 (p, t) * partialX (partialX (tauOf V)) p -
        15 * S.F2 p * partialX (partialU (tauOf V)) p -
        15 * partialX S.F2 p * partialU (tauOf V) p -
        12 * partialU S.F1 p * partialU (tauOf V) p -
        18 * partialX (fun r ↦ S.F3 (r, t)) p * partialX (tauOf V) p -
        15 * partialU S.F2 p * partialX (tauOf V) p) +
      (-6 * partialX (fun r ↦ partialU1 S.F3 r t) p * partialX (tauOf V) p -
        3 * partialU1 S.F3 p t * partialX (partialX (tauOf V)) p -
        21 * S.F3 (p, t) * partialX (partialU (tauOf V)) p -
        9 * S.F2 p * partialU (partialU (tauOf V)) p -
        21 * partialX (fun r ↦ S.F3 (r, t)) p * partialU (tauOf V) p -
        18 * partialU S.F2 p * partialU (tauOf V) p -
        21 * partialU (fun r ↦ S.F3 (r, t)) p * partialX (tauOf V) p) * t +
      (-6 * partialU (fun r ↦ partialU1 S.F3 r t) p * partialX (tauOf V) p -
        6 * partialX (fun r ↦ partialU1 S.F3 r t) p * partialU (tauOf V) p -
        6 * partialU1 S.F3 p t * partialX (partialU (tauOf V)) p -
        12 * S.F3 (p, t) * partialU (partialU (tauOf V)) p -
        24 * partialU (fun r ↦ S.F3 (r, t)) p * partialU (tauOf V) p) * t ^ 2 +
      (-6 * partialU (fun r ↦ partialU1 S.F3 r t) p * partialU (tauOf V) p -
        3 * partialU1 S.F3 p t * partialU (partialU (tauOf V)) p) * t ^ 3) := by
    fun_prop
  have hex := extract_u1_coeff1
    (3 * partialX (partialU (phiOf V)) p - 3 * partialX (partialX (xiOf V)) p -
      3 * S.F1 p * partialX (partialX (tauOf V)) p - 6 * partialX S.F1 p * partialX (tauOf V) p)
    (-9 * partialX (partialU (xiOf V)) p + 3 * partialU (partialU (phiOf V)) p -
      6 * S.F2 p * partialX (partialX (tauOf V)) p - 9 * S.F1 p * partialX (partialU (tauOf V)) p -
      9 * partialX S.F1 p * partialU (tauOf V) p - 12 * partialX S.F2 p * partialX (tauOf V) p -
      9 * partialU S.F1 p * partialX (tauOf V) p)
    (htail.differentiable (by simp) 0) fun t ↦ by
      have ht := S.detEq211 hΩ hV hp t
      linarith [ht]
  linarith

/-- Equation `(236)` (``): `φ_xxx` from `u₁⁰` in `(212)`. -/
theorem eq236 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialX (phiOf V))) p =
      3 * S.F1 p * S.G0 p * partialX (tauOf V) p - S.G0 p * partialU (phiOf V) p +
        3 * S.G0 p * partialX (xiOf V) p + S.G1 p * partialX (phiOf V) p +
        partialX S.G0 p * xiOf V p + partialY S.G0 p * tauOf V p +
        partialU S.G0 p * phiOf V p := by
  have h0 := S.detEq212 hΩ hV hp 0
  have hGx : partialX (fun r ↦ S.G (r, 0)) p = partialX S.G0 p := rfl
  have hGy : partialY (fun r ↦ S.G (r, 0)) p = partialY S.G0 p := rfl
  have hGu : partialU (fun r ↦ S.G (r, 0)) p = partialU S.G0 p := rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero, hGx, hGy, hGu] at h0
  simp only [G0, G1]
  linarith

end ThirdOrderCRSystem

end Papers.arxiv_2104_11989
