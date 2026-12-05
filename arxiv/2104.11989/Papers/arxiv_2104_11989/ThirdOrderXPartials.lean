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

public import Papers.arxiv_2104_11989.SecondOrderPartials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure `x`-Order-3 Partial Derivatives and `derivX` Transition Matrix

Formalizes third-order Clairaut symmetry helpers, smooth `u₁ = 0` Taylor extraction, the
higher `u₁`-Taylor coefficients `G2`, `G3`, equations `(236)`, `(240)`–`(243)`, and
`(253)`–`(256)` of Reza Dastranj, *"Lie symmetries of a third order PDE system"*,
`arXiv:2104.11989` (2021), and the complete 10×10 `C^∞(Ω)` transition matrix `derivX` for
`∂_x C(x, y, u)`.

## Main declarations

- `partialU_partialXX_eq`, `partialY_partialXX_eq`, `extract_u1_coeff1_smooth`,
  `extract_u1_coeff2_smooth`: third-order Clairaut swaps and smooth Taylor coefficient
  extraction at `u₁ = 0`.
- `ThirdOrderCRSystem.G2`, `ThirdOrderCRSystem.G3`: second and third `u₁`-Taylor coefficients
  of `G(x, y, u, u₁)` at `u₁ = 0`.
- `ThirdOrderCRSystem.eq240`, `eq241`, `eq242`, `eq253`, `eq254`: explicit differential and
  Taylor eliminations from `(211)`, `(212)`, and `(226)`.
- `ThirdOrderCRSystem.wPhiXXX`, `wTauXXX`, `wPhiXXU`, `wXiXXX`, and
  `partialXXX_{phi,tau,xi}_eq_evalCoeff`, `partialXXU_phi_eq_evalCoeff`: `C^∞(Ω)` linear
  expressions for `φ_{xxx}`, `τ_{xxx}`, `φ_{xxu}`, and `ξ_{xxx}`.
- `ThirdOrderCRSystem.derivX`, `partialX_initialTaylorCoeffs_eq`,
  `partialX_evalCoeff_stepWeight`: complete 10×10 `C^∞(Ω)` transition matrix `∂_x C`.

## Source correspondence

- `LieSymm.tex`:
  - `u₁`-Taylor expansion (``, L391–394): `G2`, `G3`.
  - Equations (``, ``–``, ``–``,
    L395–426, 463–478): `wPhiXXX`, `eq240`–`eq242`, `partialXXX_tau_eq_evalCoeff` (`(243)`),
    `eq253`, `eq254`, `partialXXU_phi_eq_evalCoeff` (`(255)`),
    `partialXXX_xi_eq_evalCoeff` (`(256)`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. Third-order Clairaut lemmas, smooth Taylor extraction, and `G` Taylor slices -/

section ThirdOrderHelpers

lemma partialU_partialXX_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialU (partialX (partialX f)) p = partialX (partialX (partialU f)) p := by
  have h1 : partialU (partialX f) = partialX (partialU f) :=
    funext fun q ↦ partialU_partialX_eq hf q
  rw [partialU_partialX_eq (contDiff_partialX hf) p, h1]

lemma partialY_partialXX_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialY (partialX (partialX f)) p = partialX (partialX (partialY f)) p := by
  have h1 : partialY (partialX f) = partialX (partialY f) :=
    funext fun q ↦ partialY_partialX_eq hf q
  rw [partialY_partialX_eq (contDiff_partialX hf) p, h1]

lemma partialU_partialXY_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialU (partialX (partialY f)) p = partialX (partialY (partialU f)) p := by
  have h1 : partialU (partialY f) = partialY (partialU f) :=
    funext fun q ↦ partialU_partialY_eq hf q
  rw [partialU_partialX_eq (contDiff_partialY hf) p, h1]

lemma partialU_partialYY_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialU (partialY (partialY f)) p = partialY (partialY (partialU f)) p := by
  have h1 : partialU (partialY f) = partialY (partialU f) :=
    funext fun q ↦ partialU_partialY_eq hf q
  rw [partialU_partialY_eq (contDiff_partialY hf) p, h1]

private lemma contDiff_deriv_fn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun t ↦ fderiv ℝ f t 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
  rw [heq]
  exact (hf.fderiv_right (le_refl _)).clm_apply contDiff_const

lemma extract_u1_coeff1_smooth {h₀ h₁ tail : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) (htail : ContDiff ℝ ∞ tail)
    (h : ∀ t : ℝ, h₀ t + h₁ t * t + tail t * t ^ 2 = 0) :
    deriv h₀ 0 + h₁ 0 = 0 := by
  have hderiv : deriv (fun t : ℝ ↦ h₀ t + h₁ t * t + tail t * t ^ 2) 0 = 0 := by
    have heq : (fun t : ℝ ↦ h₀ t + h₁ t * t + tail t * t ^ 2) = fun _ ↦ (0 : ℝ) := funext h
    rw [heq, deriv_const]
  have d0 := (hh₀.differentiable (by simp) 0).hasDerivAt
  have d1 := (hh₁.differentiable (by simp) 0).hasDerivAt.mul (hasDerivAt_id (0 : ℝ))
  have d2 := (htail.differentiable (by simp) 0).hasDerivAt.mul ((hasDerivAt_id (0 : ℝ)).pow 2)
  have dtot := (d0.add d1).add d2
  have heq : (fun t : ℝ ↦ h₀ t + h₁ t * t + tail t * t ^ 2) =
      ((h₀ + h₁ * id) + tail * id ^ 2) := rfl
  rw [heq, dtot.deriv] at hderiv
  simp only [Pi.pow_apply, id_eq, mul_zero, mul_one] at hderiv
  norm_num at hderiv
  linarith

lemma extract_u1_coeff2_smooth {h₀ h₁ h₂ tail : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) (htail : ContDiff ℝ ∞ tail)
    (h : ∀ t : ℝ, h₀ t + h₁ t * t + h₂ t * t ^ 2 + tail t * t ^ 3 = 0) :
    deriv (deriv h₀) 0 + 2 * deriv h₁ 0 + 2 * h₂ 0 = 0 := by
  have hstep : ∀ t : ℝ,
      (deriv h₀ t + h₁ t) + (deriv h₁ t + 2 * h₂ t) * t +
        (deriv h₂ t + deriv tail t * t + 3 * tail t) * t ^ 2 = 0 := by
    intro t
    have hd0 : deriv (fun s : ℝ ↦ h₀ s + h₁ s * s + h₂ s * s ^ 2 + tail s * s ^ 3) t = 0 := by
      have heq : (fun s : ℝ ↦ h₀ s + h₁ s * s + h₂ s * s ^ 2 + tail s * s ^ 3) =
          fun _ ↦ (0 : ℝ) := funext h
      rw [heq, deriv_const]
    have d0 := (hh₀.differentiable (by simp) t).hasDerivAt
    have d1 := (hh₁.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_id t)
    have d2 := (hh₂.differentiable (by simp) t).hasDerivAt.mul ((hasDerivAt_id t).pow 2)
    have d3 := (htail.differentiable (by simp) t).hasDerivAt.mul ((hasDerivAt_id t).pow 3)
    have dtot := ((d0.add d1).add d2).add d3
    have heq : (fun s : ℝ ↦ h₀ s + h₁ s * s + h₂ s * s ^ 2 + tail s * s ^ 3) =
        (((h₀ + h₁ * id) + h₂ * id ^ 2) + tail * id ^ 3) := rfl
    rw [heq, dtot.deriv] at hd0
    simp only [Pi.pow_apply, id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one] at hd0
    linarith
  have hd₀' : ContDiff ℝ ∞ (fun t ↦ deriv h₀ t + h₁ t) := (contDiff_deriv_fn hh₀).add hh₁
  have hd₁' : ContDiff ℝ ∞ (fun t ↦ deriv h₁ t + 2 * h₂ t) :=
    (contDiff_deriv_fn hh₁).add (contDiff_const.mul hh₂)
  have ht' : ContDiff ℝ ∞ (fun t ↦ deriv h₂ t + deriv tail t * t + 3 * tail t) :=
    ((contDiff_deriv_fn hh₂).add ((contDiff_deriv_fn htail).mul contDiff_id)).add
      (contDiff_const.mul htail)
  have hex := extract_u1_coeff1_smooth hd₀' hd₁' ht' hstep
  have dadd : deriv (fun t ↦ deriv h₀ t + h₁ t) 0 = deriv (deriv h₀) 0 + deriv h₁ 0 :=
    deriv_add ((contDiff_deriv_fn hh₀).differentiable (by simp) 0)
      (hh₁.differentiable (by simp) 0)
  rw [dadd] at hex
  linarith

private lemma contDiffOn_prod_partial {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) (δp : BasePt) :
    ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ fderiv ℝ g q (δp, 0)) (Ω ×ˢ Set.univ) :=
  (hg.fderiv_of_isOpen (hΩ.prod isOpen_univ) (le_refl _)).clm_apply contDiffOn_const

private lemma hasFDerivAt_prod_slice {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {q : BasePt × ℝ} (hq : q ∈ Ω ×ˢ Set.univ) :
    HasFDerivAt (fun r : BasePt ↦ g (r, q.2))
      ((fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ BasePt ℝ)) q.1 :=
  ((hg.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
    q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))

private lemma contDiffOn_prod_partialX {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ partialX (fun r ↦ g (r, q.2)) q.1) (Ω ×ˢ Set.univ) :=
  (contDiffOn_prod_partial hΩ hg (Pi.single 0 1, 0)).congr fun _ hq ↦ by
    rw [partialX_def, Manifold.indepPartial_of_hasFDerivAt 0 (hasFDerivAt_prod_slice hΩ hg hq)]
    rfl

private lemma contDiffOn_prod_partialY {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ partialY (fun r ↦ g (r, q.2)) q.1) (Ω ×ˢ Set.univ) :=
  (contDiffOn_prod_partial hΩ hg (Pi.single 1 1, 0)).congr fun _ hq ↦ by
    rw [partialY_def, Manifold.indepPartial_of_hasFDerivAt 1 (hasFDerivAt_prod_slice hΩ hg hq)]
    rfl

private lemma contDiffOn_prod_partialU {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ partialU (fun r ↦ g (r, q.2)) q.1) (Ω ×ˢ Set.univ) :=
  (contDiffOn_prod_partial hΩ hg (0, 1)).congr fun _ hq ↦ by
    rw [partialU_def, Manifold.depPartial_of_hasFDerivAt (hasFDerivAt_prod_slice hΩ hg hq)]
    rfl

private lemma deriv_slice_fderiv {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (δp : BasePt) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ fderiv ℝ g (p, t) (δp, 0)) t₀ =
      fderiv ℝ (fun r : BasePt ↦ partialU1 g r t₀) p δp := by
  have hg_at : ContDiffAt ℝ ∞ g (p, t₀) :=
    hg.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  have hg2 : ContDiffAt ℝ 2 g (p, t₀) := hg_at.of_le (by simp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) (p, t₀) :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_lhs : HasFDerivAt (fun q : BasePt × ℝ ↦ fderiv ℝ g q (δp, 0))
      ((fderiv ℝ (fderiv ℝ g) (p, t₀)).flip (δp, 0)) (p, t₀) := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const (δp, (0 : ℝ)) (p, t₀))
  have hl_t : HasDerivAt (fun t : ℝ ↦ (p, t)) (0, 1) t₀ :=
    (hasDerivAt_const t₀ p).prodMk (hasDerivAt_id t₀)
  have h_lhs : deriv (fun t : ℝ ↦ fderiv ℝ g (p, t) (δp, 0)) t₀ =
      fderiv ℝ (fderiv ℝ g) (p, t₀) (0, 1) (δp, 0) := by
    have hcomp := hd_lhs.comp_hasDerivAt_of_eq t₀ hl_t rfl
    change deriv ((fun q : BasePt × ℝ ↦ fderiv ℝ g q (δp, 0)) ∘ fun t : ℝ ↦ (p, t)) t₀ = _
    simpa [ContinuousLinearMap.flip_apply] using hcomp.deriv
  have hev_u1 : (fun q : BasePt × ℝ ↦ partialU1 g q.1 q.2) =ᶠ[𝓝 (p, t₀)]
      fun q : BasePt × ℝ ↦ fderiv ℝ g q (0, 1) := by
    filter_upwards [(hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩] with q hq
    have hdq : DifferentiableAt ℝ g q :=
      (hg.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)
    have hlq : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hdq.hasFDerivAt.comp_hasDerivAt_of_eq q.2 hlq rfl).deriv
  have hev_slice : (fun r : BasePt ↦ partialU1 g r t₀) =ᶠ[𝓝 p]
      fun r : BasePt ↦ fderiv ℝ g (r, t₀) (0, 1) :=
    hev_u1.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_u1 : HasFDerivAt (fun q : BasePt × ℝ ↦ fderiv ℝ g q (0, 1))
      ((fderiv ℝ (fderiv ℝ g) (p, t₀)).flip (0, 1)) (p, t₀) := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : BasePt), (1 : ℝ)) (p, t₀))
  have hl_r : HasFDerivAt (fun r : BasePt ↦ (r, t₀))
      (ContinuousLinearMap.inl ℝ BasePt ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t₀ p)
  have h_rhs : fderiv ℝ (fun r : BasePt ↦ partialU1 g r t₀) p δp =
      fderiv ℝ (fderiv ℝ g) (p, t₀) (δp, 0) (0, 1) := by
    rw [hev_slice.fderiv_eq]
    change fderiv ℝ ((fun q : BasePt × ℝ ↦ fderiv ℝ g q (0, 1)) ∘ fun r : BasePt ↦ (r, t₀)) p δp = _
    rw [(hd_u1.comp p hl_r).fderiv]
    simp [ContinuousLinearMap.flip_apply]
  have hsymm := hg2.isSymmSndFDerivAt (by simp) (0, 1) (δp, 0)
  rw [h_lhs, h_rhs, hsymm]

private lemma partialX_prod_slice_eq {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t : ℝ) :
    partialX (fun r ↦ g (r, t)) p = fderiv ℝ g (p, t) ((Pi.single 0 1, 0), 0) := by
  have hcomp := hasFDerivAt_prod_slice hΩ hg (q := (p, t)) ⟨hp, trivial⟩
  rw [partialX_def, Manifold.indepPartial_of_hasFDerivAt 0 hcomp]
  rfl

private lemma partialY_prod_slice_eq {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t : ℝ) :
    partialY (fun r ↦ g (r, t)) p = fderiv ℝ g (p, t) ((Pi.single 1 1, 0), 0) := by
  have hcomp := hasFDerivAt_prod_slice hΩ hg (q := (p, t)) ⟨hp, trivial⟩
  rw [partialY_def, Manifold.indepPartial_of_hasFDerivAt 1 hcomp]
  rfl

private lemma partialU_prod_slice_eq {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t : ℝ) :
    partialU (fun r ↦ g (r, t)) p = fderiv ℝ g (p, t) ((0, 1), 0) := by
  have hcomp := hasFDerivAt_prod_slice hΩ hg (q := (p, t)) ⟨hp, trivial⟩
  rw [partialU_def, Manifold.depPartial_of_hasFDerivAt hcomp]
  rfl

private lemma differentiableAt_partialU1_slice {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {g : BasePt × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ))
    {p : BasePt} (hp : p ∈ Ω) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun r ↦ partialU1 g r t₀) p :=
  ((contDiffOn_partialU1 hΩ hg).contDiffAt
    ((hΩ.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).differentiableAt (by simp) |>.comp p
    (differentiableAt_id.prodMk (differentiableAt_const t₀))

private lemma deriv_slice_partialX {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ partialX (fun r ↦ g (r, t)) p) t₀ =
      partialX (fun r ↦ partialU1 g r t₀) p := by
  have heq : (fun t : ℝ ↦ partialX (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((Pi.single 0 1, 0), 0) :=
    funext fun t ↦ partialX_prod_slice_eq hΩ hg hp t
  rw [heq, deriv_slice_fderiv hΩ hg hp (Pi.single 0 1, 0) t₀,
    partialX_def, Manifold.indepPartial_eq_fderiv 0 (differentiableAt_partialU1_slice hΩ hg hp t₀)]

private lemma deriv_slice_partialY {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ partialY (fun r ↦ g (r, t)) p) t₀ =
      partialY (fun r ↦ partialU1 g r t₀) p := by
  have heq : (fun t : ℝ ↦ partialY (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((Pi.single 1 1, 0), 0) :=
    funext fun t ↦ partialY_prod_slice_eq hΩ hg hp t
  rw [heq, deriv_slice_fderiv hΩ hg hp (Pi.single 1 1, 0) t₀,
    partialY_def, Manifold.indepPartial_eq_fderiv 1 (differentiableAt_partialU1_slice hΩ hg hp t₀)]

private lemma deriv_slice_partialU {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) {p : BasePt} (hp : p ∈ Ω) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ partialU (fun r ↦ g (r, t)) p) t₀ =
      partialU (fun r ↦ partialU1 g r t₀) p := by
  have heq : (fun t : ℝ ↦ partialU (fun r ↦ g (r, t)) p) =
      fun t : ℝ ↦ fderiv ℝ g (p, t) ((0, 1), 0) :=
    funext fun t ↦ partialU_prod_slice_eq hΩ hg hp t
  rw [heq, deriv_slice_fderiv hΩ hg hp (0, 1) t₀,
    partialU_def, Manifold.depPartial_of_hasFDerivAt
      (differentiableAt_partialU1_slice hΩ hg hp t₀).hasFDerivAt]

end ThirdOrderHelpers

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

/-- Second `u₁`-Taylor coefficient `∂²_{u₁} G(x, y, u, 0)` (`2 G₂` in ``). -/
noncomputable def G2 (p : BasePt) : ℝ :=
  partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p 0

/-- Third `u₁`-Taylor coefficient `∂³_{u₁} G(x, y, u, 0)` (`6 G₃` in ``). -/
noncomputable def G3 (p : BasePt) : ℝ :=
  partialU1 (fun q ↦ partialU1 (fun q' ↦ partialU1 S.G q'.1 q'.2) q.1 q.2) p 0

theorem contDiffOn_G2 (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.G2 Ω :=
  ContDiffOn.comp (contDiffOn_partialU1 hΩ (contDiffOn_partialU1 hΩ S.contDiffOn_G))
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ ⟨hp, trivial⟩

theorem contDiffOn_G3 (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.G3 Ω :=
  ContDiffOn.comp
    (contDiffOn_partialU1 hΩ (contDiffOn_partialU1 hΩ (contDiffOn_partialU1 hΩ S.contDiffOn_G)))
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ ⟨hp, trivial⟩

/-! ### 2. Solving `x`-derivatives of order 3: `(236)`, `(240)`–`(243)`, `(253)`–`(256)` -/

/-- Smooth linear weight for `φ_xxx` (`eq236`). -/
noncomputable def wPhiXXX : BasePt → Fin 10 → ℝ :=
  wScale (fun p ↦ 3 * S.F1 p * S.G0 p) (wC 4) - wScale S.G0 (wC 6) +
    wScale (fun p ↦ 3 * S.G0 p) (wC 3) + wScale S.G1 (wC 5) +
    wScale (partialX S.G0) (wC 0) + wScale (partialY S.G0) (wC 1) +
    wScale (partialU S.G0) (wC 2)

lemma contDiffOn_wPhiXXX (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXXX Ω := by
  have hG0 := S.contDiffOn_G0
  have hG1 := S.contDiffOn_G1 hΩ
  refine ((((((contDiffOn_wScale ((contDiffOn_const.mul S.contDiffOn_F1).mul hG0)
      (contDiffOn_wC 4 Ω)).sub
    (contDiffOn_wScale hG0 (contDiffOn_wC 6 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul hG0) (contDiffOn_wC 3 Ω))).add
    (contDiffOn_wScale hG1 (contDiffOn_wC 5 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialX hΩ hG0) (contDiffOn_wC 0 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialY hΩ hG0) (contDiffOn_wC 1 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialU hΩ hG0) (contDiffOn_wC 2 Ω))

theorem partialXXX_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialX (phiOf V))) p = evalCoeff S.wPhiXXX V p := by
  rw [S.eq236 hΩ hV hp]
  simp only [wPhiXXX, evalCoeff_add, evalCoeff_sub, evalCoeff_wScale, evalCoeff_wC,
    initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5, initialTaylorCoeffs_6]

/-- Equation `(240)` (``): `ξ_xx - φ_xu + F₁ τ_xx + 2 F₁_x τ_x = 0` on `Ω`. -/
theorem eq240 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (xiOf V)) p - partialX (partialU (phiOf V)) p +
      S.F1 p * partialX (partialX (tauOf V)) p +
      2 * partialX S.F1 p * partialX (tauOf V) p = 0 := by
  linarith [S.eq226 hΩ hV hp]

/-- Equation `(241)` (``): `u`-derivative of `(240)` on `Ω`. -/
theorem eq241 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (xiOf V))) p - partialX (partialU (partialU (phiOf V))) p +
      S.F1 p * partialX (partialX (partialU (tauOf V))) p +
      partialU S.F1 p * partialX (partialX (tauOf V)) p +
      2 * partialU (partialX S.F1) p * partialX (tauOf V) p +
      2 * partialX S.F1 p * partialX (partialU (tauOf V)) p = 0 := by
  have hξ := isSmooth_contDiff_xiOf hV.1
  have hτ := isSmooth_contDiff_tauOf hV.1
  have hφ := isSmooth_contDiff_phiOf hV.1
  have heq : ∀ q ∈ Ω, partialX (partialU (phiOf V)) q =
      partialX (partialX (xiOf V)) q + S.F1 q * partialX (partialX (tauOf V)) q +
        (2 * partialX S.F1 q) * partialX (tauOf V) q := fun q hq ↦ by
    rw [S.eq226 hΩ hV hq]
  have dF1 : DifferentiableAt ℝ S.F1 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have d2F1x : DifferentiableAt ℝ (fun q ↦ 2 * partialX S.F1 q) p :=
    (differentiableAt_of_contDiffOn hΩ (contDiffOn_partialX hΩ S.contDiffOn_F1) hp).const_mul 2
  have dτx : DifferentiableAt ℝ (partialX (tauOf V)) p :=
    (contDiff_partialX hτ).differentiable (by simp) p
  have dτxx : DifferentiableAt ℝ (partialX (partialX (tauOf V))) p :=
    (contDiff_partialX (contDiff_partialX hτ)).differentiable (by simp) p
  have dξxx : DifferentiableAt ℝ (partialX (partialX (xiOf V))) p :=
    (contDiff_partialX (contDiff_partialX hξ)).differentiable (by simp) p
  have h1 := dF1.fun_mul dτxx
  have h2 := d2F1x.fun_mul dτx
  have hu := partialU_congr_open hΩ heq hp
  rw [partialU_add (dξxx.fun_add h1) h2, partialU_add dξxx h1, partialU_mul dF1 dτxx,
    partialU_mul d2F1x dτx, partialU_smul, partialU_partialX_eq (contDiff_partialU hφ) p,
    partialU_partialXX_eq hξ p, partialU_partialXX_eq hτ p, partialU_partialX_eq hτ p] at hu
  linarith

private noncomputable def d12_h0 (p : BasePt) (V : Manifold.ScalarPdeVectorField 2)
    (u₁ : ℝ) : ℝ :=
  S.G (p, u₁) * partialU (phiOf V) p - 3 * S.G (p, u₁) * partialX (xiOf V) p -
    partialU1 S.G p u₁ * partialX (phiOf V) p + partialX (partialX (partialX (phiOf V))) p -
    3 * S.F1 p * S.G (p, u₁) * partialX (tauOf V) p -
    partialX (fun r ↦ S.G (r, u₁)) p * xiOf V p -
    partialY (fun r ↦ S.G (r, u₁)) p * tauOf V p -
    partialU (fun r ↦ S.G (r, u₁)) p * phiOf V p

private noncomputable def d12_h1 (p : BasePt) (V : Manifold.ScalarPdeVectorField 2)
    (u₁ : ℝ) : ℝ :=
  -3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
    S.F1 p * partialX (partialX (partialX (tauOf V))) p -
    3 * partialX S.F1 p * partialX (partialX (tauOf V)) p -
    partialU1 S.G p u₁ * partialU (phiOf V) p + partialU1 S.G p u₁ * partialX (xiOf V) p -
    4 * S.G (p, u₁) * partialU (xiOf V) p + 3 * partialX (partialX (partialU (phiOf V))) p -
    partialX (partialX (partialX (xiOf V))) p +
    S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p -
    6 * S.F2 p * S.G (p, u₁) * partialX (tauOf V) p -
    4 * S.F1 p * S.G (p, u₁) * partialU (tauOf V) p

private noncomputable def d12_h2 (p : BasePt) (V : Manifold.ScalarPdeVectorField 2)
    (u₁ : ℝ) : ℝ :=
  -6 * partialX (partialU S.F1) p * partialX (tauOf V) p -
    3 * partialX (partialX S.F2) p * partialX (tauOf V) p -
    S.F2 p * partialX (partialX (partialX (tauOf V))) p -
    3 * partialU S.F1 p * partialX (partialX (tauOf V)) p -
    3 * partialX S.F2 p * partialX (partialX (tauOf V)) p -
    3 * S.F1 p * partialX (partialX (partialU (tauOf V))) p -
    6 * partialX S.F1 p * partialX (partialU (tauOf V)) p -
    3 * partialX (partialX S.F1) p * partialU (tauOf V) p +
    partialU1 S.G p u₁ * partialU (xiOf V) p -
    3 * partialX (partialX (partialU (xiOf V))) p +
    3 * partialX (partialU (partialU (phiOf V))) p +
    S.F1 p * partialU1 S.G p u₁ * partialU (tauOf V) p -
    9 * S.F3 (p, u₁) * S.G (p, u₁) * partialX (tauOf V) p +
    S.F2 p * partialU1 S.G p u₁ * partialX (tauOf V) p -
    7 * S.F2 p * S.G (p, u₁) * partialU (tauOf V) p

private noncomputable def d12_tail (p : BasePt) (V : Manifold.ScalarPdeVectorField 2)
    (u₁ : ℝ) : ℝ :=
  (-6 * partialX (partialU S.F2) p * partialX (tauOf V) p -
    3 * partialU (partialU S.F1) p * partialX (tauOf V) p -
    3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p -
    S.F3 (p, u₁) * partialX (partialX (partialX (tauOf V))) p -
    3 * partialU S.F2 p * partialX (partialX (tauOf V)) p -
    3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p -
    3 * S.F2 p * partialX (partialX (partialU (tauOf V))) p -
    3 * S.F1 p * partialX (partialU (partialU (tauOf V))) p -
    6 * partialU S.F1 p * partialX (partialU (tauOf V)) p -
    6 * partialX S.F2 p * partialX (partialU (tauOf V)) p -
    3 * partialX S.F1 p * partialU (partialU (tauOf V)) p -
    6 * partialX (partialU S.F1) p * partialU (tauOf V) p -
    3 * partialX (partialX S.F2) p * partialU (tauOf V) p +
    partialU (partialU (partialU (phiOf V))) p -
    3 * partialX (partialU (partialU (xiOf V))) p +
    S.F2 p * partialU1 S.G p u₁ * partialU (tauOf V) p -
    3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialX (tauOf V) p +
    S.F3 (p, u₁) * partialU1 S.G p u₁ * partialX (tauOf V) p -
    10 * S.F3 (p, u₁) * S.G (p, u₁) * partialU (tauOf V) p) +
  (-6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p -
    3 * partialU (partialU S.F2) p * partialX (tauOf V) p -
    3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialX (tauOf V)) p -
    3 * S.F3 (p, u₁) * partialX (partialX (partialU (tauOf V))) p -
    3 * S.F2 p * partialX (partialU (partialU (tauOf V))) p -
    6 * partialU S.F2 p * partialX (partialU (tauOf V)) p -
    6 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p -
    S.F1 p * partialU (partialU (partialU (tauOf V))) p -
    3 * partialU S.F1 p * partialU (partialU (tauOf V)) p -
    3 * partialX S.F2 p * partialU (partialU (tauOf V)) p -
    6 * partialX (partialU S.F2) p * partialU (tauOf V) p -
    3 * partialU (partialU S.F1) p * partialU (tauOf V) p -
    3 * partialX (partialX (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p -
    partialU (partialU (partialU (xiOf V))) p +
    S.F3 (p, u₁) * partialU1 S.G p u₁ * partialU (tauOf V) p -
    3 * partialU1 S.F3 p u₁ * S.G (p, u₁) * partialU (tauOf V) p) * u₁ +
  (-3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialX (tauOf V) p -
    3 * S.F3 (p, u₁) * partialX (partialU (partialU (tauOf V))) p -
    6 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialX (partialU (tauOf V)) p -
    S.F2 p * partialU (partialU (partialU (tauOf V))) p -
    3 * partialU S.F2 p * partialU (partialU (tauOf V)) p -
    3 * partialX (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p -
    6 * partialX (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p -
    3 * partialU (partialU S.F2) p * partialU (tauOf V) p) * u₁ ^ 2 +
  (-S.F3 (p, u₁) * partialU (partialU (partialU (tauOf V))) p -
    3 * partialU (fun r ↦ S.F3 (r, u₁)) p * partialU (partialU (tauOf V)) p -
    3 * partialU (partialU (fun r ↦ S.F3 (r, u₁))) p * partialU (tauOf V) p) * u₁ ^ 3

private lemma detEq212_coeffs (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    (3 * partialX (partialX (partialU (phiOf V))) p -
      partialX (partialX (partialX (xiOf V))) p -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p -
      3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
      2 * S.G1 p * partialX (xiOf V) p - 2 * S.F1 p * S.G1 p * partialX (tauOf V) p -
      S.G2 p * partialX (phiOf V) p - partialX S.G1 p * xiOf V p -
      partialY S.G1 p * tauOf V p - partialU S.G1 p * phiOf V p -
      4 * S.G0 p * partialU (xiOf V) p - 6 * S.F2 p * S.G0 p * partialX (tauOf V) p -
      4 * S.F1 p * S.G0 p * partialU (tauOf V) p = 0) ∧
    (2 * S.F2 p * partialX (partialX (partialX (tauOf V))) p +
      6 * (partialX (partialX (partialU (xiOf V))) p -
        partialX (partialU (partialU (phiOf V))) p +
        S.F1 p * partialX (partialX (partialU (tauOf V))) p +
        partialU S.F1 p * partialX (partialX (tauOf V)) p +
        2 * partialX (partialU S.F1) p * partialX (tauOf V) p +
        2 * partialX S.F1 p * partialX (partialU (tauOf V)) p) +
      S.G2 p * partialU (phiOf V) p + S.G2 p * partialX (xiOf V) p +
      S.F1 p * S.G2 p * partialX (tauOf V) p + S.G3 p * partialX (phiOf V) p +
      partialX S.G2 p * xiOf V p + partialY S.G2 p * tauOf V p + partialU S.G2 p * phiOf V p +
      6 * S.G1 p * partialU (xiOf V) p + 10 * S.F2 p * S.G1 p * partialX (tauOf V) p +
      6 * S.F1 p * S.G1 p * partialU (tauOf V) p +
      6 * partialX (partialX S.F2) p * partialX (tauOf V) p +
      6 * partialX S.F2 p * partialX (partialX (tauOf V)) p +
      6 * partialX (partialX S.F1) p * partialU (tauOf V) p +
      18 * S.F30 p * S.G0 p * partialX (tauOf V) p +
      14 * S.F2 p * S.G0 p * partialU (tauOf V) p = 0) := by
  have cd_slice : ∀ g : BasePt × ℝ → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ) →
      ContDiff ℝ ∞ (fun t : ℝ ↦ g (p, t)) := fun g hg ↦
    contDiffOn_univ.mp (ContDiffOn.comp hg (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ ↦ ⟨hp, trivial⟩))
  have cd_px : ∀ g : BasePt × ℝ → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ) →
      ContDiff ℝ ∞ (fun t : ℝ ↦ partialX (fun r ↦ g (r, t)) p) := fun g hg ↦
    cd_slice _ (contDiffOn_prod_partialX hΩ hg)
  have cd_py : ∀ g : BasePt × ℝ → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ) →
      ContDiff ℝ ∞ (fun t : ℝ ↦ partialY (fun r ↦ g (r, t)) p) := fun g hg ↦
    cd_slice _ (contDiffOn_prod_partialY hΩ hg)
  have cd_pu : ∀ g : BasePt × ℝ → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ) →
      ContDiff ℝ ∞ (fun t : ℝ ↦ partialU (fun r ↦ g (r, t)) p) := fun g hg ↦
    cd_slice _ (contDiffOn_prod_partialU hΩ hg)
  have cG := S.contDiffOn_G
  have cG1 := contDiffOn_partialU1 hΩ cG
  have cF3 := S.contDiffOn_F3
  have cF3u1 := contDiffOn_partialU1 hΩ cF3
  have cF3x := contDiffOn_prod_partialX hΩ cF3
  have cF3u := contDiffOn_prod_partialU hΩ cF3
  have hG_s := cd_slice _ cG
  have hG1_s := cd_slice _ cG1
  have hGx_s := cd_px _ cG
  have hGy_s := cd_py _ cG
  have hGu_s := cd_pu _ cG
  have hF3_s := cd_slice _ cF3
  have hF3u1_s := cd_slice _ cF3u1
  have hF3x_s := cd_slice _ cF3x
  have hF3u_s := cd_slice _ cF3u
  have hF3xx_s := cd_px _ cF3x
  have hF3xu_s := cd_px _ cF3u
  have hF3uu_s := cd_pu _ cF3u
  have hh0 : ContDiff ℝ ∞ (S.d12_h0 p V) := by unfold d12_h0; fun_prop
  have hh1 : ContDiff ℝ ∞ (S.d12_h1 p V) := by unfold d12_h1; fun_prop
  have hh2 : ContDiff ℝ ∞ (S.d12_h2 p V) := by unfold d12_h2; fun_prop
  have htail : ContDiff ℝ ∞ (S.d12_tail p V) := by unfold d12_tail; fun_prop
  have hdecomp : ∀ t : ℝ,
      S.d12_h0 p V t + S.d12_h1 p V t * t + S.d12_h2 p V t * t ^ 2 +
        S.d12_tail p V t * t ^ 3 = 0 := fun t ↦ by
    unfold d12_h0 d12_h1 d12_h2 d12_tail
    linarith [S.detEq212 hΩ hV hp t]
  have hex1 := extract_u1_coeff1_smooth hh0 hh1
    (hh2.add (htail.mul contDiff_id)) fun t ↦ by
      simp only [id_eq]
      linear_combination hdecomp t
  have hex2 := extract_u1_coeff2_smooth hh0 hh1 hh2 htail hdecomp
  have dG : ∀ t, deriv (fun s : ℝ ↦ S.G (p, s)) t = partialU1 S.G p t := fun _ ↦ rfl
  have dG1 : ∀ t, deriv (fun s : ℝ ↦ partialU1 S.G p s) t =
      partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p t := fun _ ↦ rfl
  have dG2 : deriv (fun s : ℝ ↦ partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p s) 0 = S.G3 p := rfl
  have dGx : ∀ t, deriv (fun s : ℝ ↦ partialX (fun r ↦ S.G (r, s)) p) t =
      partialX (fun r ↦ partialU1 S.G r t) p := deriv_slice_partialX hΩ cG hp
  have dGy : ∀ t, deriv (fun s : ℝ ↦ partialY (fun r ↦ S.G (r, s)) p) t =
      partialY (fun r ↦ partialU1 S.G r t) p := deriv_slice_partialY hΩ cG hp
  have dGu : ∀ t, deriv (fun s : ℝ ↦ partialU (fun r ↦ S.G (r, s)) p) t =
      partialU (fun r ↦ partialU1 S.G r t) p := deriv_slice_partialU hΩ cG hp
  have dGx2 : deriv (fun s : ℝ ↦ partialX (fun r ↦ partialU1 S.G r s) p) 0 = partialX S.G2 p :=
    deriv_slice_partialX hΩ cG1 hp 0
  have dGy2 : deriv (fun s : ℝ ↦ partialY (fun r ↦ partialU1 S.G r s) p) 0 = partialY S.G2 p :=
    deriv_slice_partialY hΩ cG1 hp 0
  have dGu2 : deriv (fun s : ℝ ↦ partialU (fun r ↦ partialU1 S.G r s) p) 0 = partialU S.G2 p :=
    deriv_slice_partialU hΩ cG1 hp 0
  have hd_h0 : deriv (S.d12_h0 p V) = fun u₁ ↦
      partialU1 S.G p u₁ * partialU (phiOf V) p -
        3 * partialU1 S.G p u₁ * partialX (xiOf V) p -
        partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p u₁ * partialX (phiOf V) p -
        3 * S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p -
        partialX (fun r ↦ partialU1 S.G r u₁) p * xiOf V p -
        partialY (fun r ↦ partialU1 S.G r u₁) p * tauOf V p -
        partialU (fun r ↦ partialU1 S.G r u₁) p * phiOf V p := by
    funext u₁
    have l1 := (hG_s.differentiable (by simp) u₁).hasDerivAt.mul_const (partialU (phiOf V) p)
    have l2 := ((hG_s.differentiable (by simp) u₁).hasDerivAt.const_mul 3).mul_const
      (partialX (xiOf V) p)
    have l3 := (hG1_s.differentiable (by simp) u₁).hasDerivAt.mul_const (partialX (phiOf V) p)
    have l4 := hasDerivAt_const u₁ (partialX (partialX (partialX (phiOf V))) p)
    have l5 := ((hG_s.differentiable (by simp) u₁).hasDerivAt.const_mul (3 * S.F1 p)).mul_const
      (partialX (tauOf V) p)
    have l6 := (hGx_s.differentiable (by simp) u₁).hasDerivAt.mul_const (xiOf V p)
    have l7 := (hGy_s.differentiable (by simp) u₁).hasDerivAt.mul_const (tauOf V p)
    have l8 := (hGu_s.differentiable (by simp) u₁).hasDerivAt.mul_const (phiOf V p)
    have ltot : HasDerivAt (S.d12_h0 p V)
        (deriv (fun t ↦ S.G (p, t)) u₁ * partialU (phiOf V) p -
          3 * deriv (fun t ↦ S.G (p, t)) u₁ * partialX (xiOf V) p -
          deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) u₁ * partialX (phiOf V) p + 0 -
          3 * S.F1 p * deriv (fun t ↦ S.G (p, t)) u₁ * partialX (tauOf V) p -
          deriv (fun t ↦ partialX (fun r ↦ S.G (r, t)) p) u₁ * xiOf V p -
          deriv (fun t ↦ partialY (fun r ↦ S.G (r, t)) p) u₁ * tauOf V p -
          deriv (fun t ↦ partialU (fun r ↦ S.G (r, t)) p) u₁ * phiOf V p) u₁ :=
      ((((((l1.sub l2).sub l3).add l4).sub l5).sub l6).sub l7).sub l8
    rw [ltot.deriv, dG u₁, dG1 u₁, dGx u₁, dGy u₁, dGu u₁]
    simp only [mul_assoc, add_zero]
  have hd_h0_0 : deriv (deriv (S.d12_h0 p V)) 0 =
      S.G2 p * partialU (phiOf V) p - 3 * S.G2 p * partialX (xiOf V) p -
        S.G3 p * partialX (phiOf V) p - 3 * S.F1 p * S.G2 p * partialX (tauOf V) p -
        partialX S.G2 p * xiOf V p - partialY S.G2 p * tauOf V p -
        partialU S.G2 p * phiOf V p := by
    rw [hd_h0]
    have c1 := cd_slice _ (contDiffOn_partialU1 hΩ cG1)
    have c2 := cd_px _ cG1
    have c3 := cd_py _ cG1
    have c4 := cd_pu _ cG1
    have m1 := (hG1_s.differentiable (by simp) 0).hasDerivAt.mul_const (partialU (phiOf V) p)
    have m2 := ((hG1_s.differentiable (by simp) 0).hasDerivAt.const_mul 3).mul_const
      (partialX (xiOf V) p)
    have m3 := (c1.differentiable (by simp) 0).hasDerivAt.mul_const (partialX (phiOf V) p)
    have m4 := ((hG1_s.differentiable (by simp) 0).hasDerivAt.const_mul (3 * S.F1 p)).mul_const
      (partialX (tauOf V) p)
    have m5 := (c2.differentiable (by simp) 0).hasDerivAt.mul_const (xiOf V p)
    have m6 := (c3.differentiable (by simp) 0).hasDerivAt.mul_const (tauOf V p)
    have m7 := (c4.differentiable (by simp) 0).hasDerivAt.mul_const (phiOf V p)
    have mtot : HasDerivAt (fun u₁ : ℝ ↦
        partialU1 S.G p u₁ * partialU (phiOf V) p -
          3 * partialU1 S.G p u₁ * partialX (xiOf V) p -
          partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p u₁ * partialX (phiOf V) p -
          3 * S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p -
          partialX (fun r ↦ partialU1 S.G r u₁) p * xiOf V p -
          partialY (fun r ↦ partialU1 S.G r u₁) p * tauOf V p -
          partialU (fun r ↦ partialU1 S.G r u₁) p * phiOf V p)
        (deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 * partialU (phiOf V) p -
          3 * deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 * partialX (xiOf V) p -
          deriv (fun t ↦ partialU1 (fun q ↦ partialU1 S.G q.1 q.2) (p, t).1 (p, t).2) 0 *
            partialX (phiOf V) p -
          3 * S.F1 p * deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 *
            partialX (tauOf V) p -
          deriv (fun t ↦ partialX (fun r ↦ partialU1 S.G (r, t).1 (r, t).2) p) 0 * xiOf V p -
          deriv (fun t ↦ partialY (fun r ↦ partialU1 S.G (r, t).1 (r, t).2) p) 0 * tauOf V p -
          deriv (fun t ↦ partialU (fun r ↦ partialU1 S.G (r, t).1 (r, t).2) p) 0 * phiOf V p)
        0 := (((((m1.sub m2).sub m3).sub m4).sub m5).sub m6).sub m7
    rw [mtot.deriv, dG1 0, dG2, dGx2, dGy2, dGu2]
    change S.G2 p * partialU (phiOf V) p - 3 * S.G2 p * partialX (xiOf V) p -
      S.G3 p * partialX (phiOf V) p - 3 * S.F1 p * S.G2 p * partialX (tauOf V) p -
      partialX S.G2 p * xiOf V p - partialY S.G2 p * tauOf V p -
      partialU S.G2 p * phiOf V p = _
    ring
  have hd_h1_0 : deriv (S.d12_h1 p V) 0 =
      -S.G2 p * partialU (phiOf V) p + S.G2 p * partialX (xiOf V) p -
        4 * S.G1 p * partialU (xiOf V) p + S.F1 p * S.G2 p * partialX (tauOf V) p -
        6 * S.F2 p * S.G1 p * partialX (tauOf V) p -
        4 * S.F1 p * S.G1 p * partialU (tauOf V) p := by
    have m0 := hasDerivAt_const (0 : ℝ) (-3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p)
    have m1 := (hG1_s.differentiable (by simp) 0).hasDerivAt.mul_const (partialU (phiOf V) p)
    have m2 := (hG1_s.differentiable (by simp) 0).hasDerivAt.mul_const (partialX (xiOf V) p)
    have m3 := ((hG_s.differentiable (by simp) 0).hasDerivAt.const_mul 4).mul_const
      (partialU (xiOf V) p)
    have m4 := hasDerivAt_const (0 : ℝ) (3 * partialX (partialX (partialU (phiOf V))) p -
      partialX (partialX (partialX (xiOf V))) p)
    have m5 := ((hG1_s.differentiable (by simp) 0).hasDerivAt.const_mul (S.F1 p)).mul_const
      (partialX (tauOf V) p)
    have m6 := ((hG_s.differentiable (by simp) 0).hasDerivAt.const_mul (6 * S.F2 p)).mul_const
      (partialX (tauOf V) p)
    have m7 := ((hG_s.differentiable (by simp) 0).hasDerivAt.const_mul (4 * S.F1 p)).mul_const
      (partialU (tauOf V) p)
    let g1 : ℝ → ℝ := fun u₁ ↦
      (((-3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
        S.F1 p * partialX (partialX (partialX (tauOf V))) p -
        3 * partialX S.F1 p * partialX (partialX (tauOf V)) p -
        partialU1 S.G p u₁ * partialU (phiOf V) p + partialU1 S.G p u₁ * partialX (xiOf V) p -
        4 * S.G (p, u₁) * partialU (xiOf V) p) +
        (3 * partialX (partialX (partialU (phiOf V))) p -
        partialX (partialX (partialX (xiOf V))) p)) +
        S.F1 p * partialU1 S.G p u₁ * partialX (tauOf V) p -
        6 * S.F2 p * S.G (p, u₁) * partialX (tauOf V) p -
        4 * S.F1 p * S.G (p, u₁) * partialU (tauOf V) p)
    have heq : S.d12_h1 p V = g1 := by
      funext u₁; unfold d12_h1; dsimp [g1]; ring
    have mtot : HasDerivAt g1
        (0 - deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 * partialU (phiOf V) p +
          deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 * partialX (xiOf V) p -
          4 * deriv (fun t ↦ S.G (p, t)) 0 * partialU (xiOf V) p + 0 +
          S.F1 p * deriv (fun t ↦ partialU1 S.G (p, t).1 (p, t).2) 0 * partialX (tauOf V) p -
          6 * S.F2 p * deriv (fun t ↦ S.G (p, t)) 0 * partialX (tauOf V) p -
          4 * S.F1 p * deriv (fun t ↦ S.G (p, t)) 0 * partialU (tauOf V) p) 0 :=
      (((((((m0.sub m1).add m2).sub m3).add m4).add m5).sub m6).sub m7)
    rw [heq, mtot.deriv, dG 0, dG1 0]
    have hG1 : partialU1 S.G p 0 = S.G1 p := rfl
    have hG2 : partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p 0 = S.G2 p := rfl
    rw [hG1, hG2]
    ring
  rw [hd_h0] at hex1
  have hGx1 : partialX (fun r ↦ partialU1 S.G r 0) p = partialX S.G1 p := rfl
  have hGy1 : partialY (fun r ↦ partialU1 S.G r 0) p = partialY S.G1 p := rfl
  have hGu1 : partialU (fun r ↦ partialU1 S.G r 0) p = partialU S.G1 p := rfl
  have hG2_0 : partialU1 (fun q ↦ partialU1 S.G q.1 q.2) p 0 = S.G2 p := rfl
  have hG0_0 : S.G (p, 0) = S.G0 p := rfl
  have hG1_0 : partialU1 S.G p 0 = S.G1 p := rfl
  have hF3_0 : S.F3 (p, 0) = S.F30 p := rfl
  have h1_res : 3 * partialX (partialX (partialU (phiOf V))) p -
      partialX (partialX (partialX (xiOf V))) p -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p -
      3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
      2 * S.G1 p * partialX (xiOf V) p - 2 * S.F1 p * S.G1 p * partialX (tauOf V) p -
      S.G2 p * partialX (phiOf V) p - partialX S.G1 p * xiOf V p -
      partialY S.G1 p * tauOf V p - partialU S.G1 p * phiOf V p -
      4 * S.G0 p * partialU (xiOf V) p - 6 * S.F2 p * S.G0 p * partialX (tauOf V) p -
      4 * S.F1 p * S.G0 p * partialU (tauOf V) p = 0 := by
    unfold d12_h1 at hex1
    dsimp only at hex1
    rw [hGx1, hGy1, hGu1, hG2_0, hG0_0, hG1_0] at hex1
    linarith
  rw [hd_h0_0, hd_h1_0] at hex2
  have h2_res : 2 * S.F2 p * partialX (partialX (partialX (tauOf V))) p +
      6 * (partialX (partialX (partialU (xiOf V))) p -
        partialX (partialU (partialU (phiOf V))) p +
        S.F1 p * partialX (partialX (partialU (tauOf V))) p +
        partialU S.F1 p * partialX (partialX (tauOf V)) p +
        2 * partialX (partialU S.F1) p * partialX (tauOf V) p +
        2 * partialX S.F1 p * partialX (partialU (tauOf V)) p) +
      S.G2 p * partialU (phiOf V) p + S.G2 p * partialX (xiOf V) p +
      S.F1 p * S.G2 p * partialX (tauOf V) p + S.G3 p * partialX (phiOf V) p +
      partialX S.G2 p * xiOf V p + partialY S.G2 p * tauOf V p + partialU S.G2 p * phiOf V p +
      6 * S.G1 p * partialU (xiOf V) p + 10 * S.F2 p * S.G1 p * partialX (tauOf V) p +
      6 * S.F1 p * S.G1 p * partialU (tauOf V) p +
      6 * partialX (partialX S.F2) p * partialX (tauOf V) p +
      6 * partialX S.F2 p * partialX (partialX (tauOf V)) p +
      6 * partialX (partialX S.F1) p * partialU (tauOf V) p +
      18 * S.F30 p * S.G0 p * partialX (tauOf V) p +
      14 * S.F2 p * S.G0 p * partialU (tauOf V) p = 0 := by
    unfold d12_h2 at hex2
    rw [hG0_0, hG1_0, hF3_0] at hex2
    linarith
  exact ⟨h1_res, h2_res⟩

/-- Equation `(242)` (``): `u₁²` coefficient of `(212)` on `Ω`. -/
theorem eq242 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (xiOf V))) p - partialX (partialU (partialU (phiOf V))) p +
      S.F1 p * partialX (partialX (partialU (tauOf V))) p +
      (S.F2 p / 3) * partialX (partialX (partialX (tauOf V))) p +
      partialU S.F1 p * partialX (partialX (tauOf V)) p +
      2 * partialX (partialU S.F1) p * partialX (tauOf V) p +
      2 * partialX S.F1 p * partialX (partialU (tauOf V)) p +
      (S.G2 p * partialU (phiOf V) p + S.G2 p * partialX (xiOf V) p +
        S.F1 p * S.G2 p * partialX (tauOf V) p + S.G3 p * partialX (phiOf V) p +
        partialX S.G2 p * xiOf V p + partialY S.G2 p * tauOf V p + partialU S.G2 p * phiOf V p +
        6 * S.G1 p * partialU (xiOf V) p + 10 * S.F2 p * S.G1 p * partialX (tauOf V) p +
        6 * S.F1 p * S.G1 p * partialU (tauOf V) p +
        6 * partialX (partialX S.F2) p * partialX (tauOf V) p +
        6 * partialX S.F2 p * partialX (partialX (tauOf V)) p +
        6 * partialX (partialX S.F1) p * partialU (tauOf V) p +
        18 * S.F30 p * S.G0 p * partialX (tauOf V) p +
        14 * S.F2 p * S.G0 p * partialU (tauOf V) p) / 6 = 0 := by
  linarith [(S.detEq212_coeffs hΩ hV hp).2]

/-- Equation `(253)` (``): `u₁¹` coefficient of `(212)` on `Ω`. -/
theorem eq253 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    3 * partialX (partialX (partialU (phiOf V))) p -
      partialX (partialX (partialX (xiOf V))) p -
      S.F1 p * partialX (partialX (partialX (tauOf V))) p -
      3 * partialX S.F1 p * partialX (partialX (tauOf V)) p -
      3 * partialX (partialX S.F1) p * partialX (tauOf V) p -
      2 * S.G1 p * partialX (xiOf V) p - 2 * S.F1 p * S.G1 p * partialX (tauOf V) p -
      S.G2 p * partialX (phiOf V) p - partialX S.G1 p * xiOf V p -
      partialY S.G1 p * tauOf V p - partialU S.G1 p * phiOf V p -
      4 * S.G0 p * partialU (xiOf V) p - 6 * S.F2 p * S.G0 p * partialX (tauOf V) p -
      4 * S.F1 p * S.G0 p * partialU (tauOf V) p = 0 :=
  (S.detEq212_coeffs hΩ hV hp).1

/-- Equation `(254)` (``): `x`-derivative of `(226)` on `Ω`. -/
theorem eq254 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (phiOf V))) p =
      partialX (partialX (partialX (xiOf V))) p +
        S.F1 p * partialX (partialX (partialX (tauOf V))) p +
        3 * partialX S.F1 p * partialX (partialX (tauOf V)) p +
        2 * partialX (partialX S.F1) p * partialX (tauOf V) p := by
  have hτ := isSmooth_contDiff_tauOf hV.1
  have heq : ∀ q ∈ Ω, partialX (partialU (phiOf V)) q =
      partialX (partialX (xiOf V)) q + S.F1 q * partialX (partialX (tauOf V)) q +
        (2 * partialX S.F1 q) * partialX (tauOf V) q := fun q hq ↦ by
    rw [S.eq226 hΩ hV hq]
  have dF1 : DifferentiableAt ℝ S.F1 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have d2F1x : DifferentiableAt ℝ (fun q ↦ 2 * partialX S.F1 q) p :=
    (differentiableAt_of_contDiffOn hΩ (contDiffOn_partialX hΩ S.contDiffOn_F1) hp).const_mul 2
  have dτx : DifferentiableAt ℝ (partialX (tauOf V)) p :=
    (contDiff_partialX hτ).differentiable (by simp) p
  have dτxx : DifferentiableAt ℝ (partialX (partialX (tauOf V))) p :=
    (contDiff_partialX (contDiff_partialX hτ)).differentiable (by simp) p
  have dξxx : DifferentiableAt ℝ (partialX (partialX (xiOf V))) p :=
    (contDiff_partialX (contDiff_partialX (isSmooth_contDiff_xiOf hV.1))).differentiable
      (by simp) p
  have h1 := dF1.fun_mul dτxx
  have h2 := d2F1x.fun_mul dτx
  have hx := partialX_congr_open hΩ heq hp
  rw [partialX_add (dξxx.fun_add h1) h2, partialX_add dξxx h1, partialX_mul dF1 dτxx,
    partialX_mul d2F1x dτx, partialX_smul] at hx
  linarith [hx]

/-- Smooth linear weight for `τ_xxx` (`eq243`). -/
noncomputable def wTauXXX : BasePt → Fin 10 → ℝ :=
  wScale (fun p ↦ -(1 / (2 * S.F2 p)))
    (wScale S.G2 (wC 6) + wScale S.G2 (wC 3) + wScale (fun p ↦ S.F1 p * S.G2 p) (wC 4) +
      wScale S.G3 (wC 5) + wScale (partialX S.G2) (wC 0) + wScale (partialY S.G2) (wC 1) +
      wScale (partialU S.G2) (wC 2) + wScale (fun p ↦ 6 * S.G1 p) S.wXiU +
      wScale (fun p ↦ 10 * S.F2 p * S.G1 p) (wC 4) +
      wScale (fun p ↦ 6 * S.F1 p * S.G1 p) S.wTauU +
      wScale (fun p ↦ 6 * partialX (partialX S.F2) p) (wC 4) +
      wScale (fun p ↦ 6 * partialX S.F2 p) (wC 8) +
      wScale (fun p ↦ 6 * partialX (partialX S.F1) p) S.wTauU +
      wScale (fun p ↦ 18 * S.F30 p * S.G0 p) (wC 4) +
      wScale (fun p ↦ 14 * S.F2 p * S.G0 p) S.wTauU)

lemma contDiffOn_wTauXXX (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXXX Ω := by
  have hF1 := S.contDiffOn_F1
  have hF2 := S.contDiffOn_F2
  have hF1xx := contDiffOn_partialX hΩ (contDiffOn_partialX hΩ hF1)
  have hF2x := contDiffOn_partialX hΩ hF2
  have hF2xx := contDiffOn_partialX hΩ hF2x
  have hG0 := S.contDiffOn_G0
  have hG1 := S.contDiffOn_G1 hΩ
  have hG2 := S.contDiffOn_G2 hΩ
  have hG3 := S.contDiffOn_G3 hΩ
  have hinv : ContDiffOn ℝ ∞ (fun p ↦ -(1 / (2 * S.F2 p))) Ω :=
    (contDiffOn_const.div (contDiffOn_const.mul hF2)
      fun p hp ↦ mul_ne_zero two_ne_zero (S.F2_ne_zero p hp)).neg
  refine contDiffOn_wScale hinv ?_
  refine ((((((((((((((contDiffOn_wScale hG2 (contDiffOn_wC 6 Ω)).add
    (contDiffOn_wScale hG2 (contDiffOn_wC 3 Ω))).add
    (contDiffOn_wScale (hF1.mul hG2) (contDiffOn_wC 4 Ω))).add
    (contDiffOn_wScale hG3 (contDiffOn_wC 5 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialX hΩ hG2) (contDiffOn_wC 0 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialY hΩ hG2) (contDiffOn_wC 1 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialU hΩ hG2) (contDiffOn_wC 2 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul hG1) S.contDiffOn_wXiU)).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF2).mul hG1) (contDiffOn_wC 4 Ω))).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF1).mul hG1) S.contDiffOn_wTauU)).add
    (contDiffOn_wScale (contDiffOn_const.mul hF2xx) (contDiffOn_wC 4 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul hF2x) (contDiffOn_wC 8 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul hF1xx) S.contDiffOn_wTauU)).add
    ((contDiffOn_wScale ((contDiffOn_const.mul S.contDiffOn_F30).mul hG0)
      (contDiffOn_wC 4 Ω)))).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF2).mul hG0) S.contDiffOn_wTauU)

/-- Equation `(243)` (``): `τ_xxx` determined by `C(p)` on `Ω`. -/
theorem partialXXX_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialX (tauOf V))) p = evalCoeff S.wTauXXX V p := by
  have hF2 : S.F2 p ≠ 0 := S.F2_ne_zero p hp
  have hF1xu : partialU (partialX S.F1) p = partialX (partialU S.F1) p :=
    (partialX_partialU_comm (contDiffAt2_of_contDiffOn hΩ S.contDiffOn_F1 hp)).symm
  have h41 := S.eq241 hΩ hV hp
  rw [hF1xu] at h41
  have h42 := (S.detEq212_coeffs hΩ hV hp).2
  have hξu := S.partialU_xi_eq_evalCoeff hΩ hV hp
  have hτu := S.partialU_tau_eq_evalCoeff hΩ hV hp
  simp only [wTauXXX, evalCoeff_wScale, evalCoeff_add, evalCoeff_wC,
    initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5,
    initialTaylorCoeffs_6, initialTaylorCoeffs_8]
  rw [← hξu, ← hτu]
  field_simp [hF2]
  linarith

/-- Smooth linear weight for `φ_xxu` (`eq255`). -/
noncomputable def wPhiXXU : BasePt → Fin 10 → ℝ :=
  (1 / 2 : ℝ) •
    (wScale (partialX (partialX S.F1)) (wC 4) +
      wScale (fun p ↦ 2 * S.G1 p) (wC 3) +
      wScale (fun p ↦ 2 * S.F1 p * S.G1 p) (wC 4) +
      wScale S.G2 (wC 5) + wScale (partialX S.G1) (wC 0) +
      wScale (partialY S.G1) (wC 1) + wScale (partialU S.G1) (wC 2) +
      wScale (fun p ↦ 4 * S.G0 p) S.wXiU +
      wScale (fun p ↦ 6 * S.F2 p * S.G0 p) (wC 4) +
      wScale (fun p ↦ 4 * S.F1 p * S.G0 p) S.wTauU)

lemma contDiffOn_wPhiXXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXXU Ω := by
  have hF1 := S.contDiffOn_F1
  have hF2 := S.contDiffOn_F2
  have hF1xx := contDiffOn_partialX hΩ (contDiffOn_partialX hΩ hF1)
  have hG0 := S.contDiffOn_G0
  have hG1 := S.contDiffOn_G1 hΩ
  have hG2 := S.contDiffOn_G2 hΩ
  refine ContDiffOn.const_smul (1 / 2 : ℝ) ?_
  refine (((((((((contDiffOn_wScale hF1xx (contDiffOn_wC 4 Ω)).add
    (contDiffOn_wScale (contDiffOn_const.mul hG1) (contDiffOn_wC 3 Ω))).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF1).mul hG1) (contDiffOn_wC 4 Ω))).add
    (contDiffOn_wScale hG2 (contDiffOn_wC 5 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialX hΩ hG1) (contDiffOn_wC 0 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialY hΩ hG1) (contDiffOn_wC 1 Ω))).add
    (contDiffOn_wScale (contDiffOn_partialU hΩ hG1) (contDiffOn_wC 2 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul hG0) S.contDiffOn_wXiU)).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF2).mul hG0) (contDiffOn_wC 4 Ω))).add
    (contDiffOn_wScale ((contDiffOn_const.mul hF1).mul hG0) S.contDiffOn_wTauU)

/-- Equation `(255)` (``): `φ_xxu` determined by `C(p)` on `Ω`. -/
theorem partialXXU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (phiOf V))) p = evalCoeff S.wPhiXXU V p := by
  have h53 := S.eq253 hΩ hV hp
  have h54 := S.eq254 hΩ hV hp
  have hξu := S.partialU_xi_eq_evalCoeff hΩ hV hp
  have hτu := S.partialU_tau_eq_evalCoeff hΩ hV hp
  simp only [wPhiXXU, evalCoeff_constSmul, evalCoeff_add, evalCoeff_wScale, evalCoeff_wC,
    initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5]
  rw [← hξu, ← hτu]
  linarith

/-- Smooth linear weight for `ξ_xxx` (`eq256`). -/
noncomputable def wXiXXX : BasePt → Fin 10 → ℝ :=
  S.wPhiXXU - wScale S.F1 S.wTauXXX -
    wScale (fun p ↦ 3 * partialX S.F1 p) (wC 8) -
    wScale (fun p ↦ 2 * partialX (partialX S.F1) p) (wC 4)

lemma contDiffOn_wXiXXX (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXXX Ω :=
  (((S.contDiffOn_wPhiXXU hΩ).sub
    (contDiffOn_wScale S.contDiffOn_F1 (S.contDiffOn_wTauXXX hΩ))).sub
    (contDiffOn_wScale (contDiffOn_const.mul (contDiffOn_partialX hΩ S.contDiffOn_F1))
      (contDiffOn_wC 8 Ω))).sub
    (contDiffOn_wScale
      (contDiffOn_const.mul (contDiffOn_partialX hΩ (contDiffOn_partialX hΩ S.contDiffOn_F1)))
      (contDiffOn_wC 4 Ω))

/-- Equation `(256)` (``): `ξ_xxx` determined by `C(p)` on `Ω`. -/
theorem partialXXX_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialX (xiOf V))) p = evalCoeff S.wXiXXX V p := by
  have h54 := S.eq254 hΩ hV hp
  have hφ := S.partialXXU_phi_eq_evalCoeff hΩ hV hp
  have hτ := S.partialXXX_tau_eq_evalCoeff hΩ hV hp
  simp only [wXiXXX, evalCoeff_sub, evalCoeff_wScale, evalCoeff_wC,
    initialTaylorCoeffs_4, initialTaylorCoeffs_8]
  rw [← hφ, ← hτ]
  linarith

/-- Complete 10×10 `C^∞(Ω)` Pfaffian transition rows `∂_x C(p) = S.derivX · p ⬝ C(p)`. -/
noncomputable def derivX : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨7, _⟩ => S.wXiXXX
  | ⟨8, _⟩ => S.wTauXXX
  | ⟨9, _⟩ => S.wPhiXXX
  | i => S.first7DerivX i

lemma contDiffOn_derivX (hΩ : IsOpen Ω) (i : Fin 10) : ContDiffOn ℝ ∞ (S.derivX i) Ω := by
  fin_cases i
  · exact S.contDiffOn_first7DerivX hΩ 0
  · exact S.contDiffOn_first7DerivX hΩ 1
  · exact S.contDiffOn_first7DerivX hΩ 2
  · exact S.contDiffOn_first7DerivX hΩ 3
  · exact S.contDiffOn_first7DerivX hΩ 4
  · exact S.contDiffOn_first7DerivX hΩ 5
  · exact S.contDiffOn_first7DerivX hΩ 6
  · exact S.contDiffOn_wXiXXX hΩ
  · exact S.contDiffOn_wTauXXX hΩ
  · exact S.contDiffOn_wPhiXXX hΩ

theorem partialX_initialTaylorCoeffs_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (i : Fin 10) :
    partialX (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.derivX i) V p := by
  fin_cases i
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 0 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 1 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 2 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 3 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 4 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 5 (by decide)
  · exact S.partialX_first7_eq_evalCoeff hΩ hV hp 6 (by decide)
  · exact S.partialXXX_xi_eq_evalCoeff hΩ hV hp
  · exact S.partialXXX_tau_eq_evalCoeff hΩ hV hp
  · exact S.partialXXX_phi_eq_evalCoeff hΩ hV hp

lemma evalCoeff_stepWeight_all
    {V : Manifold.ScalarPdeVectorField 2} {f : BasePt → ℝ}
    {D : (BasePt → ℝ) → BasePt → ℝ} {M : Fin 10 → BasePt → Fin 10 → ℝ}
    {w : BasePt → Fin 10 → ℝ} {p : BasePt}
    (hprod : D f p = ∑ i : Fin 10,
      (D (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * D (fun q ↦ initialTaylorCoeffs V q i) p))
    (hM : ∀ i : Fin 10, D (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (M i) V p) :
    D f p = evalCoeff (stepWeight D M w) V p :=
  evalCoeff_stepWeight_core hprod fun i ↦ by rw [hM i]

lemma partialX_evalCoeff_stepWeight (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    {p : BasePt} (hp : p ∈ Ω) :
    partialX f p = evalCoeff (stepWeight partialX S.derivX w) V p :=
  evalCoeff_stepWeight_all (partialX_evalCoeff_of_eqOn hΩ hV.1 hw hf hp)
    (S.partialX_initialTaylorCoeffs_eq hΩ hV hp)

end ThirdOrderCRSystem

end Papers.arxiv_2104_11989
