module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao, "Distributional barycenter problem through
data-driven flows", arXiv:2104.14329 (v1), https://arxiv.org/abs/2104.14329. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.LocationScatterBarycenter
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Conditional-Mean Preconditioning Invariance and General-Cost Pullback

This module formalizes the conditional-mean preconditioning invariance theorem (Proposition 3)
in both Brenier/Agueh–Carlier form and Wasserstein-space form, together with the general-cost
preconditioning pullback equivalence on measurable measure families, from Section 3 of Esteban G.
Tabak, Giulio Trigila, and Wenjun Zhao, *Distributional barycenter problem through data-driven
flows* (`arXiv:2104.14329v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2104_14329`.

- **Conditional-mean preconditioning map & Brenier sufficiency (Section 3, Proposition 3)**:
  - `meanPrecondMap`, `meanPrecondMap_def`, `integral_id_map_meanPrecondMap`,
    `convexOn_comp_meanPrecondMap`, `meanPrecondMap_leftInverse_rightInverse`,
    `integral_meanPrecond_inv_eq_self`, `hasGradientAt_comp_meanPrecondMap`,
    `brenierBarycenter_cost_le`, `meanPrecond_brenierBarycenter_cost_le`.
- **Wasserstein-space preconditioning invariance (Section 3, Proposition 3)**:
  - `meanPrecond_isFrechetBarycenter_two_iff`.
- **General-cost preconditioning pullback (Section 3, line 315)**:
  - `map_symm_precondMeasure`, `isBarycenterMap_comp_iff`,
    `preconditionedCost`, `preconditionedCost_def`, `preconditionedCost_isMinOn_iff`.
- **Non-vacuity witnesses**:
  - `meanPrecond_isFrechetBarycenter_two_witness`,
    `meanPrecond_brenierBarycenter_witness`.

## Source correspondence

Compiled source: `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`).

- Section 3, Proposition 3 (lines 254–311): `meanPrecondMap`,
  `integral_id_map_meanPrecondMap`, `convexOn_comp_meanPrecondMap`,
  `hasGradientAt_comp_meanPrecondMap`, `meanPrecondMap_leftInverse_rightInverse`,
  `integral_meanPrecond_inv_eq_self`, `brenierBarycenter_cost_le`,
  `meanPrecond_brenierBarycenter_cost_le`, `meanPrecond_isFrechetBarycenter_two_iff`.
- Section 3, general-cost preconditioning pullback (lines 313–317): `map_symm_precondMeasure`,
  `isBarycenterMap_comp_iff`, `preconditionedCost`, `preconditionedCost_isMinOn_iff`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14329

open MeasureTheory Filter Set Topology ProbabilityTheory Function
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Conditional-mean preconditioning map -/

section PreconditioningMap

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]

/-- The conditional-mean rigid translation map `T₁(x, z) = x + x̄ - x̄(z)` where
`x̄ = ∫_Z x̄(w) dν(w)`. -/
def meanPrecondMap (xBar : Z → E) (ν : Measure Z) (x : E) (z : Z) : E :=
  x + (∫ w, xBar w ∂ν) - xBar z

/-- Definitional equality for `meanPrecondMap`. -/
theorem meanPrecondMap_def (xBar : Z → E) (ν : Measure Z) (x : E) (z : Z) :
    meanPrecondMap xBar ν x z = x + (∫ w, xBar w ∂ν) - xBar z :=
  (rfl)

/-- Pushing a probability measure `ρ_z` with mean `xBar z` forward along `meanPrecondMap xBar ν · z`
aligns its mean to the global mean `∫ w, xBar w ∂ν`, independently of `z`. -/
theorem integral_id_map_meanPrecondMap [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {xBar : Z → E} {ν : Measure Z} {ρz : Measure E}
    [IsProbabilityMeasure ρz] {z : Z}
    (hint : Integrable (fun x : E ↦ x) ρz) (hmean : ∫ x, x ∂ρz = xBar z) :
    ∫ w, w ∂(ρz.map (fun x ↦ meanPrecondMap xBar ν x z)) = ∫ w, xBar w ∂ν := by
  have hmeas : Measurable (fun x : E ↦ meanPrecondMap xBar ν x z) := by
    simp only [meanPrecondMap_def]
    exact ((continuous_id.add continuous_const).sub continuous_const).measurable
  rw [integral_map hmeas.aemeasurable (f := fun w : E ↦ w) aestronglyMeasurable_id]
  have hrew : (fun x : E ↦ meanPrecondMap xBar ν x z) =
      fun x : E ↦ x + ((∫ w, xBar w ∂ν) - xBar z) := by
    funext x
    rw [meanPrecondMap_def, add_sub_assoc]
  rw [hrew, integral_add hint (integrable_const _), hmean, integral_const, probReal_univ, one_smul]
  abel

/-- Precomposing a convex potential `ψ(·, z)` with the translation `meanPrecondMap xBar ν · z`
preserves convexity in `x`. -/
theorem convexOn_comp_meanPrecondMap {ψ : E → Z → ℝ} {xBar : Z → E} {ν : Measure Z}
    (hψ : ∀ z, ConvexOn ℝ Set.univ (fun w ↦ ψ w z)) (z : Z) :
    ConvexOn ℝ Set.univ (fun x ↦ ψ (meanPrecondMap xBar ν x z) z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : meanPrecondMap xBar ν (a • x + b • y) z =
      a • meanPrecondMap xBar ν x z + b • meanPrecondMap xBar ν y z := by
    simp only [meanPrecondMap_def, smul_sub, smul_add]
    have h1 : (a + b) • (∫ w, xBar w ∂ν) = ∫ w, xBar w ∂ν := by rw [hab, one_smul]
    have h2 : (a + b) • xBar z = xBar z := by rw [hab, one_smul]
    rw [add_smul] at h1 h2
    calc a • x + b • y + (∫ w, xBar w ∂ν) - xBar z
        = a • x + b • y + (a • (∫ w, xBar w ∂ν) + b • (∫ w, xBar w ∂ν)) -
            (a • xBar z + b • xBar z) := by rw [h1, h2]
      _ = a • x + a • (∫ w, xBar w ∂ν) - a • xBar z +
            (b • y + b • (∫ w, xBar w ∂ν) - b • xBar z) := by abel
  dsimp only
  rw [haff]
  exact (hψ z).2 (mem_univ _) (mem_univ _) ha hb hab

/-- The composed map `T(x, z) = T₂(meanPrecondMap xBar ν x z, z)` has two-sided inverse
`TInv(y, z) = T₂Inv(y, z) + xBar z - ∫ w, xBar w ∂ν`. -/
theorem meanPrecondMap_leftInverse_rightInverse {T₂ T₂Inv : E → Z → E} {xBar : Z → E}
    {ν : Measure Z} (hL : ∀ z, Function.LeftInverse (T₂Inv · z) (T₂ · z))
    (hR : ∀ z, Function.RightInverse (T₂Inv · z) (T₂ · z)) (z : Z) :
    Function.LeftInverse (fun y ↦ T₂Inv y z + xBar z - ∫ w, xBar w ∂ν)
        (fun x ↦ T₂ (meanPrecondMap xBar ν x z) z) ∧
      Function.RightInverse (fun y ↦ T₂Inv y z + xBar z - ∫ w, xBar w ∂ν)
        (fun x ↦ T₂ (meanPrecondMap xBar ν x z) z) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    have hLx : T₂Inv (T₂ (meanPrecondMap xBar ν x z) z) z = meanPrecondMap xBar ν x z :=
      hL z (meanPrecondMap xBar ν x z)
    rw [hLx, meanPrecondMap_def]
    abel
  · dsimp only
    have harg : meanPrecondMap xBar ν (T₂Inv y z + xBar z - ∫ w, xBar w ∂ν) z = T₂Inv y z := by
      rw [meanPrecondMap_def]
      abel
    rw [harg]
    exact hR z y

/-- Geometrical barycenter identity after preconditioning: if `∫_Z T₂Inv(y, z) dν = y`, then
`∫_Z (T₂Inv(y, z) + xBar z - ∫ w, xBar w ∂ν) dν = y`. -/
theorem integral_meanPrecond_inv_eq_self [CompleteSpace E] {T₂Inv : E → Z → E} {xBar : Z → E}
    {ν : Measure Z} [IsProbabilityMeasure ν] (hxBar : Integrable xBar ν)
    (hT₂Inv : ∀ y, Integrable (fun z ↦ T₂Inv y z) ν)
    (hgeom : ∀ y, ∫ z, T₂Inv y z ∂ν = y) (y : E) :
    ∫ z, (T₂Inv y z + xBar z - ∫ w, xBar w ∂ν) ∂ν = y := by
  have hadd : Integrable (fun z ↦ T₂Inv y z + xBar z) ν := (hT₂Inv y).add hxBar
  rw [integral_sub hadd (integrable_const _),
    integral_add (hT₂Inv y) hxBar, hgeom y, integral_const, probReal_univ, one_smul]
  abel

end PreconditioningMap

/-! ### 2. Brenier / Agueh–Carlier sufficiency and Proposition 3 -/

section PreconditioningBrenier

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z]

/-- Precomposing a differentiable potential `ψ(·, z)` with `meanPrecondMap xBar ν · z` yields the
gradient `T₂(meanPrecondMap xBar ν x z, z)`. -/
theorem hasGradientAt_comp_meanPrecondMap {ψ : E → Z → ℝ} {T₂ : E → Z → E} {xBar : Z → E}
    {ν : Measure Z} (hgrad : ∀ z w, HasGradientAt (fun u ↦ ψ u z) (T₂ w z) w) (z : Z) (x : E) :
    HasGradientAt (fun u ↦ ψ (meanPrecondMap xBar ν u z) z)
      (T₂ (meanPrecondMap xBar ν x z) z) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hshift : HasFDerivAt (fun u : E ↦ meanPrecondMap xBar ν u z)
      (ContinuousLinearMap.id ℝ E) x := by
    have hrew : (fun u : E ↦ meanPrecondMap xBar ν u z) =
        (id + fun _ : E ↦ (∫ w, xBar w ∂ν) - xBar z) := by
      funext u
      simp only [Pi.add_apply, id_eq, meanPrecondMap_def, add_sub_assoc]
    rw [hrew]
    simpa only [add_zero] using (hasFDerivAt_id x).add (hasFDerivAt_const _ x)
  have hcomp := (hgrad z (meanPrecondMap xBar ν x z)).hasFDerivAt.comp x hshift
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp

/-- Supporting-hyperplane inequality for a globally convex function on a real Hilbert space
having gradient `g` at `x`. -/
private lemma convexOn_sub_ge_inner_gradient {φ : E → ℝ} {g x y : E}
    (hconv : ConvexOn ℝ Set.univ φ) (hgrad : HasGradientAt φ g x) :
    ⟪g, y - x⟫ ≤ φ y - φ x := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let h : ℝ → ℝ := fun t ↦ φ (γ t)
  have hγ : HasDerivAt γ (y - x) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (y - x))
    have hrew : ((fun _ : ℝ ↦ x) + fun t : ℝ ↦ id t • (y - x)) = γ := by
      funext t
      rfl
    rw [hrew, zero_add, one_smul] at h1
    exact h1
  have hγ0 : γ 0 = x := by simp [γ]
  have hderiv : HasDerivAt h ⟪g, y - x⟫ 0 := by
    have hgrad' : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) (γ 0) := by
      rwa [hγ0]
    have hcomp : HasDerivAt (φ ∘ γ) (InnerProductSpace.toDual ℝ E g (y - x)) 0 :=
      hgrad'.comp_hasDerivAt (0 : ℝ) hγ
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hslope_le : ∀ t : ℝ, 0 < t → t ≤ 1 → (h t - h 0) / t ≤ φ y - φ x := by
    intro t ht0 ht1
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hle := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hle
    have hht : h t ≤ (1 - t) * φ x + t * φ y := by
      simpa only [h, γ, hcomb] using hle
    have hh0 : h 0 = φ x := by simp [h, γ]
    rw [hh0, div_le_iff₀ ht0]
    linarith
  have htend : Tendsto (fun t : ℝ ↦ (h t - h 0) / t) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ ne_of_gt ht
    have h1 : Tendsto (slope h 0) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    have hslope_eq : slope h 0 = fun t : ℝ ↦ (h t - h 0) / t := by
      funext t
      simp only [slope_def_field, sub_zero]
    rwa [hslope_eq] at h1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (h t - h 0) / t ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hslope_le t ht.1 ht.2.le
  exact le_of_tendsto htend hev

omit [CompleteSpace E] in
/-- Telescoping integration lemma: if `Φ : E → ℝ` satisfies `Φ(y') - Φ(y) ≥ ⟪y, y' - y⟫` for all
`y, y' ∈ E`, then `Φ(y) = Φ(0) + (1/2) ‖y‖²` for every `y ∈ E`. -/
private lemma eq_add_half_norm_sq_of_sub_ge_inner {Φ : E → ℝ}
    (hΦ : ∀ y y' : E, ⟪y, y' - y⟫ ≤ Φ y' - Φ y) (y : E) :
    Φ y = Φ 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  let ψ : E → ℝ := fun u ↦ Φ u - (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hstep : ∀ u v : E, -((1 / 2 : ℝ) * ‖v - u‖ ^ 2) ≤ ψ v - ψ u := by
    intro u v
    have hnorm : (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 =
        ⟪u, v - u⟫ + (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
      have hv : v = u + (v - u) := by abel
      conv_lhs => rw [hv, norm_add_sq_real]
      ring
    have h1 := hΦ u v
    dsimp only [ψ]
    linarith
  have hle : ∀ a b : E, ψ a ≤ ψ b := by
    intro a b
    have hbound : ∀ n : ℕ, 0 < n → -((1 / (2 * (n : ℝ))) * ‖b - a‖ ^ 2) ≤ ψ b - ψ a := by
      intro n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      let p : ℕ → E := fun k ↦ a + ((k : ℝ) / (n : ℝ)) • (b - a)
      have htele : ∑ k ∈ Finset.range n, (ψ (p (k + 1)) - ψ (p k)) = ψ b - ψ a := by
        rw [Finset.sum_range_sub (fun k ↦ ψ (p k)) n]
        have hp0 : p 0 = a := by simp [p]
        have hpn : p n = b := by simp [p, div_self hnR.ne']
        rw [hp0, hpn]
      have hdiff : ∀ k : ℕ, p (k + 1) - p k = ((1 : ℝ) / (n : ℝ)) • (b - a) := by
        intro k
        simp only [p, Nat.cast_add, Nat.cast_one]
        rw [add_div, add_smul]
        abel
      have hterm : ∀ k ∈ Finset.range n,
          -((1 / 2 : ℝ) * (1 / (n : ℝ)) ^ 2 * ‖b - a‖ ^ 2) ≤ ψ (p (k + 1)) - ψ (p k) := by
        intro k _
        have hk := hstep (p k) (p (k + 1))
        rw [hdiff k, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hk
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have halg : (n : ℝ) * -((1 / 2 : ℝ) * (1 / (n : ℝ)) ^ 2 * ‖b - a‖ ^ 2) =
          -((1 / (2 * (n : ℝ))) * ‖b - a‖ ^ 2) := by
        field_simp [hnR.ne']
      linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ψ a - ψ b := sub_pos.2 hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (‖b - a‖ ^ 2 / (2 * (ψ a - ψ b)))
    have hn0 : 0 < n + 1 := Nat.succ_pos n
    have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 hn0
    have h1 := hbound (n + 1) hn0
    have h2 : ‖b - a‖ ^ 2 / (2 * (ψ a - ψ b)) < ((n + 1 : ℕ) : ℝ) :=
      lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    have h3 : ‖b - a‖ ^ 2 < ((n + 1 : ℕ) : ℝ) * (2 * (ψ a - ψ b)) :=
      (div_lt_iff₀ (by positivity)).1 h2
    have h4 : (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ‖b - a‖ ^ 2 < ψ a - ψ b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith
    linarith
  have heq : ψ y = ψ 0 := le_antisymm (hle y 0) (hle 0 y)
  dsimp only [ψ] at heq
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at heq
  linarith

/-- Exact quadratic evaluation of the integrated Legendre transform
`Φ(y) = ∫_Z (⟪TInv y z, y⟫ - φ(TInv y z, z)) dν(z) = Φ(0) + (1/2) ‖y‖²` under convex potentials
`φ(·, z)` with gradient `T(·, z)`, right-inverse `TInv(·, z)`, and geometrical barycenter identity
`∫_Z TInv(y, z) dν = y`. -/
private lemma brenierFenchelIntegral_eq {ν : Measure Z} {φ : E → Z → ℝ} {T TInv : E → Z → E}
    (hconv : ∀ z, ConvexOn ℝ Set.univ (fun x ↦ φ x z))
    (hgrad : ∀ z x, HasGradientAt (fun u ↦ φ u z) (T x z) x)
    (hR : ∀ z, Function.RightInverse (TInv · z) (T · z))
    (hgeom : ∀ y, ∫ z, TInv y z ∂ν = y)
    (hTInv_int : ∀ y, Integrable (fun z ↦ TInv y z) ν)
    (hφstar_z_int : ∀ y, Integrable (fun z ↦ ⟪TInv y z, y⟫ - φ (TInv y z) z) ν) (y : E) :
    ∫ z, (⟪TInv y z, y⟫ - φ (TInv y z) z) ∂ν =
      (∫ z, (⟪TInv 0 z, (0 : E)⟫ - φ (TInv 0 z) z) ∂ν) + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  let φs : E → Z → ℝ := fun u z ↦ ⟪TInv u z, u⟫ - φ (TInv u z) z
  have hφs_sub : ∀ z u u', ⟪TInv u z, u' - u⟫ ≤ φs u' z - φs u z := by
    intro z u u'
    have hsup := convexOn_sub_ge_inner_gradient (hconv z) (hgrad z (TInv u' z)) (y := TInv u z)
    have hRu' : T (TInv u' z) z = u' := hR z u'
    rw [hRu'] at hsup
    have hinner1 : ⟪u', TInv u z - TInv u' z⟫ = ⟪TInv u z, u'⟫ - ⟪TInv u' z, u'⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have hinner2 : ⟪TInv u z, u' - u⟫ = ⟪TInv u z, u'⟫ - ⟪TInv u z, u⟫ := inner_sub_right _ _ _
    dsimp only [φs]
    linarith
  let Φ : E → ℝ := fun u ↦ ∫ z, φs u z ∂ν
  have hΦ_sub : ∀ u u', ⟪u, u' - u⟫ ≤ Φ u' - Φ u := by
    intro u u'
    have hint_inner : Integrable (fun z ↦ ⟪TInv u z, u' - u⟫) ν :=
      (hTInv_int u).inner_const (u' - u)
    have hsub_int : Integrable (fun z ↦ φs u' z - φs u z) ν :=
      (hφstar_z_int u').sub (hφstar_z_int u)
    have hle := integral_mono hint_inner hsub_int (fun z ↦ hφs_sub z u u')
    rw [integral_sub (hφstar_z_int u') (hφstar_z_int u)] at hle
    have hlin : ∫ z, ⟪TInv u z, u' - u⟫ ∂ν = ⟪∫ z, TInv u z ∂ν, u' - u⟫ := by
      simpa only [real_inner_comm (u' - u)] using integral_inner (hTInv_int u) (c := u' - u)
    rwa [hlin, hgeom u] at hle
  exact eq_add_half_norm_sq_of_sub_ge_inner hΦ_sub y

/-- **Agueh–Carlier sufficiency theorem for quadratic barycenters.** On a real Hilbert space `E`,
if `T(·, z) = ∇φ(·, z)` for globally convex potentials `φ(·, z)`, each `T(·, z)` has two-sided
inverse `TInv(·, z)` satisfying the geometrical barycenter condition `∫_Z TInv(y, z) dν = y` and
pushes `ρ z` to a common law `μ`, then `(T, μ)` minimizes the integrated quadratic transport cost
over all competitor laws `μ'` and measurable couplings `π z` of `(ρ z, μ')`. -/
theorem brenierBarycenter_cost_le [MeasurableSpace E]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ρ : Z → Measure E}
    {μ μ' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {φ : E → Z → ℝ} {T TInv : E → Z → E}
    (hconv : ∀ z, ConvexOn ℝ Set.univ (fun x ↦ φ x z))
    (hgrad : ∀ z x, HasGradientAt (fun u ↦ φ u z) (T x z) x)
    (hL : ∀ z, Function.LeftInverse (TInv · z) (T · z))
    (hR : ∀ z, Function.RightInverse (TInv · z) (T · z))
    (hgeom : ∀ y, ∫ z, TInv y z ∂ν = y)
    (hTInv_int : ∀ y, Integrable (fun z ↦ TInv y z) ν)
    (hLaw : ∀ z, HasLaw (T · z) μ (ρ z))
    (π : Z → Measure (E × E)) (hπ : ∀ z, TauCeti.IsCoupling (π z) (ρ z) μ')
    (hφ_int : ∀ z, Integrable (fun x ↦ φ x z) (ρ z))
    (hφstar_int : ∀ z, Integrable (fun y ↦ ⟪TInv y z, y⟫ - φ (TInv y z) z) μ)
    (hφstar_int' : ∀ z, Integrable (fun y ↦ ⟪TInv y z, y⟫ - φ (TInv y z) z) μ')
    (hφstar_z_int : ∀ y, Integrable (fun z ↦ ⟪TInv y z, y⟫ - φ (TInv y z) z) ν)
    (hφstar_prod : Integrable (fun p : E × Z ↦ ⟪TInv p.1 p.2, p.1⟫ - φ (TInv p.1 p.2) p.2)
      (μ.prod ν))
    (hφstar_prod' : Integrable (fun p : E × Z ↦ ⟪TInv p.1 p.2, p.1⟫ - φ (TInv p.1 p.2) p.2)
      (μ'.prod ν))
    (hx2_int : ∀ z, Integrable (fun x ↦ ‖x‖ ^ 2) (ρ z))
    (hy2_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ)
    (hy2_int' : Integrable (fun y ↦ ‖y‖ ^ 2) μ')
    (hinnerT_int : ∀ z, Integrable (fun x ↦ ⟪x, T x z⟫) (ρ z))
    (hinnerπ_int : ∀ z, Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (π z))
    (hcostπ_z_int : Integrable (fun z ↦ ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z)) ν)
    (hφ_z_int : Integrable (fun z ↦ ∫ x, φ x z ∂(ρ z)) ν)
    (hx2_z_int : Integrable (fun z ↦ ∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) ν) :
    ∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T x z‖ ^ 2 ∂(ρ z) ∂ν ≤
      ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν := by
  let φs : E → Z → ℝ := fun y z ↦ ⟪TInv y z, y⟫ - φ (TInv y z) z
  let Φ : E → ℝ := fun y ↦ ∫ z, φs y z ∂ν
  have hφstar_μ_z_int : Integrable (fun z ↦ ∫ y, φs y z ∂μ) ν := hφstar_prod.integral_prod_right
  have hφstar_μ'_z_int : Integrable (fun z ↦ ∫ y, φs y z ∂μ') ν := hφstar_prod'.integral_prod_right
  have hFY : ∀ z x y, ⟪x, y⟫ ≤ φ x z + φs y z := by
    intro z x y
    have hsup := convexOn_sub_ge_inner_gradient (hconv z) (hgrad z (TInv y z)) (y := x)
    have hRy : T (TInv y z) z = y := hR z y
    rw [hRy, real_inner_comm] at hsup
    have hsub : ⟪x - TInv y z, y⟫ = ⟪x, y⟫ - ⟪TInv y z, y⟫ := inner_sub_left _ _ _
    dsimp only [φs]
    linarith
  have hFY_eq : ∀ z x, ⟪x, T x z⟫ = φ x z + φs (T x z) z := by
    intro z x
    dsimp only [φs]
    have hLx : TInv (T x z) z = x := hL z x
    rw [hLx]
    ring
  have hΦ_eq : ∀ y, Φ y = Φ 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    brenierFenchelIntegral_eq hconv hgrad hR hgeom hTInv_int hφstar_z_int
  have hFub : ∀ {κ : Measure E} [IsProbabilityMeasure κ],
      Integrable (fun p : E × Z ↦ φs p.1 p.2) (κ.prod ν) →
      Integrable (fun y ↦ ‖y‖ ^ 2) κ →
      ∫ z, ∫ y, φs y z ∂κ ∂ν = Φ 0 + ∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂κ := by
    intro κ _ hprod hκ2
    rw [← integral_integral_swap hprod, integral_congr_ae (.of_forall hΦ_eq),
      integral_add (integrable_const _) (hκ2.const_mul _), integral_const, probReal_univ, one_smul]
  have hcostT_pt : ∀ z,
      ∫ x, (1 / 2 : ℝ) * ‖x - T x z‖ ^ 2 ∂(ρ z) =
        (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + (∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ) -
          (∫ x, φ x z ∂(ρ z)) - (∫ y, φs y z ∂μ) := by
    intro z
    have hT2_int : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖T x z‖ ^ 2) (ρ z) := by
      have h1 : Integrable (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ((ρ z).map (T · z)) := by
        rw [(hLaw z).map_eq]; exact hy2_int.const_mul _
      exact h1.comp_aemeasurable (hLaw z).aemeasurable
    have hT2_eq : ∫ x, (1 / 2 : ℝ) * ‖T x z‖ ^ 2 ∂(ρ z) = ∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ := by
      have haesm : AEStronglyMeasurable (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
          ((ρ z).map (T · z)) := by
        rw [(hLaw z).map_eq]; exact (hy2_int.const_mul _).aestronglyMeasurable
      rw [← (hLaw z).map_eq, integral_map (hLaw z).aemeasurable haesm]
    have hφsT_int : Integrable (fun x ↦ φs (T x z) z) (ρ z) := by
      have h1 : Integrable (fun y : E ↦ φs y z) ((ρ z).map (T · z)) := by
        rw [(hLaw z).map_eq]; exact hφstar_int z
      exact h1.comp_aemeasurable (hLaw z).aemeasurable
    have hφsT_eq : ∫ x, φs (T x z) z ∂(ρ z) = ∫ y, φs y z ∂μ := by
      have haesm : AEStronglyMeasurable (fun y : E ↦ φs y z) ((ρ z).map (T · z)) := by
        rw [(hLaw z).map_eq]; exact (hφstar_int z).aestronglyMeasurable
      rw [← (hLaw z).map_eq, integral_map (hLaw z).aemeasurable haesm]
    have hexp : (fun x ↦ (1 / 2 : ℝ) * ‖x - T x z‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖T x z‖ ^ 2 - ⟪x, T x z⟫ := by
      funext x; rw [norm_sub_sq_real]; ring
    have hx2_half : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ρ z) := (hx2_int z).const_mul _
    have hsum_int :
        Integrable (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖T x z‖ ^ 2) (ρ z) :=
      hx2_half.add hT2_int
    rw [hexp, integral_sub hsum_int (hinnerT_int z), integral_add hx2_half hT2_int,
      hT2_eq, integral_congr_ae (.of_forall (hFY_eq z)), integral_add (hφ_int z) hφsT_int, hφsT_eq]
    ring
  have hcostπ_pt : ∀ z,
      (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + (∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ') -
        (∫ x, φ x z ∂(ρ z)) - (∫ y, φs y z ∂μ') ≤
          ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) := by
    intro z
    have h1_int : Integrable (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) (π z) :=
      (hπ z).integrable_comp_fst ((hx2_int z).const_mul _)
    have h2_int : Integrable (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2) (π z) :=
      (hπ z).integrable_comp_snd (hy2_int'.const_mul _)
    have h12_int :
        Integrable (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2) (π z) :=
      h1_int.add h2_int
    have hφ1_int : Integrable (fun p : E × E ↦ φ p.1 z) (π z) :=
      (hπ z).integrable_comp_fst (hφ_int z)
    have hφ2_int : Integrable (fun p : E × E ↦ φs p.2 z) (π z) :=
      (hπ z).integrable_comp_snd (hφstar_int' z)
    have hexp : (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2) =
        fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ := by
      funext p; rw [norm_sub_sq_real]; ring
    have hinner_le : ∫ p, ⟪p.1, p.2⟫ ∂(π z) ≤ (∫ x, φ x z ∂(ρ z)) + (∫ y, φs y z ∂μ') := by
      calc ∫ p, ⟪p.1, p.2⟫ ∂(π z)
          ≤ ∫ p, (φ p.1 z + φs p.2 z) ∂(π z) :=
            integral_mono (hinnerπ_int z) (hφ1_int.add hφ2_int) (fun p ↦ hFY z p.1 p.2)
        _ = (∫ x, φ x z ∂(ρ z)) + (∫ y, φs y z ∂μ') := by
            rw [integral_add hφ1_int hφ2_int,
              (hπ z).integral_comp_fst (hφ_int z).aestronglyMeasurable,
              (hπ z).integral_comp_snd (hφstar_int' z).aestronglyMeasurable]
    rw [hexp, integral_sub h12_int (hinnerπ_int z), integral_add h1_int h2_int,
      (hπ z).integral_comp_fst ((hx2_int z).const_mul _).aestronglyMeasurable,
      (hπ z).integral_comp_snd (hy2_int'.const_mul _).aestronglyMeasurable]
    linarith
  have hLHS : ∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T x z‖ ^ 2 ∂(ρ z) ∂ν =
      (∫ z, ∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z) ∂ν) - (∫ z, ∫ x, φ x z ∂(ρ z) ∂ν) - Φ 0 := by
    have hadd_z : Integrable
        (fun z ↦ (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + ∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ) ν :=
      hx2_z_int.add (integrable_const _)
    have hsub1_z : Integrable
        (fun z ↦ (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + (∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ) -
          ∫ x, φ x z ∂(ρ z)) ν :=
      hadd_z.sub hφ_z_int
    rw [integral_congr_ae (.of_forall hcostT_pt),
      integral_sub hsub1_z hφstar_μ_z_int, integral_sub hadd_z hφ_z_int,
      integral_add hx2_z_int (integrable_const _), integral_const, probReal_univ, one_smul,
      hFub hφstar_prod hy2_int]
    ring
  have hRHS_lb :
      (∫ z, ∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z) ∂ν) - (∫ z, ∫ x, φ x z ∂(ρ z) ∂ν) - Φ 0 ≤
        ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν := by
    have hadd_z' : Integrable
        (fun z ↦ (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + ∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ') ν :=
      hx2_z_int.add (integrable_const _)
    have hsub1_z' : Integrable
        (fun z ↦ (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + (∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ') -
          ∫ x, φ x z ∂(ρ z)) ν :=
      hadd_z'.sub hφ_z_int
    have hint_lb : Integrable (fun z ↦
        (∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) + (∫ y, (1 / 2 : ℝ) * ‖y‖ ^ 2 ∂μ') -
          (∫ x, φ x z ∂(ρ z)) - (∫ y, φs y z ∂μ')) ν :=
      hsub1_z'.sub hφstar_μ'_z_int
    have hmono := integral_mono hint_lb hcostπ_z_int hcostπ_pt
    rw [integral_sub hsub1_z' hφstar_μ'_z_int, integral_sub hadd_z' hφ_z_int,
      integral_add hx2_z_int (integrable_const _), integral_const, probReal_univ, one_smul,
      hFub hφstar_prod' hy2_int'] at hmono
    linarith
  linarith

/-- **Proposition 3 (Brenier / Agueh–Carlier form).** Composing the conditional-mean rigid
translation `meanPrecondMap xBar ν` with a Brenier barycenter map `T₂(·, z) = ∇ψ(·, z)` of the
preconditioned distributions yields a map `T(x, z) = T₂(meanPrecondMap xBar ν x z, z)` that
minimizes the integrated quadratic transport cost of the original distributions `ρ z`. -/
theorem meanPrecond_brenierBarycenter_cost_le [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ρ : Z → Measure E}
    {μ μ' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {xBar : Z → E} {ψ : E → Z → ℝ} {T₂ T₂Inv : E → Z → E}
    (hxBar : Integrable xBar ν)
    (hψ : ∀ z, ConvexOn ℝ Set.univ (fun w ↦ ψ w z))
    (hgrad : ∀ z w, HasGradientAt (fun u ↦ ψ u z) (T₂ w z) w)
    (hL : ∀ z, Function.LeftInverse (T₂Inv · z) (T₂ · z))
    (hR : ∀ z, Function.RightInverse (T₂Inv · z) (T₂ · z))
    (hgeom : ∀ y, ∫ z, T₂Inv y z ∂ν = y)
    (hT₂Inv_int : ∀ y, Integrable (fun z ↦ T₂Inv y z) ν)
    (hLaw₂ : ∀ z, HasLaw (T₂ · z) μ ((ρ z).map (fun x ↦ meanPrecondMap xBar ν x z)))
    (π : Z → Measure (E × E)) (hπ : ∀ z, TauCeti.IsCoupling (π z) (ρ z) μ')
    (hφ_int : ∀ z, Integrable (fun x ↦ ψ (meanPrecondMap xBar ν x z) z) (ρ z))
    (hφstar_int : ∀ z, Integrable
      (fun y ↦ ⟪T₂Inv y z + xBar z - ∫ w, xBar w ∂ν, y⟫ - ψ (T₂Inv y z) z) μ)
    (hφstar_int' : ∀ z, Integrable
      (fun y ↦ ⟪T₂Inv y z + xBar z - ∫ w, xBar w ∂ν, y⟫ - ψ (T₂Inv y z) z) μ')
    (hφstar_z_int : ∀ y, Integrable
      (fun z ↦ ⟪T₂Inv y z + xBar z - ∫ w, xBar w ∂ν, y⟫ - ψ (T₂Inv y z) z) ν)
    (hφstar_prod : Integrable
      (fun p : E × Z ↦ ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2)
      (μ.prod ν))
    (hφstar_prod' : Integrable
      (fun p : E × Z ↦ ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2)
      (μ'.prod ν))
    (hx2_int : ∀ z, Integrable (fun x ↦ ‖x‖ ^ 2) (ρ z))
    (hy2_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ)
    (hy2_int' : Integrable (fun y ↦ ‖y‖ ^ 2) μ')
    (hinnerT_int : ∀ z, Integrable (fun x ↦ ⟪x, T₂ (meanPrecondMap xBar ν x z) z⟫) (ρ z))
    (hinnerπ_int : ∀ z, Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (π z))
    (hcostπ_z_int : Integrable (fun z ↦ ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z)) ν)
    (hφ_z_int : Integrable (fun z ↦ ∫ x, ψ (meanPrecondMap xBar ν x z) z ∂(ρ z)) ν)
    (hx2_z_int : Integrable (fun z ↦ ∫ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ρ z)) ν) :
    ∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν ≤
      ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν := by
  let φ : E → Z → ℝ := fun x z ↦ ψ (meanPrecondMap xBar ν x z) z
  let T : E → Z → E := fun x z ↦ T₂ (meanPrecondMap xBar ν x z) z
  let TInv : E → Z → E := fun y z ↦ T₂Inv y z + xBar z - ∫ w, xBar w ∂ν
  have hφ_TInv : ∀ y z, φ (TInv y z) z = ψ (T₂Inv y z) z := by
    intro y z
    dsimp only [φ, TInv]
    rw [meanPrecondMap_def]
    congr 1
    abel
  have hLaw : ∀ z, HasLaw (T · z) μ (ρ z) := by
    intro z
    have hmeas₁ : Measurable (fun x : E ↦ meanPrecondMap xBar ν x z) := by
      simp only [meanPrecondMap_def]
      exact ((continuous_id.add continuous_const).sub continuous_const).measurable
    exact (hLaw₂ z).fun_comp (hasLaw_map hmeas₁.aemeasurable)
  refine brenierBarycenter_cost_le (φ := φ) (T := T) (TInv := TInv)
    (convexOn_comp_meanPrecondMap hψ)
    (hasGradientAt_comp_meanPrecondMap hgrad)
    (fun z ↦ (meanPrecondMap_leftInverse_rightInverse hL hR z).1)
    (fun z ↦ (meanPrecondMap_leftInverse_rightInverse hL hR z).2)
    (integral_meanPrecond_inv_eq_self hxBar hT₂Inv_int hgeom)
    (fun y ↦ ((hT₂Inv_int y).add hxBar).sub (integrable_const _))
    hLaw π hπ hφ_int ?_ ?_ ?_ ?_ ?_ hx2_int hy2_int hy2_int' hinnerT_int hinnerπ_int
    hcostπ_z_int hφ_z_int hx2_z_int
  · simpa only [hφ_TInv] using hφstar_int
  · simpa only [hφ_TInv] using hφstar_int'
  · simpa only [hφ_TInv] using hφstar_z_int
  · simpa only [hφ_TInv] using hφstar_prod
  · simpa only [hφ_TInv] using hφstar_prod'

end PreconditioningBrenier

/-! ### 3. Wasserstein-space preconditioning invariance -/

section PreconditioningWasserstein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 3 (Wasserstein-space preconditioning invariance).** Shifting each law `μ j` in a
finite weighted family `∑ j, w j • δ_{μ j}` in `P₂(E)` by `m_bar - m j`, where
`m j = ∫ x, x ∂(μ j)` and `m_bar = ∑ j, w j • m j`, leaves the set of quadratic Fréchet
barycenters completely unchanged. -/
theorem meanPrecond_isFrechetBarycenter_two_iff {J : Type*} [Fintype J] {w : J → ℝ≥0}
    (hw : ∑ j, w j = 1) (μ : J → TauCeti.WassersteinSpace 2 E)
    (μ_bar : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2
        (∑ j, w j • Measure.dirac
          (translateWasserstein
            ((∑ k, (w k : ℝ) • ∫ x, x ∂((μ k : ProbabilityMeasure E) : Measure E)) -
              ∫ x, x ∂((μ j : ProbabilityMeasure E) : Measure E))
            (μ j)))
        μ_bar ↔
      TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) μ_bar := by
  let m : J → E := fun j ↦ ∫ x, x ∂((μ j : ProbabilityMeasure E) : Measure E)
  let mbar : E := ∑ k, (w k : ℝ) • m k
  let s : J → E := fun j ↦ mbar - m j
  have hw_real : ∑ j, (w j : ℝ) = 1 := by exact_mod_cast hw
  have hs_zero : ∑ j, (w j : ℝ) • s j = 0 := by
    simp only [s, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_real, one_smul, mbar,
      sub_self]
  have h := isFrechetBarycenter_two_translateWasserstein_apply_iff hw μ s μ_bar
  rwa [hs_zero, translateWasserstein_zero] at h

end PreconditioningWasserstein

/-! ### 4. General-cost preconditioning pullback on measure families -/

section PreconditioningGeneralCost

variable {X W Y Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

/-- Pushing the preconditioned measure `(ρ z).map (e z)` back along the inverse measurable
equivalence `(e z).symm` recovers `ρ z`. -/
theorem map_symm_precondMeasure (e : Z → (X ≃ᵐ W)) (ρ : Z → Measure X) (z : Z) :
    ((ρ z).map (e z)).map (e z).symm = ρ z := by
  rw [Measure.map_map (e z).symm.measurable (e z).measurable]
  have hcomp : ((e z).symm ∘ e z) = id := by
    funext x
    exact (e z).symm_apply_apply x
  rw [hcomp, Measure.map_id]

/-- A measurable transport map `T₂ : W → Z → Y` pushes all preconditioned distributions
`(ρ z).map (e z)` to a common barycenter `μ` if and only if the composed map
`T(x, z) = T₂(e z x, z)` pushes all original distributions `ρ z` to a common barycenter `μ`. -/
theorem isBarycenterMap_comp_iff (e : Z → (X ≃ᵐ W)) (ρ : Z → Measure X) {T₂ : W → Z → Y}
    (hT₂ : ∀ z, Measurable (T₂ · z)) :
    (∃ μ : Measure Y, ∀ z, ((ρ z).map (e z)).map (T₂ · z) = μ) ↔
      (∃ μ : Measure Y, ∀ z, (ρ z).map (fun x ↦ T₂ (e z x) z) = μ) := by
  have hmap : ∀ z, ((ρ z).map (e z)).map (T₂ · z) = (ρ z).map (fun x ↦ T₂ (e z x) z) :=
    fun z ↦ Measure.map_map (hT₂ z) (e z).measurable
  simp_rw [hmap]

omit [MeasurableSpace Y] in
/-- The pullback distributional cost `C₂(T₂, μ₁) = C(T₂ ∘ e, e⁻¹# μ₁)` induced by a `z`-dependent
measurable preconditioning equivalence `e : Z → (X ≃ᵐ W)`. -/
def preconditionedCost (C : (X → Z → Y) → (Z → Measure X) → ℝ) (e : Z → (X ≃ᵐ W))
    (T₂ : W → Z → Y) (μ₁ : Z → Measure W) : ℝ :=
  C (fun x z ↦ T₂ (e z x) z) (fun z ↦ (μ₁ z).map (e z).symm)

omit [MeasurableSpace Y] in
/-- Definitional equality for `preconditionedCost`. -/
theorem preconditionedCost_def (C : (X → Z → Y) → (Z → Measure X) → ℝ) (e : Z → (X ≃ᵐ W))
    (T₂ : W → Z → Y) (μ₁ : Z → Measure W) :
    preconditionedCost C e T₂ μ₁ =
      C (fun x z ↦ T₂ (e z x) z) (fun z ↦ (μ₁ z).map (e z).symm) :=
  (rfl)

/-- **General-cost preconditioning pullback equivalence.** For any distributional cost functional
`C : (X → Z → Y) → (Z → Measure X) → ℝ` and `z`-dependent measurable preconditioning equivalence
`e : Z → (X ≃ᵐ W)`, minimizing the pullback cost
`preconditionedCost C e · (fun z ↦ (ρ z).map (e z))` over measurable barycenter maps of the
preconditioned family `(ρ z).map (e z)` is equivalent to minimizing `C · ρ` over measurable
barycenter maps of the original family `ρ`. -/
theorem preconditionedCost_isMinOn_iff (C : (X → Z → Y) → (Z → Measure X) → ℝ)
    (e : Z → (X ≃ᵐ W)) (ρ : Z → Measure X) (T₂ : W → Z → Y) :
    IsMinOn (fun T₂' ↦ preconditionedCost C e T₂' (fun z ↦ (ρ z).map (e z)))
        {T₂' : W → Z → Y |
          (∀ z, Measurable (T₂' · z)) ∧
            ∃ μ : Measure Y, ∀ z, ((ρ z).map (e z)).map (T₂' · z) = μ}
        T₂ ↔
      IsMinOn (fun T ↦ C T ρ)
        {T : X → Z → Y |
          (∀ z, Measurable (T · z)) ∧ ∃ μ : Measure Y, ∀ z, (ρ z).map (T · z) = μ}
        (fun x z ↦ T₂ (e z x) z) := by
  have hinv : (fun z ↦ ((ρ z).map (e z)).map (e z).symm) = ρ :=
    funext (map_symm_precondMeasure e ρ)
  have hcost : ∀ T₂' : W → Z → Y,
      preconditionedCost C e T₂' (fun z ↦ (ρ z).map (e z)) = C (fun x z ↦ T₂' (e z x) z) ρ := by
    intro T₂'
    rw [preconditionedCost_def, hinv]
  rw [isMinOn_iff, isMinOn_iff]
  simp_rw [hcost]
  constructor
  · intro hmin T ⟨hTmeas, hTbary⟩
    let T₂' : W → Z → Y := fun w z ↦ T ((e z).symm w) z
    have hT₂'_meas : ∀ z, Measurable (T₂' · z) := fun z ↦ (hTmeas z).comp (e z).symm.measurable
    have hcomp_z : ∀ z, (fun x ↦ T₂' (e z x) z) = fun x ↦ T x z := fun z ↦
      funext fun x ↦ by dsimp only [T₂']; rw [(e z).symm_apply_apply x]
    have hcomp : (fun x z ↦ T₂' (e z x) z) = T := by
      funext x z
      exact congrFun (hcomp_z z) x
    have hT₂'_bary : ∃ μ : Measure Y, ∀ z, ((ρ z).map (e z)).map (T₂' · z) = μ := by
      rw [isBarycenterMap_comp_iff e ρ hT₂'_meas]
      simpa only [hcomp_z] using hTbary
    simpa only [hcomp] using hmin T₂' ⟨hT₂'_meas, hT₂'_bary⟩
  · intro hmin T₂' ⟨hT₂'meas, hT₂'bary⟩
    have hcomp_meas : ∀ z, Measurable (fun x ↦ T₂' (e z x) z) :=
      fun z ↦ (hT₂'meas z).comp (e z).measurable
    have hcomp_bary : ∃ μ : Measure Y, ∀ z, (ρ z).map (fun x ↦ T₂' (e z x) z) = μ :=
      (isBarycenterMap_comp_iff e ρ hT₂'meas).1 hT₂'bary
    exact hmin (fun x z ↦ T₂' (e z x) z) ⟨hcomp_meas, hcomp_bary⟩

end PreconditioningGeneralCost

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

private def twoPointProb {α : Type*} [MeasurableSpace α] (a b : α) : Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

private lemma twoPointProb_isProb {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure (twoPointProb a b) := by
  refine ⟨?_⟩
  simp only [twoPointProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma integrable_twoPointProb {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (f : α → E) (a b : α) :
    Integrable f (twoPointProb a b) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_twoPointProb {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) (a b : α) :
    ∫ x, f x ∂(twoPointProb a b) = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoPointProb, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hhalf]

private lemma map_twoPointProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (a b : α) :
    (twoPointProb a b).map f = twoPointProb (f a) (f b) := by
  rw [twoPointProb, twoPointProb, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, Measure.map_dirac' hf]

private lemma twoPointProb_prod_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : α) (c : β) :
    (twoPointProb a b).prod (Measure.dirac c) = twoPointProb (a, c) (b, c) := by
  have : IsProbabilityMeasure (twoPointProb a b) := twoPointProb_isProb a b
  rw [Measure.prod_dirac]
  exact map_twoPointProb (measurable_id.prodMk measurable_const) a b

private lemma convexOn_quadratic {a b : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun w : ℝ ↦ a * w ^ 2 + b * w) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : 0 ≤ a * (t * s * (x - y) ^ 2) := by positivity
  have hdiff :
      t * (a * x ^ 2 + b * x) + s * (a * y ^ 2 + b * y) -
        (a * (t * x + s * y) ^ 2 + b * (t * x + s * y)) =
      a * (t * (1 - t) * x ^ 2 + s * (1 - s) * y ^ 2 - 2 * t * s * x * y) := by
    ring
  have ht1 : 1 - t = s := by linarith
  have hs1 : 1 - s = t := by linarith
  rw [ht1, hs1] at hdiff
  linarith [show t * s * x ^ 2 + s * t * y ^ 2 - 2 * t * s * x * y = t * s * (x - y) ^ 2 by ring]

/-- Concrete Wasserstein-space witness for Proposition 3: for two Dirac laws `δ_0` and `δ_2` in
`P₂(ℝ)` with equal weights `1/2`, both the original family and its conditional-mean preconditioned
family (both shifted to `δ_1`) share the quadratic Fréchet barycenter `δ_1`. -/
theorem meanPrecond_isFrechetBarycenter_two_witness :
    let w : Fin 2 → ℝ≥0 := ![1 / 2, 1 / 2]
    let μ : Fin 2 → TauCeti.WassersteinSpace 2 ℝ :=
      ![diracWassersteinLaw 2 (0 : ℝ), diracWassersteinLaw 2 (2 : ℝ)]
    let μ_bar : TauCeti.WassersteinSpace 2 ℝ := diracWassersteinLaw 2 (1 : ℝ)
    TauCeti.IsFrechetBarycenter 2
        (∑ j, w j • Measure.dirac
          (translateWasserstein
            ((∑ k, (w k : ℝ) • ∫ x, x ∂((μ k : ProbabilityMeasure ℝ) : Measure ℝ)) -
              ∫ x, x ∂((μ j : ProbabilityMeasure ℝ) : Measure ℝ))
            (μ j)))
        μ_bar ∧
      TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) μ_bar := by
  intro w μ μ_bar
  have hw : ∑ j : Fin 2, w j = 1 := by
    apply NNReal.coe_injective
    rw [Fin.sum_univ_two]
    norm_num [w]
  have hmean0 : ∫ x, x ∂((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
    simp [μ]
  have hmean1 : ∫ x, x ∂((μ 1 : ProbabilityMeasure ℝ) : Measure ℝ) = 2 := by
    simp [μ]
  have hmbar : ∑ k : Fin 2, (w k : ℝ) • ∫ x, x ∂((μ k : ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
    rw [Fin.sum_univ_two, hmean0, hmean1]
    norm_num [w]
  have hshift_eq : ∀ j : Fin 2,
      translateWasserstein
        ((∑ k, (w k : ℝ) • ∫ x, x ∂((μ k : ProbabilityMeasure ℝ) : Measure ℝ)) -
          ∫ x, x ∂((μ j : ProbabilityMeasure ℝ) : Measure ℝ))
        (μ j) = μ_bar := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [hmbar, hmean0, translateWasserstein_toMeasure]
      simp [μ, μ_bar, Measure.map_dirac' (continuous_add_const (1 : ℝ)).measurable]
    · apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [hmbar, hmean1, translateWasserstein_toMeasure]
      simp [μ, μ_bar]
  have hb_pre : TauCeti.IsFrechetBarycenter 2
      (∑ j, w j • Measure.dirac
        (translateWasserstein
          ((∑ k, (w k : ℝ) • ∫ x, x ∂((μ k : ProbabilityMeasure ℝ) : Measure ℝ)) -
            ∫ x, x ∂((μ j : ProbabilityMeasure ℝ) : Measure ℝ))
          (μ j)))
      μ_bar := by
    simp_rw [hshift_eq]
    have hsing := isClosedUnderBarycenters_singleton (Y := ℝ) (p := 2) ENNReal.ofNat_ne_top μ_bar
    obtain ⟨ν, hν⟩ := TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac
      (p := 2) ENNReal.ofNat_ne_top hw (fun _ : Fin 2 ↦ μ_bar)
    have hν_eq : ν = μ_bar := by
      have hmem := (isClosedUnderBarycenters_iff.1 hsing) 2 w hw (fun _ : Fin 2 ↦ μ_bar)
        (fun _ ↦ mem_singleton _) (TauCeti.mem_frechetBarycenters.2 hν)
      exact mem_singleton_iff.1 hmem
    rwa [hν_eq] at hν
  exact ⟨hb_pre, (meanPrecond_isFrechetBarycenter_two_iff hw μ μ_bar).1 hb_pre⟩

/-- Concrete non-Dirac, non-identity-`T₂` Brenier / Agueh–Carlier witness for Proposition 3:
on `ℝ` with `Z = Bool` (uniform weights `1/2`), take `ρ false = (1/2) δ_0 + (1/2) δ_2` (mean `1`)
and `ρ true = (1/2) δ_1 + (1/2) δ_5` (mean `3`). Conditional-mean preconditioning shifts both
distributions to mean `2`, yielding `μ₁ false = (1/2) δ_1 + (1/2) δ_3` and
`μ₁ true = (1/2) δ_0 + (1/2) δ_4`. The non-trivial convex potentials `ψ w false = (3/4) w² - w`
and `ψ w true = (3/8) w² + (1/2) w` induce scaling-plus-shift Brenier maps `T₂` pushing both
preconditioned laws to the non-Dirac barycenter `μ = (1/2) δ_{1/2} + (1/2) δ_{7/2}`. Invoking
`meanPrecond_brenierBarycenter_cost_le` certifies optimality against the competitor `μ' = δ_2`
with product coupling `π z = (ρ z).prod μ'`, and yields strict cost improvement `5 / 8 < 7 / 4`. -/
theorem meanPrecond_brenierBarycenter_witness :
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let xBar : Bool → ℝ := fun z ↦ if z then 3 else 1
    let ρ : Bool → Measure ℝ := fun z ↦
      if z then (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (5 : ℝ)
      else (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (7 / 2 : ℝ)
    let μ' : Measure ℝ := Measure.dirac (2 : ℝ)
    let π : Bool → Measure (ℝ × ℝ) := fun z ↦ (ρ z).prod μ'
    let ψ : ℝ → Bool → ℝ := fun w z ↦
      if z then (3 / 8 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * w
      else (3 / 4 : ℝ) * w ^ 2 - w
    let T₂ : ℝ → Bool → ℝ := fun w z ↦
      if z then (3 / 4 : ℝ) * w + (1 / 2 : ℝ)
      else (3 / 2 : ℝ) * w - 1
    (∀ z, ∫ x, x ∂(ρ z) = xBar z) ∧
    (∀ z, ConvexOn ℝ Set.univ (fun w ↦ ψ w z)) ∧
    (∀ z w, HasGradientAt (fun u ↦ ψ u z) (T₂ w z) w) ∧
    (∀ z, HasLaw (T₂ · z) μ ((ρ z).map (fun x ↦ meanPrecondMap xBar ν x z))) ∧
    (∀ z, TauCeti.IsCoupling (π z) (ρ z) μ') ∧
    (∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν ≤
      ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν) ∧
    (∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν = 5 / 8) ∧
    (∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν = 7 / 4) ∧
    (∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν <
      ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν) := by
  intro ν xBar ρ μ μ' π ψ T₂
  let T₂Inv : ℝ → Bool → ℝ := fun y z ↦
    if z then (4 / 3 : ℝ) * (y - 1 / 2) else (2 / 3 : ℝ) * (y + 1)
  have hν_eq : ν = twoPointProb false true := rfl
  have hρ_false : ρ false = twoPointProb 0 2 := rfl
  have hρ_true : ρ true = twoPointProb 1 5 := rfl
  have hμ_eq : μ = twoPointProb (1 / 2) (7 / 2) := rfl
  have : IsProbabilityMeasure ν := twoPointProb_isProb false true
  have : IsProbabilityMeasure μ := twoPointProb_isProb (1 / 2) (7 / 2)
  have hρ_prob : ∀ z, IsProbabilityMeasure (ρ z) := by
    intro z
    cases z
    · exact twoPointProb_isProb 0 2
    · exact twoPointProb_isProb 1 5
  have hρ_int : ∀ (f : ℝ → ℝ) (z : Bool), Integrable f (ρ z) := by
    intro f z
    cases z
    · exact integrable_twoPointProb f 0 2
    · exact integrable_twoPointProb f 1 5
  have hπ_eq : ∀ z, π z = if z then twoPointProb (1, 2) (5, 2) else twoPointProb (0, 2) (2, 2) := by
    intro z
    cases z
    · exact twoPointProb_prod_dirac (0 : ℝ) 2 2
    · exact twoPointProb_prod_dirac (1 : ℝ) 5 2
  have hπ_int : ∀ (f : ℝ × ℝ → ℝ) (z : Bool), Integrable f (π z) := by
    intro f z
    rw [hπ_eq z]
    cases z
    · exact integrable_twoPointProb f (0, 2) (2, 2)
    · exact integrable_twoPointProb f (1, 2) (5, 2)
  have hxBar_mean : ∫ w, xBar w ∂ν = 2 := by
    rw [hν_eq, integral_twoPointProb]
    norm_num [xBar]
  have hmeans : ∀ z, ∫ x, x ∂(ρ z) = xBar z := by
    intro z
    cases z
    · rw [hρ_false, integral_twoPointProb]
      norm_num [xBar]
    · rw [hρ_true, integral_twoPointProb]
      norm_num [xBar]
  have hψ_conv : ∀ z, ConvexOn ℝ Set.univ (fun w ↦ ψ w z) := by
    intro z
    cases z
    · have hrew : (fun w : ℝ ↦ ψ w false) = fun w ↦ (3 / 4 : ℝ) * w ^ 2 + (-1 : ℝ) * w := by
        funext w
        simp only [ψ, Bool.false_eq_true, ↓reduceIte]
        ring
      rw [hrew]
      exact convexOn_quadratic (by norm_num)
    · exact convexOn_quadratic (by norm_num)
  have hψ_grad : ∀ z w, HasGradientAt (fun u ↦ ψ u z) (T₂ w z) w := by
    intro z w
    cases z
    · have hd : HasDerivAt (fun u : ℝ ↦ (3 / 4 : ℝ) * u ^ 2 - u) ((3 / 2 : ℝ) * w - 1) w := by
        have h1 := ((hasDerivAt_pow 2 w).const_mul (3 / 4 : ℝ)).sub (hasDerivAt_id w)
        have hfun : ((fun y : ℝ ↦ (3 / 4 : ℝ) * y ^ 2) - id) = fun u ↦ (3 / 4 : ℝ) * u ^ 2 - u :=
          rfl
        rw [hfun] at h1
        convert h1 using 1
        ring
      simpa only [ψ, T₂, Bool.false_eq_true, ↓reduceIte] using hd.hasGradientAt'
    · have hd : HasDerivAt (fun u : ℝ ↦ (3 / 8 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u)
          ((3 / 4 : ℝ) * w + 1 / 2) w := by
        have h1 := ((hasDerivAt_pow 2 w).const_mul (3 / 8 : ℝ)).add
          ((hasDerivAt_id w).const_mul (1 / 2 : ℝ))
        have hfun : ((fun y : ℝ ↦ (3 / 8 : ℝ) * y ^ 2) + fun y ↦ (1 / 2 : ℝ) * id y) =
            fun u ↦ (3 / 8 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u :=
          rfl
        rw [hfun] at h1
        convert h1 using 1
        ring
      simpa only [ψ, T₂, ↓reduceIte] using hd.hasGradientAt'
  have hL : ∀ z, Function.LeftInverse (T₂Inv · z) (T₂ · z) := by
    intro z w
    cases z <;> simp only [T₂, T₂Inv, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hR : ∀ z, Function.RightInverse (T₂Inv · z) (T₂ · z) := by
    intro z y
    cases z <;> simp only [T₂, T₂Inv, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hgeom : ∀ y, ∫ z, T₂Inv y z ∂ν = y := by
    intro y
    rw [hν_eq, integral_twoPointProb]
    simp only [T₂Inv, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    ring
  have hLaw₂ : ∀ z, HasLaw (T₂ · z) μ ((ρ z).map (fun x ↦ meanPrecondMap xBar ν x z)) := by
    intro z
    have hmeas₁ : Measurable (fun x : ℝ ↦ meanPrecondMap xBar ν x z) := by
      simp only [meanPrecondMap_def]
      exact ((continuous_id.add continuous_const).sub continuous_const).measurable
    have hmeas₂ : Measurable (T₂ · z) := by
      cases z
      · exact ((continuous_const.mul continuous_id).sub continuous_const).measurable
      · exact ((continuous_const.mul continuous_id).add continuous_const).measurable
    refine ⟨hmeas₂.aemeasurable, ?_⟩
    cases z
    · rw [hρ_false, map_twoPointProb hmeas₁, map_twoPointProb hmeas₂, hμ_eq]
      congr 1 <;> simp only [T₂, meanPrecondMap_def, hxBar_mean, xBar, Bool.false_eq_true,
        ↓reduceIte] <;> norm_num
    · rw [hρ_true, map_twoPointProb hmeas₁, map_twoPointProb hmeas₂, hμ_eq]
      congr 1 <;> simp only [T₂, meanPrecondMap_def, hxBar_mean, xBar, ↓reduceIte] <;> norm_num
  have hπ : ∀ z, TauCeti.IsCoupling (π z) (ρ z) μ' := fun z ↦
    have : IsProbabilityMeasure (ρ z) := hρ_prob z
    TauCeti.isCoupling_prod (ρ z) μ'
  have hφstar_meas : Measurable (fun p : ℝ × Bool ↦
      ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2) := by
    have hset : MeasurableSet {p : ℝ × Bool | p.2 = true} :=
      measurable_snd (measurableSet_singleton true)
    have hrew : (fun p : ℝ × Bool ↦
        ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2) =
        fun p : ℝ × Bool ↦
          if p.2 = true then
            ((4 / 3 : ℝ) * (p.1 - 1 / 2) + 3 - 2) * p.1 -
              ((3 / 8 : ℝ) * ((4 / 3 : ℝ) * (p.1 - 1 / 2)) ^ 2 +
                (1 / 2 : ℝ) * ((4 / 3 : ℝ) * (p.1 - 1 / 2)))
          else
            ((2 / 3 : ℝ) * (p.1 + 1) + 1 - 2) * p.1 -
              ((3 / 4 : ℝ) * ((2 / 3 : ℝ) * (p.1 + 1)) ^ 2 -
                (2 / 3 : ℝ) * (p.1 + 1)) := by
      funext ⟨y, z⟩
      cases z <;> simp only [T₂Inv, xBar, ψ, hxBar_mean,
        RCLike.inner_apply, conj_trivial, Bool.false_eq_true, ↓reduceIte, mul_comm]
    rw [hrew]
    refine Measurable.ite hset ?_ ?_
    · fun_prop
    · fun_prop
  have hφstar_prod : Integrable
      (fun p : ℝ × Bool ↦ ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2)
      (μ.prod ν) := by
    rw [integrable_prod_iff' hφstar_meas.aestronglyMeasurable]
    exact ⟨.of_forall fun _ ↦ integrable_twoPointProb _ (1 / 2) (7 / 2), Integrable.of_finite⟩
  have hφstar_prod' : Integrable
      (fun p : ℝ × Bool ↦ ⟪T₂Inv p.1 p.2 + xBar p.2 - ∫ w, xBar w ∂ν, p.1⟫ - ψ (T₂Inv p.1 p.2) p.2)
      (μ'.prod ν) := by
    rw [integrable_prod_iff' hφstar_meas.aestronglyMeasurable]
    exact ⟨.of_forall fun _ ↦ integrable_dirac (by simp), Integrable.of_finite⟩
  have hcost_le :
      ∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν ≤
        ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν :=
    meanPrecond_brenierBarycenter_cost_le (μ := μ) (μ' := μ') (xBar := xBar) (ψ := ψ)
      (T₂ := T₂) (T₂Inv := T₂Inv) Integrable.of_finite hψ_conv hψ_grad hL hR hgeom
      (fun _ ↦ Integrable.of_finite) hLaw₂ π hπ
      (fun z ↦ hρ_int _ z)
      (fun _ ↦ integrable_twoPointProb _ (1 / 2) (7 / 2))
      (fun _ ↦ integrable_dirac (by simp))
      (fun _ ↦ Integrable.of_finite)
      hφstar_prod hφstar_prod'
      (fun z ↦ hρ_int _ z)
      (integrable_twoPointProb _ (1 / 2) (7 / 2))
      (integrable_dirac (by simp))
      (fun z ↦ hρ_int _ z)
      (fun z ↦ hπ_int _ z)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hcostT :
      ∫ z, ∫ x, (1 / 2 : ℝ) * ‖x - T₂ (meanPrecondMap xBar ν x z) z‖ ^ 2 ∂(ρ z) ∂ν = 5 / 8 := by
    simp_rw [meanPrecondMap_def, hxBar_mean]
    rw [hν_eq, integral_twoPointProb]
    rw [hρ_false, hρ_true, integral_twoPointProb, integral_twoPointProb]
    simp only [T₂, xBar, Bool.false_eq_true, ↓reduceIte,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  have hcostπ :
      ∫ z, ∫ p, (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ∂(π z) ∂ν = 7 / 4 := by
    rw [hν_eq, integral_twoPointProb]
    rw [hπ_eq false, hπ_eq true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [integral_twoPointProb, integral_twoPointProb]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨hmeans, hψ_conv, hψ_grad, hLaw₂, hπ, hcost_le, hcostT, hcostπ, ?_⟩
  rw [hcostT, hcostπ]
  norm_num

end Witnesses

end Papers.arxiv_2104_14329
