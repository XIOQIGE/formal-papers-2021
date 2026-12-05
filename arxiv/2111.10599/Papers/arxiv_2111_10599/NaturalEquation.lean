module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb
   R^3_1$", arXiv:2111.10599, https://arxiv.org/abs/2111.10599. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_10599.Bonnet
public import Papers.arxiv_2111_10599.CanonicalCoords

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Natural Equations for General-Type, CMC, and Minimal Lorentz Surfaces in Minkowski 3-Space

This module formalizes the natural integro-differential equation and Bonnet-type existence and
uniqueness theorems for Lorentz surfaces of general type, constant non-zero mean curvature
surfaces, and minimal surfaces in three-dimensional Minkowski space $\mathbb{R}^3_1$ parametrized
by canonical isotropic coordinates, proved under standard Lean axioms.

## Main declarations

- Integral reconstruction of second fundamental form coefficients and general-type natural
  equation: `coeffLFromFH`, `coeffMFromFH`, `coeffNFromFH`, `SatisfiesNatEqOn`,
  `coeffLMN_from_FH_of_canonical`, `nat_eq_of_canonical`, `nat_eq_comp_properLorentzMotion`.
- Regularity and Codazzi derivatives of the reconstructed coefficients: `contDiffOn_coeffLFromFH`,
  `contDiffOn_coeffMFromFH`, `contDiffOn_coeffNFromFH`, `coordPartialScalar_one_coeffLFromFH`,
  `coordPartialScalar_zero_coeffNFromFH`, `satisfiesCodazziEqOn_fromFH`.
- Bonnet-type theorem for prescribed `(F, H)`: `nat_eq_fh_forward`, `bonnet_nat_eq_fh`.
- Constant mean curvature natural equation and two-surface theorem: `SatisfiesCMCNatEqOn`,
  `cmc_nat_eq_formulas`, `cmc_nat_eq_forward`, `cmc_two_surfaces_not_equiv`,
  `bonnet_cmc_two_surfaces`.
- Minimal Lorentz surface natural equation and uniqueness up to general Lorentz motions:
  `SatisfiesMinNatEqOn`, `satisfiesMinNatEqOn_iff_satisfiesCMCNatEqOn_zero`,
  `min_nat_eq_forward`, `bonnet_min_unique`.

## Source correspondence

- Kanchev, Kassabov, Milousheva, "Canonical Coordinates and Natural Equation for Lorentz
  Surfaces in $\mathbb{R}^3_1$" (`arXiv:2111.10599`), Section 4 (formulas (4.1), natural equation
  (4.2), Theorem 4.1, CMC identities (4.3)–(4.6), Theorem 4.2, Remark 4.1, minimal natural
  equation (4.8), and Theorem 4.3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Interval Topology

namespace Papers.arxiv_2111_10599

section NaturalEquationDefs

/-- Reconstructed second fundamental form coefficient
`L(u, v) = ε₁ + ∫_{v₀}^v F(u, s) H_u(u, s) ds` from `(F, H)`, base point `p₀`, and `ε₁`. -/
noncomputable def coeffLFromFH (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₁ : ℝ)
    (p : Fin 2 → ℝ) : ℝ :=
  ε₁ + ∫ s in p₀ 1..p 1, F ![p 0, s] * PseudoEuclidean.coordPartialScalar 0 H ![p 0, s]

/-- Definitional unfolding of `coeffLFromFH`. -/
theorem coeffLFromFH_def (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₁ : ℝ)
    (p : Fin 2 → ℝ) :
    coeffLFromFH F H p₀ ε₁ p =
      ε₁ + ∫ s in p₀ 1..p 1, F ![p 0, s] * PseudoEuclidean.coordPartialScalar 0 H ![p 0, s] :=
  rfl

/-- Reconstructed second fundamental form coefficient `M(u, v) = F(u, v) * H(u, v)`. -/
noncomputable def coeffMFromFH (F H : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  F p * H p

/-- Definitional unfolding of `coeffMFromFH`. -/
theorem coeffMFromFH_def (F H : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    coeffMFromFH F H p = F p * H p := rfl

/-- Reconstructed second fundamental form coefficient
`N(u, v) = ε₂ + ∫_{u₀}^u F(s, v) H_v(s, v) ds` from `(F, H)`, base point `p₀`, and `ε₂`. -/
noncomputable def coeffNFromFH (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₂ : ℝ)
    (p : Fin 2 → ℝ) : ℝ :=
  ε₂ + ∫ s in p₀ 0..p 0, F ![s, p 1] * PseudoEuclidean.coordPartialScalar 1 H ![s, p 1]

/-- Definitional unfolding of `coeffNFromFH`. -/
theorem coeffNFromFH_def (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₂ : ℝ)
    (p : Fin 2 → ℝ) :
    coeffNFromFH F H p₀ ε₂ p =
      ε₂ + ∫ s in p₀ 0..p 0, F ![s, p 1] * PseudoEuclidean.coordPartialScalar 1 H ![s, p 1] :=
  rfl

/-- Axis evaluation `coeffLFromFH F H p₀ ε₁ ![u, p₀ 1] = ε₁`. -/
@[simp, grind =]
theorem coeffLFromFH_axis (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₁ u : ℝ) :
    coeffLFromFH F H p₀ ε₁ ![u, p₀ 1] = ε₁ := by
  rw [coeffLFromFH_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, intervalIntegral.integral_same, add_zero]

/-- Base-point evaluation `coeffLFromFH F H p₀ ε₁ p₀ = ε₁`. -/
@[simp, grind =]
theorem coeffLFromFH_base (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₁ : ℝ) :
    coeffLFromFH F H p₀ ε₁ p₀ = ε₁ := by
  simpa [← fin2_eq_mk p₀] using coeffLFromFH_axis F H p₀ ε₁ (p₀ 0)

/-- Axis evaluation `coeffNFromFH F H p₀ ε₂ ![p₀ 0, v] = ε₂`. -/
@[simp, grind =]
theorem coeffNFromFH_axis (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₂ v : ℝ) :
    coeffNFromFH F H p₀ ε₂ ![p₀ 0, v] = ε₂ := by
  rw [coeffNFromFH_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, intervalIntegral.integral_same, add_zero]

/-- Base-point evaluation `coeffNFromFH F H p₀ ε₂ p₀ = ε₂`. -/
@[simp, grind =]
theorem coeffNFromFH_base (F H : (Fin 2 → ℝ) → ℝ) (p₀ : Fin 2 → ℝ) (ε₂ : ℝ) :
    coeffNFromFH F H p₀ ε₂ p₀ = ε₂ := by
  simpa [← fin2_eq_mk p₀] using coeffNFromFH_axis F H p₀ ε₂ (p₀ 1)

/-- Constant-`H` evaluation of `coeffLFromFH` on an open coordinate rectangle around `p₀`. -/
theorem coeffLFromFH_eq_const_of_const {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ c : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hH : ∀ q ∈ D, H q = c) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    coeffLFromFH F H p₀ ε₁ p = ε₁ := by
  rw [coeffLFromFH_def]
  have hint :
      ∫ s in p₀ 1..p 1, F ![p 0, s] * PseudoEuclidean.coordPartialScalar 0 H ![p 0, s] =
        ∫ _ in p₀ 1..p 1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hmem : ![p 0, s] ∈ D := ((hrect.2 p hp).2 s hs).1
    have hnhds : H =ᶠ[𝓝 ![p 0, s] ] fun _ ↦ c := Filter.eventually_of_mem (hDo.mem_nhds hmem) hH
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds,
      PseudoEuclidean.coordPartialScalar_const, mul_zero]
  rw [hint, intervalIntegral.integral_zero, add_zero]

/-- Constant-`H` evaluation of `coeffNFromFH` on an open coordinate rectangle around `p₀`. -/
theorem coeffNFromFH_eq_const_of_const {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₂ c : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hH : ∀ q ∈ D, H q = c) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    coeffNFromFH F H p₀ ε₂ p = ε₂ := by
  rw [coeffNFromFH_def]
  have hint :
      ∫ s in p₀ 0..p 0, F ![s, p 1] * PseudoEuclidean.coordPartialScalar 1 H ![s, p 1] =
        ∫ _ in p₀ 0..p 0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hmem : ![s, p 1] ∈ D := ((hrect.2 p hp).1 s hs).1
    have hnhds : H =ᶠ[𝓝 ![s, p 1] ] fun _ ↦ c := Filter.eventually_of_mem (hDo.mem_nhds hmem) hH
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds,
      PseudoEuclidean.coordPartialScalar_const, mul_zero]
  rw [hint, intervalIntegral.integral_zero, add_zero]

/-- Natural integro-differential equation for Lorentz surfaces of general type in canonical
isotropic coordinates with base point `p₀` and signs `(ε₁, ε₂)`. -/
def SatisfiesNatEqOn (F H : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) (p₀ : Fin 2 → ℝ)
    (ε₁ ε₂ : ℝ) : Prop :=
  ∀ p ∈ D,
    (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
        PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
      F p =
      coeffLFromFH F H p₀ ε₁ p * coeffNFromFH F H p₀ ε₂ p - F p ^ 2 * H p ^ 2

/-- Definitional unfolding of `SatisfiesNatEqOn`. -/
theorem satisfiesNatEqOn_def (F H : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) (p₀ : Fin 2 → ℝ)
    (ε₁ ε₂ : ℝ) :
    SatisfiesNatEqOn F H D p₀ ε₁ ε₂ =
      (∀ p ∈ D,
        (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
            PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p =
          coeffLFromFH F H p₀ ε₁ p * coeffNFromFH F H p₀ ε₂ p - F p ^ 2 * H p ^ 2) :=
  rfl

/-- Equivalence unfolding `SatisfiesNatEqOn`. -/
@[simp, grind =]
theorem satisfiesNatEqOn_iff {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ}
    {ε₁ ε₂ : ℝ} :
    SatisfiesNatEqOn F H D p₀ ε₁ ε₂ ↔
      ∀ p ∈ D,
        (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
            PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p =
          coeffLFromFH F H p₀ ε₁ p * coeffNFromFH F H p₀ ε₂ p - F p ^ 2 * H p ^ 2 :=
  Iff.rfl

/-- Antitonicity of `SatisfiesNatEqOn` under subset inclusion. -/
theorem SatisfiesNatEqOn.mono {F H : (Fin 2 → ℝ) → ℝ} {D D' : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (h : SatisfiesNatEqOn F H D p₀ ε₁ ε₂) (hsub : D' ⊆ D) :
    SatisfiesNatEqOn F H D' p₀ ε₁ ε₂ :=
  fun p hp ↦ h p (hsub hp)

/-- `SatisfiesNatEqOn` is equivalent to `SatisfiesGaussEqOn` for the reconstructed coefficients
`(coeffLFromFH, coeffMFromFH, coeffNFromFH)`. -/
theorem satisfiesNatEqOn_iff_satisfiesGaussEqOn {F H : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} :
    SatisfiesNatEqOn F H D p₀ ε₁ ε₂ ↔
      SatisfiesGaussEqOn F (coeffLFromFH F H p₀ ε₁) (coeffMFromFH F H)
        (coeffNFromFH F H p₀ ε₂) D := by
  simp only [satisfiesNatEqOn_iff, satisfiesGaussEqOn_iff, coeffMFromFH_def, mul_pow]

/-- Equivalence simplifying `SatisfiesNatEqOn` when `H = H₀` is constant on an open coordinate
rectangle around `p₀`. -/
theorem satisfiesNatEqOn_const_iff {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ H₀ : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hH : ∀ q ∈ D, H q = H₀) :
    SatisfiesNatEqOn F H D p₀ ε₁ ε₂ ↔
      ∀ p ∈ D,
        (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
            PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p =
          ε₁ * ε₂ - F p ^ 2 * H₀ ^ 2 := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp0 := h p hp
    rwa [coeffLFromFH_eq_const_of_const hDo hrect hH hp,
      coeffNFromFH_eq_const_of_const hDo hrect hH hp, hH p hp] at hp0
  · rw [coeffLFromFH_eq_const_of_const hDo hrect hH hp,
      coeffNFromFH_eq_const_of_const hDo hrect hH hp, hH p hp]
    exact h p hp

end NaturalEquationDefs

section ForwardAndSmoothness

private lemma differentiableAt_update_fin2 (p : Fin 2 → ℝ) (i : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p i t) (p i) := by
  rw [differentiableAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma differentiableAt_slice_fin2 {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (i : Fin 2) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i) := by
  have hfp : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hDo.mem_nhds hp)).differentiableAt one_ne_zero
  have hfp' : DifferentiableAt ℝ f (Function.update p i (p i)) := by
    rwa [Function.update_eq_self]
  exact hfp'.comp (p i) (differentiableAt_update_fin2 p i)

private lemma coeff_from_integral_slice {f G : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ p : Fin 2 → ℝ} (j : Fin 2) (ε : ℝ) (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hGc : ContinuousOn G D)
    (hmem : ∀ s ∈ Set.uIcc (p₀ j) (p j), Function.update p j s ∈ D)
    (hderiv_eq : ∀ q ∈ D, PseudoEuclidean.coordPartialScalar j f q = G q)
    (hax : f (Function.update p j (p₀ j)) = ε) :
    f p = ε + ∫ s in p₀ j..p j, G (Function.update p j s) := by
  have hcont : ContinuousOn (fun s ↦ G (Function.update p j s)) (Set.uIcc (p₀ j) (p j)) :=
    hGc.comp (continuous_pi fun i ↦ by
      by_cases hij : i = j
      · subst hij
        have hfun : (fun s : ℝ ↦ Function.update p i s i) = id := funext fun s ↦ by simp
        rw [hfun]; exact continuous_id
      · simpa [Function.update_of_ne hij] using continuous_const).continuousOn hmem
  have hderiv : ∀ s ∈ Set.uIcc (p₀ j) (p j),
      HasDerivAt (fun t ↦ f (Function.update p j t)) (G (Function.update p j s)) s := by
    intro s hs
    have hms := hmem s hs
    have hd := (differentiableAt_slice_fin2 hDo hf j hms).hasDerivAt
    have hd' : HasDerivAt (fun t ↦ f (Function.update p j t))
        (PseudoEuclidean.coordPartialScalar j f (Function.update p j s)) s := by
      simpa [PseudoEuclidean.coordPartialScalar_def] using hd
    rwa [hderiv_eq _ hms] at hd'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [Function.update_eq_self, hax] at hint
  linarith

/-- On a `C³` canonical coordinate rectangle `D`, the second fundamental form coefficients `L`,
`M`, `N` are recovered from `F = coeffF x`, `H = meanCurv x`, and `(ε₁, ε₂)` via formulas
`coeffLFromFH`, `coeffMFromFH`, and `coeffNFromFH`. -/
theorem coeffLMN_from_FH_of_canonical {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hrect : IsCoordRectAround p₀ D) :
    ∀ p ∈ D,
      coeffL x p = coeffLFromFH (coeffF x) (meanCurv x) p₀ ε₁ p ∧
      coeffM x p = coeffMFromFH (coeffF x) (meanCurv x) p ∧
      coeffN x p = coeffNFromFH (coeffF x) (meanCurv x) p₀ ε₂ p := by
  have h12 : (1 : WithTop ℕ∞) + 2 ≤ n := by simpa [show (1 : WithTop ℕ∞) + 2 = 3 from rfl] using hn
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have hn2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have hcod := satisfiesCodazziEqOn_of_isotropic hx.1 hn
  have hL1 : ContDiffOn ℝ 1 (coeffL x) D := contDiffOn_coeffL hx.1 h12
  have hN1 : ContDiffOn ℝ 1 (coeffN x) D := contDiffOn_coeffN hx.1 h12
  have hF1 : ContDiffOn ℝ 1 (coeffF x) D := (contDiffOn_coeffF hx.1 h21).of_le one_le_two
  have hH1 : ContDiffOn ℝ 1 (meanCurv x) D := contDiffOn_meanCurv hx.1 h12
  have hH0 :=
    (contDiffOn_coordPartialScalar hx.1.1 hH1 (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1) 0).continuousOn
  have hH1c :=
    (contDiffOn_coordPartialScalar hx.1.1 hH1 (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1) 1).continuousOn
  have hMF_eq : ∀ q ∈ D, coeffM x q / coeffF x q = meanCurv x q := fun q hq ↦
    (meanCurv_isotropic hx.1.2.2 hq ((hx.1.contDiffAt hq).of_le hn2)).symm
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · have hax : coeffL x (Function.update p 1 (p₀ 1)) = ε₁ := by
      simpa [update_fin2_one] using
        hx.2.2.2.2.2.1 (p 0) ((hrect.2 p hp).1 (p 0) Set.right_mem_uIcc).2
    have heq := coeff_from_integral_slice 1 ε₁ hx.1.1 hL1 (hF1.continuousOn.mul hH0)
      (fun s hs ↦ by simpa [update_fin2_one] using ((hrect.2 p hp).2 s hs).1)
      (fun q hq ↦ by
        rw [(hcod q hq).1, PseudoEuclidean.coordPartialScalar_congr_of_nhds
          (Filter.eventually_of_mem (hx.1.1.mem_nhds hq) hMF_eq)]; rfl)
      hax
    simpa [coeffLFromFH_def, update_fin2_one] using heq
  · rw [coeffMFromFH_def, meanCurv_isotropic hx.1.2.2 hp ((hx.1.contDiffAt hp).of_le hn2),
      mul_div_cancel₀ _ (hx.1.2.2 p hp).2.2.ne']
  · have hax : coeffN x (Function.update p 0 (p₀ 0)) = ε₂ := by
      simpa [update_fin2_zero] using
        hx.2.2.2.2.2.2 (p 1) ((hrect.2 p hp).2 (p 1) Set.right_mem_uIcc).2
    have heq := coeff_from_integral_slice 0 ε₂ hx.1.1 hN1 (hF1.continuousOn.mul hH1c)
      (fun s hs ↦ by simpa [update_fin2_zero] using ((hrect.2 p hp).1 s hs).1)
      (fun q hq ↦ by
        rw [(hcod q hq).2, PseudoEuclidean.coordPartialScalar_congr_of_nhds
          (Filter.eventually_of_mem (hx.1.1.mem_nhds hq) hMF_eq)]; rfl)
      hax
    simpa [coeffNFromFH_def, update_fin2_zero] using heq

/-- Every `C³` canonical isotropic surface on a coordinate rectangle around `p₀` solves the
natural equation. -/
theorem nat_eq_of_canonical {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hrect : IsCoordRectAround p₀ D) :
    SatisfiesNatEqOn (coeffF x) (meanCurv x) D p₀ ε₁ ε₂ := by
  rw [satisfiesNatEqOn_iff_satisfiesGaussEqOn, satisfiesGaussEqOn_iff]
  have hgauss := satisfiesGaussEqOn_of_isotropic hx.1 hn
  have hLMN := coeffLMN_from_FH_of_canonical hn hx hrect
  intro p hp
  obtain ⟨hL, hM, hN⟩ := hLMN p hp
  rw [← hL, ← hM, ← hN]
  exact hgauss p hp

/-- Proper Lorentz motions preserve solutions of the natural equation. -/
theorem nat_eq_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (hnat : SatisfiesNatEqOn (coeffF x) (meanCurv x) D p₀ ε₁ ε₂) :
    SatisfiesNatEqOn (coeffF (Φ ∘ x)) (meanCurv (Φ ∘ x)) D p₀ ε₁ ε₂ := by
  have hF : coeffF (Φ ∘ x) = coeffF x := funext (coeffF_comp_properLorentzMotion hΦ x)
  have hH : meanCurv (Φ ∘ x) = meanCurv x := funext (meanCurv_comp_properLorentzMotion hΦ x)
  rwa [hF, hH]

private lemma mul_add_mem_uIcc {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (b - a) * t + a ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rcases le_total a b with hab | hba
  · left; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · right; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma contDiffOn_integral_fin2 {k : ℕ∞} {G : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (p₀ : Fin 2 → ℝ) (c : ℝ) (j : Fin 2) (hDo : IsOpen D)
    (hG : ContDiffOn ℝ (↑(k + 1)) G D)
    (hmem : ∀ p ∈ D, ∀ s ∈ Set.uIcc (p₀ j) (p j), Function.update p j s ∈ D) :
    ContDiffOn ℝ (↑(k + 1)) (fun p ↦ c + ∫ s in p₀ j..p j, G (Function.update p j s)) D := by
  let φ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun q ↦ Function.update q.1 j ((q.1 j - p₀ j) * q.2 + p₀ j)
  have hφ_cd : ContDiff ℝ ⊤ φ := by
    rw [contDiff_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      have hi : ContDiff ℝ ⊤ (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 i) :=
        (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
      simpa [φ] using ((hi.sub contDiff_const).mul contDiff_snd).add contDiff_const
    · have hi : (fun q : (Fin 2 → ℝ) × ℝ ↦ φ q i) = fun q ↦ q.1 i :=
        funext fun q ↦ Function.update_of_ne hij _ q.1
      rw [hi]
      exact (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hmaps : Set.MapsTo φ (D ×ˢ Set.uIcc (0 : ℝ) 1) D := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact hmem p hp _ (mul_add_mem_uIcc ht)
  let f : (Fin 2 → ℝ) → ℝ → ℝ := fun p t ↦ G (Function.update p j ((p j - p₀ j) * t + p₀ j))
  have hf_cd : ContDiffOn ℝ (k + 1 : ℕ∞) f.uncurry (D ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hG.comp (hφ_cd.of_le le_top).contDiffOn hmaps
  have hint_cd : ContDiffOn ℝ (↑(k + 1)) (fun p ↦ ∫ t in (0 : ℝ)..1, f p t) D :=
    hf_cd.parametric_intervalIntegral hDo
  have hdiff_cd : ContDiffOn ℝ (↑(k + 1)) (fun p : Fin 2 → ℝ ↦ p j - p₀ j) D :=
    ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.sub contDiff_const).contDiffOn
  refine ((contDiffOn_const (c := c)).add (hdiff_cd.mul hint_cd)).congr fun p _ ↦ ?_
  have hsmul := intervalIntegral.smul_integral_comp_mul_add
    (fun s ↦ G (Function.update p j s)) (p j - p₀ j) (p₀ j) (a := (0 : ℝ)) (b := 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsmul
  rw [← hsmul]

/-- Regularity of `coeffLFromFH`: on an open coordinate rectangle around `p₀`, if `F` is `C^{k+1}`
and `H` is `C^{k+2}`, then `coeffLFromFH F H p₀ ε₁` is `C^{k+1}`. -/
theorem contDiffOn_coeffLFromFH {k : ℕ∞} {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hF : ContDiffOn ℝ (↑(k + 1)) F D) (hH : ContDiffOn ℝ (↑(k + 2)) H D) :
    ContDiffOn ℝ (↑(k + 1)) (coeffLFromFH F H p₀ ε₁) D := by
  have hk2 : (↑(k + 1) : WithTop ℕ∞) + 1 = ↑(k + 2) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, add_assoc]; rfl
  have hG : ContDiffOn ℝ (↑(k + 1)) (fun q ↦ F q * PseudoEuclidean.coordPartialScalar 0 H q) D :=
    hF.mul (contDiffOn_coordPartialScalar hDo hH (le_of_eq hk2) 0)
  refine (contDiffOn_integral_fin2 p₀ ε₁ 1 hDo hG fun p hp s hs ↦ ?_).congr fun p _ ↦ ?_
  · simpa [update_fin2_one] using ((hrect.2 p hp).2 s hs).1
  · simp only [coeffLFromFH_def, update_fin2_one]

/-- Regularity of `coeffMFromFH`: if `F` and `H` are `C^m` on `D`, then `coeffMFromFH F H` is
`C^m` on `D`. -/
theorem contDiffOn_coeffMFromFH {m : WithTop ℕ∞} {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hF : ContDiffOn ℝ m F D) (hH : ContDiffOn ℝ m H D) :
    ContDiffOn ℝ m (coeffMFromFH F H) D :=
  hF.mul hH

/-- Regularity of `coeffNFromFH`: on an open coordinate rectangle around `p₀`, if `F` is `C^{k+1}`
and `H` is `C^{k+2}`, then `coeffNFromFH F H p₀ ε₂` is `C^{k+1}`. -/
theorem contDiffOn_coeffNFromFH {k : ℕ∞} {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₂ : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hF : ContDiffOn ℝ (↑(k + 1)) F D) (hH : ContDiffOn ℝ (↑(k + 2)) H D) :
    ContDiffOn ℝ (↑(k + 1)) (coeffNFromFH F H p₀ ε₂) D := by
  have hk2 : (↑(k + 1) : WithTop ℕ∞) + 1 = ↑(k + 2) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, add_assoc]; rfl
  have hG : ContDiffOn ℝ (↑(k + 1)) (fun q ↦ F q * PseudoEuclidean.coordPartialScalar 1 H q) D :=
    hF.mul (contDiffOn_coordPartialScalar hDo hH (le_of_eq hk2) 1)
  refine (contDiffOn_integral_fin2 p₀ ε₂ 0 hDo hG fun p hp s hs ↦ ?_).congr fun p _ ↦ ?_
  · simpa [update_fin2_zero] using ((hrect.2 p hp).1 s hs).1
  · simp only [coeffNFromFH_def, update_fin2_zero]

private lemma coordPartialScalar_integral_fin2 {G : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (c : ℝ) (j : Fin 2) (hDo : IsOpen D) (hGc : ContinuousOn G D)
    {p : Fin 2 → ℝ} (hp : p ∈ D) (hmem : ∀ s ∈ Set.uIcc (p₀ j) (p j), Function.update p j s ∈ D) :
    PseudoEuclidean.coordPartialScalar j
        (fun q ↦ c + ∫ s in p₀ j..q j, G (Function.update q j s)) p = G p := by
  let φ : ℝ → Fin 2 → ℝ := fun s ↦ Function.update p j s
  have hφc : Continuous φ := continuous_pi fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hfun : (fun s : ℝ ↦ φ s i) = id := funext fun s ↦ by simp [φ]
      rw [hfun]; exact continuous_id
    · simpa [φ, Function.update_of_ne hij] using continuous_const
  have hint : IntervalIntegrable (fun s ↦ G (φ s)) MeasureTheory.volume (p₀ j) (p j) :=
    (hGc.comp hφc.continuousOn hmem).intervalIntegrable
  have hUo : IsOpen (φ ⁻¹' D) := hDo.preimage hφc
  have hpjU : p j ∈ φ ⁻¹' D := by simpa [φ] using hp
  have hUc : ContinuousOn (fun s ↦ G (φ s)) (φ ⁻¹' D) := hGc.comp hφc.continuousOn fun _ h ↦ h
  have hd := (intervalIntegral.integral_hasDerivAt_right hint
    (hUc.stronglyMeasurableAtFilter hUo (p j) hpjU)
    (hUc.continuousAt (hUo.mem_nhds hpjU))).const_add c
  have hslice : (fun t ↦ c + ∫ s in p₀ j..Function.update p j t j,
      G (Function.update (Function.update p j t) j s)) =
      fun t ↦ c + ∫ s in p₀ j..t, G (φ s) := by
    funext t; simp [φ]
  rw [← hslice] at hd
  have hd' : HasDerivAt (fun t ↦ c + ∫ s in p₀ j..Function.update p j t j,
      G (Function.update (Function.update p j t) j s)) (G p) (p j) := by
    simpa [φ] using hd
  exact hd'.coordPartialScalar_eq

/-- Partial `v`-derivative of `coeffLFromFH`: `∂_v (coeffLFromFH F H p₀ ε₁) p = F p * H_u p`. -/
theorem coordPartialScalar_one_coeffLFromFH {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (ε₁ : ℝ) (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hFc : ContinuousOn F D) (hH : ContDiffOn ℝ 1 H D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.coordPartialScalar 1 (coeffLFromFH F H p₀ ε₁) p =
      F p * PseudoEuclidean.coordPartialScalar 0 H p := by
  have hGc := hFc.mul
    (contDiffOn_coordPartialScalar hDo hH (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1) 0).continuousOn
  have heq : coeffLFromFH F H p₀ ε₁ =
      fun q ↦ ε₁ + ∫ s in p₀ 1..q 1,
        (fun r ↦ F r * PseudoEuclidean.coordPartialScalar 0 H r) (Function.update q 1 s) := by
    funext q; simp only [coeffLFromFH_def, update_fin2_one]
  rw [heq]
  exact coordPartialScalar_integral_fin2 ε₁ 1 hDo hGc hp fun s hs ↦ by
    simpa [update_fin2_one] using ((hrect.2 p hp).2 s hs).1

/-- Partial `u`-derivative of `coeffNFromFH`: `∂_u (coeffNFromFH F H p₀ ε₂) p = F p * H_v p`. -/
theorem coordPartialScalar_zero_coeffNFromFH {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (ε₂ : ℝ) (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hFc : ContinuousOn F D) (hH : ContDiffOn ℝ 1 H D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.coordPartialScalar 0 (coeffNFromFH F H p₀ ε₂) p =
      F p * PseudoEuclidean.coordPartialScalar 1 H p := by
  have hGc := hFc.mul
    (contDiffOn_coordPartialScalar hDo hH (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1) 1).continuousOn
  have heq : coeffNFromFH F H p₀ ε₂ =
      fun q ↦ ε₂ + ∫ s in p₀ 0..q 0,
        (fun r ↦ F r * PseudoEuclidean.coordPartialScalar 1 H r) (Function.update q 0 s) := by
    funext q; simp only [coeffNFromFH_def, update_fin2_zero]
  rw [heq]
  exact coordPartialScalar_integral_fin2 ε₂ 0 hDo hGc hp fun s hs ↦ by
    simpa [update_fin2_zero] using ((hrect.2 p hp).1 s hs).1

/-- The reconstructed coefficients `(F, coeffLFromFH, coeffMFromFH, coeffNFromFH)` automatically
satisfy the Codazzi equations on any open coordinate rectangle around `p₀` where `F ≠ 0`. -/
theorem satisfiesCodazziEqOn_fromFH {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (ε₁ ε₂ : ℝ) (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hFne : ∀ p ∈ D, F p ≠ 0) (hFc : ContinuousOn F D) (hH : ContDiffOn ℝ 1 H D) :
    SatisfiesCodazziEqOn F (coeffLFromFH F H p₀ ε₁) (coeffMFromFH F H)
      (coeffNFromFH F H p₀ ε₂) D := by
  intro p hp
  have hnhds : (fun q ↦ coeffMFromFH F H q / F q) =ᶠ[𝓝 p] H :=
    Filter.eventually_of_mem (hDo.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [coeffMFromFH_def, mul_div_cancel_left₀ _ (hFne q hq)]
  refine ⟨?_, ?_⟩
  · rw [coordPartialScalar_one_coeffLFromFH ε₁ hDo hrect hFc hH hp,
      PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]
  · rw [coordPartialScalar_zero_coeffNFromFH ε₂ hDo hrect hFc hH hp,
      PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]

end ForwardAndSmoothness

section Theorem41

private lemma coeffLFromFH_congr {F₁ F₂ H₁ H₂ : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hF : ∀ q ∈ D, F₁ q = F₂ q) (hH : ∀ q ∈ D, H₁ q = H₂ q) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    coeffLFromFH F₁ H₁ p₀ ε₁ p = coeffLFromFH F₂ H₂ p₀ ε₁ p := by
  rw [coeffLFromFH_def, coeffLFromFH_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hmem : ![p 0, s] ∈ D := ((hrect.2 p hp).2 s hs).1
  have hnhds : H₁ =ᶠ[𝓝 ![p 0, s] ] H₂ := Filter.eventually_of_mem (hDo.mem_nhds hmem) hH
  rw [hF _ hmem, PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]

private lemma coeffNFromFH_congr {F₁ F₂ H₁ H₂ : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₂ : ℝ} (hDo : IsOpen D) (hrect : IsCoordRectAround p₀ D)
    (hF : ∀ q ∈ D, F₁ q = F₂ q) (hH : ∀ q ∈ D, H₁ q = H₂ q) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    coeffNFromFH F₁ H₁ p₀ ε₂ p = coeffNFromFH F₂ H₂ p₀ ε₂ p := by
  rw [coeffNFromFH_def, coeffNFromFH_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hmem : ![s, p 1] ∈ D := ((hrect.2 p hp).1 s hs).1
  have hnhds : H₁ =ᶠ[𝓝 ![s, p 1] ] H₂ := Filter.eventually_of_mem (hDo.mem_nhds hmem) hH
  rw [hF _ hmem, PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]

private lemma exists_ball_same_sign_of_continuousOn {g : (Fin 2 → ℝ) → ℝ}
    {B : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε : ℝ} (hBo : IsOpen B) (hp₀ : p₀ ∈ B)
    (hc : ContinuousOn g B) (hg₀ : g p₀ = ε) (hε : ε ^ 2 = 1) :
    ∃ r > 0, Metric.ball p₀ r ⊆ B ∧ ∀ p ∈ Metric.ball p₀ r, g p ≠ 0 ∧ (0 < g p ↔ ε = 1) := by
  have hca : ContinuousAt g p₀ := hc.continuousAt (hBo.mem_nhds hp₀)
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · have hev : ∀ᶠ p in 𝓝 p₀, p ∈ B ∧ 0 < g p :=
      Filter.inter_mem (hBo.mem_nhds hp₀)
        (hca.eventually (isOpen_Ioi.mem_nhds (by linarith : (0 : ℝ) < g p₀)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨r, hr, fun p hp ↦ (hball hp).1, fun p hp ↦
      ⟨(hball hp).2.ne', by simp [(hball hp).2]⟩⟩
  · have hev : ∀ᶠ p in 𝓝 p₀, p ∈ B ∧ g p < 0 :=
      Filter.inter_mem (hBo.mem_nhds hp₀)
        (hca.eventually (isOpen_Iio.mem_nhds (by linarith : g p₀ < (0 : ℝ))))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨r, hr, fun p hp ↦ (hball hp).1, fun p hp ↦ ⟨(hball hp).2.ne, ?_⟩⟩
    exact ⟨fun h ↦ absurd h (not_lt_of_gt (hball hp).2), fun h ↦ by norm_num at h⟩

private lemma bonnet_nat_eq_fh_aux {k : ℕ∞} {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (hDo : IsOpen D) (hp₀ : p₀ ∈ D)
    (hFpos : ∀ p ∈ D, 0 < F p) (hF : ContDiffOn ℝ (↑(k + 2)) F D)
    (hH : ContDiffOn ℝ (↑(k + 2)) H D) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hNat : SatisfiesNatEqOn F H D p₀ ε₁ ε₂) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧ ∃ x : (Fin 2 → ℝ) → Fin 3 → ℝ,
      IsCanonicalCoordsOn (↑(k + 2)) x (Metric.ball p₀ r) p₀ ε₁ ε₂ ∧
      ∀ p ∈ Metric.ball p₀ r,
        coeffF x p = F p ∧ coeffL x p = coeffLFromFH F H p₀ ε₁ p ∧
        coeffM x p = coeffMFromFH F H p ∧ coeffN x p = coeffNFromFH F H p₀ ε₂ p ∧
        meanCurv x p = H p ∧ (0 < coeffL x p ↔ ε₁ = 1) ∧ (0 < coeffN x p ↔ ε₂ = 1) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hDo p₀ hp₀
  let B₀ : Set (Fin 2 → ℝ) := Metric.ball p₀ r₀
  have hrect₀ : IsCoordRectAround p₀ B₀ := isCoordRectAround_ball hr₀
  have hFB₀ : ContDiffOn ℝ (↑(k + 2)) F B₀ := hF.mono hball₀
  have hHB₀ : ContDiffOn ℝ (↑(k + 2)) H B₀ := hH.mono hball₀
  have hk12 : (↑(k + 1) : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (add_le_add_right (by decide) k)
  have h1_le_k2 : (1 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_trans (by decide : (1 : ℕ∞) ≤ 2) le_add_self)
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  let L := coeffLFromFH F H p₀ ε₁
  let M := coeffMFromFH F H
  let N := coeffNFromFH F H p₀ ε₂
  have hL : ContDiffOn ℝ (↑(k + 1)) L B₀ :=
    contDiffOn_coeffLFromFH Metric.isOpen_ball hrect₀ (hFB₀.of_le hk12) hHB₀
  have hM : ContDiffOn ℝ (↑(k + 1)) M B₀ :=
    contDiffOn_coeffMFromFH (hFB₀.of_le hk12) (hHB₀.of_le hk12)
  have hN : ContDiffOn ℝ (↑(k + 1)) N B₀ :=
    contDiffOn_coeffNFromFH Metric.isOpen_ball hrect₀ (hFB₀.of_le hk12) hHB₀
  have hGauss : SatisfiesGaussEqOn F L M N B₀ :=
    satisfiesNatEqOn_iff_satisfiesGaussEqOn.mp (hNat.mono hball₀)
  have hCod : SatisfiesCodazziEqOn F L M N B₀ :=
    satisfiesCodazziEqOn_fromFH ε₁ ε₂ Metric.isOpen_ball hrect₀
      (fun p hp ↦ (hFpos p (hball₀ hp)).ne') hFB₀.continuousOn (hHB₀.of_le h1_le_k2)
  obtain ⟨r₁, hr₁, hball₁, x, hxIso₁, hxCoeffs₁, _⟩ :=
    bonnet_existence_flmn Metric.isOpen_ball (Metric.mem_ball_self hr₀)
      (fun p hp ↦ hFpos p (hball₀ hp)) hFB₀ hL hM hN hGauss hCod
  obtain ⟨rL, hrL, hballL, hLsign⟩ := exists_ball_same_sign_of_continuousOn Metric.isOpen_ball
    (Metric.mem_ball_self hr₀) hL.continuousOn (coeffLFromFH_base F H p₀ ε₁) hε₁
  obtain ⟨rN, hrN, hballN, hNsign⟩ := exists_ball_same_sign_of_continuousOn Metric.isOpen_ball
    (Metric.mem_ball_self hr₀) hN.continuousOn (coeffNFromFH_base F H p₀ ε₂) hε₂
  let r : ℝ := min r₁ (min rL rN)
  have hr : 0 < r := lt_min hr₁ (lt_min hrL hrN)
  let B : Set (Fin 2 → ℝ) := Metric.ball p₀ r
  have hB_r₁ : B ⊆ Metric.ball p₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB_rL : B ⊆ Metric.ball p₀ rL :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hB_rN : B ⊆ Metric.ball p₀ rN :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hB_D : B ⊆ D := hB_r₁.trans (hball₁.trans hball₀)
  have hxIso : IsIsotropicSurfaceOn (↑(k + 2)) x B :=
    hxIso₁.mono Metric.isOpen_ball hB_r₁
  have hLNne : ∀ p ∈ B, coeffL x p ≠ 0 ∧ coeffN x p ≠ 0 := fun p hp ↦ by
    obtain ⟨_, hLx, _, hNx⟩ := hxCoeffs₁ p (hB_r₁ hp)
    exact ⟨hLx.symm ▸ (hLsign p (hB_rL hp)).1, hNx.symm ▸ (hNsign p (hB_rN hp)).1⟩
  have hgen : IsGeneralTypeOn x B :=
    (isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hxIso h2_le_k2).mpr hLNne
  have hcan : IsCanonicalCoordsOn (↑(k + 2)) x B p₀ ε₁ ε₂ := by
    refine ⟨hxIso, hgen, Metric.mem_ball_self hr, hε₁, hε₂, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rw [(hxCoeffs₁ ![u, p₀ 1] (hB_r₁ hu)).2.1]
      exact coeffLFromFH_axis F H p₀ ε₁ u
    · rw [(hxCoeffs₁ ![p₀ 0, v] (hB_r₁ hv)).2.2.2]
      exact coeffNFromFH_axis F H p₀ ε₂ v
  refine ⟨r, hr, hB_D, x, hcan, fun p hp ↦ ?_⟩
  obtain ⟨hFx, hLx, hMx, hNx⟩ := hxCoeffs₁ p (hB_r₁ hp)
  have hHx : meanCurv x p = H p := by
    rw [meanCurv_isotropic hxIso.2.2 hp ((hxIso.contDiffAt hp).of_le h2_le_k2),
      hMx, hFx]
    dsimp only [M]
    rw [coeffMFromFH_def, mul_div_cancel_left₀ _ (hFpos p (hB_D hp)).ne']
  exact ⟨hFx, hLx, hMx, hNx, hHx, hLx.symm ▸ (hLsign p (hB_rL hp)).2,
    hNx.symm ▸ (hNsign p (hB_rN hp)).2⟩

/-- **Forward and proper-motion invariance of the natural equation**: for any `C³` canonical
isotropic surface on a coordinate rectangle around `p₀`, `(F, H)` satisfies `SatisfiesNatEqOn`, and
any proper Lorentz motion `Φ` yields a canonical surface with the same `(F, H)` solving the same
natural equation. -/
theorem nat_eq_fh_forward {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hrect : IsCoordRectAround p₀ D) (hΦ : IsProperLorentzMotion Φ) :
    SatisfiesNatEqOn (coeffF x) (meanCurv x) D p₀ ε₁ ε₂ ∧
      IsCanonicalCoordsOn n (Φ ∘ x) D p₀ ε₁ ε₂ ∧
      SatisfiesNatEqOn (coeffF (Φ ∘ x)) (meanCurv (Φ ∘ x)) D p₀ ε₁ ε₂ ∧
      ∀ p ∈ D, coeffF (Φ ∘ x) p = coeffF x p ∧ meanCurv (Φ ∘ x) p = meanCurv x p :=
  ⟨nat_eq_of_canonical hn hx hrect,
    isCanonicalCoordsOn_comp_properLorentzMotion hΦ hx,
    nat_eq_comp_properLorentzMotion hΦ (nat_eq_of_canonical hn hx hrect),
    fun p _ ↦ ⟨coeffF_comp_properLorentzMotion hΦ x p, meanCurv_comp_properLorentzMotion hΦ x p⟩⟩

/-- **Bonnet-type theorem for the natural equation**: given `F > 0` and `H` of class `C^{k+2}` on
an open neighborhood `D` of `p₀` satisfying the natural equation for signs `(ε₁, ε₂)` with
`ε₁² = ε₂² = 1`, there exists an open ball `Metric.ball p₀ r ⊆ D` and a `C^{k+2}` canonical
isotropic surface `x` realizing `F`, `H`, and the signs of `(ε₁, ε₂)` for `(L, N)`, unique among
all `C³` canonical isotropic surfaces with the same `F`, `H`, and signs at `p₀` up to a proper
Lorentz motion of `ℝ³₁`. -/
theorem bonnet_nat_eq_fh {k : ℕ∞} {F H : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (hDo : IsOpen D) (hp₀ : p₀ ∈ D)
    (hFpos : ∀ p ∈ D, 0 < F p) (hF : ContDiffOn ℝ (↑(k + 2)) F D)
    (hH : ContDiffOn ℝ (↑(k + 2)) H D) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hNat : SatisfiesNatEqOn F H D p₀ ε₁ ε₂) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧ ∃ x : (Fin 2 → ℝ) → Fin 3 → ℝ,
      IsCanonicalCoordsOn (↑(k + 2)) x (Metric.ball p₀ r) p₀ ε₁ ε₂ ∧
      (∀ p ∈ Metric.ball p₀ r, coeffF x p = F p ∧ meanCurv x p = H p ∧
        (0 < coeffL x p ↔ ε₁ = 1) ∧ (0 < coeffN x p ↔ ε₂ = 1)) ∧
      ∀ (m : WithTop ℕ∞), (3 : WithTop ℕ∞) ≤ m →
        ∀ (y : (Fin 2 → ℝ) → Fin 3 → ℝ) (εy₁ εy₂ : ℝ),
          IsCanonicalCoordsOn m y (Metric.ball p₀ r) p₀ εy₁ εy₂ →
          (∀ p ∈ Metric.ball p₀ r, coeffF y p = F p ∧ meanCurv y p = H p) →
          ((0 < coeffL y p₀ ↔ ε₁ = 1) ∧ (0 < coeffN y p₀ ↔ ε₂ = 1)) →
          ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
            IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x p) := by
  obtain ⟨r, hr, hB_D, x, hcan, hprops⟩ :=
    bonnet_nat_eq_fh_aux hDo hp₀ hFpos hF hH hε₁ hε₂ hNat
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  refine ⟨r, hr, hB_D, x, hcan, fun p hp ↦ ?_, fun m hm y εy₁ εy₂ hy hyFH hysigns ↦ ?_⟩
  · obtain ⟨hFx, _, _, _, hHx, hsL, hsN⟩ := hprops p hp
    exact ⟨hFx, hHx, hsL, hsN⟩
  · have hp₀B : p₀ ∈ Metric.ball p₀ r := Metric.mem_ball_self hr
    have hrect : IsCoordRectAround p₀ (Metric.ball p₀ r) := isCoordRectAround_ball hr
    have hp₀_mk : ![p₀ 0, p₀ 1] = p₀ := (fin2_eq_mk p₀).symm
    have hLy0 : coeffL y p₀ = εy₁ := by
      simpa [hp₀_mk] using hy.2.2.2.2.2.1 (p₀ 0) (by simpa [hp₀_mk] using hp₀B)
    have hNy0 : coeffN y p₀ = εy₂ := by
      simpa [hp₀_mk] using hy.2.2.2.2.2.2 (p₀ 1) (by simpa [hp₀_mk] using hp₀B)
    have he₁ : εy₁ = ε₁ := by
      rcases sq_eq_one_iff.mp hε₁ with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hy.2.2.2.1 with rfl | rfl
      · rfl
      · exfalso; have h := hysigns.1.mpr rfl; rw [hLy0] at h; norm_num at h
      · exfalso; have h := hysigns.1.mp (by rw [hLy0]; norm_num); norm_num at h
      · rfl
    have he₂ : εy₂ = ε₂ := by
      rcases sq_eq_one_iff.mp hε₂ with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hy.2.2.2.2.1 with rfl | rfl
      · rfl
      · exfalso; have h := hysigns.2.mpr rfl; rw [hNy0] at h; norm_num at h
      · exfalso; have h := hysigns.2.mp (by rw [hNy0]; norm_num); norm_num at h
      · rfl
    have hyLMN := coeffLMN_from_FH_of_canonical hm hy hrect
    have hFy_eq : ∀ q ∈ Metric.ball p₀ r, coeffF y q = F q := fun q hq ↦ (hyFH q hq).1
    have hHy_eq : ∀ q ∈ Metric.ball p₀ r, meanCurv y q = H q := fun q hq ↦ (hyFH q hq).2
    obtain ⟨Φ, hΦ, heq⟩ := bonnet_unique_of_isIsotropicSurface3 Metric.isOpen_ball
      (convex_ball p₀ r).isPreconnected hp₀B hy.1 hm hcan.1 h2_le_k2
      (fun p hp ↦ (hprops p hp).1.trans (hFy_eq p hp).symm)
      (fun p hp ↦ by
        rw [(hprops p hp).2.1, ← he₁, (hyLMN p hp).1]
        exact coeffLFromFH_congr Metric.isOpen_ball hrect
          (fun q hq ↦ (hFy_eq q hq).symm) (fun q hq ↦ (hHy_eq q hq).symm) hp)
      (fun p hp ↦ by
        rw [(hprops p hp).2.2.1, coeffMFromFH_def, ← hFy_eq p hp, ← hHy_eq p hp,
          ← coeffMFromFH_def, ← (hyLMN p hp).2.1])
      (fun p hp ↦ by
        rw [(hprops p hp).2.2.2.1, ← he₂, (hyLMN p hp).2.2]
        exact coeffNFromFH_congr Metric.isOpen_ball hrect
          (fun q hq ↦ (hFy_eq q hq).symm) (fun q hq ↦ (hHy_eq q hq).symm) hp)
    obtain ⟨Ψ, hΨ, hΨΦ, _⟩ := hΦ.exists_inv
    exact ⟨Ψ, hΨ, fun p hp ↦ by rw [heq p hp, hΨΦ]⟩

end Theorem41

section CMCNaturalEquation

/-- Natural differential equation for constant mean curvature Lorentz surfaces in canonical
isotropic coordinates: `H₀² - K ≠ 0` and `√|H₀² - K| (ln √|H₀² - K|)_{uv} = K`. -/
def SatisfiesCMCNatEqOn (H₀ : ℝ) (K : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, H₀ ^ 2 - K p ≠ 0 ∧
    Real.sqrt |H₀ ^ 2 - K p| *
      PseudoEuclidean.coordPartialScalar 1
        (PseudoEuclidean.coordPartialScalar 0
          (fun q ↦ Real.log (Real.sqrt |H₀ ^ 2 - K q|))) p = K p

/-- Definitional unfolding of `SatisfiesCMCNatEqOn`. -/
theorem satisfiesCMCNatEqOn_def (H₀ : ℝ) (K : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) :
    SatisfiesCMCNatEqOn H₀ K D =
      (∀ p ∈ D, H₀ ^ 2 - K p ≠ 0 ∧
        Real.sqrt |H₀ ^ 2 - K p| *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0
              (fun q ↦ Real.log (Real.sqrt |H₀ ^ 2 - K q|))) p = K p) :=
  rfl

/-- Equivalence unfolding `SatisfiesCMCNatEqOn`. -/
@[simp, grind =]
theorem satisfiesCMCNatEqOn_iff {H₀ : ℝ} {K : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} :
    SatisfiesCMCNatEqOn H₀ K D ↔
      ∀ p ∈ D, H₀ ^ 2 - K p ≠ 0 ∧
        Real.sqrt |H₀ ^ 2 - K p| *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0
              (fun q ↦ Real.log (Real.sqrt |H₀ ^ 2 - K q|))) p = K p :=
  Iff.rfl

/-- Antitonicity of `SatisfiesCMCNatEqOn` under subset inclusion. -/
theorem SatisfiesCMCNatEqOn.mono {H₀ : ℝ} {K : (Fin 2 → ℝ) → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : SatisfiesCMCNatEqOn H₀ K D) (hsub : D' ⊆ D) : SatisfiesCMCNatEqOn H₀ K D' :=
  fun p hp ↦ h p (hsub hp)

private lemma coordPartialScalar_mixed_neg_of_eq {f g : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hDo : IsOpen D) (hfg : ∀ q ∈ D, f q = -g q) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 f) p =
      -PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 g) p := by
  have hd0 : ∀ q ∈ D,
      PseudoEuclidean.coordPartialScalar 0 f q = -PseudoEuclidean.coordPartialScalar 0 g q :=
    fun q hq ↦ by
      rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds
        (Filter.eventually_of_mem (hDo.mem_nhds hq) hfg), PseudoEuclidean.coordPartialScalar_neg]
  rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds
    (Filter.eventually_of_mem (hDo.mem_nhds hp) hd0), PseudoEuclidean.coordPartialScalar_neg]

/-- For a `C³` canonical isotropic surface with constant mean curvature `H₀` on a coordinate
rectangle around `p₀`, the CMC structural identities and `SatisfiesCMCNatEqOn` hold. -/
theorem cmc_nat_eq_formulas {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ H₀ : ℝ}
    (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hrect : IsCoordRectAround p₀ D)
    (hH : ∀ p ∈ D, meanCurv x p = H₀) :
    (∀ p ∈ D,
      H₀ ^ 2 - gaussCurv x p = (ε₁ * ε₂) / coeffF x p ^ 2 ∧
      coeffF x p = 1 / Real.sqrt |H₀ ^ 2 - gaussCurv x p| ∧
      (1 / coeffF x p) *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (coeffF x q))) p =
        (ε₁ * ε₂) / coeffF x p ^ 2 - H₀ ^ 2) ∧
      SatisfiesCMCNatEqOn H₀ (gaussCurv x) D := by
  have hn2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have hLMN := coeffLMN_from_FH_of_canonical hn hx hrect
  have hTheorema := theorema_egregium_isotropic hx.1 hn
  have hL_eq : ∀ q ∈ D, coeffL x q = ε₁ := fun q hq ↦ by
    rw [(hLMN q hq).1]; exact coeffLFromFH_eq_const_of_const hx.1.1 hrect hH hq
  have hN_eq : ∀ q ∈ D, coeffN x q = ε₂ := fun q hq ↦ by
    rw [(hLMN q hq).2.2]; exact coeffNFromFH_eq_const_of_const hx.1.1 hrect hH hq
  have hεprod_sq : (ε₁ * ε₂) ^ 2 = 1 := by
    rw [mul_pow, hx.2.2.2.1, hx.2.2.2.2.1, one_mul]
  have hεprod_ne : ε₁ * ε₂ ≠ 0 := fun h0 ↦ by rw [h0] at hεprod_sq; norm_num at hεprod_sq
  have habs_prod : |ε₁ * ε₂| = 1 := by
    rcases sq_eq_one_iff.mp hεprod_sq with h1 | h1 <;> simp [h1]
  have hH2K : ∀ q ∈ D, H₀ ^ 2 - gaussCurv x q = (ε₁ * ε₂) / coeffF x q ^ 2 := fun q hq ↦ by
    rw [← hH q hq, meanCurv_sq_sub_gaussCurv_isotropic hx.1.2.2 hq ((hx.1.contDiffAt hq).of_le hn2),
      hL_eq q hq, hN_eq q hq]
  have hS_eq : ∀ q ∈ D, Real.sqrt |H₀ ^ 2 - gaussCurv x q| = 1 / coeffF x q := fun q hq ↦ by
    have hFq : 0 < coeffF x q := (hx.1.2.2 q hq).2.2
    rw [hH2K q hq, abs_div, habs_prod, abs_of_pos (sq_pos_of_pos hFq), one_div,
      Real.sqrt_inv, Real.sqrt_sq hFq.le, one_div]
  have hlog_eq : ∀ q ∈ D,
      Real.log (Real.sqrt |H₀ ^ 2 - gaussCurv x q|) = -Real.log (coeffF x q) := fun q hq ↦ by
    rw [hS_eq q hq, one_div, Real.log_inv]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hTh := hTheorema p hp
    have h1 := hH2K p hp
    refine ⟨h1, by rw [hS_eq p hp, one_div_one_div], by linarith⟩
  · have hFq0 : coeffF x p ≠ 0 := (hx.1.2.2 p hp).2.2.ne'
    have hne : H₀ ^ 2 - gaussCurv x p ≠ 0 := by
      rw [hH2K p hp]; exact div_ne_zero hεprod_ne (pow_ne_zero 2 hFq0)
    have hd1 := coordPartialScalar_mixed_neg_of_eq hx.1.1 hlog_eq hp
    have hTh := hTheorema p hp
    have h1 := hH2K p hp
    refine ⟨hne, ?_⟩
    rw [hS_eq p hp, hd1]
    linarith

/-- Forward CMC natural equation and proper-Lorentz-motion invariance. -/
theorem cmc_nat_eq_forward {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ H₀ : ℝ}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hrect : IsCoordRectAround p₀ D) (hH : ∀ p ∈ D, meanCurv x p = H₀)
    (hΦ : IsProperLorentzMotion Φ) :
    SatisfiesCMCNatEqOn H₀ (gaussCurv x) D ∧
      IsCanonicalCoordsOn n (Φ ∘ x) D p₀ ε₁ ε₂ ∧
      SatisfiesCMCNatEqOn H₀ (gaussCurv (Φ ∘ x)) D ∧
      ∀ p ∈ D, meanCurv (Φ ∘ x) p = H₀ ∧ gaussCurv (Φ ∘ x) p = gaussCurv x p := by
  have hEq := (cmc_nat_eq_formulas hn hx hrect hH).2
  have hK : gaussCurv (Φ ∘ x) = gaussCurv x := funext (gaussCurv_comp_properLorentzMotion hΦ x)
  refine ⟨hEq, isCanonicalCoordsOn_comp_properLorentzMotion hΦ hx, ?_, fun p hp ↦ ?_⟩
  · rwa [hK]
  · rw [meanCurv_comp_properLorentzMotion hΦ x p, gaussCurv_comp_properLorentzMotion hΦ x p]
    exact ⟨hH p hp, rfl⟩

private lemma same_sign_of_isPreconnected_ne_zero {f : (Fin 2 → ℝ) → ℝ} {B : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (hBo : IsOpen B) (hBc : IsPreconnected B) (hc : ContinuousOn f B)
    (hne : ∀ p ∈ B, f p ≠ 0) (hp₀ : p₀ ∈ B) {p : Fin 2 → ℝ} (hp : p ∈ B) :
    (0 < f p₀ → 0 < f p) ∧ (f p₀ < 0 → f p < 0) := by
  let Upos : Set (Fin 2 → ℝ) := {q ∈ B | 0 < f q}
  let Uneg : Set (Fin 2 → ℝ) := {q ∈ B | f q < 0}
  have hUpos : IsOpen Upos := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqB, hq⟩
    exact Filter.inter_mem (hBo.mem_nhds hqB)
      ((hc.continuousAt (hBo.mem_nhds hqB)).eventually (isOpen_Ioi.mem_nhds hq))
  have hUneg : IsOpen Uneg := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqB, hq⟩
    exact Filter.inter_mem (hBo.mem_nhds hqB)
      ((hc.continuousAt (hBo.mem_nhds hqB)).eventually (isOpen_Iio.mem_nhds hq))
  have hsub : B ⊆ Upos ∪ Uneg := fun q hq ↦ by
    rcases lt_or_gt_of_ne (hne q hq) with hlt | hgt
    · exact Or.inr ⟨hq, hlt⟩
    · exact Or.inl ⟨hq, hgt⟩
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hle
    have hlt : f p < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne p hp)
    obtain ⟨q, _, ⟨_, hq1⟩, ⟨_, hq2⟩⟩ :=
      hBc Upos Uneg hUpos hUneg hsub ⟨p₀, hp₀, hp₀, h0⟩ ⟨p, hp, hp, hlt⟩
    linarith
  · by_contra hge
    have hgt : 0 < f p := lt_of_le_of_ne (not_lt.mp hge) (hne p hp).symm
    obtain ⟨q, _, ⟨_, hq1⟩, ⟨_, hq2⟩⟩ :=
      hBc Upos Uneg hUpos hUneg hsub ⟨p, hp, hp, hgt⟩ ⟨p₀, hp₀, hp₀, h0⟩
    linarith

private lemma isIsotropicCoordsOn_congr_open {x y : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {U : Set (Fin 2 → ℝ)} (hUo : IsOpen U) (hxy : ∀ q ∈ U, x q = y q)
    (hx : IsIsotropicCoordsOn x U) : IsIsotropicCoordsOn y U := by
  intro q hq
  have hnhds : x =ᶠ[𝓝 q] y := Filter.eventually_of_mem (hUo.mem_nhds hq) hxy
  have h0 := PseudoEuclidean.coordPartial_congr_of_nhds (i := 0) hnhds
  have h1 := PseudoEuclidean.coordPartial_congr_of_nhds (i := 1) hnhds
  have hE : coeffE y q = coeffE x q := by rw [coeffE_def, coeffE_def, h0]
  have hG : coeffG y q = coeffG x q := by rw [coeffG_def, coeffG_def, h1]
  have hF : coeffF y q = coeffF x q := by rw [coeffF_def, coeffF_def, h0, h1]
  rw [hE, hG, hF]
  exact hx q hq

private lemma coeff_congr_open {x y : (Fin 2 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 2 → ℝ)}
    (hUo : IsOpen U) (hxy : ∀ q ∈ U, x q = y q) (hx : IsIsotropicCoordsOn x U)
    {q : Fin 2 → ℝ} (hq : q ∈ U) :
    coeffF x q = coeffF y q ∧ coeffL x q = coeffL y q ∧ coeffM x q = coeffM y q := by
  have hy := isIsotropicCoordsOn_congr_open hUo hxy hx
  have hnhds : x =ᶠ[𝓝 q] y := Filter.eventually_of_mem (hUo.mem_nhds hq) hxy
  have h0 : PseudoEuclidean.coordPartial 0 x q = PseudoEuclidean.coordPartial 0 y q :=
    PseudoEuclidean.coordPartial_congr_of_nhds hnhds
  have h1 : PseudoEuclidean.coordPartial 1 x q = PseudoEuclidean.coordPartial 1 y q :=
    PseudoEuclidean.coordPartial_congr_of_nhds hnhds
  have h0_nhds : PseudoEuclidean.coordPartial 0 x =ᶠ[𝓝 q] PseudoEuclidean.coordPartial 0 y :=
    Filter.eventually_of_mem (hUo.mem_nhds hq) fun r hr ↦
      PseudoEuclidean.coordPartial_congr_of_nhds (Filter.eventually_of_mem (hUo.mem_nhds hr) hxy)
  have h1_nhds : PseudoEuclidean.coordPartial 1 x =ᶠ[𝓝 q] PseudoEuclidean.coordPartial 1 y :=
    Filter.eventually_of_mem (hUo.mem_nhds hq) fun r hr ↦
      PseudoEuclidean.coordPartial_congr_of_nhds (Filter.eventually_of_mem (hUo.mem_nhds hr) hxy)
  have h00 : PseudoEuclidean.secondPartial 0 0 x q = PseudoEuclidean.secondPartial 0 0 y q := by
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.secondPartial_def]
    exact PseudoEuclidean.coordPartial_congr_of_nhds h0_nhds
  have h01 : PseudoEuclidean.secondPartial 0 1 x q = PseudoEuclidean.secondPartial 0 1 y q := by
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.secondPartial_def]
    exact PseudoEuclidean.coordPartial_congr_of_nhds h1_nhds
  have hF : coeffF x q = coeffF y q := by rw [coeffF_def, coeffF_def, h0, h1]
  have hl : unitNormal x q = unitNormal y q := by
    rw [unitNormal_isotropic hx hq, unitNormal_isotropic hy hq, hF, h0, h1]
  have hL : coeffL x q = coeffL y q := by rw [coeffL_def, coeffL_def, h00, hl]
  have hM : coeffM x q = coeffM y q := by rw [coeffM_def, coeffM_def, h01, hl]
  exact ⟨hF, hL, hM⟩

/-- **Inequivalence of the two CMC surfaces**: if `x₁` and `x₂` are canonical surfaces with signs
`(ε₁, ε₂)` and `(-ε₁, -ε₂)` and the same constant non-zero mean curvature `H₀ ≠ 0` on an open
preconnected domain `B`, then `x₂` cannot be obtained from `x₁` on any nonempty open preconnected
subset `U ⊆ B` via any `C²` isotropic coordinate change `φ : U → B` (direct or swapped), even up
to composition with a proper Lorentz motion `Φ`. -/
theorem cmc_two_surfaces_not_equiv {n₁ n₂ : WithTop ℕ∞} (hn₁ : (2 : WithTop ℕ∞) ≤ n₁)
    (hn₂ : (2 : WithTop ℕ∞) ≤ n₂) {x₁ x₂ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {B U : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ H₀ : ℝ}
    (hBc : IsPreconnected B) (hH₀ : H₀ ≠ 0)
    (hx₁ : IsCanonicalCoordsOn n₁ x₁ B p₀ ε₁ ε₂)
    (hx₂ : IsCanonicalCoordsOn n₂ x₂ B p₀ (-ε₁) (-ε₂))
    (hH₁ : ∀ p ∈ B, meanCurv x₁ p = H₀) (hH₂ : ∀ p ∈ B, meanCurv x₂ p = H₀)
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUne : U.Nonempty) (hUB : U ⊆ B)
    {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (hmap : Set.MapsTo φ U B)
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsProperLorentzMotion Φ) :
    ¬ ∀ q ∈ U, x₂ q = Φ (x₁ (φ q)) := by
  intro heq
  obtain ⟨Ψ, hΨ, hΨΦ, _⟩ := hΦ.exists_inv
  have heq' : ∀ q ∈ U, (x₁ ∘ φ) q = (Ψ ∘ x₂) q := fun q hq ↦ by
    simp only [Function.comp_apply, heq q hq, hΨΦ]
  have hx₂_isoU : IsIsotropicCoordsOn (Ψ ∘ x₂) U :=
    isIsotropicCoordsOn_comp_lorentzMotion (hx₂.1.2.2.mono hUB) hΨ.isLorentzMotion
  have hcomp_iso : IsIsotropicCoordsOn (x₁ ∘ φ) U :=
    isIsotropicCoordsOn_congr_open hUo (fun q hq ↦ (heq' q hq).symm) hx₂_isoU
  have h02₁ : (0 : WithTop ℕ∞) + 2 ≤ n₁ := by simpa using hn₁
  have h02₂ : (0 : WithTop ℕ∞) + 2 ≤ n₂ := by simpa using hn₂
  have hp₀_mk : ![p₀ 0, p₀ 1] = p₀ := (fin2_eq_mk p₀).symm
  have hL₁_0 : coeffL x₁ p₀ = ε₁ := by
    simpa [hp₀_mk] using hx₁.2.2.2.2.2.1 (p₀ 0) (by simpa [hp₀_mk] using hx₁.2.2.1)
  have hL₂_0 : coeffL x₂ p₀ = -ε₁ := by
    simpa [hp₀_mk] using hx₂.2.2.2.2.2.1 (p₀ 0) (by simpa [hp₀_mk] using hx₂.2.2.1)
  have hL₁_ne : ∀ p ∈ B, coeffL x₁ p ≠ 0 :=
    fun p hp ↦ ((isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx₁.1 hn₁).mp hx₁.2.1 p hp).1
  have hL₂_ne : ∀ p ∈ B, coeffL x₂ p ≠ 0 :=
    fun p hp ↦ ((isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx₂.1 hn₂).mp hx₂.2.1 p hp).1
  have hL₁_cont : ContinuousOn (coeffL x₁) B := (contDiffOn_coeffL hx₁.1 h02₁).continuousOn
  have hL₂_cont : ContinuousOn (coeffL x₂) B := (contDiffOn_coeffL hx₂.1 h02₂).continuousOn
  obtain ⟨q₀, hq₀⟩ := hUne
  have hx₁₂ := hx₁.1.of_le hn₁
  have hx₂₂ := hx₂.1.of_le hn₂
  rcases isotropic_coordChange_classification hUo hUc (hφ.of_le one_le_two) hmap hx₁₂ hcomp_iso
    with hdir | hsw
  · have hL_dir := coeffL_comp_direct hx₁₂ hUo hφ hmap hdir hq₀
    obtain ⟨_, hL_congr, _⟩ := coeff_congr_open hUo heq' hcomp_iso hq₀
    rw [hL_congr, coeffL_comp_properLorentzMotion hΨ] at hL_dir
    have hdu0 : PseudoEuclidean.coordPartialScalar 0 (fun r ↦ φ r 0) q₀ ≠ 0 :=
      left_ne_zero_of_mul (hdir q₀ hq₀).2.2.ne'
    have hsq : 0 < PseudoEuclidean.coordPartialScalar 0 (fun r ↦ φ r 0) q₀ ^ 2 :=
      sq_pos_of_ne_zero hdu0
    have hs1 := same_sign_of_isPreconnected_ne_zero hx₁.1.1 hBc hL₁_cont hL₁_ne hx₁.2.2.1
      (hmap hq₀)
    have hs2 := same_sign_of_isPreconnected_ne_zero hx₂.1.1 hBc hL₂_cont hL₂_ne hx₂.2.2.1
      (hUB hq₀)
    rcases sq_eq_one_iff.mp hx₁.2.2.2.1 with hεp | hεn
    · have h1 : 0 < coeffL x₁ (φ q₀) := hs1.1 (by linarith)
      have h2 : coeffL x₂ q₀ < 0 := hs2.2 (by linarith)
      have hprod : 0 < PseudoEuclidean.coordPartialScalar 0 (fun r ↦ φ r 0) q₀ ^ 2 *
          coeffL x₁ (φ q₀) := mul_pos hsq h1
      linarith
    · have h1 : coeffL x₁ (φ q₀) < 0 := hs1.2 (by linarith)
      have h2 : 0 < coeffL x₂ q₀ := hs2.1 (by linarith)
      have hprod : PseudoEuclidean.coordPartialScalar 0 (fun r ↦ φ r 0) q₀ ^ 2 *
          coeffL x₁ (φ q₀) < 0 := mul_neg_of_pos_of_neg hsq h1
      linarith
  · have hH_sw := meanCurv_comp_swapped hx₁₂ hUo hφ hmap hsw hq₀
    have hx₂_U : IsIsotropicSurfaceOn 2 (Ψ ∘ x₂) U :=
      (isIsotropicSurfaceOn_comp_lorentzMotion hx₂₂ hΨ.isLorentzMotion).mono hUo hUB
    have hcomp_U : IsIsotropicSurfaceOn 2 (x₁ ∘ φ) U :=
      isIsotropicSurfaceOn_comp_swapped (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hx₁₂ hUo hφ hmap hsw
    obtain ⟨hF_c, _, hM_c⟩ := coeff_congr_open hUo heq' hcomp_iso hq₀
    have hH_c : meanCurv (x₁ ∘ φ) q₀ = meanCurv (Ψ ∘ x₂) q₀ := by
      rw [meanCurv_isotropic hcomp_U.2.2 hq₀ (hcomp_U.contDiffAt hq₀),
        meanCurv_isotropic hx₂_U.2.2 hq₀ (hx₂_U.contDiffAt hq₀), hF_c, hM_c]
    rw [hH_c, meanCurv_comp_properLorentzMotion hΨ,
      hH₂ q₀ (hUB hq₀), hH₁ (φ q₀) (hmap hq₀)] at hH_sw
    exact hH₀ (by linarith)

private lemma contDiffOn_sqrt_abs_ne_zero {m : WithTop ℕ∞} {g : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D) (hg : ContDiffOn ℝ m g D)
    (hne : ∀ p ∈ D, g p ≠ 0) :
    ContDiffOn ℝ m (fun p ↦ Real.sqrt |g p|) D := fun p hp ↦ by
  have ha := hg.contDiffAt (hDo.mem_nhds hp)
  rcases lt_or_gt_of_ne (hne p hp) with hneg | hpos
  · exact ((ha.neg.sqrt (neg_ne_zero.mpr (hne p hp))).congr_of_eventuallyEq
      ((ha.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)).mono fun q hq ↦
        show Real.sqrt |g q| = Real.sqrt (-g q) from by rw [abs_of_neg hq])).contDiffWithinAt
  · exact ((ha.sqrt (hne p hp)).congr_of_eventuallyEq
      ((ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun q hq ↦
        show Real.sqrt |g q| = Real.sqrt (g q) from by rw [abs_of_pos hq])).contDiffWithinAt

private lemma contDiffOn_inv_sqrt_abs {m : WithTop ℕ∞} {g : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D) (hg : ContDiffOn ℝ m g D)
    (hne : ∀ p ∈ D, g p ≠ 0) :
    ContDiffOn ℝ m (fun p ↦ 1 / Real.sqrt |g p|) D :=
  contDiffOn_const.div (contDiffOn_sqrt_abs_ne_zero hDo hg hne) fun p hp ↦
    (Real.sqrt_pos.mpr (abs_pos.mpr (hne p hp))).ne'

private lemma coordPartialScalar_log_of_pos {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (hfpos : ∀ p ∈ D, 0 < f p)
    {p : Fin 2 → ℝ} (hp : p ∈ D) (i : Fin 2) :
    PseudoEuclidean.coordPartialScalar i (fun q ↦ Real.log (f q)) p =
      PseudoEuclidean.coordPartialScalar i f p / f p := by
  have hfp0 : f (Function.update p i (p i)) ≠ 0 := by
    rw [Function.update_eq_self]; exact (hfpos p hp).ne'
  have hd := (differentiableAt_slice_fin2 hDo hf i hp).hasDerivAt.log hfp0
  rw [Function.update_eq_self] at hd
  exact hd.coordPartialScalar_eq

private lemma nat_eq_from_cmc_nat_eq {k : ℕ∞} {K : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {H₀ ε₁ ε₂ : ℝ} (hDo : IsOpen D) (hp₀ : p₀ ∈ D)
    (hK : ContDiffOn ℝ (↑(k + 2)) K D) (hEq : SatisfiesCMCNatEqOn H₀ K D)
    (hsign : (0 < H₀ ^ 2 - K p₀ → ε₁ * ε₂ = 1) ∧ (H₀ ^ 2 - K p₀ < 0 → ε₁ * ε₂ = -1)) :
    ∃ r₀ > 0, Metric.ball p₀ r₀ ⊆ D ∧
      let F : (Fin 2 → ℝ) → ℝ := fun q ↦ 1 / Real.sqrt |H₀ ^ 2 - K q|
      let H : (Fin 2 → ℝ) → ℝ := fun _ ↦ H₀
      (∀ p ∈ Metric.ball p₀ r₀, 0 < F p) ∧
      ContDiffOn ℝ (↑(k + 2)) F (Metric.ball p₀ r₀) ∧
      ContDiffOn ℝ (↑(k + 2)) H (Metric.ball p₀ r₀) ∧
      SatisfiesNatEqOn F H (Metric.ball p₀ r₀) p₀ ε₁ ε₂ ∧
      (∀ p ∈ Metric.ball p₀ r₀, H₀ ^ 2 - K p = (ε₁ * ε₂) / F p ^ 2) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hDo p₀ hp₀
  let B₀ : Set (Fin 2 → ℝ) := Metric.ball p₀ r₀
  let g : (Fin 2 → ℝ) → ℝ := fun q ↦ H₀ ^ 2 - K q
  let S : (Fin 2 → ℝ) → ℝ := fun q ↦ Real.sqrt |g q|
  let F : (Fin 2 → ℝ) → ℝ := fun q ↦ 1 / S q
  let H : (Fin 2 → ℝ) → ℝ := fun _ ↦ H₀
  have h2_le : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  have hg_cd : ContDiffOn ℝ (↑(k + 2)) g D := contDiffOn_const.sub hK
  have hg_ne : ∀ q ∈ D, g q ≠ 0 := fun q hq ↦ (hEq q hq).1
  have hF_cd : ContDiffOn ℝ (↑(k + 2)) F B₀ :=
    (contDiffOn_inv_sqrt_abs hDo hg_cd hg_ne).mono hball₀
  have hF_pos : ∀ p ∈ B₀, 0 < F p := fun p hp ↦
    div_pos one_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hg_ne p (hball₀ hp))))
  have hF_cd2 : ContDiffOn ℝ 2 F B₀ := hF_cd.of_le h2_le
  have hF_cd1 : ContDiffOn ℝ 1 F B₀ := hF_cd2.of_le one_le_two
  have hFu_cd1 : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartialScalar 0 F) B₀ :=
    contDiffOn_coordPartialScalar Metric.isOpen_ball hF_cd2 (by decide) 0
  have hg_same : ∀ p ∈ B₀, (0 < g p₀ → 0 < g p) ∧ (g p₀ < 0 → g p < 0) := fun p hp ↦
    same_sign_of_isPreconnected_ne_zero Metric.isOpen_ball (convex_ball p₀ r₀).isPreconnected
      (hg_cd.continuousOn.mono hball₀) (fun q hq ↦ hg_ne q (hball₀ hq))
      (Metric.mem_ball_self hr₀) hp
  have hg_eq : ∀ p ∈ B₀, g p = (ε₁ * ε₂) / F p ^ 2 := fun p hp ↦ by
    have hS2 : S p ^ 2 = |g p| := Real.sq_sqrt (abs_nonneg _)
    have hF2 : 1 / F p ^ 2 = |g p| := by simp [F, hS2]
    rw [div_eq_mul_one_div, hF2]
    rcases lt_or_gt_of_ne (hg_ne p₀ hp₀) with hneg | hpos
    · have hp_neg := (hg_same p hp).2 hneg
      rw [hsign.2 hneg, abs_of_neg hp_neg, neg_one_mul, neg_neg]
    · have hp_pos := (hg_same p hp).1 hpos
      rw [hsign.1 hpos, abs_of_pos hp_pos, one_mul]
  refine ⟨r₀, hr₀, hball₀, hF_pos, hF_cd, contDiffOn_const, ?_, hg_eq⟩
  rw [satisfiesNatEqOn_const_iff Metric.isOpen_ball (isCoordRectAround_ball hr₀) fun _ _ ↦ rfl]
  intro p hp
  have hFp := hF_pos p hp
  have hSp : 0 < S p := Real.sqrt_pos.mpr (abs_pos.mpr (hg_ne p (hball₀ hp)))
  have hF0 : F p ≠ 0 := hFp.ne'
  have hS0 : S p ≠ 0 := hSp.ne'
  have hlogF_0 : ∀ q ∈ B₀,
      PseudoEuclidean.coordPartialScalar 0 (fun r ↦ Real.log (F r)) q =
        PseudoEuclidean.coordPartialScalar 0 F q / F q := fun q hq ↦
    coordPartialScalar_log_of_pos Metric.isOpen_ball hF_cd1 hF_pos hq 0
  have hlogF_10 :
      PseudoEuclidean.coordPartialScalar 1
          (PseudoEuclidean.coordPartialScalar 0 (fun r ↦ Real.log (F r))) p =
        (PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p * F p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p ^ 2 := by
    have hnhds : PseudoEuclidean.coordPartialScalar 0 (fun r ↦ Real.log (F r)) =ᶠ[𝓝 p]
        fun q ↦ PseudoEuclidean.coordPartialScalar 0 F q / F q :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) hlogF_0
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]
    have hFu_sl := (differentiableAt_slice_fin2 Metric.isOpen_ball hFu_cd1 1 hp).hasDerivAt
    have hF_sl := (differentiableAt_slice_fin2 Metric.isOpen_ball hF_cd1 1 hp).hasDerivAt
    have hFp' : F (Function.update p 1 (p 1)) ≠ 0 := by rwa [Function.update_eq_self]
    have hdiv := hFu_sl.fun_div hF_sl hFp'
    rw [Function.update_eq_self] at hdiv
    exact hdiv.coordPartialScalar_eq
  have hlogS_eq : ∀ q ∈ B₀, Real.log (S q) = -Real.log (F q) := fun q _ ↦ by simp [F]
  have hlogS_10 := coordPartialScalar_mixed_neg_of_eq Metric.isOpen_ball hlogS_eq hp
  have hCMC := (hEq p (hball₀ hp)).2
  dsimp only [S] at hlogS_10
  rw [hlogS_10, mul_neg] at hCMC
  have hgp := hg_eq p hp
  dsimp only [g] at hgp
  have hSF : √|H₀ ^ 2 - K p| = 1 / F p := by
    dsimp only [F, S, g]; rw [one_div_one_div]
  rw [hSF, hlogF_10] at hCMC
  have h1 :
      (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
        F p = -(K p * F p ^ 2) := by
    calc (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
        F p
      _ = -(-(1 / F p *
          ((PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p *
              F p -
            PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
            F p ^ 2)) * F p ^ 2) := by field_simp [hF0]
      _ = -(K p * F p ^ 2) := by rw [hCMC]
  have h2 : (H₀ ^ 2 - K p) * F p ^ 2 = ε₁ * ε₂ := by
    rw [hgp, div_mul_cancel₀ _ (pow_ne_zero 2 hF0)]
  change (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
      PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
    F p = ε₁ * ε₂ - F p ^ 2 * H₀ ^ 2
  rw [h1]; linarith

private lemma isCoordRectAround_of_mem_ball {p₀ p₁ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (hp₁ : p₁ ∈ Metric.ball p₀ r) : IsCoordRectAround p₁ (Metric.ball p₀ r) := by
  refine ⟨hp₁, fun p hp ↦ ?_⟩
  have mem_ball_fin2_iff : ∀ {q : Fin 2 → ℝ},
      q ∈ Metric.ball p₀ r ↔ |q 0 - p₀ 0| < r ∧ |q 1 - p₀ 1| < r := fun {q} ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_two, Real.dist_eq, Real.dist_eq]
  have huIcc : ∀ {a b c s : ℝ},
      |a - c| < r → |b - c| < r → s ∈ Set.uIcc a b → |s - c| < r := fun {a b c s} ha hb hs ↦ by
    rw [abs_sub_lt_iff] at ha hb ⊢
    have h1 : min a b ≤ s ∧ s ≤ max a b := hs
    rcases le_total a b with hab | hba <;>
      [rw [min_eq_left hab, max_eq_right hab] at h1;
       rw [min_eq_right hba, max_eq_left hba] at h1] <;>
      constructor <;> linarith
  have hp₁' := mem_ball_fin2_iff.mp hp₁
  have hp' := mem_ball_fin2_iff.mp hp
  refine ⟨fun s hs ↦ ⟨mem_ball_fin2_iff.mpr ⟨huIcc hp₁'.1 hp'.1 hs, hp'.2⟩,
      mem_ball_fin2_iff.mpr ⟨huIcc hp₁'.1 hp'.1 hs, hp₁'.2⟩⟩,
    fun t ht ↦ ⟨mem_ball_fin2_iff.mpr ⟨hp'.1, huIcc hp₁'.2 hp'.2 ht⟩,
      mem_ball_fin2_iff.mpr ⟨hp₁'.1, huIcc hp₁'.2 hp'.2 ht⟩⟩⟩

private lemma const_meanCurv_coeffs_and_signs {m : WithTop ℕ∞} (hm : (3 : WithTop ℕ∞) ≤ m)
    {p₀ p₁ : Fin 2 → ℝ} {r H₀ ε₁ ε₂ εy₁ εy₂ : ℝ} (hr : 0 < r)
    {F K : (Fin 2 → ℝ) → ℝ} {y : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hFpos : ∀ p ∈ Metric.ball p₀ r, 0 < F p)
    (hFdef : ∀ p ∈ Metric.ball p₀ r, F p = 1 / Real.sqrt |H₀ ^ 2 - K p|)
    (hHK : ∀ p ∈ Metric.ball p₀ r, H₀ ^ 2 - K p = (ε₁ * ε₂) / F p ^ 2)
    (hε₁ : ε₁ ^ 2 = 1) (hy : IsCanonicalCoordsOn m y (Metric.ball p₀ r) p₁ εy₁ εy₂)
    (hycurv : ∀ p ∈ Metric.ball p₀ r, meanCurv y p = H₀ ∧ gaussCurv y p = K p) :
    IsCanonicalCoordsOn m y (Metric.ball p₀ r) p₀ εy₁ εy₂ ∧
      (∀ p ∈ Metric.ball p₀ r,
        coeffF y p = F p ∧ coeffL y p = εy₁ ∧ coeffM y p = F p * H₀ ∧ coeffN y p = εy₂) ∧
      ((εy₁ = ε₁ ∧ εy₂ = ε₂) ∨ (εy₁ = -ε₁ ∧ εy₂ = -ε₂)) := by
  let B := Metric.ball p₀ r
  have hp₀B : p₀ ∈ B := Metric.mem_ball_self hr
  have hrectB : IsCoordRectAround p₀ B := isCoordRectAround_ball hr
  have hy₀ : IsCanonicalCoordsOn m y B p₀ εy₁ εy₂ :=
    isCanonicalCoordsOn_independent_of_base_of_const_meanCurv hm hy
      (isCoordRectAround_of_mem_ball hr hy.2.2.1) ⟨H₀, fun p hp ↦ (hycurv p hp).1⟩ hp₀B
  have hy_for := cmc_nat_eq_formulas hm hy₀ hrectB (fun p hp ↦ (hycurv p hp).1)
  have hyLMN := coeffLMN_from_FH_of_canonical hm hy₀ hrectB
  have hyF : ∀ p ∈ B, coeffF y p = F p := fun p hp ↦ by
    rw [(hy_for.1 p hp).2.1, (hycurv p hp).2, hFdef p hp]
  have hyL : ∀ p ∈ B, coeffL y p = εy₁ := fun p hp ↦ by
    rw [(hyLMN p hp).1]
    exact coeffLFromFH_eq_const_of_const Metric.isOpen_ball hrectB
      (fun q hq ↦ (hycurv q hq).1) hp
  have hyN : ∀ p ∈ B, coeffN y p = εy₂ := fun p hp ↦ by
    rw [(hyLMN p hp).2.2]
    exact coeffNFromFH_eq_const_of_const Metric.isOpen_ball hrectB
      (fun q hq ↦ (hycurv q hq).1) hp
  have hyM : ∀ p ∈ B, coeffM y p = F p * H₀ := fun p hp ↦ by
    rw [(hyLMN p hp).2.1, coeffMFromFH_def, hyF p hp, (hycurv p hp).1]
  have hprod_eq : εy₁ * εy₂ = ε₁ * ε₂ := by
    have h1 := (hy_for.1 p₀ hp₀B).1
    rw [(hycurv p₀ hp₀B).2, hyF p₀ hp₀B, hHK p₀ hp₀B] at h1
    have hF2' : F p₀ ^ 2 ≠ 0 := pow_ne_zero 2 (hFpos p₀ hp₀B).ne'
    exact ((div_left_inj₀ hF2').mp h1).symm
  have hcases : (εy₁ = ε₁ ∧ εy₂ = ε₂) ∨ (εy₁ = -ε₁ ∧ εy₂ = -ε₂) := by
    rcases sq_eq_one_iff.mp hy₀.2.2.2.1 with h1 | h1 <;>
      rcases sq_eq_one_iff.mp hε₁ with h2 | h2
    · left; refine ⟨by linarith, ?_⟩; rw [h1, h2, one_mul, one_mul] at hprod_eq; exact hprod_eq
    · right; refine ⟨by linarith, ?_⟩; rw [h1, h2] at hprod_eq; linarith
    · right; refine ⟨by linarith, ?_⟩; rw [h1, h2] at hprod_eq; linarith
    · left; refine ⟨by linarith, ?_⟩; rw [h1, h2] at hprod_eq; linarith
  exact ⟨hy₀, fun p hp ↦ ⟨hyF p hp, hyL p hp, hyM p hp, hyN p hp⟩, hcases⟩

private lemma exists_proper_lorentzMotion_of_const_meanCurv {m n : WithTop ℕ∞}
    (hm : (3 : WithTop ℕ∞) ≤ m) (hn : (2 : WithTop ℕ∞) ≤ n) {p₀ : Fin 2 → ℝ} {r : ℝ}
    (hr : 0 < r) {F : (Fin 2 → ℝ) → ℝ} {H₀ ε₁ ε₂ : ℝ} {x y : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hx : IsIsotropicSurfaceOn n x (Metric.ball p₀ r))
    (hx_c : ∀ p ∈ Metric.ball p₀ r,
      coeffF x p = F p ∧ coeffL x p = ε₁ ∧ coeffM x p = F p * H₀ ∧ coeffN x p = ε₂)
    (hy : IsIsotropicSurfaceOn m y (Metric.ball p₀ r))
    (hy_c : ∀ p ∈ Metric.ball p₀ r,
      coeffF y p = F p ∧ coeffL y p = ε₁ ∧ coeffM y p = F p * H₀ ∧ coeffN y p = ε₂) :
    ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x p) := by
  obtain ⟨Φ, hΦ, heq⟩ := bonnet_unique_of_isIsotropicSurface3 Metric.isOpen_ball
    (convex_ball p₀ r).isPreconnected (Metric.mem_ball_self hr) hy hm hx hn
    (fun p hp ↦ (hx_c p hp).1.trans (hy_c p hp).1.symm)
    (fun p hp ↦ (hx_c p hp).2.1.trans (hy_c p hp).2.1.symm)
    (fun p hp ↦ (hx_c p hp).2.2.1.trans (hy_c p hp).2.2.1.symm)
    (fun p hp ↦ (hx_c p hp).2.2.2.trans (hy_c p hp).2.2.2.symm)
  obtain ⟨Ψ, hΨ, hΨΦ, _⟩ := hΦ.exists_inv
  exact ⟨Ψ, hΨ, fun p hp ↦ by rw [heq p hp, hΨΦ]⟩

private lemma const_meanCurv_from_aux {k : ℕ∞} {p₀ : Fin 2 → ℝ} {r₀ r : ℝ} (hr₀ : 0 < r₀)
    {F K : (Fin 2 → ℝ) → ℝ} {H₀ ε₁ ε₂ : ℝ} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hx_iso : IsIsotropicSurfaceOn (↑(k + 2)) x (Metric.ball p₀ r))
    (hsub : Metric.ball p₀ r ⊆ Metric.ball p₀ r₀)
    (hHK : ∀ p ∈ Metric.ball p₀ r₀, H₀ ^ 2 - K p = (ε₁ * ε₂) / F p ^ 2)
    (hprops : ∀ p ∈ Metric.ball p₀ r,
      coeffF x p = F p ∧ coeffL x p = coeffLFromFH F (fun _ ↦ H₀) p₀ ε₁ p ∧
      coeffM x p = coeffMFromFH F (fun _ ↦ H₀) p ∧
      coeffN x p = coeffNFromFH F (fun _ ↦ H₀) p₀ ε₂ p ∧ meanCurv x p = H₀) :
    (∀ p ∈ Metric.ball p₀ r,
      coeffF x p = F p ∧ coeffL x p = ε₁ ∧ coeffM x p = F p * H₀ ∧ coeffN x p = ε₂) ∧
    (∀ p ∈ Metric.ball p₀ r, meanCurv x p = H₀ ∧ gaussCurv x p = K p) := by
  have h2_le : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  have hrect₀ := isCoordRectAround_ball (p₀ := p₀) hr₀
  have hc : ∀ p ∈ Metric.ball p₀ r,
      coeffF x p = F p ∧ coeffL x p = ε₁ ∧ coeffM x p = F p * H₀ ∧ coeffN x p = ε₂ :=
    fun p hp ↦ by
      obtain ⟨hFx, hLx, hMx, hNx, _⟩ := hprops p hp
      rw [coeffLFromFH_eq_const_of_const Metric.isOpen_ball hrect₀ (fun _ _ ↦ rfl) (hsub hp)]
        at hLx
      rw [coeffMFromFH_def] at hMx
      rw [coeffNFromFH_eq_const_of_const Metric.isOpen_ball hrect₀ (fun _ _ ↦ rfl) (hsub hp)]
        at hNx
      exact ⟨hFx, hLx, hMx, hNx⟩
  refine ⟨hc, fun p hp ↦ ?_⟩
  obtain ⟨hFx, hLx, _, hNx⟩ := hc p hp
  have hHx := (hprops p hp).2.2.2.2
  have hm := meanCurv_sq_sub_gaussCurv_isotropic hx_iso.2.2 hp ((hx_iso.contDiffAt hp).of_le h2_le)
  rw [hHx, hLx, hNx, hFx] at hm
  exact ⟨hHx, by linarith [hHK p (hsub hp)]⟩

/-- **Bonnet-type theorem for CMC Lorentz surfaces**: given a non-zero constant `H₀ ≠ 0` and a
`C^{k+2}` function `K` solving `SatisfiesCMCNatEqOn H₀ K D` on an open neighborhood `D` of `p₀`,
there exist `r > 0` with `Metric.ball p₀ r ⊆ D`, signs `(ε₁, ε₂)`, and exactly two `C^{k+2}`
canonical isotropic surfaces `x₁` (with signs `(ε₁, ε₂)`) and `x₂` (with signs `(-ε₁, -ε₂)`) on
`Metric.ball p₀ r` having mean curvature `H₀` and Gauss curvature `K`, inequivalent under proper
Lorentz motions and under `C²` isotropic coordinate changes (even composed with proper Lorentz
motions), such that every `C³` canonical surface on `Metric.ball p₀ r` with `meanCurv = H₀` and
`gaussCurv = K` is obtained by a proper Lorentz motion from either `x₁` or `x₂`. -/
theorem bonnet_cmc_two_surfaces {k : ℕ∞} {H₀ : ℝ} {K : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (hDo : IsOpen D) (hp₀ : p₀ ∈ D) (hH₀ : H₀ ≠ 0)
    (hK : ContDiffOn ℝ (↑(k + 2)) K D) (hEq : SatisfiesCMCNatEqOn H₀ K D) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧ ∃ ε₁ ε₂ : ℝ, ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      ∃ x₁ x₂ : (Fin 2 → ℝ) → Fin 3 → ℝ,
        IsCanonicalCoordsOn (↑(k + 2)) x₁ (Metric.ball p₀ r) p₀ ε₁ ε₂ ∧
        IsCanonicalCoordsOn (↑(k + 2)) x₂ (Metric.ball p₀ r) p₀ (-ε₁) (-ε₂) ∧
        (∀ p ∈ Metric.ball p₀ r,
          meanCurv x₁ p = H₀ ∧ gaussCurv x₁ p = K p ∧
          meanCurv x₂ p = H₀ ∧ gaussCurv x₂ p = K p) ∧
        (¬ ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
          IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, x₂ p = Φ (x₁ p)) ∧
        (∀ (U : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → Fin 2 → ℝ)
            (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
          IsOpen U → IsPreconnected U → U.Nonempty → U ⊆ Metric.ball p₀ r →
          ContDiffOn ℝ 2 φ U → Set.MapsTo φ U (Metric.ball p₀ r) →
          IsProperLorentzMotion Φ → ¬ ∀ q ∈ U, x₂ q = Φ (x₁ (φ q))) ∧
        ∀ (m : WithTop ℕ∞), (3 : WithTop ℕ∞) ≤ m →
          ∀ (y : (Fin 2 → ℝ) → Fin 3 → ℝ) (p₁ : Fin 2 → ℝ) (εy₁ εy₂ : ℝ),
            IsCanonicalCoordsOn m y (Metric.ball p₀ r) p₁ εy₁ εy₂ →
            (∀ p ∈ Metric.ball p₀ r, meanCurv y p = H₀ ∧ gaussCurv y p = K p) →
            (∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
              IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x₁ p)) ∨
            (∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
              IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x₂ p)) := by
  let ε₁ : ℝ := 1
  let ε₂ : ℝ := if 0 < H₀ ^ 2 - K p₀ then 1 else -1
  have hε₁ : ε₁ ^ 2 = 1 := one_pow 2
  have hε₂ : ε₂ ^ 2 = 1 := by simp only [ε₂]; split_ifs <;> norm_num
  have hsign : (0 < H₀ ^ 2 - K p₀ → ε₁ * ε₂ = 1) ∧ (H₀ ^ 2 - K p₀ < 0 → ε₁ * ε₂ = -1) := by
    refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩ <;> simp only [ε₁, ε₂, one_mul]
    · split_ifs; rfl
    · split_ifs with hlt
      · exact absurd hlt (not_lt_of_gt hn)
      · rfl
  obtain ⟨r₀, hr₀, hB₀_D, hF_pos, hF_cd, hH_cd, hNat₁, hHK_eq⟩ :=
    nat_eq_from_cmc_nat_eq hDo hp₀ hK hEq hsign
  let F : (Fin 2 → ℝ) → ℝ := fun q ↦ 1 / Real.sqrt |H₀ ^ 2 - K q|
  let H : (Fin 2 → ℝ) → ℝ := fun _ ↦ H₀
  have hNat₂ : SatisfiesNatEqOn F H (Metric.ball p₀ r₀) p₀ (-ε₁) (-ε₂) := by
    rw [satisfiesNatEqOn_const_iff Metric.isOpen_ball (isCoordRectAround_ball hr₀) fun _ _ ↦ rfl]
    intro p hp
    have hp1 := (satisfiesNatEqOn_const_iff Metric.isOpen_ball (isCoordRectAround_ball hr₀)
      fun _ _ ↦ rfl).mp hNat₁ p hp
    rw [neg_mul_neg]; exact hp1
  obtain ⟨r₁, hr₁, hB₁_B₀, x₁, hcan₁, hprops₁⟩ :=
    bonnet_nat_eq_fh_aux Metric.isOpen_ball (Metric.mem_ball_self hr₀) hF_pos hF_cd hH_cd
      hε₁ hε₂ hNat₁
  obtain ⟨r₂, hr₂, hB₂_B₀, x₂, hcan₂, hprops₂⟩ :=
    bonnet_nat_eq_fh_aux Metric.isOpen_ball (Metric.mem_ball_self hr₀) hF_pos hF_cd hH_cd
      (by simp [hε₁]) (by simp [hε₂]) hNat₂
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let B : Set (Fin 2 → ℝ) := Metric.ball p₀ r
  have hB_r₁ : B ⊆ Metric.ball p₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB_r₂ : B ⊆ Metric.ball p₀ r₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hB_B₀ : B ⊆ Metric.ball p₀ r₀ := hB_r₁.trans hB₁_B₀
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  have hcan₁' := hcan₁.mono_of_mem Metric.isOpen_ball hB_r₁ (Metric.mem_ball_self hr)
  have hcan₂' := hcan₂.mono_of_mem Metric.isOpen_ball hB_r₂ (Metric.mem_ball_self hr)
  obtain ⟨hx₁_c, hcurv₁⟩ := const_meanCurv_from_aux hr₀ hcan₁'.1 hB_B₀ hHK_eq
    fun p hp ↦ let ⟨a, b, c, d, e, _⟩ := hprops₁ p (hB_r₁ hp); ⟨a, b, c, d, e⟩
  obtain ⟨hx₂_c, hcurv₂⟩ := const_meanCurv_from_aux hr₀ hcan₂'.1 hB_B₀
    (fun p hp ↦ by simpa [neg_mul_neg] using hHK_eq p hp)
    fun p hp ↦ let ⟨a, b, c, d, e, _⟩ := hprops₂ p (hB_r₂ hp); ⟨a, b, c, d, e⟩
  have hcurv : ∀ p ∈ B,
      meanCurv x₁ p = H₀ ∧ gaussCurv x₁ p = K p ∧
      meanCurv x₂ p = H₀ ∧ gaussCurv x₂ p = K p :=
    fun p hp ↦ ⟨(hcurv₁ p hp).1, (hcurv₁ p hp).2, (hcurv₂ p hp).1, (hcurv₂ p hp).2⟩
  have hnot_equiv : ∀ (U : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsOpen U → IsPreconnected U → U.Nonempty → U ⊆ B →
      ContDiffOn ℝ 2 φ U → Set.MapsTo φ U B → IsProperLorentzMotion Φ →
      ¬ ∀ q ∈ U, x₂ q = Φ (x₁ (φ q)) := fun U φ Φ hUo hUc hUne hUB hφ hmap hΦ ↦
    cmc_two_surfaces_not_equiv h2_le_k2 h2_le_k2 (convex_ball p₀ r).isPreconnected hH₀
      hcan₁' hcan₂' (fun p hp ↦ (hcurv₁ p hp).1) (fun p hp ↦ (hcurv₂ p hp).1)
      hUo hUc hUne hUB hφ hmap hΦ
  have hnot_mot : ¬ ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsProperLorentzMotion Φ ∧ ∀ p ∈ B, x₂ p = Φ (x₁ p) := by
    rintro ⟨Φ, hΦ, heq⟩
    exact hnot_equiv B id Φ Metric.isOpen_ball (convex_ball p₀ r).isPreconnected
      ⟨p₀, Metric.mem_ball_self hr⟩ Set.Subset.rfl contDiff_id.contDiffOn (Set.mapsTo_id B) hΦ heq
  refine ⟨r, hr, hB_B₀.trans hB₀_D, ε₁, ε₂, hε₁, hε₂, x₁, x₂, hcan₁', hcan₂', hcurv, hnot_mot,
    hnot_equiv, fun m hm y p₁ εy₁ εy₂ hy hycurv ↦ ?_⟩
  obtain ⟨hy₀, hy_c, hcases⟩ := const_meanCurv_coeffs_and_signs hm hr
    (fun p hp ↦ hF_pos p (hB_B₀ hp)) (fun _ _ ↦ rfl) (fun p hp ↦ hHK_eq p (hB_B₀ hp))
    hε₁ hy hycurv
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl
      (exists_proper_lorentzMotion_of_const_meanCurv hm h2_le_k2 hr hcan₁'.1 hx₁_c hy₀.1 hy_c)
  · exact Or.inr
      (exists_proper_lorentzMotion_of_const_meanCurv hm h2_le_k2 hr hcan₂'.1 hx₂_c hy₀.1 hy_c)

end CMCNaturalEquation

section MinimalNaturalEquation

/-- Natural differential equation for minimal Lorentz surfaces (`H = 0`) in canonical isotropic
coordinates: `K ≠ 0` and `√|K| (ln √|K|)_{uv} = K`. -/
def SatisfiesMinNatEqOn (K : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, K p ≠ 0 ∧
    Real.sqrt |K p| *
      PseudoEuclidean.coordPartialScalar 1
        (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (Real.sqrt |K q|))) p = K p

/-- Definitional unfolding of `SatisfiesMinNatEqOn`. -/
theorem satisfiesMinNatEqOn_def (K : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) :
    SatisfiesMinNatEqOn K D =
      (∀ p ∈ D, K p ≠ 0 ∧
        Real.sqrt |K p| *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (Real.sqrt |K q|))) p = K p) :=
  rfl

/-- Equivalence unfolding `SatisfiesMinNatEqOn`. -/
@[simp, grind =]
theorem satisfiesMinNatEqOn_iff {K : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} :
    SatisfiesMinNatEqOn K D ↔
      ∀ p ∈ D, K p ≠ 0 ∧
        Real.sqrt |K p| *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (Real.sqrt |K q|))) p = K p :=
  Iff.rfl

/-- Antitonicity of `SatisfiesMinNatEqOn` under subset inclusion. -/
theorem SatisfiesMinNatEqOn.mono {K : (Fin 2 → ℝ) → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : SatisfiesMinNatEqOn K D) (hsub : D' ⊆ D) : SatisfiesMinNatEqOn K D' :=
  fun p hp ↦ h p (hsub hp)

/-- Equivalence `SatisfiesMinNatEqOn K D ↔ SatisfiesCMCNatEqOn 0 K D`. -/
theorem satisfiesMinNatEqOn_iff_satisfiesCMCNatEqOn_zero {K : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} :
    SatisfiesMinNatEqOn K D ↔ SatisfiesCMCNatEqOn 0 K D := by
  simp only [satisfiesMinNatEqOn_iff, satisfiesCMCNatEqOn_iff, ne_eq,
    zero_pow (by decide : 2 ≠ 0), zero_sub, neg_eq_zero, abs_neg]

/-- **Forward minimal natural equation and general-Lorentz-motion invariance**: for any `C³`
minimal canonical isotropic surface on a coordinate rectangle around `p₀`, `gaussCurv x` satisfies
`SatisfiesMinNatEqOn`, and any Lorentz motion `Φ` (proper or non-proper) yields a minimal
canonical surface (with signs `(ε₁, ε₂)` or `(-ε₁, -ε₂)`) with the same Gauss curvature solving
the same minimal natural equation. -/
theorem min_nat_eq_forward {n : WithTop ℕ∞} (hn : (3 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hrect : IsCoordRectAround p₀ D) (hH : ∀ p ∈ D, meanCurv x p = 0)
    (hΦ : IsLorentzMotion Φ) :
    SatisfiesMinNatEqOn (gaussCurv x) D ∧
      (IsCanonicalCoordsOn n (Φ ∘ x) D p₀ ε₁ ε₂ ∨
        IsCanonicalCoordsOn n (Φ ∘ x) D p₀ (-ε₁) (-ε₂)) ∧
      SatisfiesMinNatEqOn (gaussCurv (Φ ∘ x)) D ∧
      ∀ p ∈ D, meanCurv (Φ ∘ x) p = 0 ∧ gaussCurv (Φ ∘ x) p = gaussCurv x p := by
  have hEq : SatisfiesMinNatEqOn (gaussCurv x) D :=
    satisfiesMinNatEqOn_iff_satisfiesCMCNatEqOn_zero.mpr (cmc_nat_eq_formulas hn hx hrect hH).2
  have hK : gaussCurv (Φ ∘ x) = gaussCurv x := funext (gaussCurv_comp_lorentzMotion hΦ x)
  rcases isLorentzMotion_iff_proper_or_nonProper.mp hΦ with hP | hNP
  · refine ⟨hEq, Or.inl (isCanonicalCoordsOn_comp_properLorentzMotion hP hx), by rwa [hK],
      fun p hp ↦ ?_⟩
    rw [meanCurv_comp_properLorentzMotion hP x p, hH p hp,
      gaussCurv_comp_properLorentzMotion hP x p]
    exact ⟨rfl, rfl⟩
  · refine ⟨hEq, Or.inr (isCanonicalCoordsOn_comp_nonProperLorentzMotion hNP hx), by rwa [hK],
      fun p hp ↦ ?_⟩
    rw [meanCurv_comp_nonProperLorentzMotion hNP x p, hH p hp, neg_zero,
      gaussCurv_comp_nonProperLorentzMotion hNP x p]
    exact ⟨rfl, rfl⟩

/-- **Bonnet-type theorem for minimal Lorentz surfaces**: given a `C^{k+2}` function `K` solving
`SatisfiesMinNatEqOn K D` on an open neighborhood `D` of `p₀`, there exist `r > 0` with
`Metric.ball p₀ r ⊆ D` and a `C^{k+2}` minimal canonical isotropic surface `x` on
`Metric.ball p₀ r` with `gaussCurv x = K` and canonical signs `(1, if K p₀ < 0 then 1 else -1)`,
unique among all `C³` minimal canonical isotropic surfaces on `Metric.ball p₀ r` with
`gaussCurv y = K` up to a general Lorentz motion `Φ` (proper or non-proper) of `ℝ³₁`. -/
theorem bonnet_min_unique {k : ℕ∞} {K : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} (hDo : IsOpen D) (hp₀ : p₀ ∈ D)
    (hK : ContDiffOn ℝ (↑(k + 2)) K D) (hEq : SatisfiesMinNatEqOn K D) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧ ∃ x : (Fin 2 → ℝ) → Fin 3 → ℝ,
      IsCanonicalCoordsOn (↑(k + 2)) x (Metric.ball p₀ r) p₀ 1
        (if K p₀ < 0 then 1 else -1) ∧
      (∀ p ∈ Metric.ball p₀ r, meanCurv x p = 0 ∧ gaussCurv x p = K p) ∧
      ∀ (m : WithTop ℕ∞), (3 : WithTop ℕ∞) ≤ m →
        ∀ (y : (Fin 2 → ℝ) → Fin 3 → ℝ) (p₁ : Fin 2 → ℝ) (εy₁ εy₂ : ℝ),
          IsCanonicalCoordsOn m y (Metric.ball p₀ r) p₁ εy₁ εy₂ →
          (∀ p ∈ Metric.ball p₀ r, meanCurv y p = 0 ∧ gaussCurv y p = K p) →
          ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
            IsLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x p) := by
  let ε₁ : ℝ := 1
  let ε₂ : ℝ := if K p₀ < 0 then 1 else -1
  have hε₁ : ε₁ ^ 2 = 1 := one_pow 2
  have hε₂ : ε₂ ^ 2 = 1 := by simp only [ε₂]; split_ifs <;> norm_num
  have hEq0 : SatisfiesCMCNatEqOn 0 K D :=
    satisfiesMinNatEqOn_iff_satisfiesCMCNatEqOn_zero.mp hEq
  have hsign : (0 < (0 : ℝ) ^ 2 - K p₀ → ε₁ * ε₂ = 1) ∧
      ((0 : ℝ) ^ 2 - K p₀ < 0 → ε₁ * ε₂ = -1) := by
    refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩ <;> simp only [ε₁, ε₂, one_mul]
    · have hKneg : K p₀ < 0 := by linarith
      split_ifs; rfl
    · have hKpos : ¬ K p₀ < 0 := by linarith
      split_ifs; rfl
  obtain ⟨r, hr, hB_D, hF_pos, hF_cd, hH_cd, hNat, hHK_eq⟩ :=
    nat_eq_from_cmc_nat_eq hDo hp₀ hK hEq0 hsign
  let F : (Fin 2 → ℝ) → ℝ := fun q ↦ 1 / Real.sqrt |(0 : ℝ) ^ 2 - K q|
  obtain ⟨r₁, hr₁, hB₁_B₀, x, hcan, hprops⟩ :=
    bonnet_nat_eq_fh_aux Metric.isOpen_ball (Metric.mem_ball_self hr) hF_pos hF_cd hH_cd
      hε₁ hε₂ hNat
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (le_add_self : (2 : ℕ∞) ≤ k + 2)
  let B := Metric.ball p₀ r₁
  obtain ⟨hx_c, hcurv⟩ := const_meanCurv_from_aux hr hcan.1 hB₁_B₀ hHK_eq
    fun p hp ↦ let ⟨a, b, c, d, e, _⟩ := hprops p hp; ⟨a, b, c, d, e⟩
  refine ⟨r₁, hr₁, hB₁_B₀.trans hB_D, x, hcan, hcurv, fun m hm y p₁ εy₁ εy₂ hy hycurv ↦ ?_⟩
  obtain ⟨hy₀, hy_c, hcases⟩ := const_meanCurv_coeffs_and_signs hm hr₁
    (fun p hp ↦ hF_pos p (hB₁_B₀ hp)) (fun _ _ ↦ rfl) (fun p hp ↦ hHK_eq p (hB₁_B₀ hp))
    hε₁ hy hycurv
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨Φ, hΦ, heq⟩ := exists_proper_lorentzMotion_of_const_meanCurv hm h2_le_k2 hr₁
      hcan.1 hx_c hy₀.1 hy_c
    exact ⟨Φ, hΦ.isLorentzMotion, heq⟩
  · let x' : (Fin 2 → ℝ) → Fin 3 → ℝ := (fun v : Fin 3 → ℝ ↦ -v) ∘ x
    have hx'_iso : IsIsotropicSurfaceOn (↑(k + 2)) x' B :=
      isIsotropicSurfaceOn_comp_lorentzMotion hcan.1 neg_isNonProperLorentzMotion.isLorentzMotion
    have hx'_c : ∀ p ∈ B,
        coeffF x' p = F p ∧ coeffL x' p = -ε₁ ∧ coeffM x' p = F p * 0 ∧ coeffN x' p = -ε₂ :=
      fun p hp ↦ by
        obtain ⟨hFx, hLx, hMx, hNx⟩ := hx_c p hp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [coeffF_comp_nonProperLorentzMotion neg_isNonProperLorentzMotion, hFx]
        · rw [coeffL_comp_nonProperLorentzMotion neg_isNonProperLorentzMotion, hLx]
        · rw [coeffM_comp_nonProperLorentzMotion neg_isNonProperLorentzMotion, hMx]; ring
        · rw [coeffN_comp_nonProperLorentzMotion neg_isNonProperLorentzMotion, hNx]
    obtain ⟨Φ₁, hΦ₁, heq⟩ := exists_proper_lorentzMotion_of_const_meanCurv hm h2_le_k2 hr₁
      hx'_iso hx'_c hy₀.1 hy_c
    exact ⟨Φ₁ ∘ (fun v : Fin 3 → ℝ ↦ -v),
      hΦ₁.isLorentzMotion.comp neg_isNonProperLorentzMotion.isLorentzMotion,
      fun p hp ↦ heq p hp⟩

end MinimalNaturalEquation

end Papers.arxiv_2111_10599
