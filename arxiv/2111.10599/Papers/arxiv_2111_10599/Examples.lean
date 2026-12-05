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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2111_10599.NaturalEquation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Examples of Lorentz Surfaces, Canonical Coordinates, and Natural Equations

This module formalizes all six explicit examples in Section 5 of Kanchev, Kassabov, and
Milousheva (`arXiv:2111.10599`), proved under standard Lean axioms.

## Main declarations

- Minimal Enneper-type surfaces of the first and second kind: `ennp1`, `ennp1Domain`,
  `isIsotropicSurfaceOn_ennp1`, `isFirstKindOn_ennp1`, `isCanonicalCoordsOn_ennp1`,
  `satisfiesMinNatEqOn_ennp1`, `ennp2`, `ennp2Domain`, `isIsotropicSurfaceOn_ennp2`,
  `isSecondKindOn_ennp2`, `isCanonicalCoordsOn_ennp2`, `satisfiesMinNatEqOn_ennp2`.
- Non-general-type Lorentz sphere: `lorentzSphere`, `r31Inner_lorentzSphere_self`,
  `isIsotropicSurfaceOn_lorentzSphere`, `unitNormal_lorentzSphere`,
  `not_isGeneralTypeOn_lorentzSphere`, `not_isCanonicalCoordsOn_lorentzSphere`,
  `not_isCanonicalCoordsOn_comp_lorentzSphere`, `not_satisfiesCMCNatEqOn_lorentzSphere`.
- Pair of inequivalent CMC cylinders with `(H, K) = (1/2, 0)`: `cylnd1`, `cylnd2`,
  `isCanonicalCoordsOn_cylnd1`, `isCanonicalCoordsOn_cylnd2`, `satisfiesCMCNatEqOn_cylnd`,
  `cylnd1_cylnd2_not_equiv`, `cylnd1_cylnd2_not_properLorentzMotion`.
- Non-CMC hyperbolic Lorentz cone and its canonical reparametrization: `cone1`,
  `isIsotropicSurfaceOn_cone1`, `isFirstKindOn_cone1`, `cone1_not_canonical`,
  `cone1Scale`, `cone1CanonDomain`, `cone1CanonBase`, `cone1CoordInv`, `cone1CoordFwd`,
  `cone1Canon`, `isCanonicalCoordsOn_cone1Canon`, `satisfiesNatEqOn_cone1Canon`.

## Source correspondence

- Kanchev, Kassabov, Milousheva (`arXiv:2111.10599`), Section 5 (Examples 5.1–5.6).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_10599

open PseudoEuclidean (coordPartial coordPartialScalar secondPartial)

section Helpers

private lemma r31Inner_vec (a0 a1 a2 b0 b1 b2 : ℝ) :
    r31Inner ![a0, a1, a2] ![b0, b1, b2] = -a0 * b0 + a1 * b1 + a2 * b2 := by
  rw [r31Inner_apply]; rfl
private lemma r31Cross_vec (a0 a1 a2 b0 b1 b2 : ℝ) : r31Cross ![a0, a1, a2] ![b0, b1, b2] =
    ![a2 * b1 - a1 * b2, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0] := by
  ext i; fin_cases i
  exacts [r31Cross_apply_zero _ _, r31Cross_apply_one _ _, r31Cross_apply_two _ _]
private lemma smul_vec3 (c a0 a1 a2 : ℝ) : c • ![a0, a1, a2] = ![c * a0, c * a1, c * a2] := by
  ext i; fin_cases i <;> rfl
private lemma neg_vec3 (a0 a1 a2 : ℝ) : -(![a0, a1, a2] : Fin 3 → ℝ) = ![-a0, -a1, -a2] := by
  ext i; fin_cases i <;> rfl
private lemma vec3_ext {a0 a1 a2 b0 b1 b2 : ℝ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    (![a0, a1, a2] : Fin 3 → ℝ) = ![b0, b1, b2] := by rw [h0, h1, h2]
private lemma hasDerivAt_of_eq' {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hfg : ∀ t, f t = g t) (hg : HasDerivAt g g' t₀) (h' : g' = f') : HasDerivAt f f' t₀ :=
  h' ▸ (funext hfg) ▸ hg
private lemma hasDerivAt_cubic6 (a c d t : ℝ) :
    HasDerivAt (fun s ↦ (a * s ^ 3 + c * s + d) / 6) ((3 * a * t ^ 2 + c) / 6) t :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) ((((hasDerivAt_pow 3 t).const_mul a).fun_add
    ((hasDerivAt_id t).const_mul c)).add_const d |>.div_const 6) (by ring)
private lemma hasDerivAt_quad2 (a b c t : ℝ) :
    HasDerivAt (fun s ↦ (a * s ^ 2 + b * s + c) / 2) ((2 * a * t + b) / 2) t :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) ((((hasDerivAt_pow 2 t).const_mul a).fun_add
    ((hasDerivAt_id t).const_mul b)).add_const c |>.div_const 2) (by ring)
private lemma coordPartial_zero_of_hasDerivAt {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    {v0 v1 v2 : ℝ} (h0 : HasDerivAt (fun t ↦ x ![t, p 1] 0) v0 (p 0))
    (h1 : HasDerivAt (fun t ↦ x ![t, p 1] 1) v1 (p 0))
    (h2 : HasDerivAt (fun t ↦ x ![t, p 1] 2) v2 (p 0)) : coordPartial 0 x p = ![v0, v1, v2] :=
  HasDerivAt.coordPartial_eq
    (by simp_rw [update_fin2_zero]; rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption)
private lemma coordPartial_one_of_hasDerivAt {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    {v0 v1 v2 : ℝ} (h0 : HasDerivAt (fun t ↦ x ![p 0, t] 0) v0 (p 1))
    (h1 : HasDerivAt (fun t ↦ x ![p 0, t] 1) v1 (p 1))
    (h2 : HasDerivAt (fun t ↦ x ![p 0, t] 2) v2 (p 1)) : coordPartial 1 x p = ![v0, v1, v2] :=
  HasDerivAt.coordPartial_eq
    (by simp_rw [update_fin2_one]; rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption)
private lemma coordPartial_zero_of_const_u {f : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf : ∀ p t, f ![t, p 1] = f p) (p : Fin 2 → ℝ) : coordPartial 0 f p = 0 :=
  ((hasDerivAt_const (p 0) (f p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [update_fin2_zero, hf])).coordPartial_eq
private lemma secondPartial_eq_coordPartial_of_eq {x G : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (i j : Fin 2) (hG : ∀ q, coordPartial j x q = G q) (p : Fin 2 → ℝ) :
    secondPartial i j x p = coordPartial i G p := by
  rw [PseudoEuclidean.secondPartial_def, show coordPartial j x = G from funext hG]
private lemma contDiff_fin2_coord (i : Fin 2) : ContDiff ℝ ⊤ (fun p : Fin 2 → ℝ ↦ p i) :=
  (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
private lemma contDiff_fin3_of_coords {f0 f1 f2 : (Fin 2 → ℝ) → ℝ}
    (h0 : ContDiff ℝ ⊤ f0) (h1 : ContDiff ℝ ⊤ f1) (h2 : ContDiff ℝ ⊤ f2) :
    ContDiff ℝ ⊤ (fun p : Fin 2 → ℝ ↦ ![f0 p, f1 p, f2 p]) := by
  rw [contDiff_pi]; intro i; fin_cases i <;> assumption
private lemma differentiableAt_slice_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 1 f) (q : Fin 2 → ℝ) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update q i t)) (q i) := by
  have hupd : HasDerivAt (fun t ↦ Function.update q i t) (Pi.single i (1 : ℝ)) (q i) := by
    rw [hasDerivAt_pi]; intro j; by_cases hj : j = i
    · subst hj; exact hasDerivAt_of_eq' (fun t ↦ by simp [Function.update_self])
        (hasDerivAt_id (q j)) (by simp [Pi.single_eq_same])
    · exact hasDerivAt_of_eq' (fun t ↦ by simp [Function.update_of_ne hj])
        (hasDerivAt_const (q i) (q j)) (by simp [Pi.single_eq_of_ne hj])
  exact ((hf.differentiable (by simp) (Function.update q i (q i))).hasFDerivAt.comp_hasDerivAt
    (q i) hupd).differentiableAt
private lemma coordPartialScalar_mixed_congr_of_open {f g : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D) (hfg : ∀ q ∈ D, f q = g q) {p : Fin 2 → ℝ}
    (hp : p ∈ D) :
    coordPartialScalar 1 (coordPartialScalar 0 f) p =
      coordPartialScalar 1 (coordPartialScalar 0 g) p :=
  PseudoEuclidean.coordPartialScalar_congr_of_nhds (Filter.eventually_of_mem (hDo.mem_nhds hp)
    fun _ hq ↦ PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (Filter.eventually_of_mem (hDo.mem_nhds hq) hfg))
private lemma satisfiesMinNatEqOn_congr_of_open {K₁ K₂ : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D) (hK : ∀ q ∈ D, K₁ q = K₂ q)
    (h1 : SatisfiesMinNatEqOn K₁ D) : SatisfiesMinNatEqOn K₂ D := by
  intro p hp; obtain ⟨hne, heq⟩ := h1 p hp
  have hmix := coordPartialScalar_mixed_congr_of_open (f := fun q ↦ Real.log (Real.sqrt |K₁ q|))
    (g := fun q ↦ Real.log (Real.sqrt |K₂ q|)) hDo (fun q hq ↦ by rw [hK q hq]) hp
  rw [← hK p hp]; exact ⟨hne, by rw [← hmix]; exact heq⟩
private lemma satisfiesNatEqOn_congr_of_open {F₁ F₂ H₁ H₂ : (Fin 2 → ℝ) → ℝ}
    {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (hDo : IsOpen D)
    (hrect : IsCoordRectAround p₀ D) (hF : ∀ q ∈ D, F₁ q = F₂ q)
    (hH : ∀ q ∈ D, H₁ q = H₂ q) (h1 : SatisfiesNatEqOn F₁ H₁ D p₀ ε₁ ε₂) :
    SatisfiesNatEqOn F₂ H₂ D p₀ ε₁ ε₂ := by
  intro p hp; have hp1 := h1 p hp
  have hnhds : F₁ =ᶠ[𝓝 p] F₂ := Filter.eventually_of_mem (hDo.mem_nhds hp) hF
  have hL : coeffLFromFH F₁ H₁ p₀ ε₁ p = coeffLFromFH F₂ H₂ p₀ ε₁ p := by
    rw [coeffLFromFH_def, coeffLFromFH_def]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hm : ![p 0, s] ∈ D := ((hrect.2 p hp).2 s hs).1
    rw [hF _ hm, PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (Filter.eventually_of_mem (hDo.mem_nhds hm) hH)]
  have hN : coeffNFromFH F₁ H₁ p₀ ε₂ p = coeffNFromFH F₂ H₂ p₀ ε₂ p := by
    rw [coeffNFromFH_def, coeffNFromFH_def]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hm : ![s, p 1] ∈ D := ((hrect.2 p hp).1 s hs).1
    rw [hF _ hm, PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (Filter.eventually_of_mem (hDo.mem_nhds hm) hH)]
  rw [← hF p hp, ← hH p hp, ← PseudoEuclidean.coordPartialScalar_congr_of_nhds (i := 0) hnhds,
    ← PseudoEuclidean.coordPartialScalar_congr_of_nhds (i := 1) hnhds,
    ← coordPartialScalar_mixed_congr_of_open hDo hF hp, ← hL, ← hN]; exact hp1
private lemma hasDerivAt_sub_const_right (v t : ℝ) : HasDerivAt (fun s : ℝ ↦ s - v) 1 t :=
  (hasDerivAt_id t).sub_const v
private lemma hasDerivAt_const_sub_right (u t : ℝ) : HasDerivAt (fun s : ℝ ↦ u - s) (-1) t :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_const t u).fun_sub (hasDerivAt_id t)) (by ring)
private lemma hasDerivAt_add_const_right (v t : ℝ) : HasDerivAt (fun s : ℝ ↦ s + v) 1 t :=
  (hasDerivAt_id t).add_const v
private lemma hasDerivAt_const_add_right (u t : ℝ) : HasDerivAt (fun s : ℝ ↦ u + s) 1 t :=
  (hasDerivAt_id t).const_add u
private lemma pow4_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < x ^ 4 := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact sq_pos_of_pos (sq_pos_of_ne_zero hx)

end Helpers

section Example51

/-- Enneper-type minimal Lorentz surface of the first kind in $\mathbb{R}^3_1$. -/
noncomputable def ennp1 (p : Fin 2 → ℝ) : Fin 3 → ℝ := (1 / 6 : ℝ) •
  ![p 0 ^ 3 - p 1 ^ 3 + 3 * p 0 - 3 * p 1,
    -p 0 ^ 3 + p 1 ^ 3 + 3 * p 0 - 3 * p 1, 3 * p 0 ^ 2 - 3 * p 1 ^ 2]

/-- Definitional unfolding of `ennp1`. -/
theorem ennp1_def (p : Fin 2 → ℝ) : ennp1 p = (1 / 6 : ℝ) • ![p 0 ^ 3 - p 1 ^ 3 + 3 * p 0 - 3 * p 1,
    -p 0 ^ 3 + p 1 ^ 3 + 3 * p 0 - 3 * p 1, 3 * p 0 ^ 2 - 3 * p 1 ^ 2] := rfl

/-- Regular domain `{p | p 0 ≠ p 1}` where `coeffF ennp1 p > 0`. -/
def ennp1Domain : Set (Fin 2 → ℝ) := {p | p 0 ≠ p 1}

/-- Definitional unfolding of `ennp1Domain`. -/
theorem ennp1Domain_def : ennp1Domain = {p : Fin 2 → ℝ | p 0 ≠ p 1} := rfl

/-- Membership characterization for `ennp1Domain`. -/
@[simp, grind =]
theorem mem_ennp1Domain_iff {p : Fin 2 → ℝ} : p ∈ ennp1Domain ↔ p 0 ≠ p 1 := Iff.rfl

/-- `ennp1Domain` is open in `Fin 2 → ℝ`. -/
theorem isOpen_ennp1Domain : IsOpen ennp1Domain :=
  (isClosed_eq (continuous_apply 0) (continuous_apply 1)).isOpen_compl

/-- `ennp1` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_ennp1 : ContDiff ℝ ⊤ ennp1 := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  refine (contDiff_const (c := (1 / 6 : ℝ))).smul (contDiff_fin3_of_coords ?_ ?_ ?_)
  · exact (((h0.pow 3).sub (h1.pow 3)).add (contDiff_const.mul h0)).sub (contDiff_const.mul h1)
  · exact (((h0.pow 3).neg.add (h1.pow 3)).add (contDiff_const.mul h0)).sub (contDiff_const.mul h1)
  · exact (contDiff_const.mul (h0.pow 2)).sub (contDiff_const.mul (h1.pow 2))

/-- First coordinate partial derivative `∂_u ennp1`. -/
theorem coordPartial_zero_ennp1 (p : Fin 2 → ℝ) :
    coordPartial 0 ennp1 p = (1 / 2 : ℝ) • ![p 0 ^ 2 + 1, 1 - p 0 ^ 2, 2 * p 0] := by
  rw [smul_vec3]; exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_cubic6 1 3 (-p 1 ^ 3 - 3 * p 1) (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_cubic6 (-1) 3 (p 1 ^ 3 - 3 * p 1) (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_quad2 1 0 (-p 1 ^ 2) (p 0)) (by ring))

/-- Second coordinate partial derivative `∂_v ennp1`. -/
theorem coordPartial_one_ennp1 (p : Fin 2 → ℝ) :
    coordPartial 1 ennp1 p = (1 / 2 : ℝ) • ![-(p 1 ^ 2 + 1), p 1 ^ 2 - 1, -2 * p 1] := by
  rw [smul_vec3]; exact coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_cubic6 (-1) (-3) (p 0 ^ 3 + 3 * p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_cubic6 1 (-3) (-p 0 ^ 3 + 3 * p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp1_def]; ring)
      (hasDerivAt_quad2 (-1) 0 (p 0 ^ 2) (p 1)) (by ring))

/-- First fundamental form coefficient `E = 0` for `ennp1`. -/
theorem coeffE_ennp1 (p : Fin 2 → ℝ) : coeffE ennp1 p = 0 := by
  rw [coeffE_def, coordPartial_zero_ennp1, smul_vec3, r31Inner_vec]; ring

/-- First fundamental form coefficient `G = 0` for `ennp1`. -/
theorem coeffG_ennp1 (p : Fin 2 → ℝ) : coeffG ennp1 p = 0 := by
  rw [coeffG_def, coordPartial_one_ennp1, smul_vec3, r31Inner_vec]; ring

/-- First fundamental form coefficient `F = (u - v)^2 / 2` for `ennp1`. -/
theorem coeffF_ennp1 (p : Fin 2 → ℝ) : coeffF ennp1 p = (p 0 - p 1) ^ 2 / 2 := by
  rw [coeffF_def, coordPartial_zero_ennp1, coordPartial_one_ennp1, smul_vec3, smul_vec3,
    r31Inner_vec]; ring

/-- `ennp1` has isotropic coordinates on `ennp1Domain`. -/
theorem isIsotropicCoordsOn_ennp1 : IsIsotropicCoordsOn ennp1 ennp1Domain := fun p hp ↦
  ⟨coeffE_ennp1 p, coeffG_ennp1 p,
    by rw [coeffF_ennp1]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)) zero_lt_two⟩

/-- `ennp1` is a `C^⊤` isotropic Lorentz surface on `ennp1Domain`. -/
theorem isIsotropicSurfaceOn_ennp1 : IsIsotropicSurfaceOn ⊤ ennp1 ennp1Domain :=
  ⟨isOpen_ennp1Domain, contDiff_ennp1.contDiffOn, isIsotropicCoordsOn_ennp1⟩

/-- Second coordinate partial `∂_u ∂_u ennp1`. -/
theorem secondPartial_zero_zero_ennp1 (p : Fin 2 → ℝ) :
    secondPartial 0 0 ennp1 p = ![p 0, -p 0, 1] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 0 coordPartial_zero_ennp1]
  exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 1 0 1 (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 (-1) 0 1 (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp) ((hasDerivAt_id (p 0)).const_mul 1) (by ring))

/-- Mixed second partial `∂_u ∂_v ennp1 = 0`. -/
theorem secondPartial_zero_one_ennp1 (p : Fin 2 → ℝ) : secondPartial 0 1 ennp1 p = 0 := by
  rw [secondPartial_eq_coordPartial_of_eq 0 1 coordPartial_one_ennp1]
  exact coordPartial_zero_of_const_u (fun q t ↦ by simp) p

/-- Second coordinate partial `∂_v ∂_v ennp1`. -/
theorem secondPartial_one_one_ennp1 (p : Fin 2 → ℝ) :
    secondPartial 1 1 ennp1 p = ![-p 1, p 1, -1] := by
  rw [secondPartial_eq_coordPartial_of_eq 1 1 coordPartial_one_ennp1]
  exact coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 (-1) 0 (-1) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 1 0 (-1) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp) ((hasDerivAt_id (p 1)).const_mul (-1)) (by ring))

/-- Second fundamental form coefficient `L = 1` for `ennp1` on `ennp1Domain`. -/
theorem coeffL_ennp1 {p : Fin 2 → ℝ} (hp : p ∈ ennp1Domain) : coeffL ennp1 p = 1 := by
  rw [coeffL_def, unitNormal_isotropic isIsotropicCoordsOn_ennp1 hp, r31Inner_smul_right,
    coeffF_ennp1, secondPartial_zero_zero_ennp1, coordPartial_zero_ennp1, coordPartial_one_ennp1,
    smul_vec3, smul_vec3, r31Cross_vec, r31Inner_vec, one_div, ← div_eq_inv_mul,
    div_eq_iff (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp)) two_ne_zero)]; ring

/-- Second fundamental form coefficient `M = 0` for `ennp1` on `ennp1Domain`. -/
theorem coeffM_ennp1 {p : Fin 2 → ℝ} (_hp : p ∈ ennp1Domain) : coeffM ennp1 p = 0 := by
  rw [coeffM_def, secondPartial_zero_one_ennp1, r31Inner_zero_left]

/-- Second fundamental form coefficient `N = 1` for `ennp1` on `ennp1Domain`. -/
theorem coeffN_ennp1 {p : Fin 2 → ℝ} (hp : p ∈ ennp1Domain) : coeffN ennp1 p = 1 := by
  rw [coeffN_def, unitNormal_isotropic isIsotropicCoordsOn_ennp1 hp, r31Inner_smul_right,
    coeffF_ennp1, secondPartial_one_one_ennp1, coordPartial_zero_ennp1, coordPartial_one_ennp1,
    smul_vec3, smul_vec3, r31Cross_vec, r31Inner_vec, one_div, ← div_eq_inv_mul,
    div_eq_iff (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp)) two_ne_zero)]; ring

/-- Gauss curvature `K = -4 / (u - v)^4` for `ennp1` on `ennp1Domain`. -/
theorem gaussCurv_ennp1 {p : Fin 2 → ℝ} (hp : p ∈ ennp1Domain) :
    gaussCurv ennp1 p = -4 / (p 0 - p 1) ^ 4 := by
  have hne : p 0 - p 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [gaussCurv_isotropic isIsotropicCoordsOn_ennp1 hp (contDiff_ennp1.contDiffAt.of_le le_top),
    coeffM_ennp1 hp, coeffL_ennp1 hp, coeffN_ennp1 hp, coeffF_ennp1, div_eq_div_iff
      (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 2 hne) two_ne_zero)) (pow_ne_zero 4 hne)]; ring

/-- Mean curvature `H = 0` for `ennp1` on `ennp1Domain` (minimal surface). -/
theorem meanCurv_ennp1 {p : Fin 2 → ℝ} (hp : p ∈ ennp1Domain) : meanCurv ennp1 p = 0 := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_ennp1 hp (contDiff_ennp1.contDiffAt.of_le le_top),
    coeffM_ennp1 hp, zero_div]

/-- `ennp1` is a Lorentz surface of the first kind on `ennp1Domain`. -/
theorem isFirstKindOn_ennp1 : IsFirstKindOn ennp1 ennp1Domain := fun p hp ↦ by
  rw [meanCurv_ennp1 hp, gaussCurv_ennp1 hp]
  have h4 := pow4_pos_of_ne_zero (sub_ne_zero.mpr hp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_div, neg_neg]
  positivity

/-- `ennp1` is of general type on `ennp1Domain`. -/
theorem isGeneralTypeOn_ennp1 : IsGeneralTypeOn ennp1 ennp1Domain :=
  isFirstKindOn_ennp1.isGeneralTypeOn

/-- Coordinates `(u, v)` of `ennp1` are canonical with signs `(1, 1)` on `ennp1Domain`. -/
theorem isCanonicalCoordsOn_ennp1 {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp1Domain) :
    IsCanonicalCoordsOn ⊤ ennp1 ennp1Domain p₀ 1 1 :=
  ⟨isIsotropicSurfaceOn_ennp1, isGeneralTypeOn_ennp1, hp₀, one_pow 2, one_pow 2,
    fun _ hu ↦ coeffL_ennp1 hu, fun _ hv ↦ coeffN_ennp1 hv⟩

/-- Ball `Metric.ball p₀ (|p₀ 0 - p₀ 1| / 2)` avoids `u = v` when `p₀ ∈ ennp1Domain`. -/
theorem ball_subset_ennp1Domain {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp1Domain) :
    Metric.ball p₀ (|p₀ 0 - p₀ 1| / 2) ⊆ ennp1Domain := by
  intro q hq heq
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos (abs_pos.mpr (sub_ne_zero.mpr hp₀))),
    Fin.forall_fin_two, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hq
  rcases le_total (p₀ 0) (p₀ 1) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hq; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hq; linarith

/-- Canonical isotropic coordinates for `ennp1` on `Metric.ball p₀ (|p₀ 0 - p₀ 1| / 2)`. -/
theorem isCanonicalCoordsOn_ennp1_ball {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp1Domain) :
    IsCanonicalCoordsOn ⊤ ennp1 (Metric.ball p₀ (|p₀ 0 - p₀ 1| / 2)) p₀ 1 1 :=
  (isCanonicalCoordsOn_ennp1 hp₀).mono_of_mem Metric.isOpen_ball (ball_subset_ennp1Domain hp₀)
    (Metric.mem_ball_self (half_pos (abs_pos.mpr (sub_ne_zero.mpr hp₀))))

/-- Canonical coordinates for `ennp1` on any open `D ⊆ ennp1Domain` with `p₀ ∈ D`. -/
theorem isCanonicalCoordsOn_ennp1_of_subset {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} (hD : IsOpen D)
    (hsub : D ⊆ ennp1Domain) (hp₀ : p₀ ∈ D) : IsCanonicalCoordsOn ⊤ ennp1 D p₀ 1 1 :=
  (isCanonicalCoordsOn_ennp1 (hsub hp₀)).mono_of_mem hD hsub hp₀

/-- `gaussCurv ennp1` solves the minimal natural equation on `ennp1Domain`. -/
theorem satisfiesMinNatEqOn_gaussCurv_ennp1 :
    SatisfiesMinNatEqOn (gaussCurv ennp1) ennp1Domain := fun p hp ↦
  let hr : ℝ := |p 0 - p 1| / 2
  have hpos : 0 < hr := half_pos (abs_pos.mpr (sub_ne_zero.mpr hp))
  (min_nat_eq_forward le_top (isCanonicalCoordsOn_ennp1_ball hp) (isCoordRectAround_ball hpos)
    (fun _ hq ↦ meanCurv_ennp1 (ball_subset_ennp1Domain hp hq)) isLorentzMotion_id).1
    p (Metric.mem_ball_self hpos)

/-- `K(u, v) = -4 / (u - v)^4` solves the minimal natural equation on `ennp1Domain`. -/
theorem satisfiesMinNatEqOn_ennp1 : SatisfiesMinNatEqOn (fun p ↦ -4 / (p 0 - p 1) ^ 4)
    ennp1Domain := satisfiesMinNatEqOn_congr_of_open isOpen_ennp1Domain
  (fun _ hq ↦ gaussCurv_ennp1 hq) satisfiesMinNatEqOn_gaussCurv_ennp1

end Example51

section Example52

/-- Enneper-type minimal Lorentz surface of the second kind in $\mathbb{R}^3_1$. -/
noncomputable def ennp2 (p : Fin 2 → ℝ) : Fin 3 → ℝ := (1 / 6 : ℝ) •
  ![p 0 ^ 3 - p 1 ^ 3 + 3 * p 0 - 3 * p 1,
    -p 0 ^ 3 + p 1 ^ 3 + 3 * p 0 - 3 * p 1, 3 * p 0 ^ 2 + 3 * p 1 ^ 2]

/-- Definitional unfolding of `ennp2`. -/
theorem ennp2_def (p : Fin 2 → ℝ) : ennp2 p = (1 / 6 : ℝ) • ![p 0 ^ 3 - p 1 ^ 3 + 3 * p 0 - 3 * p 1,
    -p 0 ^ 3 + p 1 ^ 3 + 3 * p 0 - 3 * p 1, 3 * p 0 ^ 2 + 3 * p 1 ^ 2] := rfl

/-- Regular domain `{p | p 0 + p 1 ≠ 0}` where `coeffF ennp2 p > 0`. -/
def ennp2Domain : Set (Fin 2 → ℝ) := {p | p 0 + p 1 ≠ 0}

/-- Definitional unfolding of `ennp2Domain`. -/
theorem ennp2Domain_def : ennp2Domain = {p : Fin 2 → ℝ | p 0 + p 1 ≠ 0} := rfl

/-- Membership characterization for `ennp2Domain`. -/
@[simp, grind =]
theorem mem_ennp2Domain_iff {p : Fin 2 → ℝ} : p ∈ ennp2Domain ↔ p 0 + p 1 ≠ 0 := Iff.rfl

/-- `ennp2Domain` is open in `Fin 2 → ℝ`. -/
theorem isOpen_ennp2Domain : IsOpen ennp2Domain :=
  (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const).isOpen_compl

/-- `ennp2` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_ennp2 : ContDiff ℝ ⊤ ennp2 := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  refine (contDiff_const (c := (1 / 6 : ℝ))).smul (contDiff_fin3_of_coords ?_ ?_ ?_)
  · exact (((h0.pow 3).sub (h1.pow 3)).add (contDiff_const.mul h0)).sub (contDiff_const.mul h1)
  · exact (((h0.pow 3).neg.add (h1.pow 3)).add (contDiff_const.mul h0)).sub (contDiff_const.mul h1)
  · exact (contDiff_const.mul (h0.pow 2)).add (contDiff_const.mul (h1.pow 2))

/-- First coordinate partial derivative `∂_u ennp2`. -/
theorem coordPartial_zero_ennp2 (p : Fin 2 → ℝ) :
    coordPartial 0 ennp2 p = (1 / 2 : ℝ) • ![p 0 ^ 2 + 1, 1 - p 0 ^ 2, 2 * p 0] := by
  rw [smul_vec3]; exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_cubic6 1 3 (-p 1 ^ 3 - 3 * p 1) (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_cubic6 (-1) 3 (p 1 ^ 3 - 3 * p 1) (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_quad2 1 0 (p 1 ^ 2) (p 0)) (by ring))

/-- Second coordinate partial derivative `∂_v ennp2`. -/
theorem coordPartial_one_ennp2 (p : Fin 2 → ℝ) :
    coordPartial 1 ennp2 p = (1 / 2 : ℝ) • ![-(p 1 ^ 2 + 1), p 1 ^ 2 - 1, 2 * p 1] := by
  rw [smul_vec3]; exact coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_cubic6 (-1) (-3) (p 0 ^ 3 + 3 * p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_cubic6 1 (-3) (-p 0 ^ 3 + 3 * p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [ennp2_def]; ring)
      (hasDerivAt_quad2 1 0 (p 0 ^ 2) (p 1)) (by ring))

/-- First fundamental form coefficient `E = 0` for `ennp2`. -/
theorem coeffE_ennp2 (p : Fin 2 → ℝ) : coeffE ennp2 p = 0 := by
  rw [coeffE_def, coordPartial_zero_ennp2, smul_vec3, r31Inner_vec]; ring

/-- First fundamental form coefficient `G = 0` for `ennp2`. -/
theorem coeffG_ennp2 (p : Fin 2 → ℝ) : coeffG ennp2 p = 0 := by
  rw [coeffG_def, coordPartial_one_ennp2, smul_vec3, r31Inner_vec]; ring

/-- First fundamental form coefficient `F = (u + v)^2 / 2` for `ennp2`. -/
theorem coeffF_ennp2 (p : Fin 2 → ℝ) : coeffF ennp2 p = (p 0 + p 1) ^ 2 / 2 := by
  rw [coeffF_def, coordPartial_zero_ennp2, coordPartial_one_ennp2, smul_vec3, smul_vec3,
    r31Inner_vec]; ring

/-- `ennp2` has isotropic coordinates on `ennp2Domain`. -/
theorem isIsotropicCoordsOn_ennp2 : IsIsotropicCoordsOn ennp2 ennp2Domain := fun p hp ↦
  ⟨coeffE_ennp2 p, coeffG_ennp2 p,
    by rw [coeffF_ennp2]; exact div_pos (sq_pos_of_ne_zero hp) two_pos⟩

/-- `ennp2` is a `C^⊤` isotropic Lorentz surface on `ennp2Domain`. -/
theorem isIsotropicSurfaceOn_ennp2 : IsIsotropicSurfaceOn ⊤ ennp2 ennp2Domain :=
  ⟨isOpen_ennp2Domain, contDiff_ennp2.contDiffOn, isIsotropicCoordsOn_ennp2⟩

/-- Second coordinate partial `∂_u ∂_u ennp2`. -/
theorem secondPartial_zero_zero_ennp2 (p : Fin 2 → ℝ) :
    secondPartial 0 0 ennp2 p = ![p 0, -p 0, 1] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 0 coordPartial_zero_ennp2]
  exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 1 0 1 (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 (-1) 0 1 (p 0)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp) ((hasDerivAt_id (p 0)).const_mul 1) (by ring))

/-- Mixed second partial `∂_u ∂_v ennp2 = 0`. -/
theorem secondPartial_zero_one_ennp2 (p : Fin 2 → ℝ) : secondPartial 0 1 ennp2 p = 0 := by
  rw [secondPartial_eq_coordPartial_of_eq 0 1 coordPartial_one_ennp2]
  exact coordPartial_zero_of_const_u (fun q t ↦ by simp) p

/-- Second coordinate partial `∂_v ∂_v ennp2`. -/
theorem secondPartial_one_one_ennp2 (p : Fin 2 → ℝ) :
    secondPartial 1 1 ennp2 p = ![-p 1, p 1, 1] := by
  rw [secondPartial_eq_coordPartial_of_eq 1 1 coordPartial_one_ennp2]
  exact coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 (-1) 0 (-1) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring) (hasDerivAt_quad2 1 0 (-1) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp) ((hasDerivAt_id (p 1)).const_mul 1) (by ring))

/-- Second fundamental form coefficient `L = 1` for `ennp2` on `ennp2Domain`. -/
theorem coeffL_ennp2 {p : Fin 2 → ℝ} (hp : p ∈ ennp2Domain) : coeffL ennp2 p = 1 := by
  rw [coeffL_def, unitNormal_isotropic isIsotropicCoordsOn_ennp2 hp, r31Inner_smul_right,
    coeffF_ennp2, secondPartial_zero_zero_ennp2, coordPartial_zero_ennp2, coordPartial_one_ennp2,
    smul_vec3, smul_vec3, r31Cross_vec, r31Inner_vec, one_div, ← div_eq_inv_mul,
    div_eq_iff (div_ne_zero (pow_ne_zero 2 hp) two_ne_zero)]; ring

/-- Second fundamental form coefficient `M = 0` for `ennp2` on `ennp2Domain`. -/
theorem coeffM_ennp2 {p : Fin 2 → ℝ} (_hp : p ∈ ennp2Domain) : coeffM ennp2 p = 0 := by
  rw [coeffM_def, secondPartial_zero_one_ennp2, r31Inner_zero_left]

/-- Second fundamental form coefficient `N = -1` for `ennp2` on `ennp2Domain`. -/
theorem coeffN_ennp2 {p : Fin 2 → ℝ} (hp : p ∈ ennp2Domain) : coeffN ennp2 p = -1 := by
  rw [coeffN_def, unitNormal_isotropic isIsotropicCoordsOn_ennp2 hp, r31Inner_smul_right,
    coeffF_ennp2, secondPartial_one_one_ennp2, coordPartial_zero_ennp2, coordPartial_one_ennp2,
    smul_vec3, smul_vec3, r31Cross_vec, r31Inner_vec, one_div, ← div_eq_inv_mul,
    div_eq_iff (div_ne_zero (pow_ne_zero 2 hp) two_ne_zero)]; ring

/-- Gauss curvature `K = 4 / (u + v)^4` for `ennp2` on `ennp2Domain`. -/
theorem gaussCurv_ennp2 {p : Fin 2 → ℝ} (hp : p ∈ ennp2Domain) :
    gaussCurv ennp2 p = 4 / (p 0 + p 1) ^ 4 := by
  rw [gaussCurv_isotropic isIsotropicCoordsOn_ennp2 hp (contDiff_ennp2.contDiffAt.of_le le_top),
    coeffM_ennp2 hp, coeffL_ennp2 hp, coeffN_ennp2 hp, coeffF_ennp2, div_eq_div_iff
      (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 2 hp) two_ne_zero)) (pow_ne_zero 4 hp)]; ring

/-- Mean curvature `H = 0` for `ennp2` on `ennp2Domain` (minimal surface). -/
theorem meanCurv_ennp2 {p : Fin 2 → ℝ} (hp : p ∈ ennp2Domain) : meanCurv ennp2 p = 0 := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_ennp2 hp (contDiff_ennp2.contDiffAt.of_le le_top),
    coeffM_ennp2 hp, zero_div]

/-- `ennp2` is a Lorentz surface of the second kind on `ennp2Domain`. -/
theorem isSecondKindOn_ennp2 : IsSecondKindOn ennp2 ennp2Domain := fun p hp ↦ by
  rw [meanCurv_ennp2 hp, gaussCurv_ennp2 hp]
  have hpos : 0 < 4 / (p 0 + p 1) ^ 4 := div_pos (by norm_num) (pow4_pos_of_ne_zero hp)
  linarith

/-- `ennp2` is of general type on `ennp2Domain`. -/
theorem isGeneralTypeOn_ennp2 : IsGeneralTypeOn ennp2 ennp2Domain :=
  isSecondKindOn_ennp2.isGeneralTypeOn

/-- Coordinates `(u, v)` of `ennp2` are canonical with signs `(1, -1)` on `ennp2Domain`. -/
theorem isCanonicalCoordsOn_ennp2 {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp2Domain) :
    IsCanonicalCoordsOn ⊤ ennp2 ennp2Domain p₀ 1 (-1) :=
  ⟨isIsotropicSurfaceOn_ennp2, isGeneralTypeOn_ennp2, hp₀, one_pow 2, by norm_num,
    fun _ hu ↦ coeffL_ennp2 hu, fun _ hv ↦ coeffN_ennp2 hv⟩

/-- Ball `Metric.ball p₀ (|p₀ 0 + p₀ 1| / 2)` avoids `u + v = 0` when `p₀ ∈ ennp2Domain`. -/
theorem ball_subset_ennp2Domain {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp2Domain) :
    Metric.ball p₀ (|p₀ 0 + p₀ 1| / 2) ⊆ ennp2Domain := by
  intro q hq heq
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos (abs_pos.mpr hp₀)), Fin.forall_fin_two,
    Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hq
  rcases le_total (p₀ 0 + p₀ 1) 0 with hle | hle
  · rw [abs_of_nonpos hle] at hq; linarith
  · rw [abs_of_nonneg hle] at hq; linarith

/-- Canonical isotropic coordinates for `ennp2` on `Metric.ball p₀ (|p₀ 0 + p₀ 1| / 2)`. -/
theorem isCanonicalCoordsOn_ennp2_ball {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ ennp2Domain) :
    IsCanonicalCoordsOn ⊤ ennp2 (Metric.ball p₀ (|p₀ 0 + p₀ 1| / 2)) p₀ 1 (-1) :=
  (isCanonicalCoordsOn_ennp2 hp₀).mono_of_mem Metric.isOpen_ball (ball_subset_ennp2Domain hp₀)
    (Metric.mem_ball_self (half_pos (abs_pos.mpr hp₀)))

/-- Canonical coordinates for `ennp2` on any open `D ⊆ ennp2Domain` with `p₀ ∈ D`. -/
theorem isCanonicalCoordsOn_ennp2_of_subset {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ}
    (hD : IsOpen D) (hsub : D ⊆ ennp2Domain) (hp₀ : p₀ ∈ D) :
    IsCanonicalCoordsOn ⊤ ennp2 D p₀ 1 (-1) :=
  (isCanonicalCoordsOn_ennp2 (hsub hp₀)).mono_of_mem hD hsub hp₀

/-- `gaussCurv ennp2` solves the minimal natural equation on `ennp2Domain`. -/
theorem satisfiesMinNatEqOn_gaussCurv_ennp2 :
    SatisfiesMinNatEqOn (gaussCurv ennp2) ennp2Domain := by
  intro p hp; have hr : 0 < |p 0 + p 1| / 2 := half_pos (abs_pos.mpr hp)
  exact (min_nat_eq_forward le_top (isCanonicalCoordsOn_ennp2_ball hp) (isCoordRectAround_ball hr)
    (fun _ hq ↦ meanCurv_ennp2 (ball_subset_ennp2Domain hp hq)) isLorentzMotion_id).1
    p (Metric.mem_ball_self hr)

/-- `K(u, v) = 4 / (u + v)^4` solves the minimal natural equation on `ennp2Domain`. -/
theorem satisfiesMinNatEqOn_ennp2 :
    SatisfiesMinNatEqOn (fun p ↦ 4 / (p 0 + p 1) ^ 4) ennp2Domain :=
  satisfiesMinNatEqOn_congr_of_open isOpen_ennp2Domain (fun _ hq ↦ gaussCurv_ennp2 hq)
    satisfiesMinNatEqOn_gaussCurv_ennp2

end Example52

section Example53

/-- Lorentz sphere (de Sitter surface) in $\mathbb{R}^3_1$. -/
noncomputable def lorentzSphere (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (p 0 - p 1) / Real.cosh (p 0 + p 1),
    Real.cosh (p 0 - p 1) / Real.cosh (p 0 + p 1), Real.tanh (p 0 + p 1)]

/-- Definitional unfolding of `lorentzSphere`. -/
theorem lorentzSphere_def (p : Fin 2 → ℝ) : lorentzSphere p =
    ![Real.sinh (p 0 - p 1) / Real.cosh (p 0 + p 1),
      Real.cosh (p 0 - p 1) / Real.cosh (p 0 + p 1), Real.tanh (p 0 + p 1)] := rfl

/-- `lorentzSphere` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_lorentzSphere : ContDiff ℝ ⊤ lorentzSphere := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  have hsub := h0.sub h1; have hadd := h0.add h1
  have hch : ∀ p : Fin 2 → ℝ, Real.cosh (p 0 + p 1) ≠ 0 := fun _ ↦ (Real.cosh_pos _).ne'
  have hth : (fun p : Fin 2 → ℝ ↦ Real.tanh (p 0 + p 1)) =
      fun p ↦ Real.sinh (p 0 + p 1) / Real.cosh (p 0 + p 1) :=
    funext fun p ↦ Real.tanh_eq_sinh_div_cosh (x := p 0 + p 1)
  refine contDiff_fin3_of_coords (hsub.sinh.div hadd.cosh hch) (hsub.cosh.div hadd.cosh hch) ?_
  rw [hth]; exact hadd.sinh.div hadd.cosh hch

/-- `lorentzSphere` takes values in the unit pseudosphere `⟨x, x⟩ = 1`. -/
theorem r31Inner_lorentzSphere_self (p : Fin 2 → ℝ) :
    r31Inner (lorentzSphere p) (lorentzSphere p) = 1 := by
  rw [lorentzSphere_def, r31Inner_vec, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos _).ne']
  linear_combination Real.cosh_sq_sub_sinh_sq (p 0 - p 1) - Real.cosh_sq_sub_sinh_sq (p 0 + p 1)

/-- First coordinate partial derivative `∂_u lorentzSphere`. -/
theorem coordPartial_zero_lorentzSphere (p : Fin 2 → ℝ) : coordPartial 0 lorentzSphere p =
    (1 / Real.cosh (p 0 + p 1) ^ 2) • ![Real.cosh (2 * p 1), -Real.sinh (2 * p 1), 1] := by
  have hc0 : Real.cosh (p 0 + p 1) ≠ 0 := (Real.cosh_pos _).ne'
  rw [smul_vec3]; refine coordPartial_zero_of_hasDerivAt ?_ ?_ ?_
  · have hsub := Real.cosh_sub (p 0 + p 1) (p 0 - p 1)
    rw [show (p 0 + p 1) - (p 0 - p 1) = 2 * p 1 by ring] at hsub
    exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def])
      ((hasDerivAt_sub_const_right (p 1) (p 0)).sinh.fun_div
        (hasDerivAt_add_const_right (p 1) (p 0)).cosh hc0) (by rw [hsub]; ring)
  · have hsub := Real.sinh_sub (p 0 - p 1) (p 0 + p 1)
    rw [show (p 0 - p 1) - (p 0 + p 1) = -(2 * p 1) by ring, Real.sinh_neg] at hsub
    exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def])
      ((hasDerivAt_sub_const_right (p 1) (p 0)).cosh.fun_div
        (hasDerivAt_add_const_right (p 1) (p 0)).cosh hc0)
      (by linear_combination -hsub / Real.cosh (p 0 + p 1) ^ 2)
  · exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def, Real.tanh_eq_sinh_div_cosh])
      ((hasDerivAt_add_const_right (p 1) (p 0)).sinh.fun_div
        (hasDerivAt_add_const_right (p 1) (p 0)).cosh hc0)
      (by field_simp [hc0]; linear_combination Real.cosh_sq_sub_sinh_sq (p 0 + p 1))

/-- Second coordinate partial derivative `∂_v lorentzSphere`. -/
theorem coordPartial_one_lorentzSphere (p : Fin 2 → ℝ) : coordPartial 1 lorentzSphere p =
    (1 / Real.cosh (p 0 + p 1) ^ 2) • ![-Real.cosh (2 * p 0), -Real.sinh (2 * p 0), 1] := by
  have hc0 : Real.cosh (p 0 + p 1) ≠ 0 := (Real.cosh_pos _).ne'
  rw [smul_vec3]; refine coordPartial_one_of_hasDerivAt ?_ ?_ ?_
  · have hadd := Real.cosh_add (p 0 - p 1) (p 0 + p 1)
    rw [show (p 0 - p 1) + (p 0 + p 1) = 2 * p 0 by ring] at hadd
    exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def])
      ((hasDerivAt_const_sub_right (p 0) (p 1)).sinh.fun_div
        (hasDerivAt_const_add_right (p 0) (p 1)).cosh hc0) (by rw [hadd]; ring)
  · have hadd := Real.sinh_add (p 0 - p 1) (p 0 + p 1)
    rw [show (p 0 - p 1) + (p 0 + p 1) = 2 * p 0 by ring] at hadd
    exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def])
      ((hasDerivAt_const_sub_right (p 0) (p 1)).cosh.fun_div
        (hasDerivAt_const_add_right (p 0) (p 1)).cosh hc0) (by rw [hadd]; ring)
  · exact hasDerivAt_of_eq' (fun _ ↦ by simp [lorentzSphere_def, Real.tanh_eq_sinh_div_cosh])
      ((hasDerivAt_const_add_right (p 0) (p 1)).sinh.fun_div
        (hasDerivAt_const_add_right (p 0) (p 1)).cosh hc0)
      (by field_simp [hc0]; linear_combination Real.cosh_sq_sub_sinh_sq (p 0 + p 1))

/-- First fundamental form coefficient `E = 0` for `lorentzSphere`. -/
theorem coeffE_lorentzSphere (p : Fin 2 → ℝ) : coeffE lorentzSphere p = 0 := by
  rw [coeffE_def, coordPartial_zero_lorentzSphere, r31Inner_smul_left, r31Inner_smul_right,
    r31Inner_vec]
  linear_combination -(1 / Real.cosh (p 0 + p 1) ^ 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (2 * p 1)

/-- First fundamental form coefficient `G = 0` for `lorentzSphere`. -/
theorem coeffG_lorentzSphere (p : Fin 2 → ℝ) : coeffG lorentzSphere p = 0 := by
  rw [coeffG_def, coordPartial_one_lorentzSphere, r31Inner_smul_left, r31Inner_smul_right,
    r31Inner_vec]
  linear_combination -(1 / Real.cosh (p 0 + p 1) ^ 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (2 * p 0)

/-- First fundamental form coefficient `F = 2 / cosh^2(u + v)` for `lorentzSphere`. -/
theorem coeffF_lorentzSphere (p : Fin 2 → ℝ) :
    coeffF lorentzSphere p = 2 / Real.cosh (p 0 + p 1) ^ 2 := by
  rw [coeffF_def, coordPartial_zero_lorentzSphere, coordPartial_one_lorentzSphere,
    r31Inner_smul_left, r31Inner_smul_right, r31Inner_vec]
  have hadd := Real.cosh_add (2 * p 1) (2 * p 0)
  rw [show 2 * p 1 + 2 * p 0 = 2 * (p 0 + p 1) by ring, Real.cosh_two_mul] at hadd
  have hnum : -Real.cosh (2 * p 1) * -Real.cosh (2 * p 0) +
      -Real.sinh (2 * p 1) * -Real.sinh (2 * p 0) + 1 * 1 = 2 * Real.cosh (p 0 + p 1) ^ 2 := by
    linear_combination -hadd - Real.cosh_sq_sub_sinh_sq (p 0 + p 1)
  rw [hnum]; field_simp [(Real.cosh_pos _).ne']

/-- `lorentzSphere` has isotropic coordinates on `Set.univ`. -/
theorem isIsotropicCoordsOn_lorentzSphere : IsIsotropicCoordsOn lorentzSphere Set.univ :=
  fun p _ ↦ ⟨coeffE_lorentzSphere p, coeffG_lorentzSphere p, by
    rw [coeffF_lorentzSphere]; exact div_pos zero_lt_two (sq_pos_of_pos (Real.cosh_pos _))⟩

/-- `lorentzSphere` is a `C^⊤` isotropic Lorentz surface on `Set.univ`. -/
theorem isIsotropicSurfaceOn_lorentzSphere : IsIsotropicSurfaceOn ⊤ lorentzSphere Set.univ :=
  ⟨isOpen_univ, contDiff_lorentzSphere.contDiffOn, isIsotropicCoordsOn_lorentzSphere⟩

/-- Inward unit normal `unitNormal lorentzSphere p = -lorentzSphere p`. -/
theorem unitNormal_lorentzSphere (p : Fin 2 → ℝ) :
    unitNormal lorentzSphere p = -lorentzSphere p := by
  rw [unitNormal_isotropic isIsotropicCoordsOn_lorentzSphere (Set.mem_univ p),
    coeffF_lorentzSphere, coordPartial_zero_lorentzSphere, coordPartial_one_lorentzSphere,
    r31Cross_smul_left, r31Cross_smul_right, smul_smul, smul_smul, r31Cross_vec, smul_vec3,
    lorentzSphere_def, neg_vec3, Real.tanh_eq_sinh_div_cosh]
  have hc0 : Real.cosh (p 0 + p 1) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 := Real.sinh_sub (p 0 + p 1) (p 0 - p 1); have h2 := Real.sinh_add (p 0 + p 1) (p 0 - p 1)
  have h3 := Real.cosh_sub (p 0 + p 1) (p 0 - p 1); have h4 := Real.cosh_add (p 0 + p 1) (p 0 - p 1)
  have h5 := Real.sinh_add (2 * p 0) (2 * p 1)
  rw [show (p 0 + p 1) - (p 0 - p 1) = 2 * p 1 by ring] at h1 h3
  rw [show (p 0 + p 1) + (p 0 - p 1) = 2 * p 0 by ring] at h2 h4
  rw [show 2 * p 0 + 2 * p 1 = 2 * (p 0 + p 1) by ring, Real.sinh_two_mul] at h5
  refine vec3_ext ?_ ?_ ?_
  · rw [show 1 * -Real.sinh (2 * p 0) - -Real.sinh (2 * p 1) * 1 =
      Real.sinh (2 * p 1) - Real.sinh (2 * p 0) by ring, h1, h2]; field_simp [hc0]; ring
  · rw [show 1 * -Real.cosh (2 * p 0) - Real.cosh (2 * p 1) * 1 =
      -(Real.cosh (2 * p 0) + Real.cosh (2 * p 1)) by ring, h4, h3]; field_simp [hc0]; ring
  · rw [show Real.cosh (2 * p 1) * -Real.sinh (2 * p 0) -
      -Real.sinh (2 * p 1) * -Real.cosh (2 * p 0) = -(Real.sinh (2 * p 0) * Real.cosh (2 * p 1) +
        Real.cosh (2 * p 0) * Real.sinh (2 * p 1)) by ring, ← h5]; field_simp [hc0]

private lemma r31Inner_secondPartial_lorentzSphere (i j : Fin 2) (p : Fin 2 → ℝ) :
    r31Inner (secondPartial i j lorentzSphere p) (unitNormal lorentzSphere p) =
      r31Inner (coordPartial j lorentzSphere p) (coordPartial i lorentzSphere p) := by
  have hx1 := contDiff_lorentzSphere.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
  have h1 : ∀ q : Fin 2 → ℝ, r31Inner (coordPartial j lorentzSphere q) (lorentzSphere q) = 0 := by
    intro q; have hd := differentiableAt_slice_of_contDiff hx1 q j
    have h0 := coordPartialScalar_r31Inner j hd hd
    rw [show (fun r ↦ r31Inner (lorentzSphere r) (lorentzSphere r)) = fun _ ↦ (1 : ℝ) from
        funext r31Inner_lorentzSphere_self,
      PseudoEuclidean.coordPartialScalar_const, r31Inner_comm (lorentzSphere q)] at h0; linarith
  have hT : ContDiff ℝ 1 (coordPartial j lorentzSphere) := contDiffOn_univ.mp
    (contDiffOn_coordPartial isOpen_univ contDiff_lorentzSphere.contDiffOn le_top j)
  have h2 := coordPartialScalar_r31Inner i
    (differentiableAt_slice_of_contDiff hT p i) (differentiableAt_slice_of_contDiff hx1 p i)
  rw [show (fun r ↦ r31Inner (coordPartial j lorentzSphere r) (lorentzSphere r)) = fun _ ↦ (0 : ℝ)
        from funext h1, PseudoEuclidean.coordPartialScalar_const,
      ← PseudoEuclidean.secondPartial_def] at h2
  rw [unitNormal_lorentzSphere, r31Inner_neg_right]; linarith

/-- Second fundamental form coefficient `L = 0` for `lorentzSphere`. -/
theorem coeffL_lorentzSphere (p : Fin 2 → ℝ) : coeffL lorentzSphere p = 0 := by
  rw [coeffL_def, r31Inner_secondPartial_lorentzSphere, ← coeffE_def, coeffE_lorentzSphere]

/-- Second fundamental form coefficient `M = 2 / cosh^2(u + v)` for `lorentzSphere`. -/
theorem coeffM_lorentzSphere (p : Fin 2 → ℝ) :
    coeffM lorentzSphere p = 2 / Real.cosh (p 0 + p 1) ^ 2 := by
  rw [coeffM_def, r31Inner_secondPartial_lorentzSphere, r31Inner_comm, ← coeffF_def,
    coeffF_lorentzSphere]

/-- Second fundamental form coefficient `N = 0` for `lorentzSphere`. -/
theorem coeffN_lorentzSphere (p : Fin 2 → ℝ) : coeffN lorentzSphere p = 0 := by
  rw [coeffN_def, r31Inner_secondPartial_lorentzSphere, ← coeffG_def, coeffG_lorentzSphere]

/-- Gauss curvature `K = 1` for `lorentzSphere`. -/
theorem gaussCurv_lorentzSphere (p : Fin 2 → ℝ) : gaussCurv lorentzSphere p = 1 := by
  rw [gaussCurv_isotropic isIsotropicCoordsOn_lorentzSphere (Set.mem_univ p)
      (contDiff_lorentzSphere.contDiffAt.of_le le_top), coeffL_lorentzSphere,
    coeffN_lorentzSphere, coeffM_lorentzSphere, coeffF_lorentzSphere]
  field_simp [(Real.cosh_pos _).ne']; ring

/-- Mean curvature `H = 1` for `lorentzSphere`. -/
theorem meanCurv_lorentzSphere (p : Fin 2 → ℝ) : meanCurv lorentzSphere p = 1 := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_lorentzSphere (Set.mem_univ p)
      (contDiff_lorentzSphere.contDiffAt.of_le le_top), coeffM_lorentzSphere,
    coeffF_lorentzSphere]; field_simp [(Real.cosh_pos _).ne']

/-- `lorentzSphere` is not of general type on any nonempty set `U` (`H^2 - K = 0`). -/
theorem not_isGeneralTypeOn_lorentzSphere {U : Set (Fin 2 → ℝ)} (hU : U.Nonempty) :
    ¬ IsGeneralTypeOn lorentzSphere U := by
  obtain ⟨p, hp⟩ := hU; intro hgen; have hne := hgen p hp
  rw [meanCurv_lorentzSphere, gaussCurv_lorentzSphere] at hne; norm_num at hne

/-- `lorentzSphere` admits no canonical isotropic coordinates on any domain `D`. -/
theorem not_isCanonicalCoordsOn_lorentzSphere {n : WithTop ℕ∞} {D : Set (Fin 2 → ℝ)}
    {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} : ¬ IsCanonicalCoordsOn n lorentzSphere D p₀ ε₁ ε₂ :=
  fun h ↦ not_isGeneralTypeOn_lorentzSphere ⟨p₀, h.2.2.1⟩ h.2.1

/-- `lorentzSphere` admits no canonical isotropic coordinates after any `C^2` isotropic change `φ`.
-/
theorem not_isCanonicalCoordsOn_comp_lorentzSphere {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {Dtilde : Set (Fin 2 → ℝ)} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {q₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (hφ : ContDiffOn ℝ 2 φ Dtilde) :
    ¬ IsCanonicalCoordsOn n (lorentzSphere ∘ φ) Dtilde q₀ ε₁ ε₂ := by
  intro hcan; have h2 := hcan.of_le hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h2.1.1 q₀ h2.2.2.1
  have hB := h2.mono_of_mem Metric.isOpen_ball hball (Metric.mem_ball_self hr)
  have hx2 := isIsotropicSurfaceOn_lorentzSphere.of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
  have hmap : Set.MapsTo φ (Metric.ball q₀ r) Set.univ := fun _ _ ↦ Set.mem_univ _
  have hq0 : q₀ ∈ Metric.ball q₀ r := Metric.mem_ball_self hr
  refine hB.2.1 q₀ hq0 ?_
  rcases isotropic_coordChange_classification Metric.isOpen_ball
      (convex_ball q₀ r).isPreconnected (hφ.mono hball |>.of_le one_le_two) hmap hx2
      hB.1.2.2 with hdir | hsw
  · rw [meanCurv_comp_direct hx2 Metric.isOpen_ball (hφ.mono hball) hmap hdir hq0,
      gaussCurv_comp_direct hx2 Metric.isOpen_ball (hφ.mono hball) hmap hdir hq0,
      meanCurv_lorentzSphere, gaussCurv_lorentzSphere]; norm_num
  · rw [meanCurv_comp_swapped hx2 Metric.isOpen_ball (hφ.mono hball) hmap hsw hq0,
      gaussCurv_comp_swapped hx2 Metric.isOpen_ball (hφ.mono hball) hmap hsw hq0,
      meanCurv_lorentzSphere, gaussCurv_lorentzSphere]; norm_num

/-- `gaussCurv lorentzSphere` fails the CMC natural equation for `H₀ = 1` on any nonempty `U`. -/
theorem not_satisfiesCMCNatEqOn_lorentzSphere {U : Set (Fin 2 → ℝ)} (hU : U.Nonempty) :
    ¬ SatisfiesCMCNatEqOn 1 (gaussCurv lorentzSphere) U := by
  obtain ⟨p, hp⟩ := hU; intro hcmc
  have hne := (hcmc p hp).1; rw [gaussCurv_lorentzSphere] at hne; norm_num at hne

end Example53

section Examples54And55

/-- Lorentz cylinder in $\mathbb{R}^3_1$ in canonical isotropic coordinates. -/
noncomputable def cylnd1 (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 - p 1, Real.cos (p 0 + p 1), Real.sin (p 0 + p 1)]

/-- Definitional unfolding of `cylnd1`. -/
theorem cylnd1_def (p : Fin 2 → ℝ) :
    cylnd1 p = ![p 0 - p 1, Real.cos (p 0 + p 1), Real.sin (p 0 + p 1)] := rfl

/-- `cylnd1` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_cylnd1 : ContDiff ℝ ⊤ cylnd1 := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  exact contDiff_fin3_of_coords (h0.sub h1) (Real.contDiff_cos.comp (h0.add h1))
    (Real.contDiff_sin.comp (h0.add h1))

/-- First coordinate partial derivative `∂_u cylnd1`. -/
theorem coordPartial_zero_cylnd1 (p : Fin 2 → ℝ) :
    coordPartial 0 cylnd1 p = ![1, -Real.sin (p 0 + p 1), Real.cos (p 0 + p 1)] :=
  coordPartial_zero_of_hasDerivAt (hasDerivAt_sub_const_right (p 1) (p 0))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_add_const_right (p 1) (p 0)).cos) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_add_const_right (p 1) (p 0)).sin) (by ring))

/-- Second coordinate partial derivative `∂_v cylnd1`. -/
theorem coordPartial_one_cylnd1 (p : Fin 2 → ℝ) :
    coordPartial 1 cylnd1 p = ![-1, -Real.sin (p 0 + p 1), Real.cos (p 0 + p 1)] :=
  coordPartial_one_of_hasDerivAt (hasDerivAt_const_sub_right (p 0) (p 1))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_const_add_right (p 0) (p 1)).cos) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_const_add_right (p 0) (p 1)).sin) (by ring))

/-- First fundamental form coefficient `E = 0` for `cylnd1`. -/
theorem coeffE_cylnd1 (p : Fin 2 → ℝ) : coeffE cylnd1 p = 0 := by
  rw [coeffE_def, coordPartial_zero_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- First fundamental form coefficient `G = 0` for `cylnd1`. -/
theorem coeffG_cylnd1 (p : Fin 2 → ℝ) : coeffG cylnd1 p = 0 := by
  rw [coeffG_def, coordPartial_one_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- First fundamental form coefficient `F = 2` for `cylnd1`. -/
theorem coeffF_cylnd1 (p : Fin 2 → ℝ) : coeffF cylnd1 p = 2 := by
  rw [coeffF_def, coordPartial_zero_cylnd1, coordPartial_one_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- `cylnd1` has isotropic coordinates on `Set.univ`. -/
theorem isIsotropicCoordsOn_cylnd1 : IsIsotropicCoordsOn cylnd1 Set.univ := fun p _ ↦
  ⟨coeffE_cylnd1 p, coeffG_cylnd1 p, by rw [coeffF_cylnd1]; norm_num⟩

/-- `cylnd1` is a `C^⊤` isotropic Lorentz surface on `Set.univ`. -/
theorem isIsotropicSurfaceOn_cylnd1 : IsIsotropicSurfaceOn ⊤ cylnd1 Set.univ :=
  ⟨isOpen_univ, contDiff_cylnd1.contDiffOn, isIsotropicCoordsOn_cylnd1⟩

/-- Second coordinate partial `∂_u ∂_u cylnd1`. -/
theorem secondPartial_zero_zero_cylnd1 (p : Fin 2 → ℝ) :
    secondPartial 0 0 cylnd1 p = ![0, -Real.cos (p 0 + p 1), -Real.sin (p 0 + p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 0 coordPartial_zero_cylnd1]
  exact coordPartial_zero_of_hasDerivAt (hasDerivAt_const (p 0) 1)
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_add_const_right _ _).sin.fun_neg (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_add_const_right _ _).cos (by ring))

/-- Mixed second partial `∂_u ∂_v cylnd1`. -/
theorem secondPartial_zero_one_cylnd1 (p : Fin 2 → ℝ) :
    secondPartial 0 1 cylnd1 p = ![0, -Real.cos (p 0 + p 1), -Real.sin (p 0 + p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 1 coordPartial_one_cylnd1]
  exact coordPartial_zero_of_hasDerivAt (hasDerivAt_const (p 0) (-1))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_add_const_right _ _).sin.fun_neg (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_add_const_right _ _).cos (by ring))

/-- Second coordinate partial `∂_v ∂_v cylnd1`. -/
theorem secondPartial_one_one_cylnd1 (p : Fin 2 → ℝ) :
    secondPartial 1 1 cylnd1 p = ![0, -Real.cos (p 0 + p 1), -Real.sin (p 0 + p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 1 1 coordPartial_one_cylnd1]
  exact coordPartial_one_of_hasDerivAt (hasDerivAt_const (p 1) (-1))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_add_right _ _).sin.fun_neg (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_add_right _ _).cos (by ring))

private lemma unitNormal_cylnd1 (p : Fin 2 → ℝ) :
    unitNormal cylnd1 p = ![0, -Real.cos (p 0 + p 1), -Real.sin (p 0 + p 1)] := by
  rw [unitNormal_isotropic isIsotropicCoordsOn_cylnd1 (Set.mem_univ p), coeffF_cylnd1,
    coordPartial_zero_cylnd1, coordPartial_one_cylnd1, r31Cross_vec, smul_vec3]
  exact vec3_ext (by ring) (by ring) (by ring)

/-- Second fundamental form coefficient `L = 1` for `cylnd1`. -/
theorem coeffL_cylnd1 (p : Fin 2 → ℝ) : coeffL cylnd1 p = 1 := by
  rw [coeffL_def, secondPartial_zero_zero_cylnd1, unitNormal_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- Second fundamental form coefficient `M = 1` for `cylnd1`. -/
theorem coeffM_cylnd1 (p : Fin 2 → ℝ) : coeffM cylnd1 p = 1 := by
  rw [coeffM_def, secondPartial_zero_one_cylnd1, unitNormal_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- Second fundamental form coefficient `N = 1` for `cylnd1`. -/
theorem coeffN_cylnd1 (p : Fin 2 → ℝ) : coeffN cylnd1 p = 1 := by
  rw [coeffN_def, secondPartial_one_one_cylnd1, unitNormal_cylnd1, r31Inner_vec]
  linear_combination Real.sin_sq_add_cos_sq (p 0 + p 1)

/-- Gauss curvature `K = 0` for `cylnd1`. -/
theorem gaussCurv_cylnd1 (p : Fin 2 → ℝ) : gaussCurv cylnd1 p = 0 := by
  rw [gaussCurv_isotropic isIsotropicCoordsOn_cylnd1 (Set.mem_univ p)
      (contDiff_cylnd1.contDiffAt.of_le le_top), coeffM_cylnd1, coeffL_cylnd1, coeffN_cylnd1,
    coeffF_cylnd1]; norm_num

/-- Mean curvature `H = 1 / 2` for `cylnd1`. -/
theorem meanCurv_cylnd1 (p : Fin 2 → ℝ) : meanCurv cylnd1 p = 1 / 2 := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_cylnd1 (Set.mem_univ p)
      (contDiff_cylnd1.contDiffAt.of_le le_top), coeffM_cylnd1, coeffF_cylnd1]

/-- `cylnd1` is a Lorentz surface of the first kind on `Set.univ`. -/
theorem isFirstKindOn_cylnd1 : IsFirstKindOn cylnd1 Set.univ := fun p _ ↦ by
  rw [meanCurv_cylnd1, gaussCurv_cylnd1]; norm_num

/-- `(u, v)` are canonical isotropic coordinates for `cylnd1` on `Set.univ` with signs `(1, 1)`. -/
theorem isCanonicalCoordsOn_cylnd1 (p₀ : Fin 2 → ℝ) :
    IsCanonicalCoordsOn ⊤ cylnd1 Set.univ p₀ 1 1 :=
  ⟨isIsotropicSurfaceOn_cylnd1, isFirstKindOn_cylnd1.isGeneralTypeOn, Set.mem_univ p₀,
    one_pow 2, one_pow 2, fun _ _ ↦ coeffL_cylnd1 _, fun _ _ ↦ coeffN_cylnd1 _⟩

/-- Hyperbolic Lorentz cylinder in $\mathbb{R}^3_1$ in canonical isotropic coordinates. -/
noncomputable def cylnd2 (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (p 0 - p 1), Real.cosh (p 0 - p 1), p 0 + p 1]

/-- Definitional unfolding of `cylnd2`. -/
theorem cylnd2_def (p : Fin 2 → ℝ) :
    cylnd2 p = ![Real.sinh (p 0 - p 1), Real.cosh (p 0 - p 1), p 0 + p 1] := rfl

/-- `cylnd2` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_cylnd2 : ContDiff ℝ ⊤ cylnd2 := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  exact contDiff_fin3_of_coords (h0.sub h1).sinh (h0.sub h1).cosh (h0.add h1)

/-- First coordinate partial derivative `∂_u cylnd2`. -/
theorem coordPartial_zero_cylnd2 (p : Fin 2 → ℝ) :
    coordPartial 0 cylnd2 p = ![Real.cosh (p 0 - p 1), Real.sinh (p 0 - p 1), 1] :=
  coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).sinh (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).cosh (by ring))
    (hasDerivAt_add_const_right (p 1) (p 0))

/-- Second coordinate partial derivative `∂_v cylnd2`. -/
theorem coordPartial_one_cylnd2 (p : Fin 2 → ℝ) :
    coordPartial 1 cylnd2 p = ![-Real.cosh (p 0 - p 1), -Real.sinh (p 0 - p 1), 1] :=
  coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_sub_right _ _).sinh (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_sub_right _ _).cosh (by ring))
    (hasDerivAt_const_add_right (p 0) (p 1))

/-- First fundamental form coefficient `E = 0` for `cylnd2`. -/
theorem coeffE_cylnd2 (p : Fin 2 → ℝ) : coeffE cylnd2 p = 0 := by
  rw [coeffE_def, coordPartial_zero_cylnd2, r31Inner_vec]
  linear_combination -Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- First fundamental form coefficient `G = 0` for `cylnd2`. -/
theorem coeffG_cylnd2 (p : Fin 2 → ℝ) : coeffG cylnd2 p = 0 := by
  rw [coeffG_def, coordPartial_one_cylnd2, r31Inner_vec]
  linear_combination -Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- First fundamental form coefficient `F = 2` for `cylnd2`. -/
theorem coeffF_cylnd2 (p : Fin 2 → ℝ) : coeffF cylnd2 p = 2 := by
  rw [coeffF_def, coordPartial_zero_cylnd2, coordPartial_one_cylnd2, r31Inner_vec]
  linear_combination Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- `cylnd2` has isotropic coordinates on `Set.univ`. -/
theorem isIsotropicCoordsOn_cylnd2 : IsIsotropicCoordsOn cylnd2 Set.univ := fun p _ ↦
  ⟨coeffE_cylnd2 p, coeffG_cylnd2 p, by rw [coeffF_cylnd2]; norm_num⟩

/-- `cylnd2` is a `C^⊤` isotropic Lorentz surface on `Set.univ`. -/
theorem isIsotropicSurfaceOn_cylnd2 : IsIsotropicSurfaceOn ⊤ cylnd2 Set.univ :=
  ⟨isOpen_univ, contDiff_cylnd2.contDiffOn, isIsotropicCoordsOn_cylnd2⟩

/-- Second coordinate partial `∂_u ∂_u cylnd2`. -/
theorem secondPartial_zero_zero_cylnd2 (p : Fin 2 → ℝ) :
    secondPartial 0 0 cylnd2 p = ![Real.sinh (p 0 - p 1), Real.cosh (p 0 - p 1), 0] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 0 coordPartial_zero_cylnd2]
  exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).cosh (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).sinh (by ring))
    (hasDerivAt_const (p 0) 1)

/-- Mixed second partial `∂_u ∂_v cylnd2`. -/
theorem secondPartial_zero_one_cylnd2 (p : Fin 2 → ℝ) :
    secondPartial 0 1 cylnd2 p = ![-Real.sinh (p 0 - p 1), -Real.cosh (p 0 - p 1), 0] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 1 coordPartial_one_cylnd2]
  exact coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).cosh.fun_neg (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_sub_const_right _ _).sinh.fun_neg (by ring))
    (hasDerivAt_const (p 0) 1)

/-- Second coordinate partial `∂_v ∂_v cylnd2`. -/
theorem secondPartial_one_one_cylnd2 (p : Fin 2 → ℝ) :
    secondPartial 1 1 cylnd2 p = ![Real.sinh (p 0 - p 1), Real.cosh (p 0 - p 1), 0] := by
  rw [secondPartial_eq_coordPartial_of_eq 1 1 coordPartial_one_cylnd2]
  exact coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_sub_right _ _).cosh.fun_neg (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ rfl) (hasDerivAt_const_sub_right _ _).sinh.fun_neg (by ring))
    (hasDerivAt_const (p 1) 1)

private lemma unitNormal_cylnd2 (p : Fin 2 → ℝ) :
    unitNormal cylnd2 p = ![-Real.sinh (p 0 - p 1), -Real.cosh (p 0 - p 1), 0] := by
  rw [unitNormal_isotropic isIsotropicCoordsOn_cylnd2 (Set.mem_univ p), coeffF_cylnd2,
    coordPartial_zero_cylnd2, coordPartial_one_cylnd2, r31Cross_vec, smul_vec3]
  refine vec3_ext (by ring) (by ring) (by ring)

/-- Second fundamental form coefficient `L = -1` for `cylnd2`. -/
theorem coeffL_cylnd2 (p : Fin 2 → ℝ) : coeffL cylnd2 p = -1 := by
  rw [coeffL_def, secondPartial_zero_zero_cylnd2, unitNormal_cylnd2, r31Inner_vec]
  linear_combination -Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Second fundamental form coefficient `M = 1` for `cylnd2`. -/
theorem coeffM_cylnd2 (p : Fin 2 → ℝ) : coeffM cylnd2 p = 1 := by
  rw [coeffM_def, secondPartial_zero_one_cylnd2, unitNormal_cylnd2, r31Inner_vec]
  linear_combination Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Second fundamental form coefficient `N = -1` for `cylnd2`. -/
theorem coeffN_cylnd2 (p : Fin 2 → ℝ) : coeffN cylnd2 p = -1 := by
  rw [coeffN_def, secondPartial_one_one_cylnd2, unitNormal_cylnd2, r31Inner_vec]
  linear_combination -Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Gauss curvature `K = 0` for `cylnd2`. -/
theorem gaussCurv_cylnd2 (p : Fin 2 → ℝ) : gaussCurv cylnd2 p = 0 := by
  rw [gaussCurv_isotropic isIsotropicCoordsOn_cylnd2 (Set.mem_univ p)
      (contDiff_cylnd2.contDiffAt.of_le le_top), coeffM_cylnd2, coeffL_cylnd2, coeffN_cylnd2,
    coeffF_cylnd2]; norm_num

/-- Mean curvature `H = 1 / 2` for `cylnd2`. -/
theorem meanCurv_cylnd2 (p : Fin 2 → ℝ) : meanCurv cylnd2 p = 1 / 2 := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_cylnd2 (Set.mem_univ p)
      (contDiff_cylnd2.contDiffAt.of_le le_top), coeffM_cylnd2, coeffF_cylnd2]

/-- `cylnd2` is a Lorentz surface of the first kind on `Set.univ`. -/
theorem isFirstKindOn_cylnd2 : IsFirstKindOn cylnd2 Set.univ := fun p _ ↦ by
  rw [meanCurv_cylnd2, gaussCurv_cylnd2]; norm_num

/-- `(u, v)` are canonical coordinates for `cylnd2` on `Set.univ` with signs `(-1, -1)`. -/
theorem isCanonicalCoordsOn_cylnd2 (p₀ : Fin 2 → ℝ) :
    IsCanonicalCoordsOn ⊤ cylnd2 Set.univ p₀ (-1) (-1) :=
  ⟨isIsotropicSurfaceOn_cylnd2, isFirstKindOn_cylnd2.isGeneralTypeOn, Set.mem_univ p₀,
    by norm_num, by norm_num, fun _ _ ↦ coeffL_cylnd2 _, fun _ _ ↦ coeffN_cylnd2 _⟩

/-- The trivial zero function `K = 0` solves the CMC natural equation for `H₀ = 1 / 2`. -/
theorem satisfiesCMCNatEqOn_cylnd : SatisfiesCMCNatEqOn (1 / 2 : ℝ) (fun _ ↦ 0) Set.univ := by
  intro p _; refine ⟨by norm_num, ?_⟩; simp only [sub_zero]
  have h0 : coordPartialScalar 0 (fun _ : Fin 2 → ℝ ↦ Real.log (Real.sqrt |(1 / 2 : ℝ) ^ 2|)) =
      fun _ ↦ 0 := funext fun _ ↦ PseudoEuclidean.coordPartialScalar_const _ _ _
  rw [h0, PseudoEuclidean.coordPartialScalar_const _ _ _, mul_zero]

/-- `gaussCurv cylnd1` solves the CMC natural equation for `H₀ = 1 / 2` on `Set.univ`. -/
theorem satisfiesCMCNatEqOn_gaussCurv_cylnd1 :
    SatisfiesCMCNatEqOn (1 / 2 : ℝ) (gaussCurv cylnd1) Set.univ :=
  (cmc_nat_eq_formulas le_top (isCanonicalCoordsOn_cylnd1 0) (isCoordRectAround_univ 0)
    fun p _ ↦ meanCurv_cylnd1 p).2

/-- `gaussCurv cylnd2` solves the CMC natural equation for `H₀ = 1 / 2` on `Set.univ`. -/
theorem satisfiesCMCNatEqOn_gaussCurv_cylnd2 :
    SatisfiesCMCNatEqOn (1 / 2 : ℝ) (gaussCurv cylnd2) Set.univ :=
  (cmc_nat_eq_formulas le_top (isCanonicalCoordsOn_cylnd2 0) (isCoordRectAround_univ 0)
    fun p _ ↦ meanCurv_cylnd2 p).2

/-- `cylnd1` and `cylnd2` cannot be identified on any nonempty open preconnected `U` by any
`C^2` map `φ` and proper Lorentz motion `Φ`. -/
theorem cylnd1_cylnd2_not_equiv {U : Set (Fin 2 → ℝ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hUne : U.Nonempty) {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsProperLorentzMotion Φ) :
    ¬ ∀ q ∈ U, cylnd2 q = Φ (cylnd1 (φ q)) :=
  cmc_two_surfaces_not_equiv le_top le_top isPreconnected_univ (by norm_num)
    (isCanonicalCoordsOn_cylnd1 0) (isCanonicalCoordsOn_cylnd2 0)
    (fun p _ ↦ meanCurv_cylnd1 p) (fun p _ ↦ meanCurv_cylnd2 p)
    hUo hUc hUne (Set.subset_univ U) hφ (Set.mapsTo_univ φ U) hΦ

/-- `cylnd2` cannot be obtained from `cylnd1` by any proper Lorentz motion of $\mathbb{R}^3_1$. -/
theorem cylnd1_cylnd2_not_properLorentzMotion :
    ¬ ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsProperLorentzMotion Φ ∧ ∀ p : Fin 2 → ℝ, cylnd2 p = Φ (cylnd1 p) := by
  rintro ⟨Φ, hΦ, heq⟩
  exact cylnd1_cylnd2_not_equiv isOpen_univ isPreconnected_univ ⟨0, Set.mem_univ 0⟩
    contDiff_id.contDiffOn hΦ (fun q _ ↦ heq q)

end Examples54And55

section Example56

/-- Hyperbolic Lorentz cone in $\mathbb{R}^3_1$ in non-canonical isotropic coordinates. -/
noncomputable def cone1 (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp ((p 0 + p 1) / 2) * Real.sinh (p 0 - p 1),
    Real.sqrt 3 * Real.exp ((p 0 + p 1) / 2),
    Real.exp ((p 0 + p 1) / 2) * Real.cosh (p 0 - p 1)]

/-- Definitional unfolding of `cone1`. -/
theorem cone1_def (p : Fin 2 → ℝ) : cone1 p =
    ![Real.exp ((p 0 + p 1) / 2) * Real.sinh (p 0 - p 1),
      Real.sqrt 3 * Real.exp ((p 0 + p 1) / 2),
      Real.exp ((p 0 + p 1) / 2) * Real.cosh (p 0 - p 1)] := rfl

/-- `cone1` is `C^⊤` on `Fin 2 → ℝ`. -/
theorem contDiff_cone1 : ContDiff ℝ ⊤ cone1 := by
  have h0 := contDiff_fin2_coord 0; have h1 := contDiff_fin2_coord 1
  have hexp : ContDiff ℝ ⊤ (fun p : Fin 2 → ℝ ↦ Real.exp ((p 0 + p 1) / 2)) :=
    ((h0.add h1).div_const 2).exp
  exact contDiff_fin3_of_coords (hexp.mul (h0.sub h1).sinh) (contDiff_const.mul hexp)
    (hexp.mul (h0.sub h1).cosh)

private lemma hasDerivAt_exp_half_left (u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp ((t + v) / 2)) ((1 / 2 : ℝ) * Real.exp ((u + v) / 2)) u :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) (((hasDerivAt_add_const_right v u).div_const 2).exp) (by ring)
private lemma hasDerivAt_exp_half_right (u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp ((u + t) / 2)) ((1 / 2 : ℝ) * Real.exp ((u + v) / 2)) v :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) (((hasDerivAt_const_add_right u v).div_const 2).exp) (by ring)
private lemma hasDerivAt_cone1_u (a b u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp ((t + v) / 2) * (a * Real.sinh (t - v) + b * Real.cosh (t - v)))
      (Real.exp ((u + v) / 2) *
        ((a / 2 + b) * Real.sinh (u - v) + (b / 2 + a) * Real.cosh (u - v))) u :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_exp_half_left u v).fun_mul
    (((hasDerivAt_sub_const_right v u).sinh.const_mul a).fun_add
      ((hasDerivAt_sub_const_right v u).cosh.const_mul b))) (by ring)
private lemma hasDerivAt_cone1_v (a b u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp ((u + t) / 2) * (a * Real.sinh (u - t) + b * Real.cosh (u - t)))
      (Real.exp ((u + v) / 2) *
        ((a / 2 - b) * Real.sinh (u - v) + (b / 2 - a) * Real.cosh (u - v))) v :=
  hasDerivAt_of_eq' (fun _ ↦ rfl) ((hasDerivAt_exp_half_right u v).fun_mul
    (((hasDerivAt_const_sub_right u v).sinh.const_mul a).fun_add
      ((hasDerivAt_const_sub_right u v).cosh.const_mul b))) (by ring)

/-- First coordinate partial derivative `∂_u cone1`. -/
theorem coordPartial_zero_cone1 (p : Fin 2 → ℝ) :
    coordPartial 0 cone1 p = Real.exp ((p 0 + p 1) / 2) •
      ![(1 / 2) * Real.sinh (p 0 - p 1) + Real.cosh (p 0 - p 1), Real.sqrt 3 / 2,
        (1 / 2) * Real.cosh (p 0 - p 1) + Real.sinh (p 0 - p 1)] := by
  rw [smul_vec3]; refine coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def]) (hasDerivAt_cone1_u 1 0 (p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def])
      ((hasDerivAt_exp_half_left (p 0) (p 1)).const_mul (Real.sqrt 3)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def]) (hasDerivAt_cone1_u 0 1 (p 0) (p 1)) (by ring))

/-- Second coordinate partial derivative `∂_v cone1`. -/
theorem coordPartial_one_cone1 (p : Fin 2 → ℝ) :
    coordPartial 1 cone1 p = Real.exp ((p 0 + p 1) / 2) •
      ![(1 / 2) * Real.sinh (p 0 - p 1) - Real.cosh (p 0 - p 1), Real.sqrt 3 / 2,
        (1 / 2) * Real.cosh (p 0 - p 1) - Real.sinh (p 0 - p 1)] := by
  rw [smul_vec3]; refine coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def]) (hasDerivAt_cone1_v 1 0 (p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def])
      ((hasDerivAt_exp_half_right (p 0) (p 1)).const_mul (Real.sqrt 3)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp [cone1_def]) (hasDerivAt_cone1_v 0 1 (p 0) (p 1)) (by ring))

/-- First fundamental form coefficient `E = 0` for `cone1`. -/
theorem coeffE_cone1 (p : Fin 2 → ℝ) : coeffE cone1 p = 0 := by
  rw [coeffE_def, coordPartial_zero_cone1, r31Inner_smul_left, r31Inner_smul_right, r31Inner_vec]
  linear_combination -(3 / 4 * Real.exp ((p 0 + p 1) / 2) ^ 2) *
      Real.cosh_sq_sub_sinh_sq (p 0 - p 1) +
    (Real.exp ((p 0 + p 1) / 2) ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- First fundamental form coefficient `G = 0` for `cone1`. -/
theorem coeffG_cone1 (p : Fin 2 → ℝ) : coeffG cone1 p = 0 := by
  rw [coeffG_def, coordPartial_one_cone1, r31Inner_smul_left, r31Inner_smul_right, r31Inner_vec]
  linear_combination -(3 / 4 * Real.exp ((p 0 + p 1) / 2) ^ 2) *
      Real.cosh_sq_sub_sinh_sq (p 0 - p 1) +
    (Real.exp ((p 0 + p 1) / 2) ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- First fundamental form coefficient `F = 2 * exp (u + v)` for `cone1`. -/
theorem coeffF_cone1 (p : Fin 2 → ℝ) : coeffF cone1 p = 2 * Real.exp (p 0 + p 1) := by
  rw [coeffF_def, coordPartial_zero_cone1, coordPartial_one_cone1, r31Inner_smul_left,
    r31Inner_smul_right, r31Inner_vec]
  have hexp : Real.exp ((p 0 + p 1) / 2) * Real.exp ((p 0 + p 1) / 2) = Real.exp (p 0 + p 1) := by
    rw [← Real.exp_add, add_halves]
  linear_combination (5 / 4 * Real.exp ((p 0 + p 1) / 2) ^ 2) *
      Real.cosh_sq_sub_sinh_sq (p 0 - p 1) +
    (Real.exp ((p 0 + p 1) / 2) ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) + 2 * hexp

/-- `cone1` has isotropic coordinates on `Set.univ`. -/
theorem isIsotropicCoordsOn_cone1 : IsIsotropicCoordsOn cone1 Set.univ := fun p _ ↦
  ⟨coeffE_cone1 p, coeffG_cone1 p, by rw [coeffF_cone1]; exact mul_pos two_pos (Real.exp_pos _)⟩

/-- `cone1` is a `C^⊤` isotropic Lorentz surface on `Set.univ`. -/
theorem isIsotropicSurfaceOn_cone1 : IsIsotropicSurfaceOn ⊤ cone1 Set.univ :=
  ⟨isOpen_univ, contDiff_cone1.contDiffOn, isIsotropicCoordsOn_cone1⟩

/-- Second coordinate partial `∂_u ∂_u cone1`. -/
theorem secondPartial_zero_zero_cone1 (p : Fin 2 → ℝ) :
    secondPartial 0 0 cone1 p = Real.exp ((p 0 + p 1) / 2) •
      ![(5 / 4) * Real.sinh (p 0 - p 1) + Real.cosh (p 0 - p 1), Real.sqrt 3 / 4,
        (5 / 4) * Real.cosh (p 0 - p 1) + Real.sinh (p 0 - p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 0 coordPartial_zero_cone1, smul_vec3]
  refine coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp) (hasDerivAt_cone1_u (1 / 2) 1 (p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp)
      ((hasDerivAt_exp_half_left (p 0) (p 1)).mul_const (Real.sqrt 3 / 2)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring)
      (hasDerivAt_cone1_u 1 (1 / 2) (p 0) (p 1)) (by ring))

/-- Mixed second partial `∂_u ∂_v cone1`. -/
theorem secondPartial_zero_one_cone1 (p : Fin 2 → ℝ) :
    secondPartial 0 1 cone1 p = Real.exp ((p 0 + p 1) / 2) •
      ![-(3 / 4) * Real.sinh (p 0 - p 1), Real.sqrt 3 / 4, -(3 / 4) * Real.cosh (p 0 - p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 0 1 coordPartial_one_cone1, smul_vec3]
  refine coordPartial_zero_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring)
      (hasDerivAt_cone1_u (1 / 2) (-1) (p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp)
      ((hasDerivAt_exp_half_left (p 0) (p 1)).mul_const (Real.sqrt 3 / 2)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring)
      (hasDerivAt_cone1_u (-1) (1 / 2) (p 0) (p 1)) (by ring))

/-- Second coordinate partial `∂_v ∂_v cone1`. -/
theorem secondPartial_one_one_cone1 (p : Fin 2 → ℝ) :
    secondPartial 1 1 cone1 p = Real.exp ((p 0 + p 1) / 2) •
      ![(5 / 4) * Real.sinh (p 0 - p 1) - Real.cosh (p 0 - p 1), Real.sqrt 3 / 4,
        (5 / 4) * Real.cosh (p 0 - p 1) - Real.sinh (p 0 - p 1)] := by
  rw [secondPartial_eq_coordPartial_of_eq 1 1 coordPartial_one_cone1, smul_vec3]
  refine coordPartial_one_of_hasDerivAt
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring)
      (hasDerivAt_cone1_v (1 / 2) (-1) (p 0) (p 1)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp)
      ((hasDerivAt_exp_half_right (p 0) (p 1)).mul_const (Real.sqrt 3 / 2)) (by ring))
    (hasDerivAt_of_eq' (fun _ ↦ by simp; ring)
      (hasDerivAt_cone1_v (-1) (1 / 2) (p 0) (p 1)) (by ring))

private lemma unitNormal_cone1 (p : Fin 2 → ℝ) :
    unitNormal cone1 p = (1 / 2 : ℝ) •
      ![Real.sqrt 3 * Real.sinh (p 0 - p 1), -1, Real.sqrt 3 * Real.cosh (p 0 - p 1)] := by
  rw [unitNormal_isotropic isIsotropicCoordsOn_cone1 (Set.mem_univ p), coeffF_cone1,
    coordPartial_zero_cone1, coordPartial_one_cone1, r31Cross_smul_left, r31Cross_smul_right,
    smul_smul, smul_smul, r31Cross_vec, smul_vec3, smul_vec3]
  have hfrac : (1 / (2 * Real.exp (p 0 + p 1))) *
      Real.exp ((p 0 + p 1) / 2) * Real.exp ((p 0 + p 1) / 2) = 1 / 2 := by
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, add_halves]
    field_simp [(Real.exp_pos _).ne']
  refine vec3_ext ?_ ?_ ?_
  · linear_combination (Real.sqrt 3 * Real.sinh (p 0 - p 1)) * hfrac
  · linear_combination -(Real.cosh (p 0 - p 1) ^ 2 - Real.sinh (p 0 - p 1) ^ 2) * hfrac -
      (1 / 2 : ℝ) * Real.cosh_sq_sub_sinh_sq (p 0 - p 1)
  · linear_combination (Real.sqrt 3 * Real.cosh (p 0 - p 1)) * hfrac

/-- Second fundamental form coefficient `L = (√3 / 2) * exp ((u + v) / 2)` for `cone1`. -/
theorem coeffL_cone1 (p : Fin 2 → ℝ) :
    coeffL cone1 p = (Real.sqrt 3 / 2) * Real.exp ((p 0 + p 1) / 2) := by
  rw [coeffL_def, secondPartial_zero_zero_cone1, unitNormal_cone1, r31Inner_smul_left,
    r31Inner_smul_right, r31Inner_vec]
  linear_combination (Real.exp ((p 0 + p 1) / 2) * 5 * Real.sqrt 3 / 8) *
    Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Second fundamental form coefficient `M = -(√3 / 2) * exp ((u + v) / 2)` for `cone1`. -/
theorem coeffM_cone1 (p : Fin 2 → ℝ) :
    coeffM cone1 p = -(Real.sqrt 3 / 2) * Real.exp ((p 0 + p 1) / 2) := by
  rw [coeffM_def, secondPartial_zero_one_cone1, unitNormal_cone1, r31Inner_smul_left,
    r31Inner_smul_right, r31Inner_vec]
  linear_combination -(Real.exp ((p 0 + p 1) / 2) * 3 * Real.sqrt 3 / 8) *
    Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Second fundamental form coefficient `N = (√3 / 2) * exp ((u + v) / 2)` for `cone1`. -/
theorem coeffN_cone1 (p : Fin 2 → ℝ) :
    coeffN cone1 p = (Real.sqrt 3 / 2) * Real.exp ((p 0 + p 1) / 2) := by
  rw [coeffN_def, secondPartial_one_one_cone1, unitNormal_cone1, r31Inner_smul_left,
    r31Inner_smul_right, r31Inner_vec]
  linear_combination (Real.exp ((p 0 + p 1) / 2) * 5 * Real.sqrt 3 / 8) *
    Real.cosh_sq_sub_sinh_sq (p 0 - p 1)

/-- Gauss curvature `K = 0` for `cone1`. -/
theorem gaussCurv_cone1 (p : Fin 2 → ℝ) : gaussCurv cone1 p = 0 := by
  rw [gaussCurv_isotropic isIsotropicCoordsOn_cone1 (Set.mem_univ p)
      (contDiff_cone1.contDiffAt.of_le le_top), coeffM_cone1, coeffL_cone1, coeffN_cone1]; ring

/-- Mean curvature `H = -(√3 / 4) * exp (-(u + v) / 2)` for `cone1`. -/
theorem meanCurv_cone1 (p : Fin 2 → ℝ) :
    meanCurv cone1 p = -(Real.sqrt 3 / 4) * Real.exp (-(p 0 + p 1) / 2) := by
  rw [meanCurv_isotropic isIsotropicCoordsOn_cone1 (Set.mem_univ p)
      (contDiff_cone1.contDiffAt.of_le le_top), coeffM_cone1, coeffF_cone1, neg_div, Real.exp_neg,
    show Real.exp (p 0 + p 1) = Real.exp ((p 0 + p 1) / 2) * Real.exp ((p 0 + p 1) / 2) by
      rw [← Real.exp_add, add_halves]]
  field_simp [(Real.exp_pos _).ne']; ring

/-- `cone1` is a Lorentz surface of the first kind on `Set.univ`. -/
theorem isFirstKindOn_cone1 : IsFirstKindOn cone1 Set.univ := fun p _ ↦ by
  rw [meanCurv_cone1, gaussCurv_cone1, sub_zero]
  exact sq_pos_of_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)))
    (Real.exp_pos _).ne')

/-- Coordinates `(u, v)` of `cone1` are NOT canonical on `Set.univ` for any base point `p₀`. -/
theorem cone1_not_canonical {n : WithTop ℕ∞} (p₀ : Fin 2 → ℝ) (ε₁ ε₂ : ℝ) :
    ¬ IsCanonicalCoordsOn n cone1 Set.univ p₀ ε₁ ε₂ := by
  intro hcan; have h0 := hcan.2.2.2.2.2.1 0 (Set.mem_univ _)
  have h2 := hcan.2.2.2.2.2.1 2 (Set.mem_univ _)
  rw [coeffL_cone1] at h0 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2
  have heq : Real.exp ((0 + p₀ 1) / 2) = Real.exp ((2 + p₀ 1) / 2) :=
    mul_left_cancel₀ (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num))
      (h0.trans h2.symm)
  linarith [Real.exp_injective heq]

/-- Scale constant `2 * √2 * ⁴√3` used in the canonical reparametrization of `cone1`. -/
noncomputable def cone1Scale : ℝ := 2 * Real.sqrt 2 * Real.sqrt (Real.sqrt 3)

/-- Definitional unfolding of `cone1Scale`. -/
theorem cone1Scale_def : cone1Scale = 2 * Real.sqrt 2 * Real.sqrt (Real.sqrt 3) := rfl

/-- Positivity `0 < cone1Scale`. -/
theorem cone1Scale_pos : 0 < cone1Scale := by rw [cone1Scale_def]; positivity

/-- Identity `cone1Scale ^ 2 = 8 * √3`. -/
theorem cone1Scale_sq : cone1Scale ^ 2 = 8 * Real.sqrt 3 := by
  rw [cone1Scale_def, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (Real.sqrt_nonneg 3)]; ring

/-- Identity `cone1Scale ^ 4 = 192`. -/
theorem cone1Scale_pow_four : cone1Scale ^ 4 = 192 := by
  rw [show cone1Scale ^ 4 = (cone1Scale ^ 2) ^ 2 by ring, cone1Scale_sq, mul_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- Positive quadrant domain `{q | 0 < q 0 ∧ 0 < q 1}` for canonical coordinates on `cone1`. -/
def cone1CanonDomain : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ 0 < q 1}

/-- Definitional unfolding of `cone1CanonDomain`. -/
theorem cone1CanonDomain_def : cone1CanonDomain = {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1} := rfl

/-- `cone1CanonDomain` is open in `Fin 2 → ℝ`. -/
theorem isOpen_cone1CanonDomain : IsOpen cone1CanonDomain :=
  (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 1))

/-- Base point `![cone1Scale, cone1Scale]` corresponding to `(0, 0)` on `cone1`. -/
noncomputable def cone1CanonBase : Fin 2 → ℝ := ![cone1Scale, cone1Scale]

/-- Definitional unfolding of `cone1CanonBase`. -/
theorem cone1CanonBase_def : cone1CanonBase = ![cone1Scale, cone1Scale] := rfl

private noncomputable def cone1CoordU (t : ℝ) : ℝ := 4 * Real.log (t / cone1Scale)

/-- Inverse coordinate map `(ũ, ṽ) ↦ (4 ln(ũ / C), 4 ln(ṽ / C))` from `cone1CanonDomain`. -/
noncomputable def cone1CoordInv (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![4 * Real.log (q 0 / cone1Scale), 4 * Real.log (q 1 / cone1Scale)]

/-- Definitional unfolding of `cone1CoordInv`. -/
theorem cone1CoordInv_def (q : Fin 2 → ℝ) :
    cone1CoordInv q = ![4 * Real.log (q 0 / cone1Scale), 4 * Real.log (q 1 / cone1Scale)] := rfl

/-- Forward canonical coordinate map `(u, v) ↦ (C exp(u/4), C exp(v/4))` on `cone1`. -/
noncomputable def cone1CoordFwd (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![cone1Scale * Real.exp (p 0 / 4), cone1Scale * Real.exp (p 1 / 4)]

/-- Definitional unfolding of `cone1CoordFwd`. -/
theorem cone1CoordFwd_def (p : Fin 2 → ℝ) :
    cone1CoordFwd p = ![cone1Scale * Real.exp (p 0 / 4), cone1Scale * Real.exp (p 1 / 4)] := rfl

/-- Canonical reparametrization `cone1 ∘ cone1CoordInv` of the hyperbolic Lorentz cone. -/
noncomputable def cone1Canon : (Fin 2 → ℝ) → Fin 3 → ℝ := cone1 ∘ cone1CoordInv

/-- Definitional unfolding of `cone1Canon`. -/
theorem cone1Canon_def : cone1Canon = cone1 ∘ cone1CoordInv := rfl

/-- `cone1CanonBase` belongs to `cone1CanonDomain`. -/
theorem mem_cone1CanonDomain_base : cone1CanonBase ∈ cone1CanonDomain :=
  ⟨cone1Scale_pos, cone1Scale_pos⟩

/-- `cone1CanonDomain` is a coordinate rectangle around `cone1CanonBase`. -/
theorem isCoordRectAround_cone1CanonBase : IsCoordRectAround cone1CanonBase cone1CanonDomain :=
  isCoordRectAround_pos_quadrant mem_cone1CanonDomain_base

/-- `cone1CoordInv cone1CanonBase = 0`. -/
theorem cone1CoordInv_base : cone1CoordInv cone1CanonBase = 0 := by
  rw [cone1CoordInv_def, cone1CanonBase_def]; ext i; fin_cases i <;> simp [cone1Scale_pos.ne']

/-- `cone1CoordFwd` maps `Fin 2 → ℝ` into `cone1CanonDomain`. -/
theorem cone1CoordFwd_mem_domain (p : Fin 2 → ℝ) : cone1CoordFwd p ∈ cone1CanonDomain :=
  ⟨mul_pos cone1Scale_pos (Real.exp_pos _), mul_pos cone1Scale_pos (Real.exp_pos _)⟩

/-- `cone1CoordFwd 0 = cone1CanonBase`. -/
theorem cone1CoordFwd_zero : cone1CoordFwd 0 = cone1CanonBase := by
  rw [cone1CoordFwd_def, cone1CanonBase_def]; ext i; fin_cases i <;> simp

/-- `cone1CoordInv` is a left inverse of `cone1CoordFwd` everywhere. -/
theorem cone1CoordInv_comp_fwd (p : Fin 2 → ℝ) : cone1CoordInv (cone1CoordFwd p) = p := by
  rw [cone1CoordInv_def, cone1CoordFwd_def]; ext i; fin_cases i <;>
    simp [mul_div_cancel_left₀ _ cone1Scale_pos.ne', Real.log_exp] <;> ring

/-- `cone1CoordFwd` is a left inverse of `cone1CoordInv` on `cone1CanonDomain`. -/
theorem cone1CoordFwd_comp_inv {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    cone1CoordFwd (cone1CoordInv q) = q := by
  rw [cone1CoordFwd_def, cone1CoordInv_def]; ext i; fin_cases i
  · simp [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Real.exp_log (div_pos hq.1 cone1Scale_pos), mul_div_cancel₀ _ cone1Scale_pos.ne']
  · simp [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Real.exp_log (div_pos hq.2 cone1Scale_pos), mul_div_cancel₀ _ cone1Scale_pos.ne']

private lemma contDiffOn_cone1CoordU : ContDiffOn ℝ ⊤ cone1CoordU (Set.Ioi (0 : ℝ)) :=
  contDiffOn_const.mul ((contDiffOn_id.div_const cone1Scale).log
    fun _ ht ↦ (div_pos ht cone1Scale_pos).ne')
private lemma deriv_cone1CoordU {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) : deriv cone1CoordU t = 4 / t :=
  (hasDerivAt_of_eq' (fun _ ↦ rfl)
    ((((hasDerivAt_id t).div_const cone1Scale).log (div_pos ht cone1Scale_pos).ne').const_mul 4)
    (by dsimp only [id_eq]; field_simp [cone1Scale_pos.ne', ht.ne'])).deriv
private lemma cone1Canon_eq_prod :
    cone1Canon = cone1 ∘ fun q : Fin 2 → ℝ ↦ ![cone1CoordU (q 0), cone1CoordU (q 1)] := rfl
private lemma cone1_sub :
    ∀ q ∈ cone1CanonDomain, q 0 ∈ Set.Ioi (0 : ℝ) ∧ q 1 ∈ Set.Ioi (0 : ℝ) := fun _ hq ↦ hq
private lemma cone1_map :
    Set.MapsTo (fun q : Fin 2 → ℝ ↦ ![cone1CoordU (q 0), cone1CoordU (q 1)])
      cone1CanonDomain Set.univ := fun _ _ ↦ Set.mem_univ _
private lemma cone1_pos :
    ∀ q ∈ cone1CanonDomain, 0 < deriv cone1CoordU (q 0) * deriv cone1CoordU (q 1) := fun q hq ↦ by
  rw [deriv_cone1CoordU hq.1, deriv_cone1CoordU hq.2]
  exact mul_pos (div_pos (by norm_num) hq.1) (div_pos (by norm_num) hq.2)
private lemma cone1_iso2 : IsIsotropicSurfaceOn 2 cone1 Set.univ :=
  isIsotropicSurfaceOn_cone1.of_le le_top
private lemma cone1CoordU_cd2 : ContDiffOn ℝ 2 cone1CoordU (Set.Ioi (0 : ℝ)) :=
  contDiffOn_cone1CoordU.of_le le_top

/-- `cone1CoordInv` is `C^⊤` on `cone1CanonDomain`. -/
theorem contDiffOn_cone1CoordInv : ContDiffOn ℝ ⊤ cone1CoordInv cone1CanonDomain := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact contDiffOn_cone1CoordU.comp (contDiff_fin2_coord 0).contDiffOn fun _ hq ↦ hq.1
  · exact contDiffOn_cone1CoordU.comp (contDiff_fin2_coord 1).contDiffOn fun _ hq ↦ hq.2

/-- `cone1Canon` is a `C^⊤` isotropic Lorentz surface on `cone1CanonDomain`. -/
theorem isIsotropicSurfaceOn_cone1Canon : IsIsotropicSurfaceOn ⊤ cone1Canon cone1CanonDomain := by
  rw [cone1Canon_eq_prod]
  exact isIsotropicSurfaceOn_comp_prod le_top isIsotropicSurfaceOn_cone1
    isOpen_cone1CanonDomain contDiffOn_cone1CoordU contDiffOn_cone1CoordU
    cone1_sub cone1_map cone1_pos

private lemma exp_cone1CoordU {t : ℝ} (ht : 0 < t) :
    Real.exp (cone1CoordU t) = (t / cone1Scale) ^ 4 := by
  rw [cone1CoordU, show (4 : ℝ) * Real.log (t / cone1Scale) =
      ((4 : ℕ) : ℝ) * Real.log (t / cone1Scale) by norm_num, Real.exp_nat_mul,
    Real.exp_log (div_pos ht cone1Scale_pos)]
private lemma exp_half_cone1CoordU_sum {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    Real.exp ((cone1CoordU (q 0) + cone1CoordU (q 1)) / 2) =
      (q 0 / cone1Scale) ^ 2 * (q 1 / cone1Scale) ^ 2 := by
  rw [add_div, Real.exp_add, cone1CoordU, cone1CoordU,
    show 4 * Real.log (q 0 / cone1Scale) / 2 = ((2 : ℕ) : ℝ) * Real.log (q 0 / cone1Scale) by ring,
    show 4 * Real.log (q 1 / cone1Scale) / 2 = ((2 : ℕ) : ℝ) * Real.log (q 1 / cone1Scale) by ring,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (div_pos hq.1 cone1Scale_pos),
    Real.exp_log (div_pos hq.2 cone1Scale_pos)]

/-- Transformed first fundamental form coefficient `F̃ = ũ^3 ṽ^3 / 1152` on `cone1Canon`. -/
theorem coeffF_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    coeffF cone1Canon q = q 0 ^ 3 * q 1 ^ 3 / 1152 := by
  rw [cone1Canon_eq_prod, coeffF_comp_prod (cone1_iso2.of_le one_le_two) isOpen_cone1CanonDomain
      (cone1CoordU_cd2.of_le one_le_two) (cone1CoordU_cd2.of_le one_le_two) cone1_sub cone1_map
      cone1_pos hq,
    deriv_cone1CoordU hq.1, deriv_cone1CoordU hq.2, coeffF_cone1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.exp_add, exp_cone1CoordU hq.1, exp_cone1CoordU hq.2]
  field_simp [hq.1.ne', hq.2.ne', cone1Scale_pos.ne']
  rw [show cone1Scale ^ 8 = (cone1Scale ^ 4) ^ 2 by ring, cone1Scale_pow_four]; ring

/-- Transformed coefficient `L̃ = ṽ^2 / C^2` on `cone1Canon`. -/
theorem coeffL_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    coeffL cone1Canon q = q 1 ^ 2 / cone1Scale ^ 2 := by
  rw [cone1Canon_eq_prod, coeffL_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2
      cone1CoordU_cd2 cone1_sub cone1_map cone1_pos hq, deriv_cone1CoordU hq.1, coeffL_cone1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exp_half_cone1CoordU_sum hq]; field_simp [hq.1.ne', cone1Scale_pos.ne']
  rw [show (4 : ℝ) ^ 2 * Real.sqrt 3 = 2 * cone1Scale ^ 2 by rw [cone1Scale_sq]; ring]

/-- Transformed coefficient `Ñ = ũ^2 / C^2` on `cone1Canon`. -/
theorem coeffN_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    coeffN cone1Canon q = q 0 ^ 2 / cone1Scale ^ 2 := by
  rw [cone1Canon_eq_prod, coeffN_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2
      cone1CoordU_cd2 cone1_sub cone1_map cone1_pos hq, deriv_cone1CoordU hq.2, coeffN_cone1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exp_half_cone1CoordU_sum hq]; field_simp [hq.2.ne', cone1Scale_pos.ne']
  rw [show (4 : ℝ) ^ 2 * Real.sqrt 3 = 2 * cone1Scale ^ 2 by rw [cone1Scale_sq]; ring]; ring

/-- Transformed coefficient `M̃ = -(√3 / 24) * ũ * ṽ` on `cone1Canon`. -/
theorem coeffM_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    coeffM cone1Canon q = -(Real.sqrt 3 / 24) * (q 0 * q 1) := by
  rw [cone1Canon_eq_prod, coeffM_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2
      cone1CoordU_cd2 cone1_sub cone1_map cone1_pos hq,
    deriv_cone1CoordU hq.1, deriv_cone1CoordU hq.2, coeffM_cone1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exp_half_cone1CoordU_sum hq]; field_simp [hq.1.ne', hq.2.ne', cone1Scale_pos.ne']
  rw [cone1Scale_pow_four]; ring

/-- Transformed mean curvature `H̃ = -48 * √3 / (ũ^2 ṽ^2)` on `cone1Canon`. -/
theorem meanCurv_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    meanCurv cone1Canon q = -48 * Real.sqrt 3 / (q 0 ^ 2 * q 1 ^ 2) := by
  rw [cone1Canon_eq_prod, meanCurv_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2
      cone1CoordU_cd2 cone1_sub cone1_map cone1_pos hq, meanCurv_cone1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_div, Real.exp_neg, exp_half_cone1CoordU_sum hq]
  field_simp [hq.1.ne', hq.2.ne', cone1Scale_pos.ne']; rw [cone1Scale_pow_four]; ring

/-- Transformed Gauss curvature `K̃ = 0` on `cone1Canon`. -/
theorem gaussCurv_cone1Canon {q : Fin 2 → ℝ} (hq : q ∈ cone1CanonDomain) :
    gaussCurv cone1Canon q = 0 := by
  rw [cone1Canon_eq_prod, gaussCurv_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2
      cone1CoordU_cd2 cone1_sub cone1_map cone1_pos hq, gaussCurv_cone1]

/-- `cone1Canon` is a Lorentz surface of the first kind on `cone1CanonDomain`. -/
theorem isFirstKindOn_cone1Canon : IsFirstKindOn cone1Canon cone1CanonDomain := fun q hq ↦ by
  rw [cone1Canon_eq_prod,
    meanCurv_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2 cone1CoordU_cd2
      cone1_sub cone1_map cone1_pos hq,
    gaussCurv_comp_prod cone1_iso2 isOpen_cone1CanonDomain cone1CoordU_cd2 cone1CoordU_cd2
      cone1_sub cone1_map cone1_pos hq]
  exact isFirstKindOn_cone1 _ (Set.mem_univ _)

/-- `(ũ, ṽ)` are canonical isotropic coordinates for `cone1Canon` on `cone1CanonDomain` with
base point `cone1CanonBase` and signs `(1, 1)`. -/
theorem isCanonicalCoordsOn_cone1Canon :
    IsCanonicalCoordsOn ⊤ cone1Canon cone1CanonDomain cone1CanonBase 1 1 :=
  ⟨isIsotropicSurfaceOn_cone1Canon, isFirstKindOn_cone1Canon.isGeneralTypeOn,
    mem_cone1CanonDomain_base, one_pow 2, one_pow 2,
    fun _ hu ↦ by rw [coeffL_cone1Canon hu]; simp [cone1CanonBase_def, cone1Scale_pos.ne'],
    fun _ hv ↦ by rw [coeffN_cone1Canon hv]; simp [cone1CanonBase_def, cone1Scale_pos.ne']⟩

/-- `(coeffF cone1Canon, meanCurv cone1Canon)` solves the natural equation on `cone1CanonDomain`. -/
theorem satisfiesNatEqOn_cone1Canon_invariants : SatisfiesNatEqOn (coeffF cone1Canon)
    (meanCurv cone1Canon) cone1CanonDomain cone1CanonBase 1 1 :=
  nat_eq_of_canonical le_top isCanonicalCoordsOn_cone1Canon isCoordRectAround_cone1CanonBase

/-- `F̃ = ũ^3 ṽ^3 / 1152` and `H̃ = -48 √3 / (ũ^2 ṽ^2)` solve the natural equation on
`cone1CanonDomain` with base point `cone1CanonBase` and signs `(1, 1)`. -/
theorem satisfiesNatEqOn_cone1Canon : SatisfiesNatEqOn (fun q ↦ q 0 ^ 3 * q 1 ^ 3 / 1152)
    (fun q ↦ -48 * Real.sqrt 3 / (q 0 ^ 2 * q 1 ^ 2)) cone1CanonDomain cone1CanonBase 1 1 :=
  satisfiesNatEqOn_congr_of_open isOpen_cone1CanonDomain isCoordRectAround_cone1CanonBase
    (fun _ hq ↦ coeffF_cone1Canon hq) (fun _ hq ↦ meanCurv_cone1Canon hq)
    satisfiesNatEqOn_cone1Canon_invariants

end Example56

end Papers.arxiv_2111_10599
