module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00585.LiouvilleSolver
public import Papers.arxiv_2108_00585.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Natural PDE System, Twin Liouville Decoupling, and Explicit Enneper-Type Solutions

This module formalizes the system of natural PDEs for the Gauss curvature $K$ and normal curvature
$\varkappa$ of general-type minimal Lorentz surfaces in $\mathbb{R}^4_2$, proves its algebraic and
analytic equivalence in isotropic coordinates $(t_1, t_2) = (u + v, u - v)$ to a decoupled pair of
classical Liouville equations, establishes local representation by quadruples of one-variable
functions and Möbius uniqueness of generating quadruples, and verifies the explicit rational
Enneper-type solutions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_00585.IsNaturalSystemSolutionOn`,
  `Papers.arxiv_2108_00585.IsNaturalSystemSolutionOn.mono`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_of_locally`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_delta_unique`
- `Papers.arxiv_2108_00585.hypLaplacian_comp_uvToIsotrop`,
  `Papers.arxiv_2108_00585.hypLaplacian_isotropToUv`
- `Papers.arxiv_2108_00585.natToLiouvilleG`, `Papers.arxiv_2108_00585.natToLiouvilleH`,
  `Papers.arxiv_2108_00585.liouvilleToNatK`, `Papers.arxiv_2108_00585.liouvilleToNatKappa`,
  `Papers.arxiv_2108_00585.liouvilleToNat_natToLiouville`,
  `Papers.arxiv_2108_00585.natToLiouville_liouvilleToNat`
- `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_isotropDiamond_iff`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_of_liouville_pair`,
  `Papers.arxiv_2108_00585.partialUV_log_abs_liouvilleFrac`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_of_quadruple`,
  `Papers.arxiv_2108_00585.exists_local_quadruple_of_naturalSystem`,
  `Papers.arxiv_2108_00585.liouvilleToNat_quadruple_eq_iff_mobius`
- `Papers.arxiv_2108_00585.enneperDom1`, `Papers.arxiv_2108_00585.enneperSol1K`,
  `Papers.arxiv_2108_00585.enneperSol1Kappa`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_enneperSol1`,
  `Papers.arxiv_2108_00585.enneperDom3`, `Papers.arxiv_2108_00585.enneperSol3K`,
  `Papers.arxiv_2108_00585.enneperSol3Kappa`,
  `Papers.arxiv_2108_00585.isNaturalSystemSolutionOn_enneperSol3`

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`):
  - §4 `(4.3)` (``): `IsNaturalSystemSolutionOn`.
  - §6 `(6.9)` (``) & §7 ``:
    `natToLiouvilleG`, `natToLiouvilleH`, `liouvilleToNatK`, `liouvilleToNatKappa`,
    `isNaturalSystemSolutionOn_isotropDiamond_iff`, `isNaturalSystemSolutionOn_of_quadruple`,
    `exists_local_quadruple_of_naturalSystem`.
  - §7 ``: `liouvilleToNat_quadruple_eq_iff_mobius`.
  - §7 `(7.2)` (``) & unnumbered display (``):
    `isNaturalSystemSolutionOn_enneperSol1`, `isNaturalSystemSolutionOn_enneperSol3`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2108_00585

/-! ### 1. System of Natural PDEs on Planar Open Domains -/

section NaturalSystem

/-- Solution predicate for the system of natural PDEs of general-type minimal Lorentz surfaces in
`ℝ⁴₂` on a planar open domain `D`, with sign parameter `δ ∈ {1, -1}`. -/
def IsNaturalSystemSolutionOn (K κ : ℝ × ℝ → ℝ) (δ : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ ∞ K D ∧ ContDiffOn ℝ ∞ κ D ∧ (δ = 1 ∨ δ = -1) ∧
    (∀ p ∈ D, K p ^ 2 - κ p ^ 2 ≠ 0) ∧
    ∀ p ∈ D,
      |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
          hypLaplacian (fun q ↦ Real.log |K q ^ 2 - κ q ^ 2|) p = δ * 8 * K p ∧
        |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
          hypLaplacian (fun q ↦ Real.log |(K q + κ q) / (K q - κ q)|) p = δ * 4 * κ p

theorem isNaturalSystemSolutionOn_def (K κ : ℝ × ℝ → ℝ) (δ : ℝ) (D : Set (ℝ × ℝ)) :
    IsNaturalSystemSolutionOn K κ δ D =
      (IsOpen D ∧ ContDiffOn ℝ ∞ K D ∧ ContDiffOn ℝ ∞ κ D ∧ (δ = 1 ∨ δ = -1) ∧
        (∀ p ∈ D, K p ^ 2 - κ p ^ 2 ≠ 0) ∧
        ∀ p ∈ D,
          |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
              hypLaplacian (fun q ↦ Real.log |K q ^ 2 - κ q ^ 2|) p = δ * 8 * K p ∧
            |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
              hypLaplacian (fun q ↦ Real.log |(K q + κ q) / (K q - κ q)|) p = δ * 4 * κ p) :=
  rfl

@[simp, grind =]
theorem isNaturalSystemSolutionOn_iff {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)} :
    IsNaturalSystemSolutionOn K κ δ D ↔
      IsOpen D ∧ ContDiffOn ℝ ∞ K D ∧ ContDiffOn ℝ ∞ κ D ∧ (δ = 1 ∨ δ = -1) ∧
        (∀ p ∈ D, K p ^ 2 - κ p ^ 2 ≠ 0) ∧
        ∀ p ∈ D,
          |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
              hypLaplacian (fun q ↦ Real.log |K q ^ 2 - κ q ^ 2|) p = δ * 8 * K p ∧
            |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) *
              hypLaplacian (fun q ↦ Real.log |(K q + κ q) / (K q - κ q)|) p = δ * 4 * κ p :=
  Iff.rfl

/-- Restriction of a natural PDE system solution to an open subset. -/
theorem IsNaturalSystemSolutionOn.mono {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D U : Set (ℝ × ℝ)}
    (h : IsNaturalSystemSolutionOn K κ δ D) (hU : IsOpen U) (hUD : U ⊆ D) :
    IsNaturalSystemSolutionOn K κ δ U := by
  rcases h with ⟨_, hK, hκ, hδ, hne, hpde⟩
  exact ⟨hU, hK.mono hUD, hκ.mono hUD, hδ, fun p hp ↦ hne p (hUD hp), fun p hp ↦ hpde p (hUD hp)⟩

/-- Congruence of `IsNaturalSystemSolutionOn` under equality on the open domain `D`. -/
theorem IsNaturalSystemSolutionOn.congr {K₁ κ₁ K₂ κ₂ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    (h : IsNaturalSystemSolutionOn K₁ κ₁ δ D) (hK : Set.EqOn K₁ K₂ D) (hκ : Set.EqOn κ₁ κ₂ D) :
    IsNaturalSystemSolutionOn K₂ κ₂ δ D := by
  rcases h with ⟨hD, hK₁, hκ₁, hδ, hne, hpde⟩
  refine ⟨hD, hK₁.congr hK.symm, hκ₁.congr hκ.symm, hδ,
    fun p hp ↦ by rw [← hK hp, ← hκ hp]; exact hne p hp, fun p hp ↦ ?_⟩
  have heq₁ : Set.EqOn (fun q ↦ Real.log |K₁ q ^ 2 - κ₁ q ^ 2|)
      (fun q ↦ Real.log |K₂ q ^ 2 - κ₂ q ^ 2|) D := fun q hq ↦ by simp only [hK hq, hκ hq]
  have heq₂ : Set.EqOn (fun q ↦ Real.log |(K₁ q + κ₁ q) / (K₁ q - κ₁ q)|)
      (fun q ↦ Real.log |(K₂ q + κ₂ q) / (K₂ q - κ₂ q)|) D :=
    fun q hq ↦ by simp only [hK hq, hκ hq]
  rw [← hypLaplacian_congr hD heq₁ hp, ← hypLaplacian_congr hD heq₂ hp, ← hK hp, ← hκ hp]
  exact hpde p hp

/-- Local-to-global gluing for `IsNaturalSystemSolutionOn` over an open cover. -/
theorem isNaturalSystemSolutionOn_of_locally {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hδ : δ = 1 ∨ δ = -1)
    (hloc : ∀ p ∈ D, ∃ U ⊆ D, IsOpen U ∧ p ∈ U ∧ IsNaturalSystemSolutionOn K κ δ U) :
    IsNaturalSystemSolutionOn K κ δ D :=
  ⟨hD,
    fun p hp ↦ let ⟨_, _, hUo, hpU, hs⟩ := hloc p hp
      (hs.2.1.contDiffAt (hUo.mem_nhds hpU)).contDiffWithinAt,
    fun p hp ↦ let ⟨_, _, hUo, hpU, hs⟩ := hloc p hp
      (hs.2.2.1.contDiffAt (hUo.mem_nhds hpU)).contDiffWithinAt,
    hδ,
    fun p hp ↦ let ⟨_, _, _, hpU, hs⟩ := hloc p hp; hs.2.2.2.2.1 p hpU,
    fun p hp ↦ let ⟨_, _, _, hpU, hs⟩ := hloc p hp; hs.2.2.2.2.2 p hpU⟩

/-- On any nonempty domain `D`, the sign parameter `δ` of a solution `(K, κ)` is uniquely
determined. -/
theorem isNaturalSystemSolutionOn_delta_unique {K κ : ℝ × ℝ → ℝ} {δ₁ δ₂ : ℝ} {D : Set (ℝ × ℝ)}
    (hD : D.Nonempty) (h₁ : IsNaturalSystemSolutionOn K κ δ₁ D)
    (h₂ : IsNaturalSystemSolutionOn K κ δ₂ D) : δ₁ = δ₂ := by
  rcases hD with ⟨p, hp⟩
  have hne : K p ^ 2 - κ p ^ 2 ≠ 0 := h₁.2.2.2.2.1 p hp
  have heqK : δ₁ * 8 * K p = δ₂ * 8 * K p :=
    (h₁.2.2.2.2.2 p hp).1.symm.trans (h₂.2.2.2.2.2 p hp).1
  have heqκ : δ₁ * 4 * κ p = δ₂ * 4 * κ p :=
    (h₁.2.2.2.2.2 p hp).2.symm.trans (h₂.2.2.2.2.2 p hp).2
  by_cases hKp : K p = 0
  · have hκp : κ p ≠ 0 := fun h0 ↦ hne (by rw [hKp, h0]; ring)
    rcases mul_eq_zero.mp (show (δ₁ - δ₂) * (4 * κ p) = 0 by linarith) with hsub | h4
    · linarith
    · exact False.elim (mul_ne_zero (by norm_num) hκp h4)
  · rcases mul_eq_zero.mp (show (δ₁ - δ₂) * (8 * K p) = 0 by linarith) with hsub | h8
    · linarith
    · exact False.elim (mul_ne_zero (by norm_num) hKp h8)

end NaturalSystem

/-! ### 2. Hyperbolic Laplacian in Isotropic Coordinates -/

section IsotropicLaplacian

/-- For any `C²` function `F` on `I₁ ×ˢ I₂`, the hyperbolic Laplacian of `q ↦ F (uvToIsotrop q)`
on `isotropDiamond I₁ I₂` equals `4 * partialUV F (uvToIsotrop p)`. -/
theorem hypLaplacian_comp_uvToIsotrop {I₁ I₂ : Set ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hF : ContDiffOn ℝ 2 F (I₁ ×ˢ I₂))
    (hp : p ∈ isotropDiamond I₁ I₂) :
    hypLaplacian (fun q ↦ F (uvToIsotrop q)) p = 4 * partialUV F (uvToIsotrop p) := by
  have ht : uvToIsotrop p ∈ I₁ ×ˢ I₂ := hp
  have hx_at : ContDiffAt ℝ 2 (fun q ↦ F (uvToIsotrop q)) (isotropToUv (uvToIsotrop p)) := by
    rw [isotropToUv_uvToIsotrop]
    exact (hF.contDiffAt ((hI₁.prod hI₂).mem_nhds ht)).comp p uvToIsotrop.contDiff.contDiffAt
  have hvu := partialVU_toIsotropCoord hx_at
  have hto : toIsotropCoord (fun q ↦ F (uvToIsotrop q)) = F := by
    ext t; dsimp only [toIsotropCoord_def]; rw [uvToIsotrop_isotropToUv]
  rw [hto, isotropToUv_uvToIsotrop, smul_eq_mul,
    ← partialUV_eq_partialVU (hI₁.prod hI₂) hF ht] at hvu
  linarith

/-- For any `C²` function `f` on `isotropDiamond I₁ I₂`, evaluating `hypLaplacian f` at
`isotropToUv (t₁, t₂)` yields `4 * partialUV (fun t ↦ f (isotropToUv t)) (t₁, t₂)`. -/
theorem hypLaplacian_isotropToUv {I₁ I₂ : Set ℝ} {f : ℝ × ℝ → ℝ} {t₁ t₂ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hf : ContDiffOn ℝ 2 f (isotropDiamond I₁ I₂))
    (ht₁ : t₁ ∈ I₁) (ht₂ : t₂ ∈ I₂) :
    hypLaplacian f (isotropToUv (t₁, t₂)) =
      4 * partialUV (fun t ↦ f (isotropToUv t)) (t₁, t₂) := by
  let F : ℝ × ℝ → ℝ := fun t ↦ f (isotropToUv t)
  have hF : ContDiffOn ℝ 2 F (I₁ ×ˢ I₂) :=
    hf.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦ isotropToUv_mem_isotropDiamond_iff.mpr ht
  have hp : isotropToUv (t₁, t₂) ∈ isotropDiamond I₁ I₂ :=
    isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩
  have hcomp : (fun q ↦ F (uvToIsotrop q)) = f := by
    ext q; dsimp only [F]; rw [isotropToUv_uvToIsotrop]
  have h := hypLaplacian_comp_uvToIsotrop hI₁ hI₂ hF hp
  rwa [hcomp, uvToIsotrop_isotropToUv] at h

end IsotropicLaplacian

/-! ### 3. Algebraic Bijection Between Curvature Pairs `(K, κ)` and Liouville Pairs `(G, H)` -/

section AlgebraicBijection

/-- First decoupled Liouville component `G = -δ (K + κ) / (4 |K² - κ²|^{1/4})`. -/
noncomputable def natToLiouvilleG (δ k kp : ℝ) : ℝ :=
  -δ * (k + kp) / (4 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4))

/-- Second decoupled Liouville component `H = -δ (K - κ) / (4 |K² - κ²|^{1/4})`. -/
noncomputable def natToLiouvilleH (δ k kp : ℝ) : ℝ :=
  -δ * (k - kp) / (4 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4))

/-- Reconstruction of the Gauss curvature `K = -8 δ √|G H| (G + H)` from `(G, H)`. -/
noncomputable def liouvilleToNatK (δ G H : ℝ) : ℝ :=
  -8 * δ * Real.sqrt |G * H| * (G + H)

/-- Reconstruction of the normal curvature `κ = -8 δ √|G H| (G - H)` from `(G, H)`. -/
noncomputable def liouvilleToNatKappa (δ G H : ℝ) : ℝ :=
  -8 * δ * Real.sqrt |G * H| * (G - H)

theorem natToLiouvilleG_def (δ k kp : ℝ) :
    natToLiouvilleG δ k kp = -δ * (k + kp) / (4 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4)) := rfl
theorem natToLiouvilleH_def (δ k kp : ℝ) :
    natToLiouvilleH δ k kp = -δ * (k - kp) / (4 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4)) := rfl
theorem liouvilleToNatK_def (δ G H : ℝ) :
    liouvilleToNatK δ G H = -8 * δ * Real.sqrt |G * H| * (G + H) := rfl
theorem liouvilleToNatKappa_def (δ G H : ℝ) :
    liouvilleToNatKappa δ G H = -8 * δ * Real.sqrt |G * H| * (G - H) := rfl

private lemma delta_props {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    δ ≠ 0 ∧ δ ^ 2 = 1 ∧ |δ| = 1 := by rcases hδ with rfl | rfl <;> norm_num

private lemma add_sub_ne_zero_of_sq_sub_ne_zero {k kp : ℝ} (hne : k ^ 2 - kp ^ 2 ≠ 0) :
    k + kp ≠ 0 ∧ k - kp ≠ 0 := by
  have hfac : (k + kp) * (k - kp) ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
  exact ⟨left_ne_zero_of_mul hfac, right_ne_zero_of_mul hfac⟩

/-- Nonvanishing of `natToLiouvilleG` whenever `δ = ±1` and `k² - kp² ≠ 0`. -/
theorem natToLiouvilleG_ne_zero {δ k kp : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hne : k ^ 2 - kp ^ 2 ≠ 0) : natToLiouvilleG δ k kp ≠ 0 := by
  have hrpow : 0 < |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (abs_pos.mpr hne) _
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (delta_props hδ).1)
    (add_sub_ne_zero_of_sq_sub_ne_zero hne).1) (by positivity)

/-- Nonvanishing of `natToLiouvilleH` whenever `δ = ±1` and `k² - kp² ≠ 0`. -/
theorem natToLiouvilleH_ne_zero {δ k kp : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hne : k ^ 2 - kp ^ 2 ≠ 0) : natToLiouvilleH δ k kp ≠ 0 := by
  have hrpow : 0 < |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (abs_pos.mpr hne) _
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (delta_props hδ).1)
    (add_sub_ne_zero_of_sq_sub_ne_zero hne).2) (by positivity)

/-- Product identity and sign correspondence for `natToLiouvilleG * natToLiouvilleH`. -/
theorem natToLiouville_mul_sign {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (k kp : ℝ) :
    natToLiouvilleG δ k kp * natToLiouvilleH δ k kp =
        (k ^ 2 - kp ^ 2) / (16 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 2)) ∧
      (0 < natToLiouvilleG δ k kp * natToLiouvilleH δ k kp ↔ 0 < k ^ 2 - kp ^ 2) ∧
      (natToLiouvilleG δ k kp * natToLiouvilleH δ k kp < 0 ↔ k ^ 2 - kp ^ 2 < 0) := by
  obtain ⟨_, hδ_sq, _⟩ := delta_props hδ
  have hrpow_sq : (|k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4)) ^ 2 = |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hprod : natToLiouvilleG δ k kp * natToLiouvilleH δ k kp =
      (k ^ 2 - kp ^ 2) / (16 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 2)) := by
    rw [natToLiouvilleG_def, natToLiouvilleH_def, div_mul_div_comm]
    congr 1
    · linear_combination (k ^ 2 - kp ^ 2) * hδ_sq
    · rw [← hrpow_sq]; ring
  refine ⟨hprod, ?_, ?_⟩
  · rw [hprod]
    by_cases h0 : k ^ 2 - kp ^ 2 = 0
    · simp [h0]
    · have hden : 0 < 16 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 2) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr h0) _)
      exact ⟨fun h ↦ by have hm := mul_pos h hden; rwa [div_mul_cancel₀ _ hden.ne'] at hm,
        fun h ↦ div_pos h hden⟩
  · rw [hprod]
    by_cases h0 : k ^ 2 - kp ^ 2 = 0
    · simp [h0]
    · have hden : 0 < 16 * |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 2) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr h0) _)
      exact ⟨fun h ↦ by
          have hm := mul_neg_of_neg_of_pos h hden; rwa [div_mul_cancel₀ _ hden.ne'] at hm,
        fun h ↦ div_neg_of_neg_of_pos h hden⟩

/-- Quadratic invariant `K² - κ²`, nonvanishing/sign characterizations, and fourth-root identity
for `(liouvilleToNatK, liouvilleToNatKappa)`. -/
theorem liouvilleToNat_sq_sub {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (G H : ℝ) :
    liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2 = 256 * |G * H| * (G * H) ∧
      (liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2 ≠ 0 ↔ G ≠ 0 ∧ H ≠ 0) ∧
      (0 < liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2 ↔ 0 < G * H) ∧
      (liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2 < 0 ↔ G * H < 0) ∧
      |liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2| ^ ((1 : ℝ) / 4) =
        4 * Real.sqrt |G * H| := by
  obtain ⟨_, hδ_sq, _⟩ := delta_props hδ
  have hsqrt_sq : Real.sqrt |G * H| ^ 2 = |G * H| := Real.sq_sqrt (abs_nonneg _)
  have hdiff : liouvilleToNatK δ G H ^ 2 - liouvilleToNatKappa δ G H ^ 2 =
      256 * |G * H| * (G * H) := by
    rw [liouvilleToNatK_def, liouvilleToNatKappa_def]
    calc (-8 * δ * Real.sqrt |G * H| * (G + H)) ^ 2 - (-8 * δ * Real.sqrt |G * H| * (G - H)) ^ 2
        = 256 * δ ^ 2 * Real.sqrt |G * H| ^ 2 * (G * H) := by ring
      _ = 256 * |G * H| * (G * H) := by rw [hδ_sq, hsqrt_sq]; ring
  refine ⟨hdiff, ?_, ?_, ?_, ?_⟩
  · rw [hdiff]
    exact ⟨fun hne ↦ ⟨left_ne_zero_of_mul (right_ne_zero_of_mul hne),
        right_ne_zero_of_mul (right_ne_zero_of_mul hne)⟩,
      fun ⟨hG, hH⟩ ↦ mul_ne_zero (mul_ne_zero (by norm_num) (abs_ne_zero.mpr (mul_ne_zero hG hH)))
        (mul_ne_zero hG hH)⟩
  · rw [hdiff]
    by_cases hGH : G * H = 0
    · simp [hGH]
    · have hc : 0 < 256 * |G * H| := mul_pos (by norm_num) (abs_pos.mpr hGH)
      exact ⟨fun h ↦ pos_of_mul_pos_right h hc.le, fun h ↦ mul_pos hc h⟩
  · rw [hdiff]
    by_cases hGH : G * H = 0
    · simp [hGH]
    · have hc : 0 < 256 * |G * H| := mul_pos (by norm_num) (abs_pos.mpr hGH)
      exact ⟨fun h ↦ neg_of_mul_neg_right h hc.le, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  · rw [hdiff]
    have habs : |256 * |G * H| * (G * H)| = (4 * Real.sqrt |G * H|) ^ (4 : ℕ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256), abs_abs]
      calc 256 * |G * H| * |G * H| = 256 * (Real.sqrt |G * H| ^ 2) ^ 2 := by rw [hsqrt_sq]; ring
        _ = (4 * Real.sqrt |G * H|) ^ (4 : ℕ) := by ring
    rw [habs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

/-- Left inverse law `(K, κ) ↦ (G, H) ↦ (K, κ)` for `δ = ±1` and `k² - kp² ≠ 0`. -/
theorem liouvilleToNat_natToLiouville {δ k kp : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hne : k ^ 2 - kp ^ 2 ≠ 0) :
    liouvilleToNatK δ (natToLiouvilleG δ k kp) (natToLiouvilleH δ k kp) = k ∧
      liouvilleToNatKappa δ (natToLiouvilleG δ k kp) (natToLiouvilleH δ k kp) = kp := by
  obtain ⟨_, hδ_sq, _⟩ := delta_props hδ
  let a : ℝ := |k ^ 2 - kp ^ 2|
  have ha_pos : 0 < a := abs_pos.mpr hne
  have ha4_ne : a ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have ha2_ne : a ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have ha2_sq : a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2) = a := by
    rw [← Real.rpow_add ha_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring, Real.rpow_one]
  have ha4_sq : (a ^ ((1 : ℝ) / 4) / 4) ^ 2 = a ^ ((1 : ℝ) / 2) / 16 := by
    have hsq : (a ^ ((1 : ℝ) / 4)) ^ 2 = a ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [div_pow, hsq]; norm_num
  have hsqrt : Real.sqrt |natToLiouvilleG δ k kp * natToLiouvilleH δ k kp| =
      a ^ ((1 : ℝ) / 4) / 4 := by
    have habs : |natToLiouvilleG δ k kp * natToLiouvilleH δ k kp| = a ^ ((1 : ℝ) / 2) / 16 := by
      rw [(natToLiouville_mul_sign hδ k kp).1, abs_div,
        abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ha_pos _))]
      change a / (16 * a ^ ((1 : ℝ) / 2)) = a ^ ((1 : ℝ) / 2) / 16
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) ha2_ne) (by norm_num)]
      linear_combination 16 * ha2_sq.symm
    rw [habs, ← ha4_sq, Real.sqrt_sq (by positivity)]
  constructor
  · rw [liouvilleToNatK_def, hsqrt, natToLiouvilleG_def, natToLiouvilleH_def]
    change -8 * δ * (a ^ ((1 : ℝ) / 4) / 4) *
      (-δ * (k + kp) / (4 * a ^ ((1 : ℝ) / 4)) + -δ * (k - kp) / (4 * a ^ ((1 : ℝ) / 4))) = k
    field_simp [ha4_ne]; rw [hδ_sq]; ring
  · rw [liouvilleToNatKappa_def, hsqrt, natToLiouvilleG_def, natToLiouvilleH_def]
    change -8 * δ * (a ^ ((1 : ℝ) / 4) / 4) *
      (-δ * (k + kp) / (4 * a ^ ((1 : ℝ) / 4)) - -δ * (k - kp) / (4 * a ^ ((1 : ℝ) / 4))) = kp
    field_simp [ha4_ne]; rw [hδ_sq]; ring

/-- Right inverse law `(G, H) ↦ (K, κ) ↦ (G, H)` for `δ = ±1` and nonvanishing `G, H`. -/
theorem natToLiouville_liouvilleToNat {δ G H : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hG : G ≠ 0) (hH : H ≠ 0) :
    natToLiouvilleG δ (liouvilleToNatK δ G H) (liouvilleToNatKappa δ G H) = G ∧
      natToLiouvilleH δ (liouvilleToNatK δ G H) (liouvilleToNatKappa δ G H) = H := by
  obtain ⟨_, hδ_sq, _⟩ := delta_props hδ
  have hrpow := (liouvilleToNat_sq_sub hδ G H).2.2.2.2
  have hsqrt_ne : Real.sqrt |G * H| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero hG hH))).ne'
  constructor
  · rw [natToLiouvilleG_def, hrpow, liouvilleToNatK_def, liouvilleToNatKappa_def]
    field_simp [hsqrt_ne]; linear_combination 16 * G * hδ_sq
  · rw [natToLiouvilleH_def, hrpow, liouvilleToNatK_def, liouvilleToNatKappa_def]
    field_simp [hsqrt_ne]; linear_combination 16 * H * hδ_sq

end AlgebraicBijection

/-! ### 4. Decoupling Equivalence to Twin Liouville PDEs and Local Quadruple Representation -/

section LiouvilleDecoupling

private lemma contDiffOn_abs_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} {n : ℕ∞ω} (hD : IsOpen D) (hf : ContDiffOn ℝ n f D)
    (hne : ∀ x ∈ D, f x ≠ 0) : ContDiffOn ℝ n (fun x ↦ |f x|) D := by
  intro x hx
  have hfx : ContDiffAt ℝ n f x := hf.contDiffAt (hD.mem_nhds hx)
  rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
  · exact (hfx.neg.congr_of_eventuallyEq
      (Filter.Eventually.mono (hfx.continuousAt.eventually (gt_mem_nhds hlt))
        fun _ hy ↦ abs_of_neg hy)).contDiffWithinAt
  · exact (hfx.congr_of_eventuallyEq
      (Filter.Eventually.mono (hfx.continuousAt.eventually (lt_mem_nhds hgt))
        fun _ hy ↦ abs_of_pos hy)).contDiffWithinAt

private lemma contDiffOn_rpow_abs_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} {n : ℕ∞ω} (r : ℝ) (hD : IsOpen D) (hf : ContDiffOn ℝ n f D)
    (hne : ∀ x ∈ D, f x ≠ 0) : ContDiffOn ℝ n (fun x ↦ |f x| ^ r) D := by
  have hlog : ContDiffOn ℝ n (fun x ↦ Real.log |f x|) D :=
    (contDiffOn_abs_of_ne_zero hD hf hne).log fun x hx ↦ (abs_pos.mpr (hne x hx)).ne'
  exact (contDiffOn_const.mul hlog).exp.congr fun x hx ↦ by
    rw [Real.rpow_def_of_pos (abs_pos.mpr (hne x hx)), mul_comm]

private lemma partialUV_congr {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) : partialUV f p = partialUV g p :=
  partialU_congr hD (fun _ hq ↦ partialV_congr hD hfg hq) hp

private lemma hasDerivAt_slice_u_cd2 {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    HasDerivAt (fun s ↦ f (s, p.2)) (partialU f p) p.1 := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (s, p.2)) p.1 :=
    ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt two_ne_zero).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  simpa [partialU_def] using hd.hasDerivAt

private lemma hasDerivAt_slice_v_cd2 {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    HasDerivAt (fun s ↦ f (p.1, s)) (partialV f p) p.2 := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 :=
    ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt two_ne_zero).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  simpa [partialV_def] using hd.hasDerivAt

private lemma partialUV_linear_comb {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (c₁ c₂ c₀ : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialUV (fun q ↦ c₁ * f q + c₂ * g q + c₀) p =
      c₁ * partialUV f p + c₂ * partialUV g p := by
  have hfv : ContDiffOn ℝ ∞ (partialV f) D := contDiffOn_partialV hD hf (by simp)
  have hgv : ContDiffOn ℝ ∞ (partialV g) D := contDiffOn_partialV hD hg (by simp)
  have hv_eq : ∀ q ∈ D, partialV (fun r ↦ c₁ * f r + c₂ * g r + c₀) q =
      c₁ * partialV f q + c₂ * partialV g q := fun q hq ↦ by
    have hdf : HasDerivAt (fun v ↦ c₁ * f (q.1, v)) (c₁ * partialV f q) q.2 :=
      (hasDerivAt_slice_v_cd2 hD (hf.of_le (by simp)) hq).const_mul c₁
    have hdg : HasDerivAt (fun v ↦ c₂ * g (q.1, v)) (c₂ * partialV g q) q.2 :=
      (hasDerivAt_slice_v_cd2 hD (hg.of_le (by simp)) hq).const_mul c₂
    have hdc : HasDerivAt (fun _ : ℝ ↦ c₀) 0 q.2 := hasDerivAt_const q.2 c₀
    have hdsum : HasDerivAt (fun v ↦ c₁ * f (q.1, v) + c₂ * g (q.1, v) + c₀)
        (c₁ * partialV f q + c₂ * partialV g q + 0) q.2 := (hdf.add hdg).add hdc
    rw [partialV_def, hdsum.deriv, add_zero]
  rw [partialUV_def, partialU_congr hD hv_eq hp, partialU_def]
  have hdfv : HasDerivAt (fun u ↦ c₁ * partialV f (u, p.2)) (c₁ * partialUV f p) p.1 :=
    (hasDerivAt_slice_u_cd2 hD (hfv.of_le (by simp)) hp).const_mul c₁
  have hdgv : HasDerivAt (fun u ↦ c₂ * partialV g (u, p.2)) (c₂ * partialUV g p) p.1 :=
    (hasDerivAt_slice_u_cd2 hD (hgv.of_le (by simp)) hp).const_mul c₂
  exact (hdfv.add hdgv).deriv

private lemma log_abs_natToLiouville_identities {δ k kp : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hne : k ^ 2 - kp ^ 2 ≠ 0) :
    Real.log |natToLiouvilleG δ k kp| =
        (1 / 4 : ℝ) * Real.log |k ^ 2 - kp ^ 2| +
          (1 / 2 : ℝ) * Real.log |(k + kp) / (k - kp)| - Real.log 4 ∧
      Real.log |natToLiouvilleH δ k kp| =
        (1 / 4 : ℝ) * Real.log |k ^ 2 - kp ^ 2| -
          (1 / 2 : ℝ) * Real.log |(k + kp) / (k - kp)| - Real.log 4 := by
  obtain ⟨_, _, hδ_abs⟩ := delta_props hδ
  obtain ⟨hadd, hsub⟩ := add_sub_ne_zero_of_sq_sub_ne_zero hne
  have ha_pos : 0 < |k ^ 2 - kp ^ 2| := abs_pos.mpr hne
  have hrpow_pos : 0 < |k ^ 2 - kp ^ 2| ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ha_pos _
  have hu₁ : Real.log |k ^ 2 - kp ^ 2| = Real.log (k + kp) + Real.log (k - kp) := by
    rw [Real.log_abs, show k ^ 2 - kp ^ 2 = (k + kp) * (k - kp) by ring, Real.log_mul hadd hsub]
  have hu₂ : Real.log |(k + kp) / (k - kp)| = Real.log (k + kp) - Real.log (k - kp) := by
    rw [Real.log_abs, Real.log_div hadd hsub]
  have hlogG : Real.log |natToLiouvilleG δ k kp| =
      Real.log (k + kp) - Real.log 4 - (1 / 4 : ℝ) * (Real.log (k + kp) + Real.log (k - kp)) := by
    rw [natToLiouvilleG_def, abs_div, abs_mul, abs_neg, hδ_abs, one_mul,
      abs_of_pos (mul_pos (by norm_num) hrpow_pos),
      Real.log_div (abs_ne_zero.mpr hadd) (mul_pos (by norm_num) hrpow_pos).ne',
      Real.log_abs, Real.log_mul (by norm_num) hrpow_pos.ne', Real.log_rpow ha_pos, hu₁]
    ring
  have hlogH : Real.log |natToLiouvilleH δ k kp| =
      Real.log (k - kp) - Real.log 4 - (1 / 4 : ℝ) * (Real.log (k + kp) + Real.log (k - kp)) := by
    rw [natToLiouvilleH_def, abs_div, abs_mul, abs_neg, hδ_abs, one_mul,
      abs_of_pos (mul_pos (by norm_num) hrpow_pos),
      Real.log_div (abs_ne_zero.mpr hsub) (mul_pos (by norm_num) hrpow_pos).ne',
      Real.log_abs, Real.log_mul (by norm_num) hrpow_pos.ne', Real.log_rpow ha_pos, hu₁]
    ring
  rw [hlogG, hlogH, hu₁, hu₂]; constructor <;> ring

/-- Equivalence between `IsNaturalSystemSolutionOn K κ δ (isotropDiamond I₁ I₂)` and the twin
decoupled Liouville PDEs `∂_{t₁} ∂_{t₂} log |G| = -2 G` and `∂_{t₁} ∂_{t₂} log |H| = -2 H` in
isotropic coordinates on `I₁ ×ˢ I₂`. -/
theorem isNaturalSystemSolutionOn_isotropDiamond_iff {I₁ I₂ : Set ℝ} {K κ : ℝ × ℝ → ℝ} {δ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hδ : δ = 1 ∨ δ = -1) :
    IsNaturalSystemSolutionOn K κ δ (isotropDiamond I₁ I₂) ↔
      ContDiffOn ℝ ∞ K (isotropDiamond I₁ I₂) ∧
      ContDiffOn ℝ ∞ κ (isotropDiamond I₁ I₂) ∧
      (∀ p ∈ isotropDiamond I₁ I₂, K p ^ 2 - κ p ^ 2 ≠ 0) ∧
      ContDiffOn ℝ ∞ (fun t ↦ natToLiouvilleG δ (K (isotropToUv t)) (κ (isotropToUv t)))
        (I₁ ×ˢ I₂) ∧
      ContDiffOn ℝ ∞ (fun t ↦ natToLiouvilleH δ (K (isotropToUv t)) (κ (isotropToUv t)))
        (I₁ ×ˢ I₂) ∧
      (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
        partialUV (fun s ↦ Real.log |natToLiouvilleG δ (K (isotropToUv s)) (κ (isotropToUv s))|)
          (t₁, t₂) =
          -2 * natToLiouvilleG δ (K (isotropToUv (t₁, t₂))) (κ (isotropToUv (t₁, t₂))) ∧
        partialUV (fun s ↦ Real.log |natToLiouvilleH δ (K (isotropToUv s)) (κ (isotropToUv s))|)
          (t₁, t₂) =
          -2 * natToLiouvilleH δ (K (isotropToUv (t₁, t₂))) (κ (isotropToUv (t₁, t₂)))) := by
  have hD_open : IsOpen (isotropDiamond I₁ I₂) := isOpen_isotropDiamond hI₁ hI₂
  have hP_open : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  let Kt : ℝ × ℝ → ℝ := fun t ↦ K (isotropToUv t)
  let κt : ℝ × ℝ → ℝ := fun t ↦ κ (isotropToUv t)
  let G : ℝ × ℝ → ℝ := fun t ↦ natToLiouvilleG δ (Kt t) (κt t)
  let H : ℝ × ℝ → ℝ := fun t ↦ natToLiouvilleH δ (Kt t) (κt t)
  let u₁ : ℝ × ℝ → ℝ := fun q ↦ Real.log |K q ^ 2 - κ q ^ 2|
  let u₂ : ℝ × ℝ → ℝ := fun q ↦ Real.log |(K q + κ q) / (K q - κ q)|
  let U₁ : ℝ × ℝ → ℝ := fun t ↦ u₁ (isotropToUv t)
  let U₂ : ℝ × ℝ → ℝ := fun t ↦ u₂ (isotropToUv t)
  constructor
  · rintro ⟨_, hK, hκ, _, hne, hpde⟩
    have hKt : ContDiffOn ℝ ∞ Kt (I₁ ×ˢ I₂) :=
      hK.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦ isotropToUv_mem_isotropDiamond_iff.mpr ht
    have hκt : ContDiffOn ℝ ∞ κt (I₁ ×ˢ I₂) :=
      hκ.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦ isotropToUv_mem_isotropDiamond_iff.mpr ht
    have hnet : ∀ t ∈ I₁ ×ˢ I₂, Kt t ^ 2 - κt t ^ 2 ≠ 0 := fun t ht ↦
      hne (isotropToUv t) (isotropToUv_mem_isotropDiamond_iff.mpr ht)
    have hrpow_cd : ContDiffOn ℝ ∞ (fun t ↦ |Kt t ^ 2 - κt t ^ 2| ^ ((1 : ℝ) / 4)) (I₁ ×ˢ I₂) :=
      contDiffOn_rpow_abs_of_ne_zero ((1 : ℝ) / 4) hP_open ((hKt.pow 2).sub (hκt.pow 2)) hnet
    have hden_ne : ∀ t ∈ I₁ ×ˢ I₂, 4 * |Kt t ^ 2 - κt t ^ 2| ^ ((1 : ℝ) / 4) ≠ 0 := fun t ht ↦
      mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr (hnet t ht)) _).ne'
    have hG_cd : ContDiffOn ℝ ∞ G (I₁ ×ˢ I₂) :=
      (contDiffOn_const.mul (hKt.add hκt)).div (contDiffOn_const.mul hrpow_cd) hden_ne
    have hH_cd : ContDiffOn ℝ ∞ H (I₁ ×ˢ I₂) :=
      (contDiffOn_const.mul (hKt.sub hκt)).div (contDiffOn_const.mul hrpow_cd) hden_ne
    have hu₁_cd : ContDiffOn ℝ ∞ u₁ (isotropDiamond I₁ I₂) :=
      (contDiffOn_abs_of_ne_zero hD_open ((hK.pow 2).sub (hκ.pow 2)) hne).log fun p hp ↦
        (abs_pos.mpr (hne p hp)).ne'
    have hquot_ne : ∀ p ∈ isotropDiamond I₁ I₂, (K p + κ p) / (K p - κ p) ≠ 0 := fun p hp ↦
      div_ne_zero (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).1
        (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).2
    have hu₂_cd : ContDiffOn ℝ ∞ u₂ (isotropDiamond I₁ I₂) :=
      (contDiffOn_abs_of_ne_zero hD_open
        ((hK.add hκ).div (hK.sub hκ) fun p hp ↦ (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).2)
        hquot_ne).log fun p hp ↦ (abs_pos.mpr (hquot_ne p hp)).ne'
    have hU₁_cd : ContDiffOn ℝ ∞ U₁ (I₁ ×ˢ I₂) :=
      hu₁_cd.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦
        isotropToUv_mem_isotropDiamond_iff.mpr ht
    have hU₂_cd : ContDiffOn ℝ ∞ U₂ (I₁ ×ˢ I₂) :=
      hu₂_cd.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦
        isotropToUv_mem_isotropDiamond_iff.mpr ht
    refine ⟨hK, hκ, hne, hG_cd, hH_cd, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have ht : (t₁, t₂) ∈ I₁ ×ˢ I₂ := ⟨ht₁, ht₂⟩
    obtain ⟨hpde1, hpde2⟩ :=
      hpde (isotropToUv (t₁, t₂)) (isotropToUv_mem_isotropDiamond_iff.mpr ht)
    rw [hypLaplacian_isotropToUv hI₁ hI₂ (hu₁_cd.of_le (by simp)) ht₁ ht₂] at hpde1
    rw [hypLaplacian_isotropToUv hI₁ hI₂ (hu₂_cd.of_le (by simp)) ht₁ ht₂] at hpde2
    have hlogG_eq : Set.EqOn (fun s ↦ Real.log |G s|)
        (fun s ↦ (1 / 4 : ℝ) * U₁ s + (1 / 2 : ℝ) * U₂ s + (-Real.log 4)) (I₁ ×ˢ I₂) :=
      fun s hs ↦ by
        have h := (log_abs_natToLiouville_identities hδ (hnet s hs)).1
        dsimp only [G, Kt, κt, U₁, U₂, u₁, u₂]; linarith
    have hlogH_eq : Set.EqOn (fun s ↦ Real.log |H s|)
        (fun s ↦ (1 / 4 : ℝ) * U₁ s + (-1 / 2 : ℝ) * U₂ s + (-Real.log 4)) (I₁ ×ˢ I₂) :=
      fun s hs ↦ by
        have h := (log_abs_natToLiouville_identities hδ (hnet s hs)).2
        dsimp only [H, Kt, κt, U₁, U₂, u₁, u₂]; linarith
    have hA_ne : |Kt (t₁, t₂) ^ 2 - κt (t₁, t₂) ^ 2| ^ ((1 : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr (hnet (t₁, t₂) ht)) _).ne'
    constructor
    · rw [partialUV_congr hP_open hlogG_eq ht,
        partialUV_linear_comb hP_open hU₁_cd hU₂_cd (1 / 4) (1 / 2) (-Real.log 4) ht]
      change (1 / 4 : ℝ) * partialUV U₁ (t₁, t₂) + (1 / 2 : ℝ) * partialUV U₂ (t₁, t₂) =
        -2 * (-δ * (Kt (t₁, t₂) + κt (t₁, t₂)) /
          (4 * |Kt (t₁, t₂) ^ 2 - κt (t₁, t₂) ^ 2| ^ ((1 : ℝ) / 4)))
      field_simp [hA_ne]; dsimp only [Kt, κt, U₁, U₂, u₁, u₂] at hpde1 hpde2 ⊢; linarith
    · rw [partialUV_congr hP_open hlogH_eq ht,
        partialUV_linear_comb hP_open hU₁_cd hU₂_cd (1 / 4) (-1 / 2) (-Real.log 4) ht]
      change (1 / 4 : ℝ) * partialUV U₁ (t₁, t₂) + (-1 / 2 : ℝ) * partialUV U₂ (t₁, t₂) =
        -2 * (-δ * (Kt (t₁, t₂) - κt (t₁, t₂)) /
          (4 * |Kt (t₁, t₂) ^ 2 - κt (t₁, t₂) ^ 2| ^ ((1 : ℝ) / 4)))
      field_simp [hA_ne]; dsimp only [Kt, κt, U₁, U₂, u₁, u₂] at hpde1 hpde2 ⊢; linarith
  · rintro ⟨hK, hκ, hne, hG_cd, hH_cd, hliouv⟩
    have hnet : ∀ t ∈ I₁ ×ˢ I₂, Kt t ^ 2 - κt t ^ 2 ≠ 0 := fun t ht ↦
      hne (isotropToUv t) (isotropToUv_mem_isotropDiamond_iff.mpr ht)
    have hG_ne : ∀ t ∈ I₁ ×ˢ I₂, G t ≠ 0 := fun t ht ↦ natToLiouvilleG_ne_zero hδ (hnet t ht)
    have hH_ne : ∀ t ∈ I₁ ×ˢ I₂, H t ≠ 0 := fun t ht ↦ natToLiouvilleH_ne_zero hδ (hnet t ht)
    have hlogG_cd : ContDiffOn ℝ ∞ (fun s ↦ Real.log |G s|) (I₁ ×ˢ I₂) :=
      (contDiffOn_abs_of_ne_zero hP_open hG_cd hG_ne).log
        fun s hs ↦ (abs_pos.mpr (hG_ne s hs)).ne'
    have hlogH_cd : ContDiffOn ℝ ∞ (fun s ↦ Real.log |H s|) (I₁ ×ˢ I₂) :=
      (contDiffOn_abs_of_ne_zero hP_open hH_cd hH_ne).log
        fun s hs ↦ (abs_pos.mpr (hH_ne s hs)).ne'
    have hu₁_cd : ContDiffOn ℝ ∞ u₁ (isotropDiamond I₁ I₂) :=
      (contDiffOn_abs_of_ne_zero hD_open ((hK.pow 2).sub (hκ.pow 2)) hne).log fun p hp ↦
        (abs_pos.mpr (hne p hp)).ne'
    have hquot_ne : ∀ p ∈ isotropDiamond I₁ I₂, (K p + κ p) / (K p - κ p) ≠ 0 := fun p hp ↦
      div_ne_zero (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).1
        (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).2
    have hu₂_cd : ContDiffOn ℝ ∞ u₂ (isotropDiamond I₁ I₂) :=
      (contDiffOn_abs_of_ne_zero hD_open
        ((hK.add hκ).div (hK.sub hκ) fun p hp ↦ (add_sub_ne_zero_of_sq_sub_ne_zero (hne p hp)).2)
        hquot_ne).log fun p hp ↦ (abs_pos.mpr (hquot_ne p hp)).ne'
    refine ⟨hD_open, hK, hκ, hδ, hne, fun p hp ↦ ?_⟩
    let t₁ : ℝ := p.1 + p.2
    let t₂ : ℝ := p.1 - p.2
    have ht₁ : t₁ ∈ I₁ := hp.1
    have ht₂ : t₂ ∈ I₂ := hp.2
    have ht : (t₁, t₂) ∈ I₁ ×ˢ I₂ := ⟨ht₁, ht₂⟩
    have hp_eq : isotropToUv (t₁, t₂) = p := isotropToUv_uvToIsotrop p
    obtain ⟨hlG, hlH⟩ := hliouv t₁ ht₁ t₂ ht₂
    have hU₁_eq : Set.EqOn U₁
        (fun s ↦ 2 * Real.log |G s| + 2 * Real.log |H s| + 4 * Real.log 4) (I₁ ×ˢ I₂) :=
      fun s hs ↦ by
        obtain ⟨h1, h2⟩ := log_abs_natToLiouville_identities hδ (hnet s hs)
        dsimp only [G, H, Kt, κt, U₁, u₁]; linarith
    have hU₂_eq : Set.EqOn U₂
        (fun s ↦ 1 * Real.log |G s| + (-1) * Real.log |H s| + 0) (I₁ ×ˢ I₂) :=
      fun s hs ↦ by
        obtain ⟨h1, h2⟩ := log_abs_natToLiouville_identities hδ (hnet s hs)
        dsimp only [G, H, Kt, κt, U₂, u₂]; linarith
    have hA_ne : |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr (hne p hp)) _).ne'
    obtain ⟨_, hδ_sq, _⟩ := delta_props hδ
    have hlap1 := hypLaplacian_isotropToUv hI₁ hI₂ (hu₁_cd.of_le (by simp)) ht₁ ht₂
    have hlap2 := hypLaplacian_isotropToUv hI₁ hI₂ (hu₂_cd.of_le (by simp)) ht₁ ht₂
    rw [hp_eq] at hlap1 hlap2
    dsimp only [u₁, u₂] at hlap1 hlap2
    rw [hlap1, hlap2]
    change |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) * (4 * partialUV U₁ (t₁, t₂)) = δ * 8 * K p ∧
      |K p ^ 2 - κ p ^ 2| ^ ((1 : ℝ) / 4) * (4 * partialUV U₂ (t₁, t₂)) = δ * 4 * κ p
    constructor
    · rw [partialUV_congr hP_open hU₁_eq ht,
        partialUV_linear_comb hP_open hlogG_cd hlogH_cd 2 2 (4 * Real.log 4) ht, hlG, hlH]
      rw [natToLiouvilleG_def, natToLiouvilleH_def, hp_eq]; field_simp [hA_ne]
      rcases hδ with rfl | rfl <;> ring
    · rw [partialUV_congr hP_open hU₂_eq ht,
        partialUV_linear_comb hP_open hlogG_cd hlogH_cd 1 (-1) 0 ht, hlG, hlH]
      rw [natToLiouvilleG_def, natToLiouvilleH_def, hp_eq]; field_simp [hA_ne]
      rcases hδ with rfl | rfl <;> ring

/-- Forward synthesis from a pair of smooth nonvanishing Liouville solutions `(G, H)` on
`I₁ ×ˢ I₂` to a natural PDE system solution `(K, κ)` on `isotropDiamond I₁ I₂`. -/
theorem isNaturalSystemSolutionOn_of_liouville_pair {I₁ I₂ : Set ℝ} {G H : ℝ × ℝ → ℝ} {δ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hδ : δ = 1 ∨ δ = -1)
    (hG : ContDiffOn ℝ ∞ G (I₁ ×ˢ I₂)) (hH : ContDiffOn ℝ ∞ H (I₁ ×ˢ I₂))
    (hG_ne : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, G (t₁, t₂) ≠ 0)
    (hH_ne : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, H (t₁, t₂) ≠ 0)
    (hliouvG : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      partialUV (fun s ↦ Real.log |G s|) (t₁, t₂) = -2 * G (t₁, t₂))
    (hliouvH : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      partialUV (fun s ↦ Real.log |H s|) (t₁, t₂) = -2 * H (t₁, t₂)) :
    IsNaturalSystemSolutionOn
      (fun p ↦ liouvilleToNatK δ (G (uvToIsotrop p)) (H (uvToIsotrop p)))
      (fun p ↦ liouvilleToNatKappa δ (G (uvToIsotrop p)) (H (uvToIsotrop p)))
      δ (isotropDiamond I₁ I₂) := by
  have hP_open : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  have hGH_ne : ∀ t ∈ I₁ ×ˢ I₂, G t * H t ≠ 0 := fun t ht ↦
    mul_ne_zero (hG_ne t.1 ht.1 t.2 ht.2) (hH_ne t.1 ht.1 t.2 ht.2)
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt |G t * H t|) (I₁ ×ˢ I₂) :=
    (contDiffOn_rpow_abs_of_ne_zero ((1 : ℝ) / 2) hP_open (hG.mul hH) hGH_ne).congr
      fun t _ ↦ Real.sqrt_eq_rpow |G t * H t|
  have hK_cd : ContDiffOn ℝ ∞
      (fun p ↦ liouvilleToNatK δ (G (uvToIsotrop p)) (H (uvToIsotrop p)))
      (isotropDiamond I₁ I₂) :=
    ((contDiffOn_const.mul hsqrt_cd).mul (hG.add hH)).comp uvToIsotrop.contDiff.contDiffOn
      fun _ hp ↦ hp
  have hκ_cd : ContDiffOn ℝ ∞
      (fun p ↦ liouvilleToNatKappa δ (G (uvToIsotrop p)) (H (uvToIsotrop p)))
      (isotropDiamond I₁ I₂) :=
    ((contDiffOn_const.mul hsqrt_cd).mul (hG.sub hH)).comp uvToIsotrop.contDiff.contDiffOn
      fun _ hp ↦ hp
  have hG_rec : Set.EqOn
      (fun t ↦ natToLiouvilleG δ
        (liouvilleToNatK δ (G (uvToIsotrop (isotropToUv t))) (H (uvToIsotrop (isotropToUv t))))
        (liouvilleToNatKappa δ (G (uvToIsotrop (isotropToUv t)))
          (H (uvToIsotrop (isotropToUv t)))))
      G (I₁ ×ˢ I₂) := fun t ht ↦ by
    dsimp only; rw [uvToIsotrop_isotropToUv]
    exact (natToLiouville_liouvilleToNat hδ (hG_ne t.1 ht.1 t.2 ht.2) (hH_ne t.1 ht.1 t.2 ht.2)).1
  have hH_rec : Set.EqOn
      (fun t ↦ natToLiouvilleH δ
        (liouvilleToNatK δ (G (uvToIsotrop (isotropToUv t))) (H (uvToIsotrop (isotropToUv t))))
        (liouvilleToNatKappa δ (G (uvToIsotrop (isotropToUv t)))
          (H (uvToIsotrop (isotropToUv t)))))
      H (I₁ ×ˢ I₂) := fun t ht ↦ by
    dsimp only; rw [uvToIsotrop_isotropToUv]
    exact (natToLiouville_liouvilleToNat hδ (hG_ne t.1 ht.1 t.2 ht.2) (hH_ne t.1 ht.1 t.2 ht.2)).2
  rw [isNaturalSystemSolutionOn_isotropDiamond_iff hI₁ hI₂ hδ]
  refine ⟨hK_cd, hκ_cd, fun p hp ↦ (liouvilleToNat_sq_sub hδ _ _).2.1.mpr
      ⟨hG_ne _ hp.1 _ hp.2, hH_ne _ hp.1 _ hp.2⟩,
    hG.congr hG_rec, hH.congr hH_rec, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have ht : (t₁, t₂) ∈ I₁ ×ˢ I₂ := ⟨ht₁, ht₂⟩
  have hG_pt : natToLiouvilleG δ
      (liouvilleToNatK δ (G (uvToIsotrop (isotropToUv (t₁, t₂))))
        (H (uvToIsotrop (isotropToUv (t₁, t₂)))))
      (liouvilleToNatKappa δ (G (uvToIsotrop (isotropToUv (t₁, t₂))))
        (H (uvToIsotrop (isotropToUv (t₁, t₂))))) = G (t₁, t₂) := hG_rec ht
  have hH_pt : natToLiouvilleH δ
      (liouvilleToNatK δ (G (uvToIsotrop (isotropToUv (t₁, t₂))))
        (H (uvToIsotrop (isotropToUv (t₁, t₂)))))
      (liouvilleToNatKappa δ (G (uvToIsotrop (isotropToUv (t₁, t₂))))
        (H (uvToIsotrop (isotropToUv (t₁, t₂))))) = H (t₁, t₂) := hH_rec ht
  rw [partialUV_congr hP_open (fun s hs ↦ congrArg (fun x ↦ Real.log |x|) (hG_rec hs)) ht,
    partialUV_congr hP_open (fun s hs ↦ congrArg (fun x ↦ Real.log |x|) (hH_rec hs)) ht,
    hG_pt, hH_pt]
  exact ⟨hliouvG t₁ ht₁ t₂ ht₂, hliouvH t₁ ht₁ t₂ ht₂⟩

/-- Every smooth separated one-variable pair `(g₁, g₂)` with nonvanishing derivatives makes
`liouvilleFrac g₁ g₂` a smooth nonvanishing solution of the Liouville PDE
`∂_{t₁} ∂_{t₂} log |G| = -2 G`. -/
theorem partialUV_log_abs_liouvilleFrac {I₁ I₂ : Set ℝ} {g₁ g₂ : ℝ → ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hg₁ : ContDiffOn ℝ ∞ g₁ I₁) (hg₂ : ContDiffOn ℝ ∞ g₂ I₂)
    (hg₁' : ∀ t₁ ∈ I₁, deriv g₁ t₁ ≠ 0) (hg₂' : ∀ t₂ ∈ I₂, deriv g₂ t₂ ≠ 0)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂) :
    ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ liouvilleFrac g₁ g₂ t.1 t.2) (I₁ ×ˢ I₂) ∧
      (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, liouvilleFrac g₁ g₂ t₁ t₂ ≠ 0) ∧
      (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
        partialUV (fun t ↦ Real.log |liouvilleFrac g₁ g₂ t.1 t.2|) (t₁, t₂) =
          -2 * liouvilleFrac g₁ g₂ t₁ t₂) := by
  have hP_open : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  have hdg₁ : ContDiffOn ℝ ∞ (deriv g₁) I₁ :=
    (hg₁.derivWithin hI₁.uniqueDiffOn (m := ∞) (by simp)).congr
      fun _ ht ↦ (derivWithin_of_isOpen hI₁ ht).symm
  have hdg₂ : ContDiffOn ℝ ∞ (deriv g₂) I₂ :=
    (hg₂.derivWithin hI₂.uniqueDiffOn (m := ∞) (by simp)).congr
      fun _ ht ↦ (derivWithin_of_isOpen hI₂ ht).symm
  have hg₁_p : ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ g₁ t.1) (I₁ ×ˢ I₂) :=
    hg₁.comp contDiff_fst.contDiffOn fun _ ht ↦ ht.1
  have hg₂_p : ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ g₂ t.2) (I₁ ×ˢ I₂) :=
    hg₂.comp contDiff_snd.contDiffOn fun _ ht ↦ ht.2
  have hdg₁_p : ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ deriv g₁ t.1) (I₁ ×ˢ I₂) :=
    hdg₁.comp contDiff_fst.contDiffOn fun _ ht ↦ ht.1
  have hdg₂_p : ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ deriv g₂ t.2) (I₁ ×ˢ I₂) :=
    hdg₂.comp contDiff_snd.contDiffOn fun _ ht ↦ ht.2
  have hcd : ContDiffOn ℝ ∞ (fun t : ℝ × ℝ ↦ liouvilleFrac g₁ g₂ t.1 t.2) (I₁ ×ˢ I₂) :=
    (hdg₁_p.mul hdg₂_p).div ((hg₁_p.sub hg₂_p).pow 2)
      fun t ht ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hsep t.1 ht.1 t.2 ht.2))
  refine ⟨hcd, fun t₁ ht₁ t₂ ht₂ ↦ div_ne_zero (mul_ne_zero (hg₁' t₁ ht₁) (hg₂' t₂ ht₂))
      (pow_ne_zero 2 (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂))), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hlog_eq : Set.EqOn (fun t : ℝ × ℝ ↦ Real.log |liouvilleFrac g₁ g₂ t.1 t.2|)
      (fun t : ℝ × ℝ ↦ Real.log (deriv g₁ t.1) + Real.log (deriv g₂ t.2) -
        2 * Real.log (g₁ t.1 - g₂ t.2)) (I₁ ×ˢ I₂) := fun t ht ↦ by
    dsimp only
    have hd1 : deriv g₁ t.1 ≠ 0 := hg₁' t.1 ht.1
    have hd2 : deriv g₂ t.2 ≠ 0 := hg₂' t.2 ht.2
    have hsub : g₁ t.1 - g₂ t.2 ≠ 0 := sub_ne_zero.mpr (hsep t.1 ht.1 t.2 ht.2)
    rw [Real.log_abs, liouvilleFrac_def, Real.log_div (mul_ne_zero hd1 hd2) (pow_ne_zero 2 hsub),
      Real.log_mul hd1 hd2, Real.log_pow]; ring
  have hv_eq : ∀ q ∈ I₁ ×ˢ I₂,
      partialV (fun t : ℝ × ℝ ↦ Real.log |liouvilleFrac g₁ g₂ t.1 t.2|) q =
        deriv (deriv g₂) q.2 / deriv g₂ q.2 + 2 * deriv g₂ q.2 / (g₁ q.1 - g₂ q.2) :=
    fun q hq ↦ by
      rw [partialV_congr hP_open hlog_eq hq, partialV_def]
      have hd_g₂ : HasDerivAt g₂ (deriv g₂ q.2) q.2 :=
        ((hg₂.contDiffAt (hI₂.mem_nhds hq.2)).differentiableAt (by simp)).hasDerivAt
      have hd_dg₂ : HasDerivAt (deriv g₂) (deriv (deriv g₂) q.2) q.2 :=
        ((hdg₂.contDiffAt (hI₂.mem_nhds hq.2)).differentiableAt (by simp)).hasDerivAt
      have h1 : HasDerivAt (fun _ : ℝ ↦ Real.log (deriv g₁ q.1)) 0 q.2 :=
        hasDerivAt_const q.2 _
      have h2 : HasDerivAt (fun v ↦ Real.log (deriv g₂ v))
          (deriv (deriv g₂) q.2 / deriv g₂ q.2) q.2 := hd_dg₂.log (hg₂' q.2 hq.2)
      have h3 : HasDerivAt (fun v ↦ 2 * Real.log (g₁ q.1 - g₂ v))
          (2 * ((0 - deriv g₂ q.2) / (g₁ q.1 - g₂ q.2))) q.2 :=
        (((hasDerivAt_const q.2 (g₁ q.1)).sub hd_g₂).log
          (sub_ne_zero.mpr (hsep q.1 hq.1 q.2 hq.2))).const_mul 2
      have hsum : HasDerivAt
          (fun v ↦ Real.log (deriv g₁ q.1) + Real.log (deriv g₂ v) - 2 * Real.log (g₁ q.1 - g₂ v))
          (0 + deriv (deriv g₂) q.2 / deriv g₂ q.2 -
            2 * ((0 - deriv g₂ q.2) / (g₁ q.1 - g₂ q.2))) q.2 := (h1.add h2).sub h3
      rw [hsum.deriv]; ring
  rw [partialUV_def, partialU_congr hP_open hv_eq ⟨ht₁, ht₂⟩, partialU_def]
  have hd_g₁ : HasDerivAt g₁ (deriv g₁ t₁) t₁ :=
    ((hg₁.contDiffAt (hI₁.mem_nhds ht₁)).differentiableAt (by simp)).hasDerivAt
  have hc : HasDerivAt (fun _ : ℝ ↦ deriv (deriv g₂) t₂ / deriv g₂ t₂) 0 t₁ :=
    hasDerivAt_const t₁ _
  have hq_u : HasDerivAt (fun u ↦ 2 * deriv g₂ t₂ / (g₁ u - g₂ t₂))
      ((0 * (g₁ t₁ - g₂ t₂) - 2 * deriv g₂ t₂ * (deriv g₁ t₁ - 0)) /
        (g₁ t₁ - g₂ t₂) ^ 2) t₁ :=
    (hasDerivAt_const t₁ (2 * deriv g₂ t₂)).div (hd_g₁.sub (hasDerivAt_const t₁ (g₂ t₂)))
      (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂))
  have hsum_u : HasDerivAt
      (fun u ↦ deriv (deriv g₂) t₂ / deriv g₂ t₂ + 2 * deriv g₂ t₂ / (g₁ u - g₂ t₂))
      (0 + (0 * (g₁ t₁ - g₂ t₂) - 2 * deriv g₂ t₂ * (deriv g₁ t₁ - 0)) /
        (g₁ t₁ - g₂ t₂) ^ 2) t₁ := hc.add hq_u
  rw [hsum_u.deriv, liouvilleFrac_def]
  ring

/-- Any quadruple of smooth one-variable functions `(g₁, h₁, g₂, h₂)` with nonvanishing
derivatives and `g₁ ≠ g₂`, `h₁ ≠ h₂` generates a solution to the natural PDE system on
`isotropDiamond I₁ I₂`. -/
theorem isNaturalSystemSolutionOn_of_quadruple {I₁ I₂ : Set ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {δ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hδ : δ = 1 ∨ δ = -1)
    (hg₁ : ContDiffOn ℝ ∞ g₁ I₁) (hh₁ : ContDiffOn ℝ ∞ h₁ I₁)
    (hg₂ : ContDiffOn ℝ ∞ g₂ I₂) (hh₂ : ContDiffOn ℝ ∞ h₂ I₂)
    (hg₁' : ∀ t₁ ∈ I₁, deriv g₁ t₁ ≠ 0) (hh₁' : ∀ t₁ ∈ I₁, deriv h₁ t₁ ≠ 0)
    (hg₂' : ∀ t₂ ∈ I₂, deriv g₂ t₂ ≠ 0) (hh₂' : ∀ t₂ ∈ I₂, deriv h₂ t₂ ≠ 0)
    (hsepG : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂)
    (hsepH : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, h₁ t₁ ≠ h₂ t₂) :
    IsNaturalSystemSolutionOn
      (fun p ↦ liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
        (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)))
      (fun p ↦ liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
        (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)))
      δ (isotropDiamond I₁ I₂) := by
  obtain ⟨hG_cd, hG_ne, hG_pde⟩ := partialUV_log_abs_liouvilleFrac hI₁ hI₂ hg₁ hg₂ hg₁' hg₂' hsepG
  obtain ⟨hH_cd, hH_ne, hH_pde⟩ := partialUV_log_abs_liouvilleFrac hI₁ hI₂ hh₁ hh₂ hh₁' hh₂' hsepH
  exact isNaturalSystemSolutionOn_of_liouville_pair hI₁ hI₂ hδ hG_cd hH_cd hG_ne hH_ne hG_pde
    hH_pde

/-- Local representation of any solution `(K, κ)` of the natural PDE system around any point
`p₀ ∈ D` by a quadruple `(g₁, h₁, g₂, h₂)` of smooth one-variable functions on isotropic open
intervals around `p₀.1 + p₀.2` and `p₀.1 - p₀.2`. -/
theorem exists_local_quadruple_of_naturalSystem {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} (hsol : IsNaturalSystemSolutionOn K κ δ D) (hp₀ : p₀ ∈ D) :
    ∃ r > 0,
      let J₁ := Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r)
      let J₂ := Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r)
      isotropDiamond J₁ J₂ ⊆ D ∧
      ∃ g₁ h₁ g₂ h₂ : ℝ → ℝ,
        ContDiffOn ℝ ∞ g₁ J₁ ∧ ContDiffOn ℝ ∞ h₁ J₁ ∧
        ContDiffOn ℝ ∞ g₂ J₂ ∧ ContDiffOn ℝ ∞ h₂ J₂ ∧
        (∀ t₁ ∈ J₁, 0 < deriv g₁ t₁ ∧ 0 < deriv h₁ t₁) ∧
        (∀ t₂ ∈ J₂, deriv g₂ t₂ ≠ 0 ∧ deriv h₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) ∧
        (∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂,
          liouvilleFrac g₁ g₂ t₁ t₂ =
              natToLiouvilleG δ (K (isotropToUv (t₁, t₂))) (κ (isotropToUv (t₁, t₂))) ∧
            liouvilleFrac h₁ h₂ t₁ t₂ =
              natToLiouvilleH δ (K (isotropToUv (t₁, t₂))) (κ (isotropToUv (t₁, t₂)))) ∧
        (∀ p ∈ isotropDiamond J₁ J₂,
          K p = liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
              (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
            κ p = liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
              (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2))) := by
  have hδ : δ = 1 ∨ δ = -1 := hsol.2.2.2.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsol.1 p₀ hp₀
  let r₀ : ℝ := ε / 2
  have hr₀ : 0 < r₀ := half_pos hε
  let t₁₀ : ℝ := p₀.1 + p₀.2
  let t₂₀ : ℝ := p₀.1 - p₀.2
  let I₁ : Set ℝ := Set.Ioo (t₁₀ - r₀) (t₁₀ + r₀)
  let I₂ : Set ℝ := Set.Ioo (t₂₀ - r₀) (t₂₀ + r₀)
  have ht₁₀ : t₁₀ ∈ I₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : t₂₀ ∈ I₂ := ⟨by linarith, by linarith⟩
  have hdiam_sub : isotropDiamond I₁ I₂ ⊆ D := fun p hp ↦ hball <| by
    rw [mem_isotropDiamond_iff] at hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    dsimp only [I₁, I₂, t₁₀, t₂₀, r₀] at hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  obtain ⟨_, _, hne_diam, hG_cd, hH_cd, hGH_pde⟩ :=
    (isNaturalSystemSolutionOn_isotropDiamond_iff isOpen_Ioo isOpen_Ioo hδ).mp
      (hsol.mono (isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo) hdiam_sub)
  obtain ⟨δ₁G, hδ₁G, δ₂G, hδ₂G, _, _, g₁, g₂, hg₁_cd, hg₂_cd, hg₁_pos, hg₂_ne, hg_eq⟩ :=
    exists_local_liouville_solution isOpen_Ioo isOpen_Ioo ht₁₀ ht₂₀ hG_cd
      (fun _ ht₁ _ ht₂ ↦ natToLiouvilleG_ne_zero hδ
        (hne_diam _ (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)))
      fun t₁ ht₁ t₂ ht₂ ↦ (hGH_pde t₁ ht₁ t₂ ht₂).1
  obtain ⟨δ₁H, hδ₁H, δ₂H, hδ₂H, _, _, h₁, h₂, hh₁_cd, hh₂_cd, hh₁_pos, hh₂_ne, hh_eq⟩ :=
    exists_local_liouville_solution isOpen_Ioo isOpen_Ioo ht₁₀ ht₂₀ hH_cd
      (fun _ ht₁ _ ht₂ ↦ natToLiouvilleH_ne_zero hδ
        (hne_diam _ (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)))
      fun t₁ ht₁ t₂ ht₂ ↦ (hGH_pde t₁ ht₁ t₂ ht₂).2
  let r : ℝ := min (min r₀ δ₁G) (min δ₂G (min δ₁H δ₂H))
  have hr : 0 < r := lt_min (lt_min hr₀ hδ₁G) (lt_min hδ₂G (lt_min hδ₁H hδ₂H))
  have hr_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_1G : r ≤ δ₁G := (min_le_left _ _).trans (min_le_right _ _)
  have hr_2G : r ≤ δ₂G := (min_le_right _ _).trans (min_le_left _ _)
  have hr_1H : r ≤ δ₁H := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_2H : r ≤ δ₂H := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let J₁ : Set ℝ := Set.Ioo (t₁₀ - r) (t₁₀ + r)
  let J₂ : Set ℝ := Set.Ioo (t₂₀ - r) (t₂₀ + r)
  have hJ₁_I₁ : J₁ ⊆ I₁ := fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₂_I₂ : J₂ ⊆ I₂ := fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₁_G : J₁ ⊆ Set.Ioo (t₁₀ - δ₁G) (t₁₀ + δ₁G) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₂_G : J₂ ⊆ Set.Ioo (t₂₀ - δ₂G) (t₂₀ + δ₂G) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₁_H : J₁ ⊆ Set.Ioo (t₁₀ - δ₁H) (t₁₀ + δ₁H) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₂_H : J₂ ⊆ Set.Ioo (t₂₀ - δ₂H) (t₂₀ + δ₂H) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨r, hr, fun p hp ↦ hdiam_sub ⟨hJ₁_I₁ hp.1, hJ₂_I₂ hp.2⟩, g₁, h₁, g₂, h₂,
    hg₁_cd.mono hJ₁_G, hh₁_cd.mono hJ₁_H, hg₂_cd.mono hJ₂_G, hh₂_cd.mono hJ₂_H,
    fun t₁ ht₁ ↦ ⟨hg₁_pos t₁ (hJ₁_G ht₁), hh₁_pos t₁ (hJ₁_H ht₁)⟩,
    fun t₂ ht₂ ↦ ⟨hg₂_ne t₂ (hJ₂_G ht₂), hh₂_ne t₂ (hJ₂_H ht₂)⟩,
    fun t₁ ht₁ t₂ ht₂ ↦ ⟨(hg_eq t₁ (hJ₁_G ht₁) t₂ (hJ₂_G ht₂)).1,
      (hh_eq t₁ (hJ₁_H ht₁) t₂ (hJ₂_H ht₂)).1⟩,
    fun t₁ ht₁ t₂ ht₂ ↦ ⟨(hg_eq t₁ (hJ₁_G ht₁) t₂ (hJ₂_G ht₂)).2,
      (hh_eq t₁ (hJ₁_H ht₁) t₂ (hJ₂_H ht₂)).2⟩,
    fun p hp ↦ ?_⟩
  have hfg := (hg_eq (p.1 + p.2) (hJ₁_G hp.1) (p.1 - p.2) (hJ₂_G hp.2)).2
  have hfh := (hh_eq (p.1 + p.2) (hJ₁_H hp.1) (p.1 - p.2) (hJ₂_H hp.2)).2
  have huv : isotropToUv (p.1 + p.2, p.1 - p.2) = p := isotropToUv_uvToIsotrop p
  rw [huv] at hfg hfh
  rw [hfg, hfh]
  obtain ⟨hrecK, hrecκ⟩ :=
    liouvilleToNat_natToLiouville hδ (hne_diam p ⟨hJ₁_I₁ hp.1, hJ₂_I₂ hp.2⟩)
  exact ⟨hrecK.symm, hrecκ.symm⟩

/-- Two separated smooth quadruples `(g₁, h₁, g₂, h₂)` and `(ghat₁, hhat₁, ghat₂, hhat₂)` on
nonempty preconnected open intervals `I₁, I₂` generate the same curvatures `(K, κ)` on
`isotropDiamond I₁ I₂` if and only if `(ghat₁, ghat₂)` and `(hhat₁, hhat₂)` are obtained from
`(g₁, g₂)` and `(h₁, h₂)` by nondegenerate real Möbius transformations. -/
theorem liouvilleToNat_quadruple_eq_iff_mobius {I₁ I₂ : Set ℝ} {δ : ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hI₂_ne : I₂.Nonempty)
    (hδ : δ = 1 ∨ δ = -1)
    {g₁ h₁ g₂ h₂ ghat₁ hhat₁ ghat₂ hhat₂ : ℝ → ℝ}
    (hg₁ : DifferentiableOn ℝ g₁ I₁) (hh₁ : DifferentiableOn ℝ h₁ I₁)
    (hg₂ : DifferentiableOn ℝ g₂ I₂) (hh₂ : DifferentiableOn ℝ h₂ I₂)
    (hghat₁ : DifferentiableOn ℝ ghat₁ I₁) (hhhat₁ : DifferentiableOn ℝ hhat₁ I₁)
    (hghat₂ : DifferentiableOn ℝ ghat₂ I₂) (hhhat₂ : DifferentiableOn ℝ hhat₂ I₂)
    (hg₁' : ∀ t₁ ∈ I₁, deriv g₁ t₁ ≠ 0) (hh₁' : ∀ t₁ ∈ I₁, deriv h₁ t₁ ≠ 0)
    (hg₂' : ∀ t₂ ∈ I₂, deriv g₂ t₂ ≠ 0) (hh₂' : ∀ t₂ ∈ I₂, deriv h₂ t₂ ≠ 0)
    (hghat₁' : ∀ t₁ ∈ I₁, deriv ghat₁ t₁ ≠ 0) (hhhat₁' : ∀ t₁ ∈ I₁, deriv hhat₁ t₁ ≠ 0)
    (hghat₂' : ∀ t₂ ∈ I₂, deriv ghat₂ t₂ ≠ 0) (hhhat₂' : ∀ t₂ ∈ I₂, deriv hhat₂ t₂ ≠ 0)
    (hsepG : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂)
    (hsepH : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, h₁ t₁ ≠ h₂ t₂)
    (hsepG_hat : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, ghat₁ t₁ ≠ ghat₂ t₂)
    (hsepH_hat : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, hhat₁ t₁ ≠ hhat₂ t₂) :
    (∀ p ∈ isotropDiamond I₁ I₂,
      liouvilleToNatK δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
        liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
      liouvilleToNatKappa δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
        liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2))) ↔
      (∃ a₁ b₁ c₁ d₁ : ℝ, a₁ * d₁ - b₁ * c₁ ≠ 0 ∧
        (∀ t₁ ∈ I₁, c₁ * g₁ t₁ + d₁ ≠ 0 ∧ ghat₁ t₁ = mobius a₁ b₁ c₁ d₁ (g₁ t₁)) ∧
        (∀ t₂ ∈ I₂, c₁ * g₂ t₂ + d₁ ≠ 0 ∧ ghat₂ t₂ = mobius a₁ b₁ c₁ d₁ (g₂ t₂))) ∧
      (∃ a₂ b₂ c₂ d₂ : ℝ, a₂ * d₂ - b₂ * c₂ ≠ 0 ∧
        (∀ t₁ ∈ I₁, c₂ * h₁ t₁ + d₂ ≠ 0 ∧ hhat₁ t₁ = mobius a₂ b₂ c₂ d₂ (h₁ t₁)) ∧
        (∀ t₂ ∈ I₂, c₂ * h₂ t₂ + d₂ ≠ 0 ∧ hhat₂ t₂ = mobius a₂ b₂ c₂ d₂ (h₂ t₂))) := by
  rw [← liouvilleFrac_eq_iff_mobius hI₁_open hI₁_conn hI₁_ne hI₂_open hI₂_conn hI₂_ne
      hg₁ hghat₁ hg₂ hghat₂ hg₁' hg₂' hghat₂' hsepG hsepG_hat,
    ← liouvilleFrac_eq_iff_mobius hI₁_open hI₁_conn hI₁_ne hI₂_open hI₂_conn hI₂_ne
      hh₁ hhhat₁ hh₂ hhhat₂ hh₁' hh₂' hhhat₂' hsepH hsepH_hat]
  have hpair_eq : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      (liouvilleToNatK δ (liouvilleFrac ghat₁ ghat₂ t₁ t₂) (liouvilleFrac hhat₁ hhat₂ t₁ t₂) =
          liouvilleToNatK δ (liouvilleFrac g₁ g₂ t₁ t₂) (liouvilleFrac h₁ h₂ t₁ t₂) ∧
        liouvilleToNatKappa δ (liouvilleFrac ghat₁ ghat₂ t₁ t₂)
            (liouvilleFrac hhat₁ hhat₂ t₁ t₂) =
          liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ t₁ t₂) (liouvilleFrac h₁ h₂ t₁ t₂)) →
      liouvilleFrac ghat₁ ghat₂ t₁ t₂ = liouvilleFrac g₁ g₂ t₁ t₂ ∧
        liouvilleFrac hhat₁ hhat₂ t₁ t₂ = liouvilleFrac h₁ h₂ t₁ t₂ := by
    rintro t₁ ht₁ t₂ ht₂ ⟨hK, hκ⟩
    have hG : liouvilleFrac g₁ g₂ t₁ t₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (hg₁' t₁ ht₁) (hg₂' t₂ ht₂))
        (pow_ne_zero 2 (sub_ne_zero.mpr (hsepG t₁ ht₁ t₂ ht₂)))
    have hH : liouvilleFrac h₁ h₂ t₁ t₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (hh₁' t₁ ht₁) (hh₂' t₂ ht₂))
        (pow_ne_zero 2 (sub_ne_zero.mpr (hsepH t₁ ht₁ t₂ ht₂)))
    have hGh : liouvilleFrac ghat₁ ghat₂ t₁ t₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (hghat₁' t₁ ht₁) (hghat₂' t₂ ht₂))
        (pow_ne_zero 2 (sub_ne_zero.mpr (hsepG_hat t₁ ht₁ t₂ ht₂)))
    have hHh : liouvilleFrac hhat₁ hhat₂ t₁ t₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (hhhat₁' t₁ ht₁) (hhhat₂' t₂ ht₂))
        (pow_ne_zero 2 (sub_ne_zero.mpr (hsepH_hat t₁ ht₁ t₂ ht₂)))
    obtain ⟨rG, rH⟩ := natToLiouville_liouvilleToNat hδ hG hH
    obtain ⟨rGh, rHh⟩ := natToLiouville_liouvilleToNat hδ hGh hHh
    rw [← hK, ← hκ] at rG rH
    exact ⟨rGh.symm.trans rG, rHh.symm.trans rH⟩
  constructor
  · intro heq
    refine ⟨fun t₁ ht₁ t₂ ht₂ ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    · have hp := heq (isotropToUv (t₁, t₂)) (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)
      have h1 : (isotropToUv (t₁, t₂)).1 + (isotropToUv (t₁, t₂)).2 = t₁ :=
        congrArg Prod.fst (uvToIsotrop_isotropToUv (t₁, t₂))
      have h2 : (isotropToUv (t₁, t₂)).1 - (isotropToUv (t₁, t₂)).2 = t₂ :=
        congrArg Prod.snd (uvToIsotrop_isotropToUv (t₁, t₂))
      rw [h1, h2] at hp
      exact (hpair_eq t₁ ht₁ t₂ ht₂ hp).1
    · have hp := heq (isotropToUv (t₁, t₂)) (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)
      have h1 : (isotropToUv (t₁, t₂)).1 + (isotropToUv (t₁, t₂)).2 = t₁ :=
        congrArg Prod.fst (uvToIsotrop_isotropToUv (t₁, t₂))
      have h2 : (isotropToUv (t₁, t₂)).1 - (isotropToUv (t₁, t₂)).2 = t₂ :=
        congrArg Prod.snd (uvToIsotrop_isotropToUv (t₁, t₂))
      rw [h1, h2] at hp
      exact (hpair_eq t₁ ht₁ t₂ ht₂ hp).2
  · rintro ⟨heqG, heqH⟩ p hp
    rw [heqG (p.1 + p.2) hp.1 (p.1 - p.2) hp.2, heqH (p.1 + p.2) hp.1 (p.1 - p.2) hp.2]
    exact ⟨rfl, rfl⟩

end LiouvilleDecoupling

/-! ### 5. Explicit Rational Enneper-Type Solutions of the Natural PDE System -/

section EnneperSolutions

/-- Regularity domain `{p ∈ ℝ × ℝ | u² - 9 v² ≠ 0}` for the first/second-type Enneper curvature
pair. -/
def enneperDom1 : Set (ℝ × ℝ) := {p | p.1 ^ 2 - 9 * p.2 ^ 2 ≠ 0}

/-- Gauss curvature `K(u, v) = (64 u² + 576 v²) / |u² - 9 v²|³` of the first/second-type Enneper
surface in isothermal coordinates. -/
noncomputable def enneperSol1K (p : ℝ × ℝ) : ℝ :=
  (64 * p.1 ^ 2 + 576 * p.2 ^ 2) / |p.1 ^ 2 - 9 * p.2 ^ 2| ^ 3

/-- Normal curvature `κ(u, v) = -384 u v / |u² - 9 v²|³` of the first/second-type Enneper surface
in isothermal coordinates. -/
noncomputable def enneperSol1Kappa (p : ℝ × ℝ) : ℝ :=
  (-384 * p.1 * p.2) / |p.1 ^ 2 - 9 * p.2 ^ 2| ^ 3

/-- Regularity domain `{p ∈ ℝ × ℝ | 3 u² + 8 u v - 3 v² ≠ 0}` for the third-type Enneper curvature
pair. -/
def enneperDom3 : Set (ℝ × ℝ) := {p | 3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 ≠ 0}

/-- Gauss curvature `K(u, v) = (256 u² - 384 u v - 256 v²) / |3 u² + 8 u v - 3 v²|³` of the
third-type Enneper surface in isothermal coordinates. -/
noncomputable def enneperSol3K (p : ℝ × ℝ) : ℝ :=
  (256 * p.1 ^ 2 - 384 * p.1 * p.2 - 256 * p.2 ^ 2) /
    |3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2| ^ 3

/-- Normal curvature `κ(u, v) = (320 u² + 320 v²) / |3 u² + 8 u v - 3 v²|³` of the third-type
Enneper surface in isothermal coordinates. -/
noncomputable def enneperSol3Kappa (p : ℝ × ℝ) : ℝ :=
  (320 * p.1 ^ 2 + 320 * p.2 ^ 2) / |3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2| ^ 3

theorem enneperDom1_def : enneperDom1 = {p : ℝ × ℝ | p.1 ^ 2 - 9 * p.2 ^ 2 ≠ 0} := rfl
@[simp, grind =] theorem mem_enneperDom1_iff {p : ℝ × ℝ} :
    p ∈ enneperDom1 ↔ p.1 ^ 2 - 9 * p.2 ^ 2 ≠ 0 := Iff.rfl
theorem enneperSol1K_def (p : ℝ × ℝ) :
    enneperSol1K p = (64 * p.1 ^ 2 + 576 * p.2 ^ 2) / |p.1 ^ 2 - 9 * p.2 ^ 2| ^ 3 := rfl
theorem enneperSol1Kappa_def (p : ℝ × ℝ) :
    enneperSol1Kappa p = (-384 * p.1 * p.2) / |p.1 ^ 2 - 9 * p.2 ^ 2| ^ 3 := rfl

theorem enneperDom3_def :
    enneperDom3 = {p : ℝ × ℝ | 3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 ≠ 0} := rfl
@[simp, grind =] theorem mem_enneperDom3_iff {p : ℝ × ℝ} :
    p ∈ enneperDom3 ↔ 3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 ≠ 0 := Iff.rfl
theorem enneperSol3K_def (p : ℝ × ℝ) :
    enneperSol3K p =
      (256 * p.1 ^ 2 - 384 * p.1 * p.2 - 256 * p.2 ^ 2) /
        |3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2| ^ 3 := rfl
theorem enneperSol3Kappa_def (p : ℝ × ℝ) :
    enneperSol3Kappa p =
      (320 * p.1 ^ 2 + 320 * p.2 ^ 2) / |3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2| ^ 3 := rfl

private lemma deriv_const_mul_id (c t : ℝ) : deriv (fun s : ℝ ↦ c * s) t = c := by simp

/-- Unified PDE verification for linear Enneper quadruples `(2 t₁, t₁, t₂, c t₂)` with
`|c| = 2`. -/
private lemma isNaturalSystemSolutionOn_enneperLinear {c : ℝ} (hc : |c| = 2)
    {D : Set (ℝ × ℝ)} {K κ : ℝ × ℝ → ℝ} (hD : IsOpen D)
    (hdom : ∀ p, p ∈ D ↔ (2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - c * (p.1 - p.2)) ≠ 0)
    (hK : ∀ p ∈ D, K p =
      16 * (2 * ((p.1 + p.2) - c * (p.1 - p.2)) ^ 2 + c * (2 * (p.1 + p.2) - (p.1 - p.2)) ^ 2) /
        |(2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - c * (p.1 - p.2))| ^ 3)
    (hκ : ∀ p ∈ D, κ p =
      16 * (2 * ((p.1 + p.2) - c * (p.1 - p.2)) ^ 2 - c * (2 * (p.1 + p.2) - (p.1 - p.2)) ^ 2) /
        |(2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - c * (p.1 - p.2))| ^ 3) :
    IsNaturalSystemSolutionOn K κ (-1) D := by
  have hc_ne : c ≠ 0 := abs_ne_zero.mp (by rw [hc]; norm_num)
  refine isNaturalSystemSolutionOn_of_locally hD (Or.inr rfl) fun p₀ hp₀ ↦ ?_
  let t₁₀ : ℝ := p₀.1 + p₀.2
  let t₂₀ : ℝ := p₀.1 - p₀.2
  have hprod₀ := (hdom p₀).mp hp₀
  have h1₀ : 2 * t₁₀ - t₂₀ ≠ 0 := left_ne_zero_of_mul hprod₀
  have h2₀ : t₁₀ - c * t₂₀ ≠ 0 := right_ne_zero_of_mul hprod₀
  let r : ℝ := min (|2 * t₁₀ - t₂₀| / 4) (|t₁₀ - c * t₂₀| / 4)
  have hr : 0 < r := lt_min (div_pos (abs_pos.mpr h1₀) (by norm_num))
    (div_pos (abs_pos.mpr h2₀) (by norm_num))
  have hr1 : r ≤ |2 * t₁₀ - t₂₀| / 4 := min_le_left _ _
  have hr2 : r ≤ |t₁₀ - c * t₂₀| / 4 := min_le_right _ _
  let J₁ : Set ℝ := Set.Ioo (t₁₀ - r) (t₁₀ + r)
  let J₂ : Set ℝ := Set.Ioo (t₂₀ - r) (t₂₀ + r)
  have hsepG : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂, (2 : ℝ) * t₁ ≠ 1 * t₂ := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hdiff : |(2 * t₁ - t₂) - (2 * t₁₀ - t₂₀)| < 3 * r := by
      rw [show (2 * t₁ - t₂) - (2 * t₁₀ - t₂₀) = 2 * (t₁ - t₁₀) - (t₂ - t₂₀) by ring, abs_lt]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    rw [show 2 * t₁ - t₂ = 0 by linarith, zero_sub, abs_neg] at hdiff
    linarith [abs_pos.mpr h1₀]
  have hsepH : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂, (1 : ℝ) * t₁ ≠ c * t₂ := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hc_dist : |c * (t₂ - t₂₀)| < 2 * r := by
      rw [abs_mul, hc]
      exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩)
        (by norm_num)
    have hdiff : |(t₁ - c * t₂) - (t₁₀ - c * t₂₀)| < 3 * r := by
      calc |(t₁ - c * t₂) - (t₁₀ - c * t₂₀)|
          = |(t₁ - t₁₀) - c * (t₂ - t₂₀)| := by ring_nf
        _ ≤ |t₁ - t₁₀| + |c * (t₂ - t₂₀)| := abs_sub _ _
        _ < r + 2 * r := add_lt_add_of_lt_of_lt
            (abs_lt.mpr ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩) hc_dist
        _ = 3 * r := by ring
    rw [show t₁ - c * t₂ = 0 by linarith, zero_sub, abs_neg] at hdiff
    linarith [abs_pos.mpr h2₀]
  have hsub_dom : isotropDiamond J₁ J₂ ⊆ D := fun p hp ↦ (hdom p).mpr <|
    mul_ne_zero
      (by intro h0; exact hsepG (p.1 + p.2) hp.1 (p.1 - p.2) hp.2 (by linarith))
      (by intro h0; exact hsepH (p.1 + p.2) hp.1 (p.1 - p.2) hp.2 (by linarith))
  have hquad := isNaturalSystemSolutionOn_of_quadruple isOpen_Ioo isOpen_Ioo (Or.inr rfl)
    (g₁ := fun t ↦ (2 : ℝ) * t) (h₁ := fun t ↦ (1 : ℝ) * t)
    (g₂ := fun t ↦ (1 : ℝ) * t) (h₂ := fun t ↦ c * t)
    (contDiffOn_const.mul contDiffOn_id) (contDiffOn_const.mul contDiffOn_id)
    (contDiffOn_const.mul contDiffOn_id) (contDiffOn_const.mul contDiffOn_id)
    (fun t _ ↦ by rw [deriv_const_mul_id]; norm_num)
    (fun t _ ↦ by rw [deriv_const_mul_id]; norm_num)
    (fun t _ ↦ by rw [deriv_const_mul_id]; norm_num)
    (fun t _ ↦ by rw [deriv_const_mul_id]; exact hc_ne)
    hsepG hsepH
  have hp₀_mem : p₀ ∈ isotropDiamond J₁ J₂ := by
    rw [mem_isotropDiamond_iff]
    exact ⟨⟨by dsimp only [t₁₀]; linarith, by dsimp only [t₁₀]; linarith⟩,
      ⟨by dsimp only [t₂₀]; linarith, by dsimp only [t₂₀]; linarith⟩⟩
  have hsqrt : ∀ p : ℝ × ℝ,
      Real.sqrt |(2 * 1 / (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) ^ 2) *
        (1 * c / (1 * (p.1 + p.2) - c * (p.1 - p.2)) ^ 2)| =
        2 / |(2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - c * (p.1 - p.2))| := fun p ↦ by
    have hsq : |(2 * 1 / (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) ^ 2) *
        (1 * c / (1 * (p.1 + p.2) - c * (p.1 - p.2)) ^ 2)| =
        (2 / |(2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - c * (p.1 - p.2))|) ^ 2 := by
      rw [show 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = 2 * (p.1 + p.2) - (p.1 - p.2) by ring,
        show 1 * (p.1 + p.2) - c * (p.1 - p.2) = (p.1 + p.2) - c * (p.1 - p.2) by ring,
        div_mul_div_comm, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 1),
        abs_mul, abs_one, one_mul, hc, ← mul_pow, abs_pow]
      ring
    rw [hsq, Real.sqrt_sq (div_nonneg (by norm_num) (abs_nonneg _))]
  refine ⟨isotropDiamond J₁ J₂, hsub_dom, isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo, hp₀_mem,
    hquad.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)⟩
  · dsimp only
    let a : ℝ := 2 * (p.1 + p.2) - (p.1 - p.2)
    let b : ℝ := (p.1 + p.2) - c * (p.1 - p.2)
    have ha : a ≠ 0 := left_ne_zero_of_mul ((hdom p).mp (hsub_dom hp))
    have hb : b ≠ 0 := right_ne_zero_of_mul ((hdom p).mp (hsub_dom hp))
    have hab : |a * b| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero ha hb)
    have hab_sq : |a * b| ^ 2 = (a * b) ^ 2 := sq_abs _
    rw [liouvilleToNatK_def, liouvilleFrac_def, liouvilleFrac_def,
      deriv_const_mul_id, deriv_const_mul_id, deriv_const_mul_id, deriv_const_mul_id,
      hsqrt p, hK p (hsub_dom hp)]
    change -8 * -1 * (2 / |a * b|) *
        (2 * 1 / (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) ^ 2 +
          1 * c / (1 * (p.1 + p.2) - c * (p.1 - p.2)) ^ 2) =
      16 * (2 * b ^ 2 + c * a ^ 2) / |a * b| ^ 3
    rw [show 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = a by dsimp only [a]; ring,
      show 1 * (p.1 + p.2) - c * (p.1 - p.2) = b by dsimp only [b]; ring]
    field_simp [ha, hb, hab]
    linear_combination 16 * (2 * b ^ 2 + c * a ^ 2) * hab_sq
  · dsimp only
    let a : ℝ := 2 * (p.1 + p.2) - (p.1 - p.2)
    let b : ℝ := (p.1 + p.2) - c * (p.1 - p.2)
    have ha : a ≠ 0 := left_ne_zero_of_mul ((hdom p).mp (hsub_dom hp))
    have hb : b ≠ 0 := right_ne_zero_of_mul ((hdom p).mp (hsub_dom hp))
    have hab : |a * b| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero ha hb)
    have hab_sq : |a * b| ^ 2 = (a * b) ^ 2 := sq_abs _
    rw [liouvilleToNatKappa_def, liouvilleFrac_def, liouvilleFrac_def,
      deriv_const_mul_id, deriv_const_mul_id, deriv_const_mul_id, deriv_const_mul_id,
      hsqrt p, hκ p (hsub_dom hp)]
    change -8 * -1 * (2 / |a * b|) *
        (2 * 1 / (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) ^ 2 -
          1 * c / (1 * (p.1 + p.2) - c * (p.1 - p.2)) ^ 2) =
      16 * (2 * b ^ 2 - c * a ^ 2) / |a * b| ^ 3
    rw [show 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = a by dsimp only [a]; ring,
      show 1 * (p.1 + p.2) - c * (p.1 - p.2) = b by dsimp only [b]; ring]
    field_simp [ha, hb, hab]
    linear_combination 16 * (2 * b ^ 2 - c * a ^ 2) * hab_sq

/-- The rational pair `(enneperSol1K, enneperSol1Kappa)` solves the natural PDE system on
`enneperDom1` for `δ = -1` with strictly positive discriminant `K² - κ² > 0`, and `(1, 0)` lies in
`enneperDom1`. -/
theorem isNaturalSystemSolutionOn_enneperSol1 :
    IsNaturalSystemSolutionOn enneperSol1K enneperSol1Kappa (-1) enneperDom1 ∧
      (∀ p ∈ enneperDom1, 0 < enneperSol1K p ^ 2 - enneperSol1Kappa p ^ 2) ∧
      ((1 : ℝ), (0 : ℝ)) ∈ enneperDom1 := by
  have hopen : IsOpen enneperDom1 :=
    isOpen_ne.preimage ((continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2)))
  have hprod : ∀ p : ℝ × ℝ,
      (2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - (2 : ℝ) * (p.1 - p.2)) =
        -(p.1 ^ 2 - 9 * p.2 ^ 2) := fun _ ↦ by ring
  refine ⟨isNaturalSystemSolutionOn_enneperLinear (c := 2) (by norm_num) hopen
      (fun p ↦ by rw [mem_enneperDom1_iff, hprod p, neg_ne_zero])
      (fun p _ ↦ by rw [enneperSol1K_def, hprod p, abs_neg]; congr 1; ring)
      (fun p _ ↦ by rw [enneperSol1Kappa_def, hprod p, abs_neg]; congr 1; ring),
    fun p hp ↦ ?_, by norm_num [enneperDom1]⟩
  rw [enneperSol1K_def, enneperSol1Kappa_def, div_pow, div_pow, ← sub_div,
    show (64 * p.1 ^ 2 + 576 * p.2 ^ 2) ^ 2 - (-384 * p.1 * p.2) ^ 2 =
      4096 * (p.1 ^ 2 - 9 * p.2 ^ 2) ^ 2 by ring]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hp))
    (pow_pos (pow_pos (abs_pos.mpr hp) 3) 2)

/-- The rational pair `(enneperSol3K, enneperSol3Kappa)` solves the natural PDE system on
`enneperDom3` for `δ = -1` with strictly negative discriminant `K² - κ² < 0`, and `(1, 0)` lies in
`enneperDom3`. -/
theorem isNaturalSystemSolutionOn_enneperSol3 :
    IsNaturalSystemSolutionOn enneperSol3K enneperSol3Kappa (-1) enneperDom3 ∧
      (∀ p ∈ enneperDom3, enneperSol3K p ^ 2 - enneperSol3Kappa p ^ 2 < 0) ∧
      ((1 : ℝ), (0 : ℝ)) ∈ enneperDom3 := by
  have hopen : IsOpen enneperDom3 :=
    isOpen_ne.preimage (((continuous_const.mul (continuous_fst.pow 2)).add
      ((continuous_const.mul continuous_fst).mul continuous_snd)).sub
      (continuous_const.mul (continuous_snd.pow 2)))
  have hprod : ∀ p : ℝ × ℝ,
      (2 * (p.1 + p.2) - (p.1 - p.2)) * ((p.1 + p.2) - (-2 : ℝ) * (p.1 - p.2)) =
        3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 := fun _ ↦ by ring
  refine ⟨isNaturalSystemSolutionOn_enneperLinear (c := -2) (by norm_num) hopen
      (fun p ↦ by rw [mem_enneperDom3_iff, hprod p])
      (fun p _ ↦ by rw [enneperSol3K_def, hprod p]; congr 1; ring)
      (fun p _ ↦ by rw [enneperSol3Kappa_def, hprod p]; congr 1; ring),
    fun p hp ↦ ?_, by norm_num [enneperDom3]⟩
  rw [enneperSol3K_def, enneperSol3Kappa_def, div_pow, div_pow, ← sub_div,
    show (256 * p.1 ^ 2 - 384 * p.1 * p.2 - 256 * p.2 ^ 2) ^ 2 -
        (320 * p.1 ^ 2 + 320 * p.2 ^ 2) ^ 2 =
      -4096 * (3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2) ^ 2 by ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hp))
    (pow_pos (pow_pos (abs_pos.mpr hp) 3) 2)

end EnneperSolutions

end Papers.arxiv_2108_00585
