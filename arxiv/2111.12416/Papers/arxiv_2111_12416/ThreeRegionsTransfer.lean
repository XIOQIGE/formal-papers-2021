module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.ThreeRegions
public import Papers.arxiv_2111_12416.TwoRegionsWayInOut

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Region Zone Conjugacies, Central-Strip Transfer, and Right-Zone Exit Confinement

Reusable zone-shift conjugacies and quantitative transition bounds for Theorem 2
(`\label{thm:3r.simple}`, lines 463–483) of Penalva, Desroches, Teruel, and Vich
(`arXiv:2111.12416v1`) under standard Lean axioms:

1. **Zone shifts (`shiftL`, `shiftR`)**: isometric affine translations conjugating `threeRegionFlow`
   on `{x ≤ ρ}` (resp. `{μ ≤ x}`) to `twoRegionFlow` on `{x ≤ 0}` (resp. `{0 ≤ x}`), and
   evaluating `twoRegionDistL` along `twoRegionEntryCurveCorrected`.
2. **Central-strip transfer (`central_strip_transfer_estimate`)**: quadratic Taylor + MVT transfer
   bound along `threeRegionSolC`, deriving `|d_R - |ρ / μ| * d_L| ≤ C_err * d_L^2` directly from
   the central-zone ODE without smuggled external bounds.
3. **Right-zone exit confinement (`right_zone_exit_confinement`)**: uniform half-space `{x ≥ 0}`
   confinement up to the first exit time `t_o` on `twoRegionDistR k ε t_o q = δ` for initial points
   near `twoRegionPointR k ε`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem pointA_def (m ε : ℝ) :
    twoRegionPointA m ε = WithLp.toLp 2 ![0, -ε, m * ε] := rfl

private theorem pointR_def (k ε : ℝ) :
    twoRegionPointR k ε = WithLp.toLp 2 ![0, -ε, -k * ε] := rfl

private theorem slicePointL_def (m z₀ ε t : ℝ) :
    twoRegionSlicePointL m z₀ ε t =
      WithLp.toLp 2 ![z₀ + ε * t - m * ε, -m * (z₀ + ε * t - m * ε) - ε, z₀ + ε * t] := rfl

private theorem slicePointR_def (k z₀ ε t : ℝ) :
    twoRegionSlicePointR k z₀ ε t =
      WithLp.toLp 2 ![z₀ + ε * t + k * ε, k * (z₀ + ε * t + k * ε) - ε, z₀ + ε * t] := rfl

private theorem distL_def (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionDistL m ε t p =
      dist (twoRegionSolL m ε t p) (twoRegionSlicePointL m (p 2) ε t) := rfl

private theorem entryCurveCorrected_def (m ε δ zᵢ : ℝ) :
    twoRegionEntryCurveCorrected m ε δ zᵢ =
      WithLp.toLp 2 ![zᵢ - m * ε, -m * (zᵢ - m * ε) - ε + δ, zᵢ] := rfl

private theorem ampRSq_def (k ε y₀ z₀ : ℝ) :
    twoRegionAmpRSq k ε y₀ z₀ =
      (4 / (4 - k ^ 2)) * ((y₀ + ε) ^ 2 + (z₀ + k * ε) * (z₀ - k * y₀)) := rfl

/-! ### 1. Affine zone-shift conjugacies and left-zone entry distance -/

/-- Left-zone affine translation mapping `{x ≤ 0}` onto `{x ≤ ρ}` and `twoRegionSlowAttracting`
onto `threeRegionSlowAttracting`. -/
@[expose] noncomputable def shiftL (m ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![w 0 + ρ, w 1 - m * ρ, w 2 + ρ]

/-- Definitional expansion of `shiftL`. -/
theorem shiftL_def (m ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    shiftL m ρ w = WithLp.toLp 2 ![w 0 + ρ, w 1 - m * ρ, w 2 + ρ] := rfl

@[simp, grind =] theorem shiftL_apply_zero (m ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftL m ρ w) 0 = w 0 + ρ := rfl

@[simp, grind =] theorem shiftL_apply_one (m ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftL m ρ w) 1 = w 1 - m * ρ := rfl

@[simp, grind =] theorem shiftL_apply_two (m ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftL m ρ w) 2 = w 2 + ρ := rfl

/-- Right-zone affine translation mapping `{0 ≤ x}` onto `{μ ≤ x}` and `twoRegionSlowRepelling`
onto `threeRegionSlowRepelling`. -/
@[expose] noncomputable def shiftR (k μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![w 0 + μ, w 1 + k * μ, w 2 + μ]

/-- Definitional expansion of `shiftR`. -/
theorem shiftR_def (k μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    shiftR k μ w = WithLp.toLp 2 ![w 0 + μ, w 1 + k * μ, w 2 + μ] := rfl

@[simp, grind =] theorem shiftR_apply_zero (k μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftR k μ w) 0 = w 0 + μ := rfl

@[simp, grind =] theorem shiftR_apply_one (k μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftR k μ w) 1 = w 1 + k * μ := rfl

@[simp, grind =] theorem shiftR_apply_two (k μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (shiftR k μ w) 2 = w 2 + μ := rfl

/-- `shiftL m ρ` is an isometry on `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_shiftL (m ρ : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    dist (shiftL m ρ u) (shiftL m ρ v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm,
    ← Real.sqrt_sq (norm_nonneg (shiftL m ρ u - shiftL m ρ v)),
    ← Real.sqrt_sq (norm_nonneg (u - v)),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1; simp [shiftL, Real.norm_eq_abs, sq_abs]

/-- `shiftR k μ` is an isometry on `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_shiftR (k μ : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    dist (shiftR k μ u) (shiftR k μ v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm,
    ← Real.sqrt_sq (norm_nonneg (shiftR k μ u - shiftR k μ v)),
    ← Real.sqrt_sq (norm_nonneg (u - v)),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1; simp [shiftR, Real.norm_eq_abs, sq_abs]

/-- `shiftL` maps the shifted entry curve `zᵢ - ρ` to the unshifted entry curve at `zᵢ`. -/
theorem shiftL_entryCurve (m ρ ε δ zᵢ : ℝ) :
    shiftL m ρ (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)) =
      twoRegionEntryCurveCorrected m ε δ zᵢ := by
  apply euclideanThree_ext <;> simp [shiftL, entryCurveCorrected_def] <;> ring

/-- `shiftL` maps `twoRegionPointA m ε` to `threeRegionPointA m ρ ε`. -/
theorem shiftL_pointA (m ρ ε : ℝ) :
    shiftL m ρ (twoRegionPointA m ε) = threeRegionPointA m ρ ε := by
  apply euclideanThree_ext <;> simp [shiftL, pointA_def, threeRegionPointA_def] <;> ring

/-- `shiftL` translates `twoRegionSlicePointL` in `z` by `+ ρ`. -/
theorem shiftL_slicePointL (m ρ z₀ ε t : ℝ) :
    shiftL m ρ (twoRegionSlicePointL m z₀ ε t) = twoRegionSlicePointL m (z₀ + ρ) ε t := by
  apply euclideanThree_ext <;> simp [shiftL, slicePointL_def] <;> ring

/-- `shiftR` maps `twoRegionPointR k ε` to `threeRegionPointR k μ ε`. -/
theorem shiftR_pointR (k μ ε : ℝ) :
    shiftR k μ (twoRegionPointR k ε) = threeRegionPointR k μ ε := by
  apply euclideanThree_ext <;> simp [shiftR, pointR_def, threeRegionPointR_def] <;> ring

/-- `shiftR` translates `twoRegionSlicePointR` in `z` by `+ μ`. -/
theorem shiftR_slicePointR (k μ z₀ ε t : ℝ) :
    shiftR k μ (twoRegionSlicePointR k z₀ ε t) = twoRegionSlicePointR k (z₀ + μ) ε t := by
  apply euclideanThree_ext <;> simp [shiftR, slicePointR_def] <;> ring

/-- Left-zone flow equivariance: while `twoRegionFlow` stays in `{x ≤ 0}`, `threeRegionFlow`
from `shiftL m ρ w` equals `shiftL m ρ` applied to `twoRegionFlow`. -/
theorem threeRegionFlow_shiftL {m k ρ μ ε t : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin 3))
    (hmem : ∀ s ∈ uIcc 0 t, (twoRegionFlow m k ε s w) 0 ≤ 0) :
    threeRegionFlow m k ρ μ ε hρ hμ t (shiftL m ρ w) =
      shiftL m ρ (twoRegionFlow m k ε t w) := by
  let γ := fun s ↦ shiftL m ρ (twoRegionFlow m k ε s w)
  have hF : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-m * u 0 - u 1, u 0 - u 2, ε])
      (threeRegionVec m k ρ μ ε) { u | u 0 ≤ ρ } := fun u hu ↦ by
    apply euclideanThree_ext <;>
      simp [threeRegionVec_def, threeRegionMap_of_le_left (hρ.trans hμ) hu]
  have hγd : ∀ s ∈ uIcc 0 t, HasDerivAt γ (WithLp.toLp 2
      ![-m * (γ s) 0 - (γ s) 1, (γ s) 0 - (γ s) 2, ε]) s := fun s hs ↦ by
    have hd := hasDerivAt_twoRegionFlow m k ε w s
    let pr (i : Fin 3) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have h0 := (((pr 0).hasFDerivAt.comp_hasDerivAt s hd).add_const ρ)
    have h1 := (((pr 1).hasFDerivAt.comp_hasDerivAt s hd).sub_const (m * ρ))
    have h2 := (((pr 2).hasFDerivAt.comp_hasDerivAt s hd).add_const ρ)
    have h0' : HasDerivAt (fun r ↦ (γ r) 0) (-m * (γ s) 0 - (γ s) 1) s :=
      h0.congr_deriv (by
        simp [pr, γ, shiftL, twoRegionMap_of_nonpos (hmem s hs)]; ring)
    have h1' : HasDerivAt (fun r ↦ (γ r) 1) ((γ s) 0 - (γ s) 2) s :=
      h1.congr_deriv (by simp [pr, γ, shiftL])
    have h2' : HasDerivAt (fun r ↦ (γ r) 2) ε s := h2.congr_deriv (by simp [pr])
    have hcomp : γ = fun r ↦ (γ r) 0 • PiLp.single 2 0 1 + (γ r) 1 • PiLp.single 2 1 1 +
        (γ r) 2 • PiLp.single 2 2 1 := funext fun _ ↦ by apply euclideanThree_ext <;> simp
    rw [hcomp]
    exact (((h0'.smul_const _).add (h1'.smul_const _)).add (h2'.smul_const _)).congr_deriv
      (by apply euclideanThree_ext <;> simp)
  have hmemZ : ∀ s ∈ uIcc 0 t, (γ s) 0 ≤ ρ := fun s hs ↦ by
    change (twoRegionFlow m k ε s w) 0 + ρ ≤ ρ; linarith [hmem s hs]
  simpa [γ, threeRegionFlow_def, Flow.map_zero_apply] using
    (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
      (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) hF hγd hmemZ).symm

/-- Right-zone flow equivariance: while `twoRegionFlow` stays in `{0 ≤ x}`, `threeRegionFlow`
from `shiftR k μ w` equals `shiftR k μ` applied to `twoRegionFlow`. -/
theorem threeRegionFlow_shiftR {m k ρ μ ε t : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin 3))
    (hmem : ∀ s ∈ uIcc 0 t, 0 ≤ (twoRegionFlow m k ε s w) 0) :
    threeRegionFlow m k ρ μ ε hρ hμ t (shiftR k μ w) =
      shiftR k μ (twoRegionFlow m k ε t w) := by
  let γ := fun s ↦ shiftR k μ (twoRegionFlow m k ε s w)
  have hF : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![k * u 0 - u 1, u 0 - u 2, ε])
      (threeRegionVec m k ρ μ ε) { u | μ ≤ u 0 } := fun u hu ↦ by
    apply euclideanThree_ext <;>
      simp [threeRegionVec_def, threeRegionMap_of_ge_right (hρ.trans hμ) hu]
  have hγd : ∀ s ∈ uIcc 0 t, HasDerivAt γ (WithLp.toLp 2
      ![k * (γ s) 0 - (γ s) 1, (γ s) 0 - (γ s) 2, ε]) s := fun s hs ↦ by
    have hd := hasDerivAt_twoRegionFlow m k ε w s
    let pr (i : Fin 3) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have h0 := (((pr 0).hasFDerivAt.comp_hasDerivAt s hd).add_const μ)
    have h1 := (((pr 1).hasFDerivAt.comp_hasDerivAt s hd).add_const (k * μ))
    have h2 := (((pr 2).hasFDerivAt.comp_hasDerivAt s hd).add_const μ)
    have h0' : HasDerivAt (fun r ↦ (γ r) 0) (k * (γ s) 0 - (γ s) 1) s :=
      h0.congr_deriv (by
        simp [pr, γ, shiftR, twoRegionMap_of_nonneg (hmem s hs)]; ring)
    have h1' : HasDerivAt (fun r ↦ (γ r) 1) ((γ s) 0 - (γ s) 2) s :=
      h1.congr_deriv (by simp [pr, γ, shiftR])
    have h2' : HasDerivAt (fun r ↦ (γ r) 2) ε s := h2.congr_deriv (by simp [pr])
    have hcomp : γ = fun r ↦ (γ r) 0 • PiLp.single 2 0 1 + (γ r) 1 • PiLp.single 2 1 1 +
        (γ r) 2 • PiLp.single 2 2 1 := funext fun _ ↦ by apply euclideanThree_ext <;> simp
    rw [hcomp]
    exact (((h0'.smul_const _).add (h1'.smul_const _)).add (h2'.smul_const _)).congr_deriv
      (by apply euclideanThree_ext <;> simp)
  have hmemZ : ∀ s ∈ uIcc 0 t, μ ≤ (γ s) 0 := fun s hs ↦ by
    change μ ≤ (twoRegionFlow m k ε s w) 0 + μ; linarith [hmem s hs]
  simpa [γ, threeRegionFlow_def, Flow.map_zero_apply] using
    (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
      (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) hF hγd hmemZ).symm

/-- Exact Lemma 2 left-zone distance along `twoRegionEntryCurveCorrected m ε δ z`. -/
theorem distL_entryCorrected_eq {m ε δ : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (hδ : 0 < δ)
    (z s : ℝ) :
    twoRegionDistL m ε s (twoRegionEntryCurveCorrected m ε δ z) =
      δ * Real.exp (-m / 2 * s) *
        (Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) s) /
          Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) 0)) := by
  let pRef : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -ε + δ, m * ε]
  have hdist_eq : twoRegionDistL m ε s (twoRegionEntryCurveCorrected m ε δ z) =
      twoRegionDistL m ε s pRef := by
    rw [distL_def, distL_def,
      dist_horizontal_three (u := twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ z))
        (v := twoRegionSlicePointL m ((twoRegionEntryCurveCorrected m ε δ z) 2) ε s) rfl,
      dist_horizontal_three (u := twoRegionSolL m ε s pRef)
        (v := twoRegionSlicePointL m (pRef 2) ε s) rfl]
    congr 1
    have he0 : (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ z)) 0 -
        (twoRegionSlicePointL m ((twoRegionEntryCurveCorrected m ε δ z) 2) ε s) 0 =
        (twoRegionSolL m ε s pRef) 0 - (twoRegionSlicePointL m (pRef 2) ε s) 0 := by
      change (z + ε * s - m * ε + Real.exp (-m / 2 * s) *
          (((z - m * ε) - z + m * ε) * Real.cos (Dynamics.focusFreq m * s) +
            ((-m * (z - m * ε + (z - m * ε)) - 2 * (-m * (z - m * ε) - ε + δ + ε)) /
              Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * s))) -
          (z + ε * s - m * ε) =
        (m * ε + ε * s - m * ε + Real.exp (-m / 2 * s) *
          ((0 - m * ε + m * ε) * Real.cos (Dynamics.focusFreq m * s) +
            ((-m * (m * ε - m * ε + 0) - 2 * (-ε + δ + ε)) / Real.sqrt (4 - m ^ 2)) *
              Real.sin (Dynamics.focusFreq m * s))) - (m * ε + ε * s - m * ε)
      ring
    have he1 : (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ z)) 1 -
        (twoRegionSlicePointL m ((twoRegionEntryCurveCorrected m ε δ z) 2) ε s) 1 =
        (twoRegionSolL m ε s pRef) 1 - (twoRegionSlicePointL m (pRef 2) ε s) 1 := by
      change (-m * (z + ε * s - m * ε) - ε + Real.exp (-m / 2 * s) *
          ((m * (z - m * ε) + (-m * (z - m * ε) - ε + δ + ε)) *
              Real.cos (Dynamics.focusFreq m * s) +
            ((m ^ 2 * (z - m * ε) + m * (-m * (z - m * ε) - ε + δ + ε) +
                2 * ((z - m * ε) - z + m * ε)) / Real.sqrt (4 - m ^ 2)) *
              Real.sin (Dynamics.focusFreq m * s))) - (-m * (z + ε * s - m * ε) - ε) =
        (-m * (m * ε + ε * s - m * ε) - ε + Real.exp (-m / 2 * s) *
          ((m * (m * ε - m * ε) + (-ε + δ + ε)) * Real.cos (Dynamics.focusFreq m * s) +
            ((m ^ 2 * (m * ε - m * ε) + m * (-ε + δ + ε) + 2 * (0 - m * ε + m * ε)) /
              Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * s))) -
          (-m * (m * ε + ε * s - m * ε) - ε)
      ring
    rw [he0, he1]
  have hne : pRef ≠ twoRegionPointA m ε := fun h ↦ by
    have h1 : (-ε + δ) = -ε := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h
    linarith
  have h0 : twoRegionDistL m ε 0 pRef = δ := by
    rw [distL_def, twoRegionSolL_zero,
      dist_horizontal_three (u := pRef) (v := twoRegionSlicePointL m (pRef 2) ε 0)
        (by simp [slicePointL_def])]
    simp [slicePointL_def, pRef, Real.sqrt_sq hδ.le]
  rw [hdist_eq, (twoRegionDistL_eq hm0 hm2 ε (-ε + δ) (m * ε) s).2 hne, h0]

/-! ### 2. Central-strip transfer estimate (`threeRegionSolC`) -/

private theorem distL_slice_coords (m ρ ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp0 : p 0 = ρ) :
    let Δy := p 1 - (-m * ρ - ε)
    let Δz := p 2 - (ρ + m * ε)
    dist p (twoRegionSlicePointL m (p 2) ε 0) = Real.sqrt (Δz ^ 2 + (Δy + m * Δz) ^ 2) := by
  intro Δy Δz
  rw [dist_horizontal_three (by simp [slicePointL_def])]
  congr 1
  have h0 : p 0 - (twoRegionSlicePointL m (p 2) ε 0) 0 = -Δz := by
    simp [slicePointL_def, hp0, Δz]; ring
  have h1 : p 1 - (twoRegionSlicePointL m (p 2) ε 0) 1 = Δy + m * Δz := by
    simp [slicePointL_def, Δy, Δz]; ring
  rw [h0, h1, neg_sq]

private theorem distR_slice_coords (k μ ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp0 : p 0 = μ) :
    let Δy := p 1 - (k * μ - ε)
    let Δz := p 2 - (μ - k * ε)
    dist p (twoRegionSlicePointR k (p 2) ε 0) = Real.sqrt (Δz ^ 2 + (Δy - k * Δz) ^ 2) := by
  intro Δy Δz
  rw [dist_horizontal_three (by simp [slicePointR_def])]
  congr 1
  have h0 : p 0 - (twoRegionSlicePointR k (p 2) ε 0) 0 = -Δz := by
    simp [slicePointR_def, hp0, Δz]; ring
  have h1 : p 1 - (twoRegionSlicePointR k (p 2) ε 0) 1 = Δy - k * Δz := by
    simp [slicePointR_def, Δy, Δz]; ring
  rw [h0, h1, neg_sq]

private theorem mvt_abs_le {g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hM : ∀ s ∈ Icc a b, |g' s| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    |g t₂ - g t₁| ≤ M * |t₂ - t₁| := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g' a)).trans (hM a ⟨le_rfl, hab⟩)
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun s hs ↦ (hg s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩).continuousAt.continuousWithinAt)
      fun s hs ↦ hg s ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩
    have hc_Icc : c ∈ Icc a b := ⟨ht₁.1.trans hc_mem.1.le, hc_mem.2.le.trans ht₂.2⟩
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hc_eq
    rw [← hc_eq, abs_mul, abs_of_pos (sub_pos.2 hlt)]
    exact mul_le_mul_of_nonneg_right (hM c hc_Icc) (sub_pos.2 hlt).le
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun s hs ↦ (hg s ⟨ht₂.1.trans hs.1, hs.2.trans ht₁.2⟩).continuousAt.continuousWithinAt)
      fun s hs ↦ hg s ⟨ht₂.1.trans hs.1.le, hs.2.le.trans ht₁.2⟩
    have hc_Icc : c ∈ Icc a b := ⟨ht₂.1.trans hc_mem.1.le, hc_mem.2.le.trans ht₁.2⟩
    rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hc_eq
    rw [abs_sub_comm, ← hc_eq, abs_mul, abs_of_pos (sub_pos.2 hgt), abs_sub_comm t₂ t₁,
      abs_of_pos (sub_pos.2 hgt)]
    exact mul_le_mul_of_nonneg_right (hM c hc_Icc) (sub_pos.2 hgt).le

private theorem quad_taylor_abs_le {g g' g'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s)
    (hM : ∀ s ∈ Icc a b, |g'' s| ≤ M)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) :
    |(g t₁ - g t₀) - g' t₀ * (t₁ - t₀)| ≤ M * (t₁ - t₀) ^ 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g'' a)).trans (hM a ⟨le_rfl, hab⟩)
  rcases eq_or_ne t₁ t₀ with rfl | hne
  · simp
  · have hslope : ∃ c ∈ Icc a b, c ∈ uIcc t₀ t₁ ∧ g t₁ - g t₀ = g' c * (t₁ - t₀) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
          (fun s hs ↦ (hg s ⟨ht₁.1.trans hs.1, hs.2.trans ht₀.2⟩).continuousAt.continuousWithinAt)
          fun s hs ↦ hg s ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₀.2⟩
        rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hc_eq
        refine ⟨c, ⟨ht₁.1.trans hc_mem.1.le, hc_mem.2.le.trans ht₀.2⟩,
          uIcc_of_ge hlt.le ▸ ⟨hc_mem.1.le, hc_mem.2.le⟩, by linarith⟩
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt
          (fun s hs ↦ (hg s ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩).continuousAt.continuousWithinAt)
          fun s hs ↦ hg s ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht₁.2⟩
        rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hc_eq
        refine ⟨c, ⟨ht₀.1.trans hc_mem.1.le, hc_mem.2.le.trans ht₁.2⟩,
          uIcc_of_le hgt.le ▸ ⟨hc_mem.1.le, hc_mem.2.le⟩, hc_eq.symm⟩
    obtain ⟨c, hc_Icc, hc_uIcc, hc_eq⟩ := hslope
    rw [hc_eq, ← sub_mul, abs_mul]
    have hc_dist : |c - t₀| ≤ |t₁ - t₀| := by
      rcases le_or_gt t₀ t₁ with hle | hgt
      · rw [uIcc_of_le hle] at hc_uIcc
        rw [abs_of_nonneg (sub_nonneg.2 hc_uIcc.1), abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [hc_uIcc.2]
      · rw [uIcc_of_ge hgt.le] at hc_uIcc
        rw [abs_sub_comm, abs_sub_comm t₁ t₀, abs_of_nonneg (sub_nonneg.2 hc_uIcc.2),
          abs_of_nonneg (sub_nonneg.2 hgt.le)]
        linarith [hc_uIcc.1]
    have hdiff := (mvt_abs_le hab hg' hM ht₀ hc_Icc).trans
      (mul_le_mul_of_nonneg_left hc_dist hM_nn)
    calc |g' c - g' t₀| * |t₁ - t₀|
        ≤ (M * |t₁ - t₀|) * |t₁ - t₀| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      _ = M * (t₁ - t₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Exact identity `m + l = (m + k) * μ / (μ - ρ)` for `ρ < μ`. -/
theorem threeRegionSlope_add_left_eq {m k ρ μ : ℝ} (hρμ : ρ < μ) :
    m + threeRegionSlope m k ρ μ = (m + k) * μ / (μ - ρ) := by
  rw [threeRegionSlope_def]; field_simp [(sub_pos.2 hρμ).ne']; ring

/-- Positivity `0 < m + l` whenever `ρ < 0 < μ` and `0 < m + k`, discharging the guard in
`lemma_mk_connection`. -/
theorem threeRegionSlope_add_left_pos {m k ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hmk : 0 < m + k) :
    0 < m + threeRegionSlope m k ρ μ := by
  rw [threeRegionSlope_add_left_eq (hρ.trans hμ)]
  exact div_pos (mul_pos hmk hμ) (sub_pos.2 (hρ.trans hμ))

/-- Central-strip transition estimate along `threeRegionSolC`: for `p` on `{x = ρ}` within
`d_L < r₀` of `threeRegionPointA`, the trajectory crosses `[ρ, μ]` monotonically at time `t_c`
and satisfies `|d_R - |ρ / μ| * d_L| ≤ C_err * d_L^2`. -/
theorem central_strip_transfer_estimate {ρ μ ε : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε)
    (hm0 : 0 < connSlopeM ρ μ ε) (hk0 : 0 < connSlopeK ρ μ ε) :
    let m := connSlopeM ρ μ ε
    let k := connSlopeK ρ μ ε
    let l := threeRegionSlope m k ρ μ
    let n := threeRegionIntercept m k ρ μ
    let tHat := connFlightTime ρ μ ε
    ∃ r₀ > 0, ∃ τ₀ > 0, ∃ C_err C_p : ℝ, 0 < C_err ∧ 0 < C_p ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = ρ →
        let dL := dist p (twoRegionSlicePointL m (p 2) ε 0)
        dL < r₀ →
        ∃ t_c ∈ Ioo 0 (tHat + τ₀),
          (∀ s ∈ Icc 0 t_c, (threeRegionSolC l n ε s p) 0 ∈ Icc ρ μ) ∧
          (∀ s ∈ Ico 0 t_c, (threeRegionSolC l n ε s p) 0 < μ) ∧
          (threeRegionSolC l n ε t_c p) 0 = μ ∧
          |t_c - tHat| ≤ C_p * dL ∧
          dist (threeRegionSolC l n ε t_c p) (threeRegionPointR k μ ε) ≤ C_p * dL ∧
          |dist (threeRegionSolC l n ε t_c p)
              (twoRegionSlicePointR k ((threeRegionSolC l n ε t_c p) 2) ε 0) -
            |ρ / μ| * dL| ≤ C_err * dL ^ 2 := by
  intro m k l n tHat
  have hρμ : ρ < μ := hρ.trans hμ
  have hmk : 0 < m + k := add_pos hm0 hk0
  have hml : 0 < m + l := threeRegionSlope_add_left_pos hρ hμ hmk
  obtain ⟨_, htHat_pos⟩ := connFlightTime_eq_sqrt ρ μ ε
  obtain ⟨hl_eq, hl_abs, hfreq⟩ := threeRegionSlope_conn_eq hρ hμ hε.ne'
  change l = (2 / tHat) * Real.log |ρ / μ| at hl_eq
  change |l| < 2 at hl_abs
  have hξ_pos : 0 < Dynamics.focusFreq l := Dynamics.focusFreq_pos hl_abs
  have hΔ_pos : 0 < 4 - l ^ 2 := by have := sq_lt_sq.2 (by simpa using hl_abs : |l| < |2|); linarith
  have hD_pos : 0 < Real.sqrt (4 - l ^ 2) := Real.sqrt_pos.2 hΔ_pos
  have hconn := threeRegionSolC_connect hρ hμ hε.ne'
  have hexp_tHat : Real.exp (l / 2 * tHat) = -ρ / μ := by
    have htHat_ne : tHat ≠ 0 := htHat_pos.ne'
    rw [show l / 2 * tHat = Real.log |ρ / μ| by
        rw [hl_eq]; field_simp [htHat_ne],
      Real.exp_log (abs_pos.2 (div_ne_zero hρ.ne hμ.ne')), abs_div, abs_of_neg hρ, abs_of_pos hμ]
  have hbal : (k - l) * μ + ρ * (m + l) = 0 := by
    dsimp [l]; rw [threeRegionSlope_def]; field_simp [(sub_pos.2 hρμ).ne']; ring
  set T₁ := tHat + 1
  have hT₁_pos : 0 < T₁ := by positivity
  set E : ℝ := max 1 (Real.exp (l / 2 * T₁))
  have hE_ge1 : 1 ≤ E := le_max_left _ _
  have hE_bound : ∀ t ∈ Icc 0 T₁, Real.exp (l / 2 * t) ≤ E := fun t ht ↦ by
    rcases le_or_gt 0 l with hl0 | hl0
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (div_nonneg hl0 zero_le_two))).trans
        (le_max_right _ _)
    · have hle0 : l / 2 * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hl0]) ht.1
      exact (Real.exp_le_one_iff.2 hle0).trans hE_ge1
  set ξ := Dynamics.focusFreq l
  set g₀ : ℝ → ℝ := fun t ↦ (threeRegionSolC l n ε t (threeRegionPointA m ρ ε)) 0
  set g₀' : ℝ → ℝ := fun t ↦ ε * (1 + ((m + l) / ξ) * Real.sin (ξ * t) * Real.exp (l / 2 * t))
  set g₀'' : ℝ → ℝ := fun t ↦
    ε * ((m + l) / ξ) * Real.exp (l / 2 * t) * (ξ * Real.cos (ξ * t) + (l / 2) * Real.sin (ξ * t))
  have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ (g₀' t) t :=
    hasDerivAt_threeRegionSolC_pointA_zero hρ hμ hl_abs
  have hg₀'_deriv : ∀ t : ℝ, HasDerivAt g₀' (g₀'' t) t := fun t ↦ by
    have hs := ((hasDerivAt_id' t).const_mul ξ).sin
    have he := ((hasDerivAt_id' t).const_mul (l / 2)).exp
    have hmul := (hs.const_mul ((m + l) / ξ)).mul he
    exact ((hmul.const_add 1).const_mul ε).congr_deriv (by dsimp [g₀'']; ring)
  set M_X : ℝ := 1 + ε * ((m + l) / ξ) * E * (ξ + |l| / 2)
  have hM_X_pos : 0 < M_X := by positivity
  have hM_X_bound : ∀ t ∈ Icc 0 T₁, |g₀'' t| ≤ M_X := fun t ht ↦ by
    have htrig : |ξ * Real.cos (ξ * t) + (l / 2) * Real.sin (ξ * t)| ≤ ξ + |l| / 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_cos_le_one _)
      · rw [abs_mul, abs_div, abs_two]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hεml : 0 ≤ ε * ((m + l) / ξ) := by positivity
    rw [show g₀'' t = (ε * ((m + l) / ξ)) * Real.exp (l / 2 * t) *
        (ξ * Real.cos (ξ * t) + (l / 2) * Real.sin (ξ * t)) from rfl,
      abs_mul, abs_mul, abs_of_nonneg hεml, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hE_bound t ht) hεml)
      htrig (abs_nonneg _) (by positivity)
    dsimp [M_X]; linarith only [h1]
  set τ₀ : ℝ := min 1 (ε / (2 * M_X))
  have hτ₀_pos : 0 < τ₀ := lt_min one_pos (by positivity)
  have hτ₀_le1 : τ₀ ≤ 1 := min_le_left _ _
  have hτ₀_leT₁ : tHat + τ₀ ≤ T₁ := by dsimp [T₁]; linarith only [hτ₀_le1]
  have hg₀'_Icc : ∀ t ∈ Icc 0 (tHat + τ₀), ε / 2 ≤ g₀' t := fun t ht ↦ by
    rcases le_or_gt t tHat with hle | hgt
    · have hsin : 0 ≤ Real.sin (ξ * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hξ_pos.le ht.1) ((mul_le_mul_of_nonneg_left hle hξ_pos.le).trans_eq hfreq)
      have hterm : 0 ≤ ((m + l) / ξ) * Real.sin (ξ * t) * Real.exp (l / 2 * t) := by positivity
      dsimp [g₀']
      have hmul : ε * (1 / 2) ≤ ε * (1 + ((m + l) / ξ) * Real.sin (ξ * t) * Real.exp (l / 2 * t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hterm]) hε.le
      linarith only [hmul]
    · have hmvt := mvt_abs_le hT₁_pos.le (fun s _ ↦ hg₀'_deriv s) hM_X_bound
        ⟨htHat_pos.le, by linarith only [htHat_pos, hτ₀_leT₁]⟩ ⟨ht.1, ht.2.trans hτ₀_leT₁⟩
      have hg₀'_hat : g₀' tHat = ε := by
        dsimp [g₀']; rw [hfreq, Real.sin_pi]; ring
      have hdist : |t - tHat| ≤ ε / (2 * M_X) := by
        rw [abs_of_pos (sub_pos.2 hgt)]
        exact (sub_le_iff_le_add'.2 ht.2).trans (min_le_right _ _)
      have hdiff : |g₀' t - g₀' tHat| ≤ ε / 2 :=
        calc |g₀' t - g₀' tHat| ≤ M_X * |t - tHat| := hmvt
          _ ≤ M_X * (ε / (2 * M_X)) := mul_le_mul_of_nonneg_left hdist hM_X_pos.le
          _ = ε / 2 := by field_simp [hM_X_pos.ne']
      rw [hg₀'_hat] at hdiff
      linarith only [(abs_le.1 hdiff).1]
  set y₀ : ℝ → ℝ := fun t ↦ (threeRegionSolC l n ε t (threeRegionPointA m ρ ε)) 1
  set y₀' : ℝ → ℝ := fun t ↦ g₀ t - (ρ + m * ε + ε * t)
  set y₀'' : ℝ → ℝ := fun t ↦ g₀' t - ε
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (y₀' t) t := fun t ↦ by
    have hsol := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
      (@hasDerivAt_threeRegionSolC l hl_abs n ε (threeRegionPointA m ρ ε) t)
    refine hsol.congr_deriv ?_
    change g₀ t - (threeRegionSolC l n ε t (threeRegionPointA m ρ ε)) 2 = y₀' t
    have h2 : (threeRegionSolC l n ε t (threeRegionPointA m ρ ε)) 2 = ρ + m * ε + ε * t := by
      rw [threeRegionSolC_def, threeRegionPointA_def]; rfl
    rw [h2]
  have hy₀'_deriv : ∀ t : ℝ, HasDerivAt y₀' (y₀'' t) t := fun t ↦
    ((hg₀_deriv t).sub ((((hasDerivAt_id' t).const_mul ε).const_add (ρ + m * ε)).congr_deriv
      (by ring)))
  set M_Y : ℝ := ε * ((m + l) / ξ) * E
  have hM_Y_nn : 0 ≤ M_Y := by positivity
  have hM_Y_bound : ∀ t ∈ Icc 0 T₁, |y₀'' t| ≤ M_Y := fun t ht ↦ by
    rw [show y₀'' t = (ε * ((m + l) / ξ)) * Real.sin (ξ * t) * Real.exp (l / 2 * t) by
      dsimp [y₀'', g₀']; ring]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε * ((m + l) / ξ)),
      abs_of_pos (Real.exp_pos _)]
    calc ε * ((m + l) / ξ) * |Real.sin (ξ * t)| * Real.exp (l / 2 * t)
        ≤ ε * ((m + l) / ξ) * 1 * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
            (hE_bound t ht) (Real.exp_pos _).le (by positivity)
      _ = M_Y := by ring
  set C_X : ℝ := 1 + E * (1 + (|l| / 2 + 1 + m) / ξ)
  set C_Y : ℝ := |l| + E * (1 + m + |l| + ((|l ^ 2 - 2| + |l| * (1 + m)) / (2 * ξ)))
  have hC_X_pos : 0 < C_X := by positivity
  have hC_Y_pos : 0 < C_Y := by positivity
  set C_dX : ℝ := |l| * C_X + C_Y
  have hC_dX_pos : 0 < C_dX := by positivity
  set C_t1 : ℝ := 4 * C_X / ε
  have hC_t1_pos : 0 < C_t1 := by positivity
  set C_t2 : ℝ := M_X * C_t1 ^ 2 + C_dX * C_t1
  set C_y2 : ℝ := M_Y * C_t1 ^ 2 + (C_X + 1) * C_t1
  set C_err : ℝ := Real.sqrt (C_t2 ^ 2 + C_y2 ^ 2) + 1
  have hC_err_pos : 0 < C_err := by positivity
  set C_p : ℝ := C_t1 + C_Y + (|k| * ε + M_Y * T₁) * C_t1 + (ε * C_t1 + 1) + 1
  have hC_p_pos : 0 < C_p := by positivity
  set r₀ : ℝ := min (ε / (4 * (C_dX + 1))) (min (ε * τ₀ / (4 * (C_X + 1))) (τ₀ / (2 * C_t1)))
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨r₀, hr₀_pos, τ₀, hτ₀_pos, C_err, C_p, hC_err_pos, hC_p_pos, ?_⟩
  intro p hp0 dL hdL
  set Δy : ℝ := p 1 - (-m * ρ - ε)
  set Δz : ℝ := p 2 - (ρ + m * ε)
  have hdL_eq : dL = Real.sqrt (Δz ^ 2 + (Δy + m * Δz) ^ 2) := distL_slice_coords m ρ ε p hp0
  have hdL_nn : 0 ≤ dL := dist_nonneg
  have hΔz_le : |Δz| ≤ dL := by
    rw [hdL_eq, ← Real.sqrt_sq (abs_nonneg Δz), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Δy + m * Δz)])
  have hΔymz_le : |Δy + m * Δz| ≤ dL := by
    rw [hdL_eq, ← Real.sqrt_sq (abs_nonneg (Δy + m * Δz)), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg Δz])
  have hΔy_le : |Δy| ≤ (1 + m) * dL := by
    calc |Δy| = |(Δy + m * Δz) + -(m * Δz)| := by ring_nf
      _ ≤ |Δy + m * Δz| + |-(m * Δz)| := abs_add_le _ _
      _ = |Δy + m * Δz| + m * |Δz| := by rw [abs_neg, abs_mul, abs_of_pos hm0]
      _ ≤ dL + m * dL := add_le_add hΔymz_le (mul_le_mul_of_nonneg_left hΔz_le hm0.le)
      _ = (1 + m) * dL := by ring
  let X : ℝ → ℝ := fun t ↦ (threeRegionSolC l n ε t p) 0
  let Y : ℝ → ℝ := fun t ↦ (threeRegionSolC l n ε t p) 1
  let Z : ℝ → ℝ := fun t ↦ (threeRegionSolC l n ε t p) 2
  have hp_coords : p 0 = ρ ∧ p 1 = -m * ρ - ε + Δy ∧ p 2 = ρ + m * ε + Δz :=
    ⟨hp0, by dsimp [Δy]; ring, by dsimp [Δz]; ring⟩
  have hX_diff : ∀ t : ℝ, X t - g₀ t =
      Δz + Real.exp (l / 2 * t) *
        (-Δz * Real.cos (ξ * t) + ((l / 2 * Δz - Δy) / ξ) * Real.sin (ξ * t)) := fun t ↦ by
    dsimp [X, g₀, ξ]; rw [threeRegionSolC_def, threeRegionSolC_def]
    simp only [hp_coords.1, hp_coords.2.1, hp_coords.2.2, threeRegionPointA_def]
    dsimp; ring
  have hY_diff : ∀ t : ℝ, Y t - y₀ t =
      l * Δz + Real.exp (l / 2 * t) *
        ((Δy - l * Δz) * Real.cos (ξ * t) +
          (((l ^ 2 - 2) * Δz - l * Δy) / (2 * ξ)) * Real.sin (ξ * t)) := fun t ↦ by
    dsimp [Y, y₀, ξ]; rw [threeRegionSolC_def, threeRegionSolC_def]
    simp only [hp_coords.1, hp_coords.2.1, hp_coords.2.2, threeRegionPointA_def]
    dsimp; ring
  have hZ_diff : ∀ t : ℝ, Z t - (ρ + m * ε + ε * t) = Δz := fun t ↦ by
    dsimp [Z]; rw [threeRegionSolC_def]; simp [hp_coords.2.2]
  have hX_hat : X tHat - g₀ tHat = (1 - ρ / μ) * Δz := by
    rw [hX_diff tHat, show ξ * tHat = Real.pi from hfreq, Real.cos_pi, Real.sin_pi, hexp_tHat]
    ring
  have hY_hat : Y tHat - y₀ tHat = l * (1 - ρ / μ) * Δz + (ρ / μ) * Δy := by
    rw [hY_diff tHat, show ξ * tHat = Real.pi from hfreq, Real.cos_pi, Real.sin_pi, hexp_tHat]
    ring
  have hX_bound : ∀ t ∈ Icc 0 T₁, |X t - g₀ t| ≤ C_X * dL := fun t ht ↦ by
    rw [hX_diff t]
    have hnum : |l / 2 * Δz - Δy| ≤ (|l| / 2 + 1 + m) * dL := by
      calc |l / 2 * Δz - Δy| ≤ |l / 2 * Δz| + |Δy| := abs_sub _ _
        _ = (|l| / 2) * |Δz| + |Δy| := by rw [abs_mul, abs_div, abs_two]
        _ ≤ (|l| / 2) * dL + (1 + m) * dL :=
            add_le_add (mul_le_mul_of_nonneg_left hΔz_le (by positivity)) hΔy_le
        _ = (|l| / 2 + 1 + m) * dL := by ring
    have hosc : |-Δz * Real.cos (ξ * t) + ((l / 2 * Δz - Δy) / ξ) * Real.sin (ξ * t)| ≤
        (1 + (|l| / 2 + 1 + m) / ξ) * dL := by
      have h1 : |-Δz * Real.cos (ξ * t)| ≤ dL := by
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hΔz_le
      have h2 : |((l / 2 * Δz - Δy) / ξ) * Real.sin (ξ * t)| ≤
          ((|l| / 2 + 1 + m) / ξ) * dL := by
        rw [abs_mul, abs_div, abs_of_pos hξ_pos]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
          ((div_le_div_of_nonneg_right hnum hξ_pos.le).trans_eq (by ring))
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hprod := mul_le_mul (hE_bound t ht) hosc (abs_nonneg _) (by positivity)
    calc |Δz| + Real.exp (l / 2 * t) * _
        ≤ dL + E * ((1 + (|l| / 2 + 1 + m) / ξ) * dL) := add_le_add hΔz_le hprod
      _ = C_X * dL := by dsimp [C_X]; ring
  have hY_bound : ∀ t ∈ Icc 0 T₁, |Y t - y₀ t| ≤ C_Y * dL := fun t ht ↦ by
    rw [hY_diff t]
    have hc1 : |Δy - l * Δz| ≤ (1 + m + |l|) * dL := by
      have h1 : |l * Δz| ≤ |l| * dL := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hΔz_le (abs_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add hΔy_le h1).trans_eq (by ring))
    have hc2 : |(l ^ 2 - 2) * Δz - l * Δy| ≤ (|l ^ 2 - 2| + |l| * (1 + m)) * dL := by
      have h1 : |(l ^ 2 - 2) * Δz| ≤ |l ^ 2 - 2| * dL := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hΔz_le (abs_nonneg _)
      have h2 : |l * Δy| ≤ |l| * ((1 + m) * dL) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hΔy_le (abs_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hosc : |(Δy - l * Δz) * Real.cos (ξ * t) +
          (((l ^ 2 - 2) * Δz - l * Δy) / (2 * ξ)) * Real.sin (ξ * t)| ≤
        (1 + m + |l| + (|l ^ 2 - 2| + |l| * (1 + m)) / (2 * ξ)) * dL := by
      have h1 : |(Δy - l * Δz) * Real.cos (ξ * t)| ≤ (1 + m + |l|) * dL := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc1
      have h2 : |(((l ^ 2 - 2) * Δz - l * Δy) / (2 * ξ)) * Real.sin (ξ * t)| ≤
          ((|l ^ 2 - 2| + |l| * (1 + m)) / (2 * ξ)) * dL := by
        rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos hξ_pos)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
          ((div_le_div_of_nonneg_right hc2 (mul_pos two_pos hξ_pos).le).trans_eq (by ring))
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hprod := mul_le_mul (hE_bound t ht) hosc (abs_nonneg _) (by positivity)
    calc |l| * |Δz| + Real.exp (l / 2 * t) * _
        ≤ |l| * dL + E * ((1 + m + |l| + (|l ^ 2 - 2| + |l| * (1 + m)) / (2 * ξ)) * dL) :=
          add_le_add (mul_le_mul_of_nonneg_left hΔz_le (abs_nonneg _)) hprod
      _ = C_Y * dL := by dsimp [C_Y]; ring
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (l * X t + n - Y t) t := fun t ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
      (@hasDerivAt_threeRegionSolC l hl_abs n ε p t)).congr_deriv rfl
  have hXd_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ X s - g₀ s) (l * (X t - g₀ t) - (Y t - y₀ t)) t :=
    fun t ↦ by
      have hg0' : HasDerivAt g₀ (l * g₀ t + n - y₀ t) t :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
          (@hasDerivAt_threeRegionSolC l hl_abs n ε (threeRegionPointA m ρ ε) t)).congr_deriv
            rfl
      exact ((hX_deriv t).sub hg0').congr_deriv (by ring)
  have hYd_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Y s - y₀ s) ((X t - g₀ t) - Δz) t := fun t ↦ by
    have hYp : HasDerivAt Y (X t - Z t) t :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
        (@hasDerivAt_threeRegionSolC l hl_abs n ε p t)).congr_deriv rfl
    exact (hYp.sub (hy₀_deriv t)).congr_deriv (by
      have hz := hZ_diff t; dsimp [y₀']; linarith only [hz])
  have hXd_bound : ∀ t ∈ Icc 0 T₁, |l * (X t - g₀ t) - (Y t - y₀ t)| ≤ C_dX * dL := fun t ht ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc |l| * |X t - g₀ t| + |Y t - y₀ t| ≤ |l| * (C_X * dL) + C_Y * dL :=
          add_le_add (mul_le_mul_of_nonneg_left (hX_bound t ht) (abs_nonneg _)) (hY_bound t ht)
      _ = C_dX * dL := by dsimp [C_dX]; ring
  have hYd_bound : ∀ t ∈ Icc 0 T₁, |(X t - g₀ t) - Δz| ≤ (C_X + 1) * dL := fun t ht ↦ by
    calc |(X t - g₀ t) - Δz| ≤ |X t - g₀ t| + |Δz| := abs_sub _ _
      _ ≤ C_X * dL + dL := add_le_add (hX_bound t ht) hΔz_le
      _ = (C_X + 1) * dL := by ring
  have hX_cont : Continuous X := continuous_iff_continuousAt.2 fun t ↦ (hX_deriv t).continuousAt
  have hXp_ge : ∀ t ∈ Icc 0 (tHat + τ₀), ε / 4 ≤ l * X t + n - Y t := fun t ht ↦ by
    have ht1 : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.trans hτ₀_leT₁⟩
    have hg0_eq : l * g₀ t + n - y₀ t = g₀' t :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
        (@hasDerivAt_threeRegionSolC l hl_abs n ε (threeRegionPointA m ρ ε) t)).congr_deriv
          rfl).unique (hg₀_deriv t)
    have hdiff := hXd_bound t ht1
    have hsm : C_dX * dL ≤ ε / 4 := by
      have h1 : dL < ε / (4 * (C_dX + 1)) := hdL.trans_le (min_le_left _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (C_dX + 1))).1 h1
      have h3 : 4 * (C_dX * dL) ≤ dL * (4 * (C_dX + 1)) := by
        rw [show dL * (4 * (C_dX + 1)) = 4 * (C_dX * dL) + 4 * dL by ring]
        linarith only [hdL_nn]
      linarith only [h2, h3]
    linarith only [hg0_eq, hg₀'_Icc t ht, (abs_le.1 hdiff).1, hsm]
  have hX_mono : StrictMonoOn X (Icc 0 (tHat + τ₀)) := strictMonoOn_of_deriv_pos
    (convex_Icc 0 (tHat + τ₀)) hX_cont.continuousOn fun t hti ↦ by
      rw [interior_Icc] at hti; rw [(hX_deriv t).deriv]
      exact lt_of_lt_of_le (by positivity) (hXp_ge t ⟨hti.1.le, hti.2.le⟩)
  have hX0 : X 0 = ρ := by dsimp [X]; rw [threeRegionSolC_zero]; exact hp0
  have hX_end : μ < X (tHat + τ₀) := by
    have hg0_hat : g₀ tHat = μ := by dsimp [g₀]; rw [hconn]; rfl
    have hg0_slope : ε / 2 * τ₀ ≤ g₀ (tHat + τ₀) - g₀ tHat := by
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g₀ g₀'
        (by linarith only [hτ₀_pos] : tHat < tHat + τ₀)
        (fun s _ ↦ (hg₀_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hg₀_deriv s
      have hc_eq' : g₀' c * τ₀ = g₀ (tHat + τ₀) - g₀ tHat := by
        rw [hc_eq, add_sub_cancel_left, div_mul_cancel₀ _ hτ₀_pos.ne']
      have hge := hg₀'_Icc c ⟨htHat_pos.le.trans hc_mem.1.le, hc_mem.2.le⟩
      exact (mul_le_mul_of_nonneg_right hge hτ₀_pos.le).trans_eq hc_eq'
    have hdiff_end := hX_bound (tHat + τ₀) ⟨by positivity, hτ₀_leT₁⟩
    have hsm : C_X * dL < ε * τ₀ / 4 := by
      have h1 : dL < ε * τ₀ / (4 * (C_X + 1)) := hdL.trans_le ((min_le_right _ _).trans
        (min_le_left _ _))
      have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (C_X + 1))).1 h1
      have h3 : 4 * (C_X * dL) ≤ dL * (4 * (C_X + 1)) := by
        rw [show dL * (4 * (C_X + 1)) = 4 * (C_X * dL) + 4 * dL by ring]
        linarith only [hdL_nn]
      linarith only [h2, h3]
    have hετ : 0 < ε * τ₀ := mul_pos hε hτ₀_pos
    linarith only [hg0_hat, hg0_slope, (abs_le.1 hdiff_end).1, hsm, hετ]
  obtain ⟨t_c, htc_mem, htc_eq⟩ := intermediate_value_Icc (by positivity : 0 ≤ tHat + τ₀)
    hX_cont.continuousOn ⟨hX0.symm ▸ hρμ.le, hX_end.le⟩
  have htc_pos : 0 < t_c :=
    htc_mem.1.lt_of_ne fun h0 ↦ by rw [← h0, hX0] at htc_eq; linarith only [htc_eq, hρμ]
  have htc_lt : t_c < tHat + τ₀ :=
    htc_mem.2.lt_of_ne fun h1 ↦ by rw [h1] at htc_eq; linarith only [htc_eq, hX_end]
  have htc_Icc : ∀ s ∈ Icc 0 t_c, X s ∈ Icc ρ μ := fun s hs ↦
    ⟨hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, by positivity⟩ ⟨hs.1, hs.2.trans htc_mem.2⟩ hs.1,
     htc_eq ▸ hX_mono.monotoneOn ⟨hs.1, hs.2.trans htc_mem.2⟩ htc_mem hs.2⟩
  have htc_T₁ : t_c ∈ Icc 0 T₁ := ⟨htc_pos.le, htc_mem.2.trans hτ₀_leT₁⟩
  have htHat_T₁ : tHat ∈ Icc 0 T₁ := ⟨htHat_pos.le, by dsimp [T₁]; linarith only⟩
  have hg0_hat : g₀ tHat = μ := by dsimp [g₀]; rw [hconn]; rfl
  have hy0_hat : y₀ tHat = k * μ - ε := by dsimp [y₀]; rw [hconn]; rfl
  have hZ0_hat : ρ + m * ε + ε * tHat = μ - k * ε := by
    have h2 : (threeRegionSolC l n ε tHat (threeRegionPointA m ρ ε)) 2 =
        (threeRegionPointR k μ ε) 2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hconn
    rw [threeRegionSolC_def, threeRegionPointA_def, threeRegionPointR_def] at h2
    simpa using h2
  have hg0'_hat : g₀' tHat = ε := by
    dsimp [g₀']; rw [hfreq, Real.sin_pi]; ring
  have hy0'_hat : y₀' tHat = k * ε := by dsimp [y₀']; rw [hg0_hat, hZ0_hat]; ring
  have hh_bound : |t_c - tHat| ≤ C_t1 * dL := by
    have h_prod : (ε / 4) * |t_c - tHat| ≤ C_X * dL := by
      rcases lt_trichotomy tHat t_c with hlt | heq | hgt
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope X (fun t ↦ l * X t + n - Y t)
          hlt (fun s _ ↦ (hX_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hX_deriv s
        have hc_Icc : c ∈ Icc 0 (tHat + τ₀) :=
          ⟨htHat_pos.le.trans hc_mem.1.le, hc_mem.2.le.trans htc_mem.2⟩
        have hslope : ε / 4 ≤ (X t_c - X tHat) / (t_c - tHat) := hc_eq ▸ hXp_ge c hc_Icc
        rw [le_div_iff₀ (sub_pos.2 hlt)] at hslope
        rw [abs_of_pos (sub_pos.2 hlt)]
        have hdiff := hX_bound tHat htHat_T₁
        linarith only [hslope, htc_eq, hg0_hat, (abs_le.1 hdiff).1]
      · rw [← heq, sub_self, abs_zero, mul_zero]; positivity
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope X (fun t ↦ l * X t + n - Y t)
          hgt (fun s _ ↦ (hX_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hX_deriv s
        have hc_Icc : c ∈ Icc 0 (tHat + τ₀) :=
          ⟨htc_mem.1.trans hc_mem.1.le, hc_mem.2.le.trans (le_add_of_nonneg_right hτ₀_pos.le)⟩
        have hslope : ε / 4 ≤ (X tHat - X t_c) / (tHat - t_c) := hc_eq ▸ hXp_ge c hc_Icc
        rw [le_div_iff₀ (sub_pos.2 hgt)] at hslope
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 hgt)]
        have hdiff := hX_bound tHat htHat_T₁
        linarith only [hslope, htc_eq, hg0_hat, (abs_le.1 hdiff).2]
    have h4 : ε * |t_c - tHat| ≤ 4 * C_X * dL := by linarith only [h_prod]
    dsimp [C_t1]; rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith only [h4]
  have hg0_quad : |(g₀ t_c - g₀ tHat) - ε * (t_c - tHat)| ≤ M_X * C_t1 ^ 2 * dL ^ 2 := by
    have hq := quad_taylor_abs_le hT₁_pos.le (fun s _ ↦ hg₀_deriv s)
      (fun s _ ↦ hg₀'_deriv s) hM_X_bound htHat_T₁ htc_T₁
    rw [hg0'_hat] at hq
    have hsq : (t_c - tHat) ^ 2 ≤ (C_t1 * dL) ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg (mul_nonneg hC_t1_pos.le hdL_nn)]; exact hh_bound)
    exact hq.trans ((mul_le_mul_of_nonneg_left hsq hM_X_pos.le).trans_eq
      (by rw [mul_pow, mul_assoc]))
  have hXd_mvt : |(X t_c - g₀ t_c) - (X tHat - g₀ tHat)| ≤ C_dX * C_t1 * dL ^ 2 := by
    have hm := mvt_abs_le hT₁_pos.le (fun s _ ↦ hXd_deriv s) hXd_bound htHat_T₁ htc_T₁
    have hm2 := hm.trans (mul_le_mul_of_nonneg_left hh_bound (mul_nonneg hC_dX_pos.le hdL_nn))
    exact hm2.trans_eq (by rw [mul_mul_mul_comm, ← sq])
  set Δz_μ : ℝ := Z t_c - (μ - k * ε)
  set Δy_μ : ℝ := Y t_c - (k * μ - ε)
  have hΔz_μ_eq : Δz_μ = ε * (t_c - tHat) + Δz := by
    have hzc := hZ_diff t_c
    dsimp [Δz_μ]; linarith only [hzc, hZ0_hat]
  have hΔz_μ_est : |Δz_μ - (ρ / μ) * Δz| ≤ C_t2 * dL ^ 2 := by
    have hid : Δz_μ - (ρ / μ) * Δz = -((g₀ t_c - g₀ tHat) - ε * (t_c - tHat)) -
        ((X t_c - g₀ t_c) - (X tHat - g₀ tHat)) := by
      rw [hΔz_μ_eq]
      have h0 : X t_c - g₀ tHat = 0 := by rw [htc_eq, hg0_hat, sub_self]
      linarith only [h0, hX_hat]
    rw [hid]
    calc |-((g₀ t_c - g₀ tHat) - ε * (t_c - tHat)) -
          ((X t_c - g₀ t_c) - (X tHat - g₀ tHat))|
        ≤ |-((g₀ t_c - g₀ tHat) - ε * (t_c - tHat))| +
          |(X t_c - g₀ t_c) - (X tHat - g₀ tHat)| := abs_sub _ _
      _ = |(g₀ t_c - g₀ tHat) - ε * (t_c - tHat)| +
          |(X t_c - g₀ t_c) - (X tHat - g₀ tHat)| := by rw [abs_neg]
      _ ≤ M_X * C_t1 ^ 2 * dL ^ 2 + C_dX * C_t1 * dL ^ 2 := add_le_add hg0_quad hXd_mvt
      _ = C_t2 * dL ^ 2 := by dsimp [C_t2]; rw [← add_mul]
  have hy0_quad : |(y₀ t_c - y₀ tHat) - k * ε * (t_c - tHat)| ≤ M_Y * C_t1 ^ 2 * dL ^ 2 := by
    have hq := quad_taylor_abs_le hT₁_pos.le (fun s _ ↦ hy₀_deriv s)
      (fun s _ ↦ hy₀'_deriv s) hM_Y_bound htHat_T₁ htc_T₁
    rw [hy0'_hat] at hq
    have hsq : (t_c - tHat) ^ 2 ≤ (C_t1 * dL) ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg (mul_nonneg hC_t1_pos.le hdL_nn)]; exact hh_bound)
    exact hq.trans ((mul_le_mul_of_nonneg_left hsq hM_Y_nn).trans_eq
      (by rw [mul_pow, ← mul_assoc M_Y]))
  have hYd_mvt : |(Y t_c - y₀ t_c) - (Y tHat - y₀ tHat)| ≤ (C_X + 1) * C_t1 * dL ^ 2 := by
    have hm := mvt_abs_le hT₁_pos.le (fun s _ ↦ hYd_deriv s) hYd_bound htHat_T₁ htc_T₁
    have hnn : 0 ≤ (C_X + 1) * dL := mul_nonneg (by linarith only [hC_X_pos]) hdL_nn
    have hm2 := hm.trans (mul_le_mul_of_nonneg_left hh_bound hnn)
    exact hm2.trans_eq (by rw [mul_mul_mul_comm, ← sq])
  have hbal_div : l * (1 - ρ / μ) - k = (ρ / μ) * m := by
    have hmul : (l * (1 - ρ / μ) - k) * μ = (ρ / μ) * m * μ := by
      field_simp [hμ.ne']; linarith only [hbal]
    exact mul_right_cancel₀ hμ.ne' hmul
  have hΔy_μ_est : |(Δy_μ - k * Δz_μ) - (ρ / μ) * (Δy + m * Δz)| ≤ C_y2 * dL ^ 2 := by
    have hid : (Δy_μ - k * Δz_μ) - (ρ / μ) * (Δy + m * Δz) =
        ((y₀ t_c - y₀ tHat) - k * ε * (t_c - tHat)) +
        ((Y t_c - y₀ t_c) - (Y tHat - y₀ tHat)) := by
      have hid1 : Y t_c - y₀ tHat = ((y₀ t_c - y₀ tHat) + (Y t_c - y₀ t_c) -
          (Y tHat - y₀ tHat)) + (l * (1 - ρ / μ) * Δz + (ρ / μ) * Δy) := by
        rw [← hY_hat]; ring
      dsimp only [Δy_μ]
      rw [hΔz_μ_eq, ← hy0_hat, hid1]
      linear_combination Δz * hbal_div
    rw [hid]
    calc |((y₀ t_c - y₀ tHat) - k * ε * (t_c - tHat)) + ((Y t_c - y₀ t_c) - (Y tHat - y₀ tHat))|
        ≤ |(y₀ t_c - y₀ tHat) - k * ε * (t_c - tHat)| +
          |(Y t_c - y₀ t_c) - (Y tHat - y₀ tHat)| := abs_add_le _ _
      _ ≤ M_Y * C_t1 ^ 2 * dL ^ 2 + (C_X + 1) * C_t1 * dL ^ 2 := add_le_add hy0_quad hYd_mvt
      _ = C_y2 * dL ^ 2 := by dsimp [C_y2]; rw [← add_mul]
  have hy0'_bound : ∀ s ∈ Icc 0 T₁, |y₀' s| ≤ |k| * ε + M_Y * T₁ := fun s hs ↦ by
    have hm := mvt_abs_le hT₁_pos.le (fun r _ ↦ hy₀'_deriv r) hM_Y_bound htHat_T₁ hs
    have hst : |s - tHat| ≤ T₁ := abs_le.2 ⟨by linarith only [hs.1, htHat_T₁.2],
      by linarith only [hs.2, htHat_T₁.1]⟩
    have hdiff : |y₀' s - k * ε| ≤ M_Y * T₁ := by
      rw [← hy0'_hat]; exact hm.trans (mul_le_mul_of_nonneg_left hst hM_Y_nn)
    have htri : |y₀' s| ≤ |k * ε| + |y₀' s - k * ε| := by
      calc |y₀' s| = |k * ε + (y₀' s - k * ε)| := by ring_nf
        _ ≤ |k * ε| + |y₀' s - k * ε| := abs_add_le _ _
    rw [abs_mul, abs_of_pos hε] at htri
    linarith only [htri, hdiff]
  have hy0_mvt : |y₀ t_c - y₀ tHat| ≤ (|k| * ε + M_Y * T₁) * C_t1 * dL := by
    have hm := mvt_abs_le hT₁_pos.le (fun r _ ↦ hy₀_deriv r) hy0'_bound htHat_T₁ htc_T₁
    have hnn : 0 ≤ |k| * ε + M_Y * T₁ := add_nonneg (mul_nonneg (abs_nonneg _) hε.le)
      (mul_nonneg hM_Y_nn hT₁_pos.le)
    exact (hm.trans (mul_le_mul_of_nonneg_left hh_bound hnn)).trans_eq (mul_assoc _ _ _).symm
  have hdist_R : dist (threeRegionSolC l n ε t_c p) (threeRegionPointR k μ ε) ≤ C_p * dL := by
    have h0 : (threeRegionSolC l n ε t_c p) 0 - (threeRegionPointR k μ ε) 0 = 0 := by
      change X t_c - μ = 0; rw [htc_eq, sub_self]
    have h1 : |(threeRegionSolC l n ε t_c p) 1 - (threeRegionPointR k μ ε) 1| ≤
        (C_Y + (|k| * ε + M_Y * T₁) * C_t1) * dL := by
      change |Y t_c - (k * μ - ε)| ≤ _
      rw [← hy0_hat, show Y t_c - y₀ tHat = (Y t_c - y₀ t_c) + (y₀ t_c - y₀ tHat) by ring]
      exact ((abs_add_le _ _).trans (add_le_add (hY_bound t_c htc_T₁) hy0_mvt)).trans_eq
        (add_mul _ _ _).symm
    have h2 : |(threeRegionSolC l n ε t_c p) 2 - (threeRegionPointR k μ ε) 2| ≤
        (ε * C_t1 + 1) * dL := by
      change |Δz_μ| ≤ _
      rw [hΔz_μ_eq]
      calc |ε * (t_c - tHat) + Δz| ≤ |ε * (t_c - tHat)| + |Δz| := abs_add_le _ _
        _ = ε * |t_c - tHat| + |Δz| := by rw [abs_mul, abs_of_pos hε]
        _ ≤ ε * (C_t1 * dL) + dL := add_le_add (mul_le_mul_of_nonneg_left hh_bound hε.le) hΔz_le
        _ = (ε * C_t1 + 1) * dL := by rw [← mul_assoc, ← add_one_mul]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h0, zero_pow two_ne_zero, zero_add]
    set b1 := (threeRegionSolC l n ε t_c p) 1 - (threeRegionPointR k μ ε) 1
    set b2 := (threeRegionSolC l n ε t_c p) 2 - (threeRegionPointR k μ ε) 2
    have hsq_le : b1 ^ 2 + b2 ^ 2 ≤ (|b1| + |b2|) ^ 2 := by
      nlinarith only [sq_abs b1, sq_abs b2, mul_nonneg (abs_nonneg b1) (abs_nonneg b2)]
    refine (Real.sqrt_le_sqrt hsq_le).trans ?_
    rw [Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hsum : |b1| + |b2| ≤ (C_Y + (|k| * ε + M_Y * T₁) * C_t1 + (ε * C_t1 + 1)) * dL :=
      (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm
    have hCp_bd : C_Y + (|k| * ε + M_Y * T₁) * C_t1 + (ε * C_t1 + 1) ≤ C_p := by
      dsimp [C_p]; linarith only [hC_t1_pos]
    exact hsum.trans (mul_le_mul_of_nonneg_right hCp_bd hdL_nn)
  have hdR_est : |dist (threeRegionSolC l n ε t_c p)
        (twoRegionSlicePointR k ((threeRegionSolC l n ε t_c p) 2) ε 0) - |ρ / μ| * dL| ≤
      C_err * dL ^ 2 := by
    have hdR_eq := distR_slice_coords k μ ε (threeRegionSolC l n ε t_c p) htc_eq
    change dist (threeRegionSolC l n ε t_c p)
        (twoRegionSlicePointR k ((threeRegionSolC l n ε t_c p) 2) ε 0) =
      Real.sqrt (Δz_μ ^ 2 + (Δy_μ - k * Δz_μ) ^ 2) at hdR_eq
    let uV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Δz_μ, Δy_μ - k * Δz_μ]
    let vV : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(ρ / μ) * Δz, (ρ / μ) * (Δy + m * Δz)]
    have huV0 : uV 0 = Δz_μ := rfl
    have huV1 : uV 1 = Δy_μ - k * Δz_μ := rfl
    have hvV0 : vV 0 = (ρ / μ) * Δz := rfl
    have hvV1 : vV 1 = (ρ / μ) * (Δy + m * Δz) := rfl
    have huV : ‖uV‖ = dist (threeRegionSolC l n ε t_c p)
        (twoRegionSlicePointR k ((threeRegionSolC l n ε t_c p) 2) ε 0) := by
      rw [hdR_eq, ← Real.sqrt_sq (norm_nonneg uV), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; rw [huV0, huV1]
    have hvV : ‖vV‖ = |ρ / μ| * dL := by
      rw [← Real.sqrt_sq (norm_nonneg vV), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; rw [hvV0, hvV1]
      have hfac : ((ρ / μ) * Δz) ^ 2 + ((ρ / μ) * (Δy + m * Δz)) ^ 2 =
          (ρ / μ) ^ 2 * (Δz ^ 2 + (Δy + m * Δz) ^ 2) := by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, hdL_eq]
    have hdiff : ‖uV - vV‖ ≤ C_err * dL ^ 2 := by
      have hC_t2_nn : 0 ≤ C_t2 := add_nonneg (mul_nonneg hM_X_pos.le (sq_nonneg _))
        (mul_nonneg hC_dX_pos.le hC_t1_pos.le)
      have hC_y2_nn : 0 ≤ C_y2 := add_nonneg (mul_nonneg hM_Y_nn (sq_nonneg _))
        (mul_nonneg (by linarith only [hC_X_pos]) hC_t1_pos.le)
      have h1sq : (Δz_μ - (ρ / μ) * Δz) ^ 2 ≤ (C_t2 * dL ^ 2) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg (mul_nonneg hC_t2_nn (sq_nonneg dL))]; exact hΔz_μ_est)
      have h2sq : ((Δy_μ - k * Δz_μ) - (ρ / μ) * (Δy + m * Δz)) ^ 2 ≤ (C_y2 * dL ^ 2) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg (mul_nonneg hC_y2_nn (sq_nonneg dL))]; exact hΔy_μ_est)
      rw [← Real.sqrt_sq (norm_nonneg (uV - vV)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [huV0, huV1, hvV0, hvV1]
      have hle : (Δz_μ - (ρ / μ) * Δz) ^ 2 +
            ((Δy_μ - k * Δz_μ) - (ρ / μ) * (Δy + m * Δz)) ^ 2 ≤
          (C_t2 ^ 2 + C_y2 ^ 2) * (dL ^ 2) ^ 2 :=
        (add_le_add h1sq h2sq).trans_eq (by rw [mul_pow, mul_pow, ← add_mul])
      refine (Real.sqrt_le_sqrt hle).trans ?_
      rw [Real.sqrt_mul (add_nonneg (sq_nonneg C_t2) (sq_nonneg C_y2)), Real.sqrt_sq (sq_nonneg dL)]
      have hCerr_ge : Real.sqrt (C_t2 ^ 2 + C_y2 ^ 2) ≤ C_err := by
        dsimp [C_err]; linarith only
      exact mul_le_mul_of_nonneg_right hCerr_ge (sq_nonneg dL)
    rw [← huV, ← hvV]
    exact (abs_norm_sub_norm_le uV vV).trans hdiff
  have hlt_mu : ∀ s ∈ Ico 0 t_c, (threeRegionSolC l n ε s p) 0 < μ := fun s hs ↦
    htc_eq ▸ hX_mono ⟨hs.1, hs.2.le.trans htc_mem.2⟩ htc_mem hs.2
  have hCp_ge : C_t1 ≤ C_p := by
    have hnn1 : 0 ≤ (|k| * ε + M_Y * T₁) * C_t1 :=
      mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hε.le)
        (mul_nonneg hM_Y_nn hT₁_pos.le)) hC_t1_pos.le
    have hnn2 : 0 ≤ ε * C_t1 := mul_nonneg hε.le hC_t1_pos.le
    dsimp [C_p]; linarith only [hC_Y_pos, hnn1, hnn2]
  refine ⟨t_c, ⟨htc_pos, htc_lt⟩, fun s hs ↦ htc_Icc s hs, hlt_mu, htc_eq, ?_, hdist_R, hdR_est⟩
  exact hh_bound.trans (mul_le_mul_of_nonneg_right hCp_ge hdL_nn)

/-! ### 3. Right-zone `{0 ≤ x}` confinement up to `twoRegionDistR = δ` -/

private theorem distR_def (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionDistR k ε t p =
      dist (twoRegionSolR k ε t p) (twoRegionSlicePointR k (p 2) ε t) := rfl

private theorem right_zone_amp_le {k ε : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (q : EuclideanSpace ℝ (Fin 3)) :
    twoRegionAmpR k ε (q 1) (q 2) ≤ (4 / Real.sqrt (4 - k ^ 2)) * dist q (twoRegionPointR k ε) := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  set pR := twoRegionPointR k ε
  set r := dist q pR
  have h1 : |q 1 + ε| ≤ r := by
    dsimp [r]; rw [dist_eq_norm]
    simpa [pR, pointR_def, PiLp.sub_apply, Real.norm_eq_abs,
      sub_neg_eq_add] using PiLp.norm_apply_le (q - pR) 1
  have h2 : |q 2 + k * ε| ≤ r := by
    dsimp [r]; rw [dist_eq_norm]
    simpa [pR, pointR_def, PiLp.sub_apply, Real.norm_eq_abs,
      sub_neg_eq_add] using PiLp.norm_apply_le (q - pR) 2
  have hquad : (q 1 + ε) ^ 2 + (q 2 + k * ε) * (q 2 - k * q 1) =
      (q 1 + ε) ^ 2 - k * (q 1 + ε) * (q 2 + k * ε) + (q 2 + k * ε) ^ 2 := by ring
  have hle : (q 1 + ε) ^ 2 + (q 2 + k * ε) * (q 2 - k * q 1) ≤ 4 * r ^ 2 := by
    rw [hquad]
    have hmid : -(k * (q 1 + ε) * (q 2 + k * ε)) ≤ 2 * (|q 1 + ε| * |q 2 + k * ε|) := by
      calc -(k * (q 1 + ε) * (q 2 + k * ε))
          ≤ |-(k * (q 1 + ε) * (q 2 + k * ε))| := le_abs_self _
        _ = k * (|q 1 + ε| * |q 2 + k * ε|) := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hk0, mul_assoc]
        _ ≤ 2 * (|q 1 + ε| * |q 2 + k * ε|) :=
            mul_le_mul_of_nonneg_right hk2.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsq1 : (q 1 + ε) ^ 2 ≤ r ^ 2 :=
      calc (q 1 + ε) ^ 2 = |q 1 + ε| ^ 2 := (sq_abs _).symm
        _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (q 2 + k * ε) ^ 2 ≤ r ^ 2 :=
      calc (q 2 + k * ε) ^ 2 = |q 2 + k * ε| ^ 2 := (sq_abs _).symm
        _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmul : |q 1 + ε| * |q 2 + k * ε| ≤ r ^ 2 :=
      (mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg).trans_eq (sq r).symm
    linarith
  have hsq_le : twoRegionAmpRSq k ε (q 1) (q 2) ≤ ((4 / Real.sqrt (4 - k ^ 2)) * r) ^ 2 := by
    rw [ampRSq_def]
    calc (4 / (4 - k ^ 2)) * ((q 1 + ε) ^ 2 + (q 2 + k * ε) * (q 2 - k * q 1))
        ≤ (4 / (4 - k ^ 2)) * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((4 / Real.sqrt (4 - k ^ 2)) * r) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hΔ.le]; ring
  exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by positivity)])

private theorem right_zone_dx_lip {k ε : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (q : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |(k * (twoRegionSolR k ε s q) 0 - (twoRegionSolR k ε s q) 1) - ε| ≤
      Real.exp (k / 2) * ((k + 1) + (|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) *
        dist q (twoRegionPointR k ε) := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  set pR := twoRegionPointR k ε
  set r := dist q pR
  set d0 : ℝ := q 0
  set d1 : ℝ := q 1 + ε
  set d2 : ℝ := q 2 + k * ε
  have hd0 : |d0| ≤ r := by
    dsimp [r]; rw [dist_eq_norm]
    simpa [d0, pR, pointR_def, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (q - pR) 0
  have hd1 : |d1| ≤ r := by
    dsimp [r]; rw [dist_eq_norm]
    simpa [d1, pR, pointR_def, PiLp.sub_apply, Real.norm_eq_abs,
      sub_neg_eq_add] using PiLp.norm_apply_le (q - pR) 1
  have hd2 : |d2| ≤ r := by
    dsimp [r]; rw [dist_eq_norm]
    simpa [d2, pR, pointR_def, PiLp.sub_apply, Real.norm_eq_abs,
      sub_neg_eq_add] using PiLp.norm_apply_le (q - pR) 2
  have hid : k * (twoRegionSolR k ε s q) 0 - (twoRegionSolR k ε s q) 1 - ε =
      Real.exp (k / 2 * s) * ((k * d0 - d1) * Real.cos (Dynamics.focusFreq k * s) +
        (((k ^ 2 - 2) * d0 - k * d1 + 2 * d2) / Real.sqrt (4 - k ^ 2)) *
          Real.sin (Dynamics.focusFreq k * s)) := by
    change k * (q 2 + ε * s + k * ε + Real.exp (k / 2 * s) *
        ((q 0 - q 2 - k * ε) * Real.cos (Dynamics.focusFreq k * s) +
          ((k * (q 2 + k * ε + q 0) - 2 * (q 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * s))) -
      (k * (q 2 + ε * s + k * ε) - ε + Real.exp (k / 2 * s) *
        ((-k * (q 2 + k * ε) + (q 1 + ε)) * Real.cos (Dynamics.focusFreq k * s) +
          ((k ^ 2 * (q 2 + k * ε) - k * (q 1 + ε) + 2 * (q 0 - q 2 - k * ε)) /
            Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * s))) - ε = _
    dsimp [d0, d1, d2]; ring
  have hc1 : |k * d0 - d1| ≤ (k + 1) * r := by
    calc |k * d0 - d1| ≤ |k * d0| + |d1| := abs_sub _ _
      _ = k * |d0| + |d1| := by rw [abs_mul, abs_of_pos hk0]
      _ ≤ k * r + r := add_le_add (mul_le_mul_of_nonneg_left hd0 hk0.le) hd1
      _ = (k + 1) * r := by ring
  have hc2 : |((k ^ 2 - 2) * d0 - k * d1 + 2 * d2) / Real.sqrt (4 - k ^ 2)| ≤
      ((|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
    rw [abs_div, abs_of_pos hD, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD]
    have hnum : |(k ^ 2 - 2) * d0 - k * d1 + 2 * d2| ≤
        |k ^ 2 - 2| * |d0| + k * |d1| + 2 * |d2| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]
      · rw [abs_mul, abs_of_pos hk0]
      · rw [abs_mul, abs_two]
    nlinarith [abs_nonneg (k ^ 2 - 2)]
  have hosc : |(k * d0 - d1) * Real.cos (Dynamics.focusFreq k * s) +
        (((k ^ 2 - 2) * d0 - k * d1 + 2 * d2) / Real.sqrt (4 - k ^ 2)) *
          Real.sin (Dynamics.focusFreq k * s)| ≤
      ((k + 1) + (|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
    calc |(k * d0 - d1) * Real.cos (Dynamics.focusFreq k * s) +
          (((k ^ 2 - 2) * d0 - k * d1 + 2 * d2) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * s)|
        ≤ |(k * d0 - d1) * Real.cos (Dynamics.focusFreq k * s)| +
          |(((k ^ 2 - 2) * d0 - k * d1 + 2 * d2) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * s)| := abs_add_le _ _
      _ ≤ (k + 1) * r + ((|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
          refine add_le_add ?_ ?_
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc1
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hc2
      _ = ((k + 1) + (|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) * r := by ring
  have hexp_le : Real.exp (k / 2 * s) ≤ Real.exp (k / 2) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2, hk0])
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (k / 2 * s) * _ ≤ Real.exp (k / 2) *
        (((k + 1) + (|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2)) * r) :=
      mul_le_mul hexp_le hosc (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- Right-zone exit confinement: for `q` on `{x = 0}` sufficiently close to `twoRegionPointR k ε`
(`q ≠ twoRegionPointR k ε`), the solution `twoRegionSolR` remains in `{0 ≤ x}` on `[0, t_o]` up to
its first exit `twoRegionDistR k ε t_o q = δ`, exits at positive `z`, and satisfies Lemma 2's exact
distance equation. -/
theorem right_zone_exit_confinement {k ε δ : ℝ}
    (hk0 : 0 < k) (hk2 : k < 2) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r_R > 0,
      ∀ q : EuclideanSpace ℝ (Fin 3),
        q 0 = 0 → q ≠ twoRegionPointR k ε → dist q (twoRegionPointR k ε) < r_R →
        let t_o := sInf { s : ℝ | 0 < s ∧ twoRegionDistR k ε s q = δ }
        0 < t_o ∧
        twoRegionDistR k ε t_o q = δ ∧
        (∀ s ∈ Ico 0 t_o, twoRegionDistR k ε s q < δ) ∧
        (∀ s ∈ Icc 0 t_o, 0 ≤ (twoRegionSolR k ε s q) 0) ∧
        0 < q 2 + k * ε + ε * t_o ∧
        δ = twoRegionDistR k ε 0 q * Real.exp (k / 2 * t_o) *
          (Real.sqrt (twoRegionModR k ε (q 1) (q 2) t_o) /
            Real.sqrt (twoRegionModR k ε (q 1) (q 2) 0)) := by
  have hk_abs : |k| < 2 := abs_lt.2 ⟨by linarith, hk2⟩
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  set M : ℝ := max 1 ((δ + 1) / ε)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (δ + 1) / ε ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  set C_amp : ℝ := 4 / Real.sqrt (4 - k ^ 2)
  have hC_amp : 0 < C_amp := by positivity
  set C_dist : ℝ := C_amp * Real.exp (k / 2 * M) * Real.sqrt 2
  have hC_dist : 0 < C_dist := by positivity
  set C_dx : ℝ := Real.exp (k / 2) *
    ((k + 1) + (|k ^ 2 - 2| + k + 2) / Real.sqrt (4 - k ^ 2))
  have hC_dx : 0 < C_dx := by positivity
  set r_R : ℝ := min (min (1 / 2) (ε / 4))
    (min (ε / (4 * C_dx))
      (min (δ / (2 * Real.sqrt 2 * C_amp)) ((min (δ / 2) (ε / 4)) / C_dist)))
  have hr_R : 0 < r_R := by positivity
  refine ⟨r_R, hr_R, fun q hq0 hq_ne hdist ↦ ?_⟩
  intro t_o
  have hq_eq : (WithLp.toLp 2 ![0, q 1, q 2] : EuclideanSpace ℝ (Fin 3)) = q :=
    euclideanThree_ext hq0.symm rfl rfl
  have hne_coords : ¬(q 1 = -ε ∧ q 2 = -k * ε) := fun ⟨h1, h2⟩ ↦
    hq_ne (euclideanThree_ext hq0 h1 h2)
  have hϑ_pos : 0 < twoRegionAmpR k ε (q 1) (q 2) :=
    Real.sqrt_pos.2 (twoRegionAmpRSq_pos hk_abs hne_coords)
  have hϑ_le : twoRegionAmpR k ε (q 1) (q 2) ≤ C_amp * dist q (twoRegionPointR k ε) :=
    right_zone_amp_le hk0 hk2 q
  have hinit : Real.sqrt 2 * twoRegionAmpR k ε (q 1) (q 2) < δ := by
    have h1 : dist q (twoRegionPointR k ε) < δ / (2 * Real.sqrt 2 * C_amp) :=
      hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : Real.sqrt 2 * twoRegionAmpR k ε (q 1) (q 2) ≤
        Real.sqrt 2 * C_amp * dist q (twoRegionPointR k ε) := by
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    have h3 : Real.sqrt 2 * C_amp * dist q (twoRegionPointR k ε) < δ / 2 := by
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < Real.sqrt 2 * C_amp)
      have heq : Real.sqrt 2 * C_amp * (δ / (2 * Real.sqrt 2 * C_amp)) = δ / 2 := by
        field_simp [hC_amp.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
      linarith
    linarith
  obtain ⟨ht_o_pos, ht_o_eq, ht_o_min⟩ := by
    have h := exists_twoRegionDistR_eq_of_lt_initial hk0 hk2 hδ hϑ_pos hinit
    rwa [hq_eq] at h
  change 0 < t_o at ht_o_pos
  change twoRegionDistR k ε t_o q = δ at ht_o_eq
  have hdist_M : ∀ s ∈ Icc 0 M, twoRegionDistR k ε s q < min (δ / 2) (ε / 4) := fun s hs ↦ by
    have hf := (twoRegionDistR_eq hk0 hk2 ε (q 1) (q 2) s).1
    rw [hq_eq] at hf
    have he_le : Real.exp (k / 2 * s) ≤ Real.exp (k / 2 * M) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (half_pos hk0).le)
    have hC_le : Real.sqrt (twoRegionModR k ε (q 1) (q 2) s) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (twoRegionModR_bounds hk0 hk2 ε (q 1) (q 2) s).2.2.1.le
    have hle1 : twoRegionDistR k ε s q ≤ C_dist * dist q (twoRegionPointR k ε) := by
      rw [hf]
      have hamp_exp : twoRegionAmpR k ε (q 1) (q 2) * Real.exp (k / 2 * s) ≤
          C_amp * dist q (twoRegionPointR k ε) * Real.exp (k / 2 * M) :=
        mul_le_mul hϑ_le he_le (Real.exp_pos _).le (by positivity)
      calc twoRegionAmpR k ε (q 1) (q 2) * Real.exp (k / 2 * s) *
            Real.sqrt (twoRegionModR k ε (q 1) (q 2) s)
          ≤ (C_amp * dist q (twoRegionPointR k ε) * Real.exp (k / 2 * M)) * Real.sqrt 2 :=
            mul_le_mul hamp_exp hC_le (Real.sqrt_nonneg _) (by positivity)
        _ = C_dist * dist q (twoRegionPointR k ε) := by dsimp [C_dist]; ring
    have h2 : dist q (twoRegionPointR k ε) < min (δ / 2) (ε / 4) / C_dist :=
      hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h3 : C_dist * dist q (twoRegionPointR k ε) < min (δ / 2) (ε / 4) :=
      (lt_div_iff₀' hC_dist).1 h2
    exact hle1.trans_lt h3
  have hM_lt : M < t_o := by
    by_contra! hle
    have hlt := hdist_M t_o ⟨ht_o_pos.le, hle⟩
    linarith [ht_o_eq, min_le_left (δ / 2) (ε / 4)]
  have hcont : Continuous (fun s : ℝ ↦ twoRegionDistR k ε s q) := by
    have hsol : Continuous (fun s : ℝ ↦ twoRegionSolR k ε s q) :=
      continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_twoRegionSolR hk0 hk2 ε q s).continuousAt
    have hpt : Continuous (fun s : ℝ ↦ twoRegionSlicePointR k (q 2) ε s) := by
      simp_rw [slicePointR_def]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    exact hsol.dist hpt
  have hd_lt_Ico : ∀ s ∈ Ico 0 t_o, twoRegionDistR k ε s q < δ := fun s hs ↦ by
    have hd0 : twoRegionDistR k ε 0 q < δ :=
      (hdist_M 0 ⟨le_rfl, hM_pos.le⟩).trans_le ((min_le_left _ _).trans (by linarith))
    by_contra! hge
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hs.1 hcont.continuousOn ⟨hd0.le, hge⟩
    have hr_pos : 0 < r := hr_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at hr_eq; linarith
    have ht_le : t_o ≤ r := ht_o_min r hr_pos hr_eq
    linarith [hr_mem.2, hs.2]
  have hd_le_Icc : ∀ s ∈ Icc 0 t_o, twoRegionDistR k ε s q ≤ δ := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact ht_o_eq.le
    · exact (hd_lt_Ico s ⟨hs.1, hlt⟩).le
  have hd2_half : |q 2 + k * ε| < 1 / 2 := by
    have h1 : |q 2 + k * ε| ≤ dist q (twoRegionPointR k ε) := by
      simpa [pointR_def, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs,
        sub_neg_eq_add] using PiLp.norm_apply_le (q - twoRegionPointR k ε) 2
    exact h1.trans_lt (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hd2_eps : |q 2 + k * ε| < ε / 4 := by
    have h1 : |q 2 + k * ε| ≤ dist q (twoRegionPointR k ε) := by
      simpa [pointR_def, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs,
        sub_neg_eq_add] using PiLp.norm_apply_le (q - twoRegionPointR k ε) 2
    exact h1.trans_lt (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hmem_01 : ∀ s ∈ Icc 0 1, 0 ≤ (twoRegionSolR k ε s q) 0 := fun s hs ↦ by
    set f : ℝ → ℝ := fun r ↦ (twoRegionSolR k ε r q) 0
    have hf_deriv : ∀ r : ℝ, HasDerivAt f
        (k * (twoRegionSolR k ε r q) 0 - (twoRegionSolR k ε r q) 1) r := fun r ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_twoRegionSolR hk0 hk2 ε q r)).congr_deriv (by simp)
    have hf_mono : StrictMonoOn f (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuous_iff_continuousAt.2 fun r ↦ (hf_deriv r).continuousAt).continuousOn
      fun r hri ↦ by
        rw [interior_Icc] at hri; rw [(hf_deriv r).deriv]
        have hlip := @right_zone_dx_lip k ε hk0 hk2 q r ⟨hri.1.le, hri.2.le⟩
        have hsmall : C_dx * dist q (twoRegionPointR k ε) < ε / 4 := by
          have h1 : dist q (twoRegionPointR k ε) < ε / (4 * C_dx) :=
            hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hm := mul_lt_mul_of_pos_left h1 hC_dx
          rwa [show C_dx * (ε / (4 * C_dx)) = ε / 4 by field_simp [hC_dx.ne']] at hm
        linarith [(abs_le.1 hlip).1]
    have hf0 : f 0 = 0 := by
      change (twoRegionSolR k ε 0 q) 0 = 0; rw [twoRegionSolR_zero]; exact hq0
    exact hf0 ▸ hf_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
  have hmem_all : ∀ s ∈ Icc 0 t_o, 0 ≤ (twoRegionSolR k ε s q) 0 := fun s hs ↦ by
    have hx_err : |(twoRegionSolR k ε s q) 0 - (q 2 + ε * s + k * ε)| ≤
        twoRegionDistR k ε s q := by
      have h1 := PiLp.norm_apply_le (twoRegionSolR k ε s q - twoRegionSlicePointR k (q 2) ε s) 0
      simpa [distR_def, slicePointR_def, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs]
        using h1
    rcases le_or_gt s 1 with hs1 | hs1
    · exact hmem_01 s ⟨hs.1, hs1⟩
    · rcases le_or_gt s M with hsM | hsM
      · have hds := (hdist_M s ⟨hs.1, hsM⟩).trans_le (min_le_right _ _)
        have hεs : ε ≤ ε * s := by nlinarith [hs1, hε]
        linarith [(abs_le.1 hx_err).1, (abs_le.1 hd2_eps.le).1]
      · have hds := hd_le_Icc s hs
        have hεs : δ + 1 ≤ ε * s := by
          have h1 : δ + 1 ≤ ε * M := (div_le_iff₀' hε).1 hM2
          exact h1.trans (mul_le_mul_of_nonneg_left hsM.le hε.le)
        linarith [(abs_le.1 hx_err).1, (abs_le.1 hd2_half.le).1]
  have hpos_z : 0 < q 2 + k * ε + ε * t_o := by
    have h1 : δ + 1 ≤ ε * M := (div_le_iff₀' hε).1 hM2
    have h2 : ε * M < ε * t_o := mul_lt_mul_of_pos_left hM_lt hε
    linarith [(abs_le.1 hd2_half.le).1]
  have hd_formula := (twoRegionDistR_eq hk0 hk2 ε (q 1) (q 2) t_o).2 (by rwa [hq_eq])
  rw [hq_eq, ht_o_eq] at hd_formula
  exact ⟨ht_o_pos, ht_o_eq, hd_lt_Ico, hmem_all, hpos_z, hd_formula⟩

end Papers.arxiv_2111_12416
