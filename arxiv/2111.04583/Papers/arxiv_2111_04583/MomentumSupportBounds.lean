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

public import Papers.arxiv_2111_04583.MagneticConfinement

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Global Characteristic Trajectories on the Confined Annulus

This module completes Section 3.3 (Corollary 3.4, `\label{uniquetraj}`) of Jang, Strain, and Wong
(`arXiv:2111.04583`), constructing a smoothly clamped globally Lipschitz characteristic vector field
and proving existence and uniqueness of global interior trajectories on $[0, T]$ under standard
Lean axioms (the downstream Section 4 $L^\infty$ and momentum-support bounds follow in
`MomentBoundsAndErrata.lean`).

## Main declarations

- `Papers.«arxiv-2111.04583».clampedCharField`,
  `Papers.«arxiv-2111.04583».clampedCharField_eq_of_mem`:
  smoothly clamped characteristic vector field agreeing with the relativistic Vlasov–Maxwell
  characteristic field inside $[r_{\min}, r_{\max}] \times \overline{B}(0, p_{\max})$.
- `Papers.«arxiv-2111.04583».continuousOn_and_lipschitz_clampedCharField`:
  continuity and global Lipschitz continuity in $(r, p)$ of the clamped characteristic field.
- `Papers.«arxiv-2111.04583».exists_unique_confined_characteristic`:
  existence and uniqueness of global interior $C^1$ characteristic trajectories on $[0, T]$
  (`\label{uniquetraj}`).

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\label{uniquetraj}` (`mainNoColors.tex:1189–1193`): Corollary 3.4 unique global trajectory.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Smoothly clamped characteristic field and Corollary 3.4 -/

private lemma norm_sq_vec2_eq (p : Vec2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_vec2_zero_le_norm (p : Vec2) : |p 0| ≤ ‖p‖ := by
  have hsq : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_vec2_eq, sq_abs]
    linarith [sq_nonneg (p 1)]
  nlinarith [abs_nonneg (p 0), norm_nonneg p]

private lemma abs_vec2_one_le_norm (p : Vec2) : |p 1| ≤ ‖p‖ := by
  have hsq : |p 1| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_vec2_eq, sq_abs]
    linarith [sq_nonneg (p 0)]
  nlinarith [abs_nonneg (p 1), norm_nonneg p]

private lemma norm_vec2_le_abs_sum (a b : ℝ) : ‖vec2 a b‖ ≤ |a| + |b| := by
  have hsq : ‖vec2 a b‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [norm_sq_vec2_eq, vec2_zero_apply, vec2_one_apply]
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  nlinarith [norm_nonneg (vec2 a b), abs_nonneg a, abs_nonneg b]

private lemma norm_prod_le_sum (x : ℝ × Vec2) : ‖x‖ ≤ |x.1| + ‖x.2‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma abs_fst_le_norm_prod (x : ℝ × Vec2) : |x.1| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_left _ _

private lemma norm_snd_le_norm_prod (x : ℝ × Vec2) : ‖x.2‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact le_max_right _ _

/-- Smoothly clamped characteristic vector field on `ℝ × Vec2` that agrees identically with the
relativistic cylindrical characteristic ODE field on `[r_min, r_max] × closedBall 0 p_max`
(whenever `[r_min, r_max] ⊆ [r₁, r₂]` and `0 ≤ p_max`) and vanishes outside
`[r_min - 1, r_max + 1] × closedBall 0 (p_max + 1)`. -/
def clampedCharField (r₁ r₂ r_min r_max p_max : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (s : ℝ) (z : ℝ × Vec2) : ℝ × Vec2 :=
  let rc : ℝ := max r₁ (min r₂ z.1)
  let χr : ℝ :=
    Real.smoothTransition (z.1 - (r_min - 1)) * Real.smoothTransition ((r_max + 1) - z.1)
  let χp : ℝ := Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2)
  (χr * χp) •
    (relVelR z.2,
      vec2 (radialForce (Er s rc) (Bbar s rc) rc z.2)
        (angularForce (Eθ s rc) (Bbar s rc) rc z.2))

theorem clampedCharField_def (r₁ r₂ r_min r_max p_max : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (s : ℝ) (z : ℝ × Vec2) :
    clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z =
      (Real.smoothTransition (z.1 - (r_min - 1)) *
          Real.smoothTransition ((r_max + 1) - z.1) *
          Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2)) •
        (relVelR z.2,
          vec2 (radialForce (Er s (max r₁ (min r₂ z.1))) (Bbar s (max r₁ (min r₂ z.1)))
              (max r₁ (min r₂ z.1)) z.2)
            (angularForce (Eθ s (max r₁ (min r₂ z.1))) (Bbar s (max r₁ (min r₂ z.1)))
              (max r₁ (min r₂ z.1)) z.2)) := rfl

theorem clampedCharField_apply (r₁ r₂ r_min r_max p_max : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (s : ℝ) (z : ℝ × Vec2) :
    clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z =
      (Real.smoothTransition (z.1 - (r_min - 1)) *
          Real.smoothTransition ((r_max + 1) - z.1) *
          Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2)) •
        (relVelR z.2,
          vec2 (radialForce (Er s (max r₁ (min r₂ z.1))) (Bbar s (max r₁ (min r₂ z.1)))
              (max r₁ (min r₂ z.1)) z.2)
            (angularForce (Eθ s (max r₁ (min r₂ z.1))) (Bbar s (max r₁ (min r₂ z.1)))
              (max r₁ (min r₂ z.1)) z.2)) := rfl

theorem clampedCharField_eq_of_mem {r₁ r₂ r_min r_max p_max : ℝ}
    (hr₁_min : r₁ ≤ r_min) (hmax_r₂ : r_max ≤ r₂) (hp_nn : 0 ≤ p_max)
    (Er Eθ Bbar : ℝ → ℝ → ℝ) (s : ℝ) {z : ℝ × Vec2}
    (hz_r : z.1 ∈ Icc r_min r_max) (hz_p : ‖z.2‖ ≤ p_max) :
    clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z =
      (relVelR z.2,
        vec2 (radialForce (Er s z.1) (Bbar s z.1) z.1 z.2)
          (angularForce (Eθ s z.1) (Bbar s z.1) z.1 z.2)) := by
  have hrc : max r₁ (min r₂ z.1) = z.1 := by
    rw [min_eq_right (hz_r.2.trans hmax_r₂), max_eq_right (hr₁_min.trans hz_r.1)]
  have hχr1 : Real.smoothTransition (z.1 - (r_min - 1)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hz_r.1])
  have hχr2 : Real.smoothTransition ((r_max + 1) - z.1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hz_r.2])
  have hsq_le : ‖z.2‖ ^ 2 ≤ p_max ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg z.2]) hz_p
  have hχp : Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith)
  rw [clampedCharField_apply, hrc, hχr1, hχr2, hχp, mul_one, mul_one, one_smul]

private lemma lipschitz_of_contDiff_compact_support {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 1 g) {R : ℝ} (_hR : 1 ≤ R)
    (hsupp : ∀ z : E, R - 1 ≤ ‖z‖ → g z = 0) :
    ∃ L ≥ 0, ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hf_cont : Continuous (fderiv ℝ g) :=
    ((contDiff_succ_iff_fderiv (n := 0)).mp hg).2.2.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hf_cont.continuousOn
  let L : ℝ := max M 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hball_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall (0 : E) R) (C := L)
      (fun z _ ↦ hg.differentiable one_ne_zero z)
      (fun z hz ↦ (hM z hz).trans (le_max_left _ _))
      (convex_closedBall 0 R) hy hx
  have hcross : ∀ x y : E, ‖x‖ ≤ R → R < ‖y‖ → ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x y hx hy ↦ by
    have gy0 : g y = 0 := hsupp y (by linarith)
    let φ : ℝ → ℝ := fun t ↦ ‖(1 - t) • x + t • y‖
    have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
    have hφ0 : φ 0 ≤ R := by simpa [φ] using hx
    have hφ1 : R ≤ φ 1 := by simpa [φ] using hy.le
    obtain ⟨t₀, ht₀, hφt₀⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn ⟨hφ0, hφ1⟩
    let z₀ : E := (1 - t₀) • x + t₀ • y
    have hz₀_norm : ‖z₀‖ = R := hφt₀
    have gz₀ : g z₀ = 0 := hsupp z₀ (by linarith)
    have hz₀_mem : z₀ ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hz₀_norm]
    have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    have hdiff : x - z₀ = t₀ • (x - y) := by
      dsimp [z₀]
      module
    have hnorm_diff : ‖x - z₀‖ ≤ ‖x - y‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀.2
    calc ‖g x - g y‖ = ‖g x - g z₀‖ := by rw [gy0, gz₀]
      _ ≤ L * ‖x - z₀‖ := hball_lip x hx_mem z₀ hz₀_mem
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hnorm_diff hL_nn
  refine ⟨L, hL_nn, fun x y ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx <;> rcases le_or_gt ‖y‖ R with hy | hy
  · exact hball_lip x (by simpa [dist_zero_right] using hx) y (by simpa [dist_zero_right] using hy)
  · exact hcross x y hx hy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact hcross y x hy hx
  · rw [hsupp x (by linarith), hsupp y (by linarith), sub_self, norm_zero]
    exact mul_nonneg hL_nn (norm_nonneg _)

private lemma lipschitz_on_Icc_prod_snd {T r₁ r₂ : ℝ} (hT : 0 < T) (hr : r₁ < r₂)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |g t r| ≤ M) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc r₁ r₂, ∀ y ∈ Icc r₁ r₂, |g t x - g t y| ≤ L * |x - y|) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc r₁ r₂
  have hUS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hr)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  have hf_cont : ContinuousOn (fderivWithin ℝ (uncurry g) S) S :=
    hg.continuousOn_fderivWithin hUS le_rfl
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf_cont
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _,
    fun t ht r hr_mem ↦ (hM₀ (t, r) ⟨ht, hr_mem⟩).trans (le_max_left _ _),
    fun t ht x hx y hy ↦ ?_⟩
  have hdr : ∀ z ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun u ↦ g t u) (fderivWithin ℝ (uncurry g) S (t, z) (0, 1)) (Icc r₁ r₂) z :=
    fun z hz ↦ by
      have hin : HasDerivWithinAt (fun u : ℝ ↦ (t, u)) (0, 1) (Icc r₁ r₂) z :=
        (hasDerivWithinAt_const z (Icc r₁ r₂) t).prodMk (hasDerivWithinAt_id z (Icc r₁ r₂))
      have hmaps : MapsTo (fun u : ℝ ↦ (t, u)) (Icc r₁ r₂) S := fun u hu ↦ ⟨ht, hu⟩
      have hcomp : HasDerivWithinAt (uncurry g ∘ fun u : ℝ ↦ (t, u))
          (fderivWithin ℝ (uncurry g) S (t, z) (0, 1)) (Icc r₁ r₂) z :=
        ((hg.differentiableOn one_ne_zero (t, z) ⟨ht, hz⟩).hasFDerivWithinAt).comp_hasDerivWithinAt
          z hin hmaps
      exact hcomp
  have hbnd : ∀ z ∈ Icc r₁ r₂, ‖fderivWithin ℝ (uncurry g) S (t, z) (0, 1)‖ ≤ max L₀ 0 :=
    fun z hz ↦ by
      have h1 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      calc ‖fderivWithin ℝ (uncurry g) S (t, z) (0, 1)‖
          ≤ ‖fderivWithin ℝ (uncurry g) S (t, z)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max L₀ 0 * 1 :=
            mul_le_mul ((hL₀ (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)) h1 (norm_nonneg _)
              (le_max_right _ _)
        _ = max L₀ 0 := mul_one _
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc r₁ r₂) (C := max L₀ 0)
      hdr hbnd (convex_Icc r₁ r₂) hy hx

private lemma abs_lorentzFactor_sub_le (p q : Vec2) :
    |MeasureTheory.lorentzFactor p - MeasureTheory.lorentzFactor q| ≤ ‖p - q‖ := by
  rw [MeasureTheory.lorentzFactor_def, MeasureTheory.lorentzFactor_def]
  have hpos_sum : 0 < Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2) := by positivity
  have hnum : |Real.sqrt (1 + ‖p‖ ^ 2) - Real.sqrt (1 + ‖q‖ ^ 2)| *
      (Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2)) =
      |‖p‖ ^ 2 - ‖q‖ ^ 2| := by
    rw [← abs_of_pos hpos_sum, ← abs_mul]
    congr 1
    have hp2 : Real.sqrt (1 + ‖p‖ ^ 2) ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hq2 : Real.sqrt (1 + ‖q‖ ^ 2) ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (Real.sqrt (1 + ‖p‖ ^ 2) - Real.sqrt (1 + ‖q‖ ^ 2)) *
        (Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2)) =
        Real.sqrt (1 + ‖p‖ ^ 2) ^ 2 - Real.sqrt (1 + ‖q‖ ^ 2) ^ 2 by ring]
  have hsum_ge : ‖p‖ + ‖q‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2) := by
    have hsp : ‖p‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg p)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hsq : ‖q‖ ≤ Real.sqrt (1 + ‖q‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg q)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hfac : |‖p‖ ^ 2 - ‖q‖ ^ 2| = |‖p‖ - ‖q‖| * (‖p‖ + ‖q‖) := by
    have : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q))]
  have hle_prod : |Real.sqrt (1 + ‖p‖ ^ 2) - Real.sqrt (1 + ‖q‖ ^ 2)| *
      (Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2)) ≤
      ‖p - q‖ * (Real.sqrt (1 + ‖p‖ ^ 2) + Real.sqrt (1 + ‖q‖ ^ 2)) := by
    rw [hnum, hfac]
    exact mul_le_mul (abs_norm_sub_norm_le p q) hsum_ge
      (add_nonneg (norm_nonneg p) (norm_nonneg q)) (norm_nonneg _)
  exact le_of_mul_le_mul_right hle_prod hpos_sum

private lemma lipschitz_relVelR (p q : Vec2) : |relVelR p - relVelR q| ≤ 2 * ‖p - q‖ := by
  have hγp := MeasureTheory.lorentzFactor_pos p
  have hγq := MeasureTheory.lorentzFactor_pos q
  have h1_γp : 1 ≤ MeasureTheory.lorentzFactor p := MeasureTheory.one_le_lorentzFactor p
  rw [relVelR_apply, relVelR_apply]
  have hid : p 0 / MeasureTheory.lorentzFactor p - q 0 / MeasureTheory.lorentzFactor q =
      (p 0 - q 0) / MeasureTheory.lorentzFactor p +
        (q 0 / MeasureTheory.lorentzFactor q) *
          ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
            MeasureTheory.lorentzFactor p) := by
    field_simp [hγp.ne', hγq.ne']
    ring
  rw [hid]
  have ht1 : |(p 0 - q 0) / MeasureTheory.lorentzFactor p| ≤ ‖p - q‖ := by
    rw [abs_div, abs_of_pos hγp]
    exact (div_le_self (abs_nonneg _) h1_γp).trans
      (by simpa [Pi.sub_apply] using abs_vec2_zero_le_norm (p - q))
  have ht2 : |(q 0 / MeasureTheory.lorentzFactor q) *
      ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
        MeasureTheory.lorentzFactor p)| ≤ ‖p - q‖ := by
    rw [abs_mul, abs_div, abs_of_pos hγq, abs_div, abs_of_pos hγp, abs_sub_comm]
    have hq_rel : |q 0| / MeasureTheory.lorentzFactor q ≤ 1 := by
      rw [← abs_of_pos hγq, ← abs_div]
      simpa [relVelR_apply] using abs_relVelR_le_one q
    have hdiv_le : |MeasureTheory.lorentzFactor p - MeasureTheory.lorentzFactor q| /
        MeasureTheory.lorentzFactor p ≤ ‖p - q‖ :=
      (div_le_self (abs_nonneg _) h1_γp).trans (abs_lorentzFactor_sub_le p q)
    calc |q 0| / MeasureTheory.lorentzFactor q *
          (|MeasureTheory.lorentzFactor p - MeasureTheory.lorentzFactor q| /
            MeasureTheory.lorentzFactor p)
        ≤ 1 * ‖p - q‖ := mul_le_mul hq_rel hdiv_le (by positivity) zero_le_one
      _ = ‖p - q‖ := one_mul _
  linarith [abs_add_le ((p 0 - q 0) / MeasureTheory.lorentzFactor p)
    ((q 0 / MeasureTheory.lorentzFactor q) *
      ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
        MeasureTheory.lorentzFactor p))]

private lemma lipschitz_relVelTheta (p q : Vec2) :
    |relVelTheta p - relVelTheta q| ≤ 2 * ‖p - q‖ := by
  have hγp := MeasureTheory.lorentzFactor_pos p
  have hγq := MeasureTheory.lorentzFactor_pos q
  have h1_γp : 1 ≤ MeasureTheory.lorentzFactor p := MeasureTheory.one_le_lorentzFactor p
  rw [relVelTheta_apply, relVelTheta_apply]
  have hid : p 1 / MeasureTheory.lorentzFactor p - q 1 / MeasureTheory.lorentzFactor q =
      (p 1 - q 1) / MeasureTheory.lorentzFactor p +
        (q 1 / MeasureTheory.lorentzFactor q) *
          ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
            MeasureTheory.lorentzFactor p) := by
    field_simp [hγp.ne', hγq.ne']
    ring
  rw [hid]
  have ht1 : |(p 1 - q 1) / MeasureTheory.lorentzFactor p| ≤ ‖p - q‖ := by
    rw [abs_div, abs_of_pos hγp]
    exact (div_le_self (abs_nonneg _) h1_γp).trans
      (by simpa [Pi.sub_apply] using abs_vec2_one_le_norm (p - q))
  have ht2 : |(q 1 / MeasureTheory.lorentzFactor q) *
      ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
        MeasureTheory.lorentzFactor p)| ≤ ‖p - q‖ := by
    rw [abs_mul, abs_div, abs_of_pos hγq, abs_div, abs_of_pos hγp, abs_sub_comm]
    have hq_rel : |q 1| / MeasureTheory.lorentzFactor q ≤ 1 := by
      rw [← abs_of_pos hγq, ← abs_div]
      simpa [relVelTheta_apply] using abs_relVelTheta_le_one q
    have hdiv_le : |MeasureTheory.lorentzFactor p - MeasureTheory.lorentzFactor q| /
        MeasureTheory.lorentzFactor p ≤ ‖p - q‖ :=
      (div_le_self (abs_nonneg _) h1_γp).trans (abs_lorentzFactor_sub_le p q)
    calc |q 1| / MeasureTheory.lorentzFactor q *
          (|MeasureTheory.lorentzFactor p - MeasureTheory.lorentzFactor q| /
            MeasureTheory.lorentzFactor p)
        ≤ 1 * ‖p - q‖ := mul_le_mul hq_rel hdiv_le (by positivity) zero_le_one
      _ = ‖p - q‖ := one_mul _
  linarith [abs_add_le ((p 1 - q 1) / MeasureTheory.lorentzFactor p)
    ((q 1 / MeasureTheory.lorentzFactor q) *
      ((MeasureTheory.lorentzFactor q - MeasureTheory.lorentzFactor p) /
        MeasureTheory.lorentzFactor p))]

private lemma lipschitz_curv_r {r₁ r₂ Bp : ℝ} {rc : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hBp_pos : 0 < Bp)
    (hrc_lip : ∀ x y : ℝ, |rc x - rc y| ≤ |x - y|)
    (hrc_mem : ∀ x : ℝ, rc x ∈ Icc r₁ r₂)
    {z₁ z₂ : ℝ × Vec2} (hz₁p : ‖z₁.2‖ ≤ Bp) (hz₂p : ‖z₂.2‖ ≤ Bp) :
    |(z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
      (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
      (5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by
  have hrc₁ := hrc_mem z₁.1
  have hrc₂ := hrc_mem z₂.1
  have hrc₁_pos : 0 < rc z₁.1 := hr₁.trans_le hrc₁.1
  have hrc₂_pos : 0 < rc z₂.1 := hr₁.trans_le hrc₂.1
  have hγ₁_pos := MeasureTheory.lorentzFactor_pos z₁.2
  have hγ₂_pos := MeasureTheory.lorentzFactor_pos z₂.2
  have h1_γ₁ := MeasureTheory.one_le_lorentzFactor z₁.2
  have hd1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := abs_fst_le_norm_prod (z₁ - z₂)
  have hd2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := norm_snd_le_norm_prod (z₁ - z₂)
  have hid : (z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
      (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2) =
      ((z₁.2 1 - z₂.2 1) * (z₁.2 1 + z₂.2 1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) +
      (z₂.2 1) ^ 2 *
        ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
          rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
          (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) := by
    field_simp [hrc₁_pos.ne', hrc₂_pos.ne', hγ₁_pos.ne', hγ₂_pos.ne']
    ring
  rw [hid]
  have hp1_1 : |z₁.2 1| ≤ Bp := (abs_vec2_one_le_norm z₁.2).trans hz₁p
  have hp2_1 : |z₂.2 1| ≤ Bp := (abs_vec2_one_le_norm z₂.2).trans hz₂p
  have hdiff_p1 : |z₁.2 1 - z₂.2 1| ≤ ‖z₁.2 - z₂.2‖ := by
    simpa [Pi.sub_apply] using abs_vec2_one_le_norm (z₁.2 - z₂.2)
  have hterm1 : |((z₁.2 1 - z₂.2 1) * (z₁.2 1 + z₂.2 1)) /
      (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)| ≤ (2 * Bp / r₁) * ‖z₁ - z₂‖ := by
    rw [abs_div, abs_of_pos (mul_pos hrc₁_pos hγ₁_pos), abs_mul]
    have hden : r₁ ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 := by
      nlinarith [hrc₁.1, h1_γ₁]
    have hnum : |z₁.2 1 - z₂.2 1| * |z₁.2 1 + z₂.2 1| ≤ (2 * Bp) * ‖z₁ - z₂‖ := by
      have hsum : |z₁.2 1 + z₂.2 1| ≤ 2 * Bp :=
        (abs_add_le _ _).trans (by linarith)
      calc |z₁.2 1 - z₂.2 1| * |z₁.2 1 + z₂.2 1|
          ≤ ‖z₁ - z₂‖ * (2 * Bp) :=
            mul_le_mul (hdiff_p1.trans hd2) hsum (abs_nonneg _) (norm_nonneg _)
        _ = (2 * Bp) * ‖z₁ - z₂‖ := mul_comm _ _
    calc |z₁.2 1 - z₂.2 1| * |z₁.2 1 + z₂.2 1| /
          (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)
        ≤ ((2 * Bp) * ‖z₁ - z₂‖) / r₁ :=
          div_le_div₀ (by positivity) hnum hr₁ hden
      _ = (2 * Bp / r₁) * ‖z₁ - z₂‖ := by ring
  have hterm2 : |(z₂.2 1) ^ 2 *
      ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
        rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
      ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
        (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))| ≤
      (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) * ‖z₁ - z₂‖ := by
    have hsplit : (z₂.2 1) ^ 2 *
        ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
          rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
          (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) =
        ((z₂.2 1) ^ 2 * (rc z₂.1 - rc z₁.1)) /
          (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1) +
        ((z₂.2 1) ^ 2 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
          (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2) := by
      field_simp [hrc₁_pos.ne', hrc₂_pos.ne', hγ₁_pos.ne', hγ₂_pos.ne']
    rw [hsplit]
    have ha : |((z₂.2 1) ^ 2 * (rc z₂.1 - rc z₁.1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1)| ≤
        (Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hrc₁_pos hγ₁_pos) hrc₂_pos),
        abs_mul, abs_pow, abs_sub_comm (rc z₂.1)]
      have hden : r₁ ^ 2 ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 := by
        have h1 : r₁ ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 := by
          nlinarith [hrc₁.1, h1_γ₁]
        nlinarith [hrc₂.1]
      have hnum : |z₂.2 1| ^ 2 * |rc z₁.1 - rc z₂.1| ≤ Bp ^ 2 * ‖z₁ - z₂‖ :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp2_1 2)
          ((hrc_lip z₁.1 z₂.1).trans hd1) (abs_nonneg _) (by positivity)
      calc |z₂.2 1| ^ 2 * |rc z₁.1 - rc z₂.1| /
            (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1)
          ≤ (Bp ^ 2 * ‖z₁ - z₂‖) / r₁ ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr₁) hden
        _ = (Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by ring
    have hb : |((z₂.2 1) ^ 2 *
        (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
        (Bp / r₁) * ‖z₁ - z₂‖ := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hγ₁_pos hrc₂_pos) hγ₂_pos),
        abs_mul, abs_pow, abs_sub_comm (MeasureTheory.lorentzFactor z₂.2)]
      have hden : r₁ * MeasureTheory.lorentzFactor z₂.2 ≤
          MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2 := by
        have h1 : r₁ ≤ MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 := by
          nlinarith [hrc₂.1, h1_γ₁]
        exact mul_le_mul_of_nonneg_right h1 hγ₂_pos.le
      have hp_le_γ : |z₂.2 1| ≤ MeasureTheory.lorentzFactor z₂.2 := by
        have hsq : |z₂.2 1| ^ 2 ≤ MeasureTheory.lorentzFactor z₂.2 ^ 2 := by
          rw [MeasureTheory.sq_lorentzFactor, norm_sq_vec2_eq, sq_abs]
          nlinarith [sq_nonneg (z₂.2 0)]
        nlinarith [abs_nonneg (z₂.2 1), hγ₂_pos]
      have hnum : |z₂.2 1| ^ 2 *
          |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2| ≤
          (Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2 := by
        have hsq_b : |z₂.2 1| ^ 2 ≤ Bp * MeasureTheory.lorentzFactor z₂.2 := by
          calc |z₂.2 1| ^ 2 = |z₂.2 1| * |z₂.2 1| := sq _
            _ ≤ Bp * MeasureTheory.lorentzFactor z₂.2 :=
              mul_le_mul hp2_1 hp_le_γ (abs_nonneg _) hBp_pos.le
        calc |z₂.2 1| ^ 2 *
              |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2|
            ≤ (Bp * MeasureTheory.lorentzFactor z₂.2) * ‖z₁ - z₂‖ :=
              mul_le_mul hsq_b ((abs_lorentzFactor_sub_le z₁.2 z₂.2).trans hd2)
                (abs_nonneg _) (by positivity)
          _ = (Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2 := by ring
      calc |z₂.2 1| ^ 2 *
            |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2| /
            (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)
          ≤ ((Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2) /
              (r₁ * MeasureTheory.lorentzFactor z₂.2) :=
            div_le_div₀ (by positivity) hnum (mul_pos hr₁ hγ₂_pos) hden
        _ = (Bp / r₁) * ‖z₁ - z₂‖ := by
          rw [mul_div_mul_right _ _ hγ₂_pos.ne', div_mul_eq_mul_div]
    linarith [abs_add_le
      (((z₂.2 1) ^ 2 * (rc z₂.1 - rc z₁.1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1))
      (((z₂.2 1) ^ 2 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))]
  have hC_ge : 2 * Bp / r₁ + (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) ≤ 5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 := by
    have hsum : 2 * Bp / r₁ + (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) = 3 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 := by
      ring
    have h5 : 5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 = (3 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2) + 2 * (Bp / r₁) := by
      ring
    have hbp : 0 ≤ Bp / r₁ := by positivity
    linarith
  linarith [abs_add_le
    (((z₁.2 1 - z₂.2 1) * (z₁.2 1 + z₂.2 1)) /
      (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2))
    ((z₂.2 1) ^ 2 *
      ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
        rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
      ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
        (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))),
    mul_le_mul_of_nonneg_right hC_ge (norm_nonneg (z₁ - z₂))]

private lemma lipschitz_curv_θ {r₁ r₂ Bp : ℝ} {rc : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hBp_pos : 0 < Bp)
    (hrc_lip : ∀ x y : ℝ, |rc x - rc y| ≤ |x - y|)
    (hrc_mem : ∀ x : ℝ, rc x ∈ Icc r₁ r₂)
    {z₁ z₂ : ℝ × Vec2} (hz₁p : ‖z₁.2‖ ≤ Bp) (hz₂p : ‖z₂.2‖ ≤ Bp) :
    |(z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
      (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
      (5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by
  have hrc₁ := hrc_mem z₁.1
  have hrc₂ := hrc_mem z₂.1
  have hrc₁_pos : 0 < rc z₁.1 := hr₁.trans_le hrc₁.1
  have hrc₂_pos : 0 < rc z₂.1 := hr₁.trans_le hrc₂.1
  have hγ₁_pos := MeasureTheory.lorentzFactor_pos z₁.2
  have hγ₂_pos := MeasureTheory.lorentzFactor_pos z₂.2
  have h1_γ₁ := MeasureTheory.one_le_lorentzFactor z₁.2
  have hd1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := abs_fst_le_norm_prod (z₁ - z₂)
  have hd2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := norm_snd_le_norm_prod (z₁ - z₂)
  have hid : (z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
      (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2) =
      ((z₁.2 0 - z₂.2 0) * z₁.2 1 + z₂.2 0 * (z₁.2 1 - z₂.2 1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) +
      (z₂.2 0 * z₂.2 1) *
        ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
          rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
          (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) := by
    field_simp [hrc₁_pos.ne', hrc₂_pos.ne', hγ₁_pos.ne', hγ₂_pos.ne']
    ring
  rw [hid]
  have hp1_1 : |z₁.2 1| ≤ Bp := (abs_vec2_one_le_norm z₁.2).trans hz₁p
  have hp2_0 : |z₂.2 0| ≤ Bp := (abs_vec2_zero_le_norm z₂.2).trans hz₂p
  have hp2_1 : |z₂.2 1| ≤ Bp := (abs_vec2_one_le_norm z₂.2).trans hz₂p
  have hdiff_p0 : |z₁.2 0 - z₂.2 0| ≤ ‖z₁.2 - z₂.2‖ := by
    simpa [Pi.sub_apply] using abs_vec2_zero_le_norm (z₁.2 - z₂.2)
  have hdiff_p1 : |z₁.2 1 - z₂.2 1| ≤ ‖z₁.2 - z₂.2‖ := by
    simpa [Pi.sub_apply] using abs_vec2_one_le_norm (z₁.2 - z₂.2)
  have hterm1 : |((z₁.2 0 - z₂.2 0) * z₁.2 1 + z₂.2 0 * (z₁.2 1 - z₂.2 1)) /
      (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)| ≤ (2 * Bp / r₁) * ‖z₁ - z₂‖ := by
    rw [abs_div, abs_of_pos (mul_pos hrc₁_pos hγ₁_pos)]
    have hden : r₁ ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 := by
      nlinarith [hrc₁.1, h1_γ₁]
    have hnum1 : |(z₁.2 0 - z₂.2 0) * z₁.2 1| ≤ Bp * ‖z₁ - z₂‖ := by
      rw [abs_mul]
      calc |z₁.2 0 - z₂.2 0| * |z₁.2 1| ≤ ‖z₁ - z₂‖ * Bp :=
            mul_le_mul (hdiff_p0.trans hd2) hp1_1 (abs_nonneg _) (norm_nonneg _)
        _ = Bp * ‖z₁ - z₂‖ := mul_comm _ _
    have hnum2 : |z₂.2 0 * (z₁.2 1 - z₂.2 1)| ≤ Bp * ‖z₁ - z₂‖ := by
      rw [abs_mul]
      exact mul_le_mul hp2_0 (hdiff_p1.trans hd2) (abs_nonneg _) hBp_pos.le
    have hnum : |(z₁.2 0 - z₂.2 0) * z₁.2 1 + z₂.2 0 * (z₁.2 1 - z₂.2 1)| ≤
        (2 * Bp) * ‖z₁ - z₂‖ :=
      (abs_add_le _ _).trans (by linarith)
    calc |(z₁.2 0 - z₂.2 0) * z₁.2 1 + z₂.2 0 * (z₁.2 1 - z₂.2 1)| /
          (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)
        ≤ ((2 * Bp) * ‖z₁ - z₂‖) / r₁ :=
          div_le_div₀ (by positivity) hnum hr₁ hden
      _ = (2 * Bp / r₁) * ‖z₁ - z₂‖ := by ring
  have hterm2 : |(z₂.2 0 * z₂.2 1) *
      ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
        rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
      ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
        (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))| ≤
      (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) * ‖z₁ - z₂‖ := by
    have hsplit : (z₂.2 0 * z₂.2 1) *
        ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
          rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
          (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) =
        ((z₂.2 0 * z₂.2 1) * (rc z₂.1 - rc z₁.1)) /
          (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1) +
        ((z₂.2 0 * z₂.2 1) *
          (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
          (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2) := by
      field_simp [hrc₁_pos.ne', hrc₂_pos.ne', hγ₁_pos.ne', hγ₂_pos.ne']
    rw [hsplit]
    have ha : |((z₂.2 0 * z₂.2 1) * (rc z₂.1 - rc z₁.1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1)| ≤
        (Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hrc₁_pos hγ₁_pos) hrc₂_pos),
        abs_mul, abs_mul, abs_sub_comm (rc z₂.1)]
      have hden : r₁ ^ 2 ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 := by
        have h1 : r₁ ≤ rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 := by
          nlinarith [hrc₁.1, h1_γ₁]
        nlinarith [hrc₂.1]
      have hp01 : |z₂.2 0| * |z₂.2 1| ≤ Bp ^ 2 := by
        nlinarith [mul_le_mul hp2_0 hp2_1 (abs_nonneg _) hBp_pos.le]
      have hnum : |z₂.2 0| * |z₂.2 1| * |rc z₁.1 - rc z₂.1| ≤ Bp ^ 2 * ‖z₁ - z₂‖ :=
        mul_le_mul hp01 ((hrc_lip z₁.1 z₂.1).trans hd1) (abs_nonneg _) (by positivity)
      calc |z₂.2 0| * |z₂.2 1| * |rc z₁.1 - rc z₂.1| /
            (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1)
          ≤ (Bp ^ 2 * ‖z₁ - z₂‖) / r₁ ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr₁) hden
        _ = (Bp ^ 2 / r₁ ^ 2) * ‖z₁ - z₂‖ := by ring
    have hb : |((z₂.2 0 * z₂.2 1) *
        (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
        (Bp / r₁) * ‖z₁ - z₂‖ := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hγ₁_pos hrc₂_pos) hγ₂_pos),
        abs_mul, abs_mul, abs_sub_comm (MeasureTheory.lorentzFactor z₂.2)]
      have hden : r₁ * MeasureTheory.lorentzFactor z₂.2 ≤
          MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2 := by
        have h1 : r₁ ≤ MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 := by
          nlinarith [hrc₂.1, h1_γ₁]
        exact mul_le_mul_of_nonneg_right h1 hγ₂_pos.le
      have hp_le_γ : |z₂.2 1| ≤ MeasureTheory.lorentzFactor z₂.2 := by
        have hsq : |z₂.2 1| ^ 2 ≤ MeasureTheory.lorentzFactor z₂.2 ^ 2 := by
          rw [MeasureTheory.sq_lorentzFactor, norm_sq_vec2_eq, sq_abs]
          nlinarith [sq_nonneg (z₂.2 0)]
        nlinarith [abs_nonneg (z₂.2 1), hγ₂_pos]
      have hnum : |z₂.2 0| * |z₂.2 1| *
          |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2| ≤
          (Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2 := by
        have hsq_b : |z₂.2 0| * |z₂.2 1| ≤ Bp * MeasureTheory.lorentzFactor z₂.2 :=
          mul_le_mul hp2_0 hp_le_γ (abs_nonneg _) hBp_pos.le
        calc |z₂.2 0| * |z₂.2 1| *
              |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2|
            ≤ (Bp * MeasureTheory.lorentzFactor z₂.2) * ‖z₁ - z₂‖ :=
              mul_le_mul hsq_b ((abs_lorentzFactor_sub_le z₁.2 z₂.2).trans hd2)
                (abs_nonneg _) (by positivity)
          _ = (Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2 := by ring
      calc |z₂.2 0| * |z₂.2 1| *
            |MeasureTheory.lorentzFactor z₁.2 - MeasureTheory.lorentzFactor z₂.2| /
            (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)
          ≤ ((Bp * ‖z₁ - z₂‖) * MeasureTheory.lorentzFactor z₂.2) /
              (r₁ * MeasureTheory.lorentzFactor z₂.2) :=
            div_le_div₀ (by positivity) hnum (mul_pos hr₁ hγ₂_pos) hden
        _ = (Bp / r₁) * ‖z₁ - z₂‖ := by
          rw [mul_div_mul_right _ _ hγ₂_pos.ne', div_mul_eq_mul_div]
    linarith [abs_add_le
      (((z₂.2 0 * z₂.2 1) * (rc z₂.1 - rc z₁.1)) /
        (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2 * rc z₂.1))
      (((z₂.2 0 * z₂.2 1) *
        (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
        (MeasureTheory.lorentzFactor z₁.2 * rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))]
  have hC_ge : 2 * Bp / r₁ + (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) ≤ 5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 := by
    have hsum : 2 * Bp / r₁ + (Bp ^ 2 / r₁ ^ 2 + Bp / r₁) = 3 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 := by
      ring
    have h5 : 5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2 = (3 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2) + 2 * (Bp / r₁) := by
      ring
    have hbp : 0 ≤ Bp / r₁ := by positivity
    linarith
  linarith [abs_add_le
    (((z₁.2 0 - z₂.2 0) * z₁.2 1 + z₂.2 0 * (z₁.2 1 - z₂.2 1)) /
      (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2))
    ((z₂.2 0 * z₂.2 1) *
      ((rc z₂.1 - rc z₁.1) * MeasureTheory.lorentzFactor z₂.2 +
        rc z₁.1 * (MeasureTheory.lorentzFactor z₂.2 - MeasureTheory.lorentzFactor z₁.2)) /
      ((rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) *
        (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))),
    mul_le_mul_of_nonneg_right hC_ge (norm_nonneg (z₁ - z₂))]

/-- Joint continuity and global spatial Lipschitz continuity of `clampedCharField` on
`[0, T] × (ℝ × Vec2)`. -/
theorem continuousOn_and_lipschitz_clampedCharField {r₁ r₂ T r_min r_max p_max : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hp_nn : 0 ≤ p_max)
    {Er Eθ Bbar : ℝ → ℝ → ℝ}
    (hEr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hEθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hBbar : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ContinuousOn (uncurry (clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar))
        (Icc 0 T ×ˢ univ) ∧
      ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ z₂ : ℝ × Vec2,
        ‖clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z₁ -
          clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  let rc : ℝ → ℝ := fun r ↦ max r₁ (min r₂ r)
  have hrc_cont : Continuous rc := continuous_const.max (continuous_const.min continuous_id)
  have hrc_mem : ∀ r : ℝ, rc r ∈ Icc r₁ r₂ := fun r ↦
    ⟨le_max_left _ _, max_le hr.le (min_le_left _ _)⟩
  have hrc_lip : ∀ x y : ℝ, |rc x - rc y| ≤ |x - y| := fun x y ↦ by
    have hmin : |min r₂ x - min r₂ y| ≤ |x - y| := by
      rcases le_total r₂ x with hx | hx <;> rcases le_total r₂ y with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right hx, min_eq_right hy]
    have hmax : ∀ u v : ℝ, |max r₁ u - max r₁ v| ≤ |u - v| := fun u v ↦ by
      rcases le_total r₁ u with hu | hu <;> rcases le_total r₁ v with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left hu, max_eq_left hv]
    exact (hmax (min r₂ x) (min r₂ y)).trans hmin
  let χ : ℝ × Vec2 → ℝ := fun z ↦
    Real.smoothTransition (z.1 - (r_min - 1)) * Real.smoothTransition ((r_max + 1) - z.1) *
      Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2)
  have hχ_c1 : ContDiff ℝ 1 χ := by
    have h1 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ z.1 - (r_min - 1)) :=
      contDiff_fst.sub contDiff_const
    have h2 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ (r_max + 1) - z.1) :=
      contDiff_const.sub contDiff_fst
    have hnsq : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ ‖z.2‖ ^ 2) := by
      have heq : (fun z : ℝ × Vec2 ↦ ‖z.2‖ ^ 2) =
          fun z : ℝ × Vec2 ↦ (z.2 0) ^ 2 + (z.2 1) ^ 2 :=
        funext fun z ↦ norm_sq_vec2_eq z.2
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).pow 2)
    have h3 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ (p_max + 1) ^ 2 - ‖z.2‖ ^ 2) :=
      contDiff_const.sub hnsq
    exact (((Real.smoothTransition.contDiff (n := 1)).comp h1).mul
      ((Real.smoothTransition.contDiff (n := 1)).comp h2)).mul
      ((Real.smoothTransition.contDiff (n := 1)).comp h3)
  have hχ_bnd : ∀ z : ℝ × Vec2, |χ z| ≤ 1 := fun z ↦ by
    have hnn : 0 ≤ χ z := mul_nonneg
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _)
    rw [abs_of_nonneg hnn]
    calc χ z ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) (mul_nonneg zero_le_one zero_le_one)
      _ = 1 := by ring
  let Sbox : Set (ℝ × Vec2) := Icc (r_min - 1) (r_max + 1) ×ˢ Metric.closedBall 0 (p_max + 1)
  have hχ_supp : ∀ z : ℝ × Vec2, z ∉ Sbox → χ z = 0 := fun z hz ↦ by
    simp only [Sbox, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right, not_and_or,
      not_le] at hz
    rcases hz with (hlt | hgt) | hpgt
    · have h0 : Real.smoothTransition (z.1 - (r_min - 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [χ, h0]
    · have h0 : Real.smoothTransition ((r_max + 1) - z.1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [χ, h0]
    · have hsq : (p_max + 1) ^ 2 < ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
      have h0 : Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [χ, h0]
  let Rbig : ℝ := max |r_min - 1| |r_max + 1| + (p_max + 1) + 2
  have hRbig : 1 ≤ Rbig := by
    have : 0 ≤ max |r_min - 1| |r_max + 1| := (abs_nonneg _).trans (le_max_left _ _)
    dsimp [Rbig]; linarith
  obtain ⟨Lχ, hLχ_nn, hχ_lip⟩ := lipschitz_of_contDiff_compact_support hχ_c1 hRbig fun z hz ↦ by
    apply hχ_supp
    simp only [Sbox, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right, not_and_or, not_le]
    by_contra hall
    push Not at hall
    have habs1 : |z.1| ≤ max |r_min - 1| |r_max + 1| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (r_min - 1), le_max_left |r_min - 1| |r_max + 1|],
        by linarith [le_abs_self (r_max + 1), le_max_right |r_min - 1| |r_max + 1|]⟩
    have hnorm_le := norm_prod_le_sum z
    dsimp [Rbig] at hz
    linarith [hall.2]
  let V : ℝ → ℝ × Vec2 → ℝ × Vec2 := fun s z ↦
    (relVelR z.2,
      vec2 (radialForce (Er s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2)
        (angularForce (Eθ s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2))
  have hV_cont : ContinuousOn (uncurry V) (Icc 0 T ×ˢ univ) := by
    have hEr_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦ Er w.1 (rc w.2.1)) (Icc 0 T ×ˢ univ) :=
      hEr.continuousOn.comp
        (continuousOn_fst.prodMk (hrc_cont.comp (continuous_fst.comp continuous_snd)).continuousOn)
        fun w hw ↦ ⟨hw.1, hrc_mem w.2.1⟩
    have hEθ_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦ Eθ w.1 (rc w.2.1)) (Icc 0 T ×ˢ univ) :=
      hEθ.continuousOn.comp
        (continuousOn_fst.prodMk (hrc_cont.comp (continuous_fst.comp continuous_snd)).continuousOn)
        fun w hw ↦ ⟨hw.1, hrc_mem w.2.1⟩
    have hB_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦ Bbar w.1 (rc w.2.1)) (Icc 0 T ×ˢ univ) :=
      hBbar.continuousOn.comp
        (continuousOn_fst.prodMk (hrc_cont.comp (continuous_fst.comp continuous_snd)).continuousOn)
        fun w hw ↦ ⟨hw.1, hrc_mem w.2.1⟩
    have hγ_c : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ MeasureTheory.lorentzFactor w.2.2) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦ MeasureTheory.lorentzFactor w.2.2) =
          fun w : ℝ × (ℝ × Vec2) ↦ Real.sqrt (1 + ‖w.2.2‖ ^ 2) :=
        funext fun w ↦ MeasureTheory.lorentzFactor_def w.2.2
      rw [heq]; fun_prop
    have hp0_c : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ w.2.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_snd.comp continuous_snd)
    have hp1_c : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ w.2.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_snd.comp continuous_snd)
    have hvr_c : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ relVelR w.2.2) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦ relVelR w.2.2) =
          fun w : ℝ × (ℝ × Vec2) ↦ w.2.2 0 / MeasureTheory.lorentzFactor w.2.2 :=
        funext fun w ↦ relVelR_apply w.2.2
      rw [heq]
      exact hp0_c.div hγ_c fun w ↦ (MeasureTheory.lorentzFactor_pos _).ne'
    have hvθ_c : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ relVelTheta w.2.2) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦ relVelTheta w.2.2) =
          fun w : ℝ × (ℝ × Vec2) ↦ w.2.2 1 / MeasureTheory.lorentzFactor w.2.2 :=
        funext fun w ↦ relVelTheta_apply w.2.2
      rw [heq]
      exact hp1_c.div hγ_c fun w ↦ (MeasureTheory.lorentzFactor_pos _).ne'
    have hrc_pos : ∀ w : ℝ × (ℝ × Vec2), rc w.2.1 ≠ 0 :=
      fun w ↦ (hr₁.trans_le (hrc_mem w.2.1).1).ne'
    have hFr_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦
        radialForce (Er w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2)
        (Icc 0 T ×ˢ univ) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦
          radialForce (Er w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2) =
          fun w ↦ Er w.1 (rc w.2.1) + relVelTheta w.2.2 * Bbar w.1 (rc w.2.1) +
            MeasureTheory.lorentzFactor w.2.2 * relVelTheta w.2.2 ^ 2 / rc w.2.1 :=
        funext fun w ↦ radialForce_apply _ _ _ _
      rw [heq]
      exact (hEr_c.add (hvθ_c.continuousOn.mul hB_c)).add
        ((hγ_c.mul (hvθ_c.pow 2)).continuousOn.div
          (hrc_cont.comp (continuous_fst.comp continuous_snd)).continuousOn fun w _ ↦ hrc_pos w)
    have hFθ_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦
        angularForce (Eθ w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2)
        (Icc 0 T ×ˢ univ) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦
          angularForce (Eθ w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2) =
          fun w ↦ Eθ w.1 (rc w.2.1) - relVelR w.2.2 * Bbar w.1 (rc w.2.1) -
            MeasureTheory.lorentzFactor w.2.2 * relVelR w.2.2 * relVelTheta w.2.2 / rc w.2.1 :=
        funext fun w ↦ angularForce_apply _ _ _ _
      rw [heq]
      exact (hEθ_c.sub (hvr_c.continuousOn.mul hB_c)).sub
        (((hγ_c.mul hvr_c).mul hvθ_c).continuousOn.div
          (hrc_cont.comp (continuous_fst.comp continuous_snd)).continuousOn fun w _ ↦ hrc_pos w)
    have hvec_c : ContinuousOn (fun w : ℝ × (ℝ × Vec2) ↦
        vec2 (radialForce (Er w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2)
          (angularForce (Eθ w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2))
        (Icc 0 T ×ˢ univ) := by
      have heq : (fun w : ℝ × (ℝ × Vec2) ↦
          vec2 (radialForce (Er w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2)
            (angularForce (Eθ w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2)) =
          fun w ↦ radialForce (Er w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2 •
              vec2 1 0 +
            angularForce (Eθ w.1 (rc w.2.1)) (Bbar w.1 (rc w.2.1)) (rc w.2.1) w.2.2 •
              vec2 0 1 :=
        funext fun w ↦ by
          ext i; fin_cases i <;> simp
      rw [heq]
      exact (hFr_c.smul continuousOn_const).add (hFθ_c.smul continuousOn_const)
    exact hvr_c.continuousOn.prodMk hvec_c
  refine ⟨?_, ?_⟩
  · have hχ_snd : Continuous (fun w : ℝ × (ℝ × Vec2) ↦ χ w.2) :=
      hχ_c1.continuous.comp continuous_snd
    have heq : uncurry (clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar) =
        fun w : ℝ × (ℝ × Vec2) ↦ χ w.2 • V w.1 w.2 := rfl
    rw [heq]
    exact hχ_snd.continuousOn.smul hV_cont
  · obtain ⟨MEr, LEr, hMEr_nn, hLEr_nn, hEr_b, hEr_l⟩ := lipschitz_on_Icc_prod_snd hT hr hEr
    obtain ⟨MEθ, LEθ, hMEθ_nn, hLEθ_nn, hEθ_b, hEθ_l⟩ := lipschitz_on_Icc_prod_snd hT hr hEθ
    obtain ⟨MB, LB, hMB_nn, hLB_nn, hB_b, hB_l⟩ := lipschitz_on_Icc_prod_snd hT hr hBbar
    let Bp : ℝ := p_max + 1
    have hBp_pos : 0 < Bp := by dsimp [Bp]; linarith
    let MV : ℝ := 1 + (MEr + MB + Real.sqrt (1 + Bp ^ 2) / r₁) +
      (MEθ + MB + Real.sqrt (1 + Bp ^ 2) / r₁)
    have hMV_nn : 0 ≤ MV := by dsimp [MV]; positivity
    have hV_bnd : ∀ s ∈ Icc 0 T, ∀ z ∈ Sbox, ‖V s z‖ ≤ MV := fun s hs z hz ↦ by
      have hzp : ‖z.2‖ ≤ Bp := by
        simpa [Sbox, Bp, dist_zero_right] using hz.2
      have hγ_le : MeasureTheory.lorentzFactor z.2 ≤ Real.sqrt (1 + Bp ^ 2) := by
        rw [MeasureTheory.lorentzFactor_def]
        apply Real.sqrt_le_sqrt
        nlinarith [norm_nonneg z.2]
      have hFr_b : |radialForce (Er s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2| ≤
          MEr + MB + Real.sqrt (1 + Bp ^ 2) / r₁ := by
        rw [radialForce_apply]
        have h1 := hEr_b s hs (rc z.1) (hrc_mem z.1)
        have h2 : |relVelTheta z.2 * Bbar s (rc z.1)| ≤ 1 * MB := by
          rw [abs_mul]
          exact mul_le_mul (abs_relVelTheta_le_one z.2) (hB_b s hs (rc z.1) (hrc_mem z.1))
            (abs_nonneg _) zero_le_one
        have h3 : |MeasureTheory.lorentzFactor z.2 * relVelTheta z.2 ^ 2 / rc z.1| ≤
            Real.sqrt (1 + Bp ^ 2) / r₁ := by
          have hrc_p : 0 < rc z.1 := hr₁.trans_le (hrc_mem z.1).1
          rw [abs_div, abs_of_pos hrc_p, abs_mul,
            abs_of_pos (MeasureTheory.lorentzFactor_pos z.2), abs_pow]
          have hnum : MeasureTheory.lorentzFactor z.2 * |relVelTheta z.2| ^ 2 ≤
              Real.sqrt (1 + Bp ^ 2) := by
            have hsq1 : |relVelTheta z.2| ^ 2 ≤ 1 := by
              nlinarith [abs_relVelTheta_le_one z.2, abs_nonneg (relVelTheta z.2)]
            nlinarith [MeasureTheory.lorentzFactor_pos z.2]
          exact div_le_div₀ (Real.sqrt_nonneg _) hnum hr₁ (hrc_mem z.1).1
        linarith [abs_add_le (Er s (rc z.1) + relVelTheta z.2 * Bbar s (rc z.1))
          (MeasureTheory.lorentzFactor z.2 * relVelTheta z.2 ^ 2 / rc z.1),
          abs_add_le (Er s (rc z.1)) (relVelTheta z.2 * Bbar s (rc z.1))]
      have hFθ_b : |angularForce (Eθ s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2| ≤
          MEθ + MB + Real.sqrt (1 + Bp ^ 2) / r₁ := by
        rw [angularForce_apply]
        have h1 := hEθ_b s hs (rc z.1) (hrc_mem z.1)
        have h2 : |relVelR z.2 * Bbar s (rc z.1)| ≤ 1 * MB := by
          rw [abs_mul]
          exact mul_le_mul (abs_relVelR_le_one z.2) (hB_b s hs (rc z.1) (hrc_mem z.1))
            (abs_nonneg _) zero_le_one
        have h3 : |MeasureTheory.lorentzFactor z.2 * relVelR z.2 * relVelTheta z.2 / rc z.1| ≤
            Real.sqrt (1 + Bp ^ 2) / r₁ := by
          have hrc_p : 0 < rc z.1 := hr₁.trans_le (hrc_mem z.1).1
          rw [abs_div, abs_of_pos hrc_p, abs_mul, abs_mul,
            abs_of_pos (MeasureTheory.lorentzFactor_pos z.2)]
          have hprod1 : |relVelR z.2| * |relVelTheta z.2| ≤ 1 :=
            (mul_le_mul (abs_relVelR_le_one z.2) (abs_relVelTheta_le_one z.2)
              (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hnum : MeasureTheory.lorentzFactor z.2 * |relVelR z.2| * |relVelTheta z.2| ≤
              Real.sqrt (1 + Bp ^ 2) := by
            have : MeasureTheory.lorentzFactor z.2 * (|relVelR z.2| * |relVelTheta z.2|) ≤
                Real.sqrt (1 + Bp ^ 2) * 1 :=
              mul_le_mul hγ_le hprod1 (by positivity) (Real.sqrt_nonneg _)
            linarith
          exact div_le_div₀ (Real.sqrt_nonneg _) hnum hr₁ (hrc_mem z.1).1
        calc |Eθ s (rc z.1) - relVelR z.2 * Bbar s (rc z.1) -
                MeasureTheory.lorentzFactor z.2 * relVelR z.2 * relVelTheta z.2 / rc z.1|
            ≤ |Eθ s (rc z.1) - relVelR z.2 * Bbar s (rc z.1)| +
                |MeasureTheory.lorentzFactor z.2 * relVelR z.2 * relVelTheta z.2 / rc z.1| :=
              abs_sub _ _
          _ ≤ (|Eθ s (rc z.1)| + |relVelR z.2 * Bbar s (rc z.1)|) +
                |MeasureTheory.lorentzFactor z.2 * relVelR z.2 * relVelTheta z.2 / rc z.1| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ MEθ + MB + Real.sqrt (1 + Bp ^ 2) / r₁ := by linarith
      dsimp only [V]
      rw [Prod.norm_def]
      have hv1 : |relVelR z.2| ≤ MV := by
        have := abs_relVelR_le_one z.2
        have hsr : 0 ≤ Real.sqrt (1 + Bp ^ 2) / r₁ := by positivity
        dsimp only [MV]; linarith
      have hv2 : ‖vec2 (radialForce (Er s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2)
          (angularForce (Eθ s (rc z.1)) (Bbar s (rc z.1)) (rc z.1) z.2)‖ ≤ MV :=
        (norm_vec2_le_abs_sum _ _).trans (by dsimp only [MV]; linarith)
      exact max_le hv1 hv2
    have hV_lip : ∃ LV ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Sbox, ∀ z₂ ∈ Sbox,
        ‖V s z₁ - V s z₂‖ ≤ LV * ‖z₁ - z₂‖ := by
      have hvr_lip : ∀ p q : Vec2, |relVelR p - relVelR q| ≤ 2 * ‖p - q‖ := lipschitz_relVelR
      have hvθ_lip : ∀ p q : Vec2, |relVelTheta p - relVelTheta q| ≤ 2 * ‖p - q‖ :=
        lipschitz_relVelTheta
      let Ccurv : ℝ := 5 * Bp / r₁ + Bp ^ 2 / r₁ ^ 2
      let LV : ℝ := 2 + (LEr + LB + 2 * MB + Ccurv) + (LEθ + LB + 2 * MB + Ccurv)
      refine ⟨LV, by dsimp [LV, Ccurv]; positivity, fun s hs z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hz₁p : ‖z₁.2‖ ≤ Bp := by simpa [Sbox, Bp, dist_zero_right] using hz₁.2
      have hz₂p : ‖z₂.2‖ ≤ Bp := by simpa [Sbox, Bp, dist_zero_right] using hz₂.2
      have hrc₁ := hrc_mem z₁.1
      have hrc₂ := hrc_mem z₂.1
      have hd1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := abs_fst_le_norm_prod (z₁ - z₂)
      have hd2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := norm_snd_le_norm_prod (z₁ - z₂)
      have hcurv_r : |(z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
          (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
          Ccurv * ‖z₁ - z₂‖ :=
        lipschitz_curv_r hr₁ hBp_pos hrc_lip hrc_mem hz₁p hz₂p
      have hcurv_θ : |(z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
          (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| ≤
          Ccurv * ‖z₁ - z₂‖ :=
        lipschitz_curv_θ hr₁ hBp_pos hrc_lip hrc_mem hz₁p hz₂p
      have hmag_r : |relVelTheta z₁.2 * Bbar s (rc z₁.1) - relVelTheta z₂.2 * Bbar s (rc z₂.1)| ≤
          (2 * MB + LB) * ‖z₁ - z₂‖ := by
        have hid : relVelTheta z₁.2 * Bbar s (rc z₁.1) - relVelTheta z₂.2 * Bbar s (rc z₂.1) =
            (relVelTheta z₁.2 - relVelTheta z₂.2) * Bbar s (rc z₁.1) +
              relVelTheta z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1)) := by ring
        rw [hid]
        have h1 : |(relVelTheta z₁.2 - relVelTheta z₂.2) * Bbar s (rc z₁.1)| ≤
            (2 * MB) * ‖z₁ - z₂‖ := by
          rw [abs_mul]
          calc |relVelTheta z₁.2 - relVelTheta z₂.2| * |Bbar s (rc z₁.1)|
              ≤ (2 * ‖z₁ - z₂‖) * MB :=
                mul_le_mul ((hvθ_lip z₁.2 z₂.2).trans (by linarith)) (hB_b s hs (rc z₁.1) hrc₁)
                  (abs_nonneg _) (by positivity)
            _ = (2 * MB) * ‖z₁ - z₂‖ := by ring
        have h2 : |relVelTheta z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1))| ≤
            LB * ‖z₁ - z₂‖ := by
          rw [abs_mul]
          calc |relVelTheta z₂.2| * |Bbar s (rc z₁.1) - Bbar s (rc z₂.1)|
              ≤ 1 * (LB * ‖z₁ - z₂‖) :=
                mul_le_mul (abs_relVelTheta_le_one z₂.2)
                  ((hB_l s hs (rc z₁.1) hrc₁ (rc z₂.1) hrc₂).trans
                    (mul_le_mul_of_nonneg_left ((hrc_lip z₁.1 z₂.1).trans hd1) hLB_nn))
                  (abs_nonneg _) zero_le_one
            _ = LB * ‖z₁ - z₂‖ := one_mul _
        linarith [abs_add_le ((relVelTheta z₁.2 - relVelTheta z₂.2) * Bbar s (rc z₁.1))
          (relVelTheta z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1)))]
      have hmag_θ : |relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1)| ≤
          (2 * MB + LB) * ‖z₁ - z₂‖ := by
        have hid : relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1) =
            (relVelR z₁.2 - relVelR z₂.2) * Bbar s (rc z₁.1) +
              relVelR z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1)) := by ring
        rw [hid]
        have h1 : |(relVelR z₁.2 - relVelR z₂.2) * Bbar s (rc z₁.1)| ≤
            (2 * MB) * ‖z₁ - z₂‖ := by
          rw [abs_mul]
          calc |relVelR z₁.2 - relVelR z₂.2| * |Bbar s (rc z₁.1)|
              ≤ (2 * ‖z₁ - z₂‖) * MB :=
                mul_le_mul ((hvr_lip z₁.2 z₂.2).trans (by linarith)) (hB_b s hs (rc z₁.1) hrc₁)
                  (abs_nonneg _) (by positivity)
            _ = (2 * MB) * ‖z₁ - z₂‖ := by ring
        have h2 : |relVelR z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1))| ≤
            LB * ‖z₁ - z₂‖ := by
          rw [abs_mul]
          calc |relVelR z₂.2| * |Bbar s (rc z₁.1) - Bbar s (rc z₂.1)|
              ≤ 1 * (LB * ‖z₁ - z₂‖) :=
                mul_le_mul (abs_relVelR_le_one z₂.2)
                  ((hB_l s hs (rc z₁.1) hrc₁ (rc z₂.1) hrc₂).trans
                    (mul_le_mul_of_nonneg_left ((hrc_lip z₁.1 z₂.1).trans hd1) hLB_nn))
                  (abs_nonneg _) zero_le_one
            _ = LB * ‖z₁ - z₂‖ := one_mul _
        linarith [abs_add_le ((relVelR z₁.2 - relVelR z₂.2) * Bbar s (rc z₁.1))
          (relVelR z₂.2 * (Bbar s (rc z₁.1) - Bbar s (rc z₂.1)))]
      have hFr_d : |radialForce (Er s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2 -
          radialForce (Er s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2| ≤
          (LEr + LB + 2 * MB + Ccurv) * ‖z₁ - z₂‖ := by
        rw [radialForce_eq_div_lorentzFactor, radialForce_eq_div_lorentzFactor]
        have hEr_d : |Er s (rc z₁.1) - Er s (rc z₂.1)| ≤ LEr * ‖z₁ - z₂‖ :=
          (hEr_l s hs (rc z₁.1) hrc₁ (rc z₂.1) hrc₂).trans
            (mul_le_mul_of_nonneg_left ((hrc_lip z₁.1 z₂.1).trans hd1) hLEr_nn)
        have hsplit : (Er s (rc z₁.1) + relVelTheta z₁.2 * Bbar s (rc z₁.1) +
            (z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)) -
            (Er s (rc z₂.1) + relVelTheta z₂.2 * Bbar s (rc z₂.1) +
            (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) =
            (Er s (rc z₁.1) - Er s (rc z₂.1)) +
              (relVelTheta z₁.2 * Bbar s (rc z₁.1) - relVelTheta z₂.2 * Bbar s (rc z₂.1)) +
              ((z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
                (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) := by ring
        rw [hsplit]
        linarith [abs_add_le
          ((Er s (rc z₁.1) - Er s (rc z₂.1)) +
            (relVelTheta z₁.2 * Bbar s (rc z₁.1) - relVelTheta z₂.2 * Bbar s (rc z₂.1)))
          ((z₁.2 1) ^ 2 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
            (z₂.2 1) ^ 2 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)),
          abs_add_le (Er s (rc z₁.1) - Er s (rc z₂.1))
            (relVelTheta z₁.2 * Bbar s (rc z₁.1) - relVelTheta z₂.2 * Bbar s (rc z₂.1))]
      have hFθ_d : |angularForce (Eθ s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2 -
          angularForce (Eθ s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2| ≤
          (LEθ + LB + 2 * MB + Ccurv) * ‖z₁ - z₂‖ := by
        rw [angularForce_eq_div_lorentzFactor, angularForce_eq_div_lorentzFactor]
        have hEθ_d : |Eθ s (rc z₁.1) - Eθ s (rc z₂.1)| ≤ LEθ * ‖z₁ - z₂‖ :=
          (hEθ_l s hs (rc z₁.1) hrc₁ (rc z₂.1) hrc₂).trans
            (mul_le_mul_of_nonneg_left ((hrc_lip z₁.1 z₂.1).trans hd1) hLEθ_nn)
        have hsplit : (Eθ s (rc z₁.1) - relVelR z₁.2 * Bbar s (rc z₁.1) -
            z₁.2 0 * z₁.2 1 / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2)) -
            (Eθ s (rc z₂.1) - relVelR z₂.2 * Bbar s (rc z₂.1) -
            z₂.2 0 * z₂.2 1 / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) =
            (Eθ s (rc z₁.1) - Eθ s (rc z₂.1)) -
              (relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1)) -
              ((z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
                (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)) := by ring
        rw [hsplit]
        have htri1 : |(Eθ s (rc z₁.1) - Eθ s (rc z₂.1)) -
            (relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1)) -
            ((z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
              (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2))| ≤
            |(Eθ s (rc z₁.1) - Eθ s (rc z₂.1)) -
              (relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1))| +
            |(z₁.2 0 * z₁.2 1) / (rc z₁.1 * MeasureTheory.lorentzFactor z₁.2) -
              (z₂.2 0 * z₂.2 1) / (rc z₂.1 * MeasureTheory.lorentzFactor z₂.2)| :=
          abs_sub _ _
        have htri2 : |(Eθ s (rc z₁.1) - Eθ s (rc z₂.1)) -
            (relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1))| ≤
            |Eθ s (rc z₁.1) - Eθ s (rc z₂.1)| +
            |relVelR z₁.2 * Bbar s (rc z₁.1) - relVelR z₂.2 * Bbar s (rc z₂.1)| :=
          abs_sub _ _
        linarith
      dsimp only [V]
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      have hvec_sub : vec2 (radialForce (Er s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2)
          (angularForce (Eθ s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2) -
          vec2 (radialForce (Er s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2)
            (angularForce (Eθ s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2) =
          vec2 (radialForce (Er s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2 -
              radialForce (Er s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2)
            (angularForce (Eθ s (rc z₁.1)) (Bbar s (rc z₁.1)) (rc z₁.1) z₁.2 -
              angularForce (Eθ s (rc z₂.1)) (Bbar s (rc z₂.1)) (rc z₂.1) z₂.2) := by
        ext i; fin_cases i <;> simp
      rw [hvec_sub]
      have hCcurv_nn : 0 ≤ Ccurv := by dsimp only [Ccurv]; positivity
      have h2_le_LV : (2 : ℝ) ≤ LV := by
        dsimp only [LV]
        linarith [hLEr_nn, hLEθ_nn, hLB_nn, hMB_nn, hCcurv_nn]
      refine max_le ?_ ?_
      · exact ((hvr_lip z₁.2 z₂.2).trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right h2_le_LV (norm_nonneg _))
      · refine (norm_vec2_le_abs_sum _ _).trans ?_
        have hsum_le : (LEr + LB + 2 * MB + Ccurv) * ‖z₁ - z₂‖ +
            (LEθ + LB + 2 * MB + Ccurv) * ‖z₁ - z₂‖ ≤ LV * ‖z₁ - z₂‖ := by
          dsimp only [LV]; nlinarith [norm_nonneg (z₁ - z₂)]
        linarith
    obtain ⟨LV, hLV_nn, hV_lip_box⟩ := hV_lip
    refine ⟨Lχ * MV + LV, by positivity, fun s hs z₁ z₂ ↦ ?_⟩
    have heq1 : clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z₁ = χ z₁ • V s z₁ := rfl
    have heq2 : clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar s z₂ = χ z₂ • V s z₂ := rfl
    rw [heq1, heq2]
    by_cases h1 : z₁ ∈ Sbox <;> by_cases h2 : z₂ ∈ Sbox
    · have hid : χ z₁ • V s z₁ - χ z₂ • V s z₂ =
          (χ z₁ - χ z₂) • V s z₁ + χ z₂ • (V s z₁ - V s z₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hid]
      calc ‖(χ z₁ - χ z₂) • V s z₁ + χ z₂ • (V s z₁ - V s z₂)‖
          ≤ ‖(χ z₁ - χ z₂) • V s z₁‖ + ‖χ z₂ • (V s z₁ - V s z₂)‖ := norm_add_le _ _
        _ = |χ z₁ - χ z₂| * ‖V s z₁‖ + |χ z₂| * ‖V s z₁ - V s z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (Lχ * ‖z₁ - z₂‖) * MV + 1 * (LV * ‖z₁ - z₂‖) :=
          add_le_add (mul_le_mul (hχ_lip z₁ z₂) (hV_bnd s hs z₁ h1) (norm_nonneg _) (by positivity))
            (mul_le_mul (hχ_bnd z₂) (hV_lip_box s hs z₁ h1 z₂ h2) (norm_nonneg _) zero_le_one)
        _ = (Lχ * MV + LV) * ‖z₁ - z₂‖ := by ring
    · rw [hχ_supp z₂ h2, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      have hz2_zero : |χ z₁| = |χ z₁ - χ z₂| := by rw [hχ_supp z₂ h2, sub_zero]
      rw [hz2_zero]
      calc |χ z₁ - χ z₂| * ‖V s z₁‖ ≤ (Lχ * ‖z₁ - z₂‖) * MV :=
            mul_le_mul (hχ_lip z₁ z₂) (hV_bnd s hs z₁ h1) (norm_nonneg _) (by positivity)
        _ = (Lχ * MV) * ‖z₁ - z₂‖ := by ring
        _ ≤ (Lχ * MV + LV) * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLV_nn) (norm_nonneg _)
    · rw [hχ_supp z₁ h1, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      have hz1_zero : |χ z₂| = |χ z₁ - χ z₂| := by rw [hχ_supp z₁ h1, zero_sub, abs_neg]
      rw [hz1_zero]
      calc |χ z₁ - χ z₂| * ‖V s z₂‖ ≤ (Lχ * ‖z₁ - z₂‖) * MV :=
            mul_le_mul (hχ_lip z₁ z₂) (hV_bnd s hs z₂ h2) (norm_nonneg _) (by positivity)
        _ = (Lχ * MV) * ‖z₁ - z₂‖ := by ring
        _ ≤ (Lχ * MV + LV) * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLV_nn) (norm_nonneg _)
    · rw [hχ_supp z₁ h1, hχ_supp z₂ h2]
      simp only [zero_smul, sub_self, norm_zero]
      positivity

/-- **Corollary 3.4 (`\label{uniquetraj}`)**: Under the $L^\infty$ electromagnetic field bound
`\eqref{boundsEB}` and a truncated external magnetic potential (`IsExternalPotential`), for every
initial phase-space point $(r_0, p_0) \in [r_1 + \delta_0, r_2 - \delta_0] \times
\overline{B}(0, M_0)$, there exists a unique global classical characteristic trajectory $(R, P)$
on $[0, T]$ starting at $(r_0, p_0)$, remaining strictly inside
$(r_1 + \delta, r_2 - \delta) \times \mathbb{R}^2$ at distance strictly greater than $\delta$ from
$\partial\Omega$. -/
theorem exists_unique_confined_characteristic {r₁ r₂ T δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {ψbase : ℝ → ℝ} {ψext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    {r₀ : ℝ} {p₀ : Vec2} (hr₀ : r₀ ∈ Icc (r₁ + δ₀) (r₂ - δ₀)) (hp₀ : ‖p₀‖ ≤ M₀) :
    ∃ R : ℝ → ℝ, ∃ P : ℝ → Vec2,
      IsCharacteristicOn r₁ r₂ 0 T Er Eθ (fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r)
        R P ∧
      R 0 = r₀ ∧
      P 0 = p₀ ∧
      (∀ s ∈ Icc 0 T,
        R s ∈ Ioo (r₁ + δ) (r₂ - δ) ∧
        ∀ θ : ℝ, δ < Metric.infDist ((R s) • radialUnit θ) (frontier (annulus r₁ r₂))) ∧
      ∀ R' : ℝ → ℝ, ∀ P' : ℝ → Vec2,
        IsCharacteristicOn r₁ r₂ 0 T Er Eθ (fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r)
          R' P' →
        R' 0 = r₀ → P' 0 = p₀ →
        ∀ s ∈ Icc 0 T, R' s = R s ∧ P' s = P s := by
  have hr : r₁ < r₂ := by linarith
  have hδ_lt : δ < (r₂ - r₁) / 2 := by linarith
  have hψbase : IsBasePotential r₁ r₂ δ ψbase := hψext.1
  have hψext_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂) :=
    hψext.2.1
  have hdt_eq : ∀ {t τ r : ℝ}, 0 < t → t ≤ T → τ ∈ Icc 0 t → r ∈ Icc r₁ r₂ →
      ∀ {g : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      derivWithin (fun u ↦ g u r) (Icc 0 t) τ = derivWithin (fun u ↦ g u r) (Icc 0 T) τ :=
    fun {t τ r} ht_pos ht hτ hr_mem {g} hg ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht⟩
      have hslice : ContDiffOn ℝ 1 (fun u ↦ g u r) (Icc 0 T) :=
        hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hr_mem⟩
      have hdT : HasDerivWithinAt (fun u ↦ g u r) (derivWithin (fun u ↦ g u r) (Icc 0 T) τ)
          (Icc 0 T) τ :=
        (hslice.differentiableOn one_ne_zero τ hτT).hasDerivWithinAt
      exact (hdT.mono (Icc_subset_Icc_right ht)).derivWithin (uniqueDiffOn_Icc ht_pos τ hτ)
  have hmax_sub : ∀ {t : ℝ}, 0 < t → t ≤ T → IsMaxwellSolutionOn r₁ r₂ t f Er Eθ B :=
    fun {t} ht_pos ht ↦ by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
      have hprod : Icc 0 t ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ :=
        Set.prod_mono hsub Subset.rfl
      refine ⟨hmax.1.mono hprod, hmax.2.1.mono hprod, hmax.2.2.1.mono hprod,
        fun τ hτ r hr_mem ↦ hmax.2.2.2.1 τ (hsub hτ) r hr_mem,
        fun τ hτ r hr_mem ↦ ?_,
        fun τ hτ r hr_mem ↦ ?_,
        fun τ hτ r hr_mem ↦ ?_⟩
      · rw [hdt_eq ht_pos ht hτ hr_mem hmax.1]
        exact hmax.2.2.2.2.1 τ (hsub hτ) r hr_mem
      · rw [hdt_eq ht_pos ht hτ hr_mem hmax.2.1]
        exact hmax.2.2.2.2.2.1 τ (hsub hτ) r hr_mem
      · rw [hdt_eq ht_pos ht hτ hr_mem hmax.2.2.1]
        exact hmax.2.2.2.2.2.2 τ (hsub hτ) r hr_mem
  let C : ℝ := fieldGrowthRate r₁ r₂ Eb T
  let Ctilde : ℝ := totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T
  have hC : 0 < C := fieldGrowthRate_pos hr₁ hr Eb hT.le
  have hCt : 0 ≤ Ctilde := by
    have h0 := (hEB T (right_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr hT.le) r₁
      (left_mem_Icc.mpr hr.le)).2
    have h1 := (abs_nonneg _).trans h0
    simpa [Ctilde] using h1
  let Bbar : ℝ → ℝ → ℝ := fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r
  have hBbar_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) := by
    have hψ_T : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      hψext_c2.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩
    have hH_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      contDiffOn_snd.mul hψ_T
    have hUS : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc r₁ r₂) :=
      (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hr)
    have hd_c1 : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) := by
      have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2)
          (Icc 0 T ×ˢ Icc r₁ r₂)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        hH_c2.fderivWithin hUS le_rfl
      have heq : EqOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
          (fun q : ℝ × ℝ ↦ fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2)
            (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ by
          have hin : HasDerivWithinAt (fun s : ℝ ↦ (q.1, s)) (0, 1) (Icc r₁ r₂) q.2 :=
            (hasDerivWithinAt_const q.2 (Icc r₁ r₂) q.1).prodMk
              (hasDerivWithinAt_id q.2 (Icc r₁ r₂))
          have hmaps : MapsTo (fun s : ℝ ↦ (q.1, s)) (Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
            fun s hs ↦ ⟨hq.1, hs⟩
          have hcomp : HasDerivWithinAt
              ((fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2) ∘ fun s : ℝ ↦ (q.1, s))
              (fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2)
                (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1)) (Icc r₁ r₂) q.2 :=
            ((hH_c2.differentiableOn (by simp) q hq).hasFDerivWithinAt).comp_hasDerivWithinAt
              q.2 hin hmaps
          exact hcomp.derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
        hf1).congr heq
    have hBext_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂) := by
      have heq : (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2) =
          fun q : ℝ × ℝ ↦ (1 / q.2) * derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2 :=
        funext fun q ↦ externalMagField_apply r₁ r₂ ψext q.1 q.2
      rw [heq]
      exact (contDiffOn_const.div contDiffOn_snd
        fun q (hq : q ∈ Icc 0 T ×ˢ Icc r₁ r₂) ↦ (hr₁.trans_le hq.2.1).ne').mul hd_c1
    exact hmax.2.2.1.add hBext_c1
  let r_min : ℝ := r₁ + δ / 2
  let r_max : ℝ := r₂ - δ / 2
  let p_bound : ℝ := M₀ + 4 * Ctilde * Real.exp (C * T) / C
  let p_max : ℝ := p_bound + 1
  have hr₁_le_min : r₁ ≤ r_min := by dsimp only [r_min]; linarith
  have hmax_le_r₂ : r_max ≤ r₂ := by dsimp only [r_max]; linarith
  have hp_max_nn : 0 ≤ p_max := by dsimp only [p_max, p_bound]; positivity
  let Fclamp := clampedCharField r₁ r₂ r_min r_max p_max Er Eθ Bbar
  obtain ⟨hF_cont, K_lip, _, hF_lip⟩ :=
    continuousOn_and_lipschitz_clampedCharField hr₁ hr hT hp_max_nn
      hmax.1 hmax.2.1 hBbar_c1
  let γ : ℝ → ℝ × Vec2 := ODE.nonautFlow Fclamp 0 T 0 (r₀, p₀)
  let R : ℝ → ℝ := fun s ↦ (γ s).1
  let P : ℝ → Vec2 := fun s ↦ (γ s).2
  have hγ_init : γ 0 = (r₀, p₀) := ODE.nonautFlow_init Fclamp (left_mem_Icc.mpr hT.le) (r₀, p₀)
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    ODE.continuousOn_nonautFlow (left_mem_Icc.mpr hT.le) hF_cont hF_lip (r₀, p₀)
  have hγ_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (Fclamp s (γ s)) (Icc 0 T) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_nonautFlow (left_mem_Icc.mpr hT.le) hF_cont hF_lip (r₀, p₀) hs
  have hchar_on_sub : ∀ {t : ℝ}, t ∈ Icc 0 T →
      (∀ τ ∈ Icc 0 t, R τ ∈ Icc r_min r_max ∧ ‖P τ‖ ≤ p_max) →
      IsCharacteristicOn r₁ r₂ 0 t Er Eθ Bbar R P := fun {t} ht hbox τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hR_Icc : R τ ∈ Icc r₁ r₂ :=
      ⟨hr₁_le_min.trans (hbox τ hτ).1.1, (hbox τ hτ).1.2.trans hmax_le_r₂⟩
    have hFeq := clampedCharField_eq_of_mem
      hr₁_le_min hmax_le_r₂ hp_max_nn Er Eθ Bbar τ (hbox τ hτ).1 (hbox τ hτ).2
    have hdγ := (hγ_deriv τ hτT).mono (Icc_subset_Icc_right ht.2)
    dsimp only [Fclamp] at hdγ
    rw [hFeq] at hdγ
    refine ⟨hR_Icc, ?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hdγ
    · exact (ContinuousLinearMap.snd ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hdγ
  let G : Set ℝ := {t ∈ Icc 0 T | ∀ τ ∈ Icc 0 t,
    R τ ∈ Icc (r₁ + δ) (r₂ - δ) ∧ ‖P τ‖ ≤ p_bound}
  have h0_mem : 0 ∈ G := by
    refine ⟨left_mem_Icc.mpr hT.le, fun τ hτ ↦ ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    have hR0 : R 0 = r₀ := congrArg Prod.fst hγ_init
    have hP0 : P 0 = p₀ := congrArg Prod.snd hγ_init
    rw [hR0, hP0]
    refine ⟨⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩, ?_⟩
    have h0_le : M₀ ≤ p_bound := by
      dsimp only [p_bound]
      exact le_add_of_nonneg_right (by positivity)
    exact hp₀.trans h0_le
  have hG_bdd : BddAbove G := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup G
  have htStar_Icc : tStar ∈ Icc 0 T :=
    ⟨le_csSup hG_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
  have hIco_tStar : ∀ τ ∈ Ico 0 tStar, R τ ∈ Icc (r₁ + δ) (r₂ - δ) ∧ ‖P τ‖ ≤ p_bound :=
    fun τ hτ ↦ by
      obtain ⟨t, htG, hlt⟩ := (lt_csSup_iff hG_bdd ⟨0, h0_mem⟩).mp hτ.2
      exact htG.2 τ ⟨hτ.1, hlt.le⟩
  have htStar_in_G : tStar ∈ G := by
    rcases eq_or_lt_of_le htStar_Icc.1 with h0eq | htStar_pos
    · exact h0eq ▸ h0_mem
    · have hIcc_lt : Icc 0 T ∈ 𝓝[<] tStar :=
        Filter.mem_of_superset (Icc_mem_nhdsLT htStar_pos)
          fun _ hu ↦ ⟨hu.1, hu.2.trans htStar_Icc.2⟩
      have hR_lim : Tendsto R (𝓝[<] tStar) (𝓝 (R tStar)) :=
        (continuous_fst.comp_continuousOn hγ_cont tStar htStar_Icc).mono_of_mem_nhdsWithin hIcc_lt
      have hP_lim : Tendsto (fun u ↦ ‖P u‖) (𝓝[<] tStar) (𝓝 ‖P tStar‖) :=
        ((continuous_norm.comp continuous_snd).comp_continuousOn hγ_cont tStar
          htStar_Icc).mono_of_mem_nhdsWithin hIcc_lt
      have hR_tStar : R tStar ∈ Icc (r₁ + δ) (r₂ - δ) :=
        isClosed_Icc.mem_of_tendsto hR_lim
          (Filter.Eventually.mono (Ico_mem_nhdsLT htStar_pos) fun u hu ↦ (hIco_tStar u hu).1)
      have hP_tStar : ‖P tStar‖ ≤ p_bound :=
        isClosed_Iic.mem_of_tendsto hP_lim
          (Filter.Eventually.mono (Ico_mem_nhdsLT htStar_pos) fun u hu ↦ (hIco_tStar u hu).2)
      refine ⟨htStar_Icc, fun τ hτ ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact ⟨hR_tStar, hP_tStar⟩
      · exact hIco_tStar τ ⟨hτ.1, hlt⟩
  have htStar_eq_T : tStar = T := by
    by_contra hne
    have hlt_T : tStar < T := lt_of_le_of_ne htStar_Icc.2 hne
    have hbox_tStar : ∀ τ ∈ Icc 0 tStar, R τ ∈ Icc r_min r_max ∧ ‖P τ‖ ≤ p_max := fun τ hτ ↦
      ⟨⟨by dsimp only [r_min]; linarith [(htStar_in_G.2 τ hτ).1.1],
        by dsimp only [r_max]; linarith [(htStar_in_G.2 τ hτ).1.2]⟩,
       (htStar_in_G.2 τ hτ).2.trans (by dsimp only [p_max]; linarith)⟩
    have hchar_tStar := hchar_on_sub htStar_Icc hbox_tStar
    have hR0 : R 0 = r₀ := congrArg Prod.fst hγ_init
    have hP0 : P 0 = p₀ := congrArg Prod.snd hγ_init
    have hP_tight : ‖P tStar‖ ≤ M₀ + 4 * Ctilde * Real.exp (C * tStar) / C := by
      have hb := characteristic_momentum_bound_four htStar_Icc.1 hC hCt hchar_tStar
        (fun τ hτ ↦ (hEB T (right_mem_Icc.mpr hT.le) τ ⟨hτ.1, hτ.2.trans htStar_Icc.2⟩
          (R τ) (hchar_tStar τ hτ).1).1)
        tStar (right_mem_Icc.mpr htStar_Icc.1)
      rw [hP0] at hb
      exact hb.trans (add_le_add_left hp₀ _)
    have hP_strict : ‖P tStar‖ ≤ p_bound := by
      have hexp_le : Real.exp (C * tStar) ≤ Real.exp (C * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htStar_Icc.2 hC.le)
      have hdiv_le : 4 * Ctilde * Real.exp (C * tStar) / C ≤
          4 * Ctilde * Real.exp (C * T) / C :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hC.le
      dsimp only [p_bound]; linarith
    have hR_open : R tStar ∈ Ioo (r₁ + δ) (r₂ - δ) := by
      rcases eq_or_lt_of_le htStar_Icc.1 with h0eq | htStar_pos
      · have hR_at0 : R tStar = r₀ := by rw [← h0eq]; exact hR0
        rw [hR_at0]
        exact ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
      · exact (magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt htStar_Icc.1
          hM₀ (hmax_sub htStar_pos htStar_Icc.2)
          (fun s hs τ hτ r hr_mem ↦ hEB s ⟨hs.1, hs.2.trans htStar_Icc.2⟩ τ hτ r hr_mem)
          hψext hchar_tStar (hR0 ▸ hr₀) (hP0 ▸ hp₀) tStar (right_mem_Icc.mpr htStar_Icc.1) 0).1
    have hcont_tStar : ContinuousWithinAt
        (fun u ↦ (R u, ‖P u‖)) (Icc tStar T) tStar :=
      ((continuous_fst.comp_continuousOn hγ_cont).prodMk
        ((continuous_norm.comp continuous_snd).comp_continuousOn hγ_cont)
        tStar htStar_Icc).mono (fun _ hu ↦ ⟨htStar_Icc.1.trans hu.1, hu.2⟩)
    have hopen : {q : ℝ × ℝ | q.1 ∈ Ioo (r₁ + δ) (r₂ - δ) ∧ q.2 < p_max} ∈
        𝓝 (R tStar, ‖P tStar‖) :=
      ((isOpen_Ioo.preimage continuous_fst).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds
        ⟨hR_open, lt_of_le_of_lt hP_strict (lt_add_one p_bound)⟩
    have hev := hcont_tStar.eventually hopen
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    let tNext : ℝ := min T (tStar + ε / 2)
    have htNext_gt : tStar < tNext := lt_min hlt_T (by linarith)
    have htNext_pos : 0 < tNext := lt_of_le_of_lt htStar_Icc.1 htNext_gt
    have htNext_le_T : tNext ≤ T := min_le_left _ _
    have htNext_in_G : tNext ∈ G := by
      have hbox_tNext : ∀ u ∈ Icc 0 tNext, R u ∈ Icc r_min r_max ∧ ‖P u‖ ≤ p_max := fun u hu ↦ by
        rcases le_or_gt u tStar with hle | hgt
        · exact hbox_tStar u ⟨hu.1, hle⟩
        · have hd : dist u tStar < ε := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
            have : tNext ≤ tStar + ε / 2 := min_le_right _ _
            linarith [hu.2]
          have hq := hε hd ⟨hgt.le, hu.2.trans htNext_le_T⟩
          exact ⟨⟨by dsimp only [r_min]; linarith [hq.1.1],
            by dsimp only [r_max]; linarith [hq.1.2]⟩, hq.2.le⟩
      have hchar_tNext := hchar_on_sub ⟨htStar_Icc.1.trans htNext_gt.le, htNext_le_T⟩ hbox_tNext
      refine ⟨⟨htStar_Icc.1.trans htNext_gt.le, htNext_le_T⟩, fun u hu ↦ ?_⟩
      have hconf_u := magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt
        htNext_pos.le hM₀ (hmax_sub htNext_pos htNext_le_T)
        (fun s hs τ hτ r hr_mem ↦ hEB s ⟨hs.1, hs.2.trans htNext_le_T⟩ τ hτ r hr_mem)
        hψext hchar_tNext (hR0 ▸ hr₀) (hP0 ▸ hp₀) u hu 0
      have hPu := characteristic_momentum_bound_four htNext_pos.le hC hCt hchar_tNext
        (fun τ hτ ↦ (hEB T (right_mem_Icc.mpr hT.le) τ ⟨hτ.1, hτ.2.trans htNext_le_T⟩
          (R τ) (hchar_tNext τ hτ).1).1)
        u hu
      rw [hP0] at hPu
      have hdiv_le : 4 * Ctilde * Real.exp (C * tNext) / C ≤
          4 * Ctilde * Real.exp (C * T) / C :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htNext_le_T hC.le)) (by positivity))
          hC.le
      exact ⟨⟨hconf_u.1.1.le, hconf_u.1.2.le⟩,
        hPu.trans (by dsimp only [p_max, p_bound]; linarith)⟩
    exact not_lt_of_ge (le_csSup hG_bdd htNext_in_G) htNext_gt
  have hT_in_G : T ∈ G := htStar_eq_T ▸ htStar_in_G
  have hbox_T : ∀ τ ∈ Icc 0 T, R τ ∈ Icc r_min r_max ∧ ‖P τ‖ ≤ p_max := fun τ hτ ↦
    ⟨⟨by dsimp only [r_min]; linarith [(hT_in_G.2 τ hτ).1.1],
      by dsimp only [r_max]; linarith [(hT_in_G.2 τ hτ).1.2]⟩,
     (hT_in_G.2 τ hτ).2.trans (by dsimp only [p_max]; linarith)⟩
  have hchar_T := hchar_on_sub (right_mem_Icc.mpr hT.le) hbox_T
  have hR0 : R 0 = r₀ := congrArg Prod.fst hγ_init
  have hP0 : P 0 = p₀ := congrArg Prod.snd hγ_init
  refine ⟨R, P, hchar_T, hR0, hP0, fun s hs ↦ ?_, fun R' P' hchar' hR'0 hP'0 s hs ↦ ?_⟩
  · refine ⟨?_, fun θ ↦ ?_⟩
    · exact (magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt hT.le hM₀ hmax
        hEB hψext hchar_T (hR0 ▸ hr₀) (hP0 ▸ hp₀) s hs 0).1
    · have hc := magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt hT.le hM₀ hmax
        hEB hψext hchar_T (hR0 ▸ hr₀) (hP0 ▸ hp₀) s hs θ
      exact lt_of_lt_of_le hc.2.2.2.1 hc.2.2.2.2
  · have hbox' : ∀ τ ∈ Icc 0 T, (R' τ, P' τ).1 ∈ Icc r_min r_max ∧ ‖(R' τ, P' τ).2‖ ≤ p_max :=
      fun τ hτ ↦ by
        have hconf' := magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt hT.le hM₀ hmax
          hEB hψext hchar' (hR'0 ▸ hr₀) (hP'0 ▸ hp₀) τ hτ 0
        have hP' := characteristic_momentum_bound_four hT.le hC hCt hchar'
          (fun u hu ↦ (hEB T (right_mem_Icc.mpr hT.le) u hu
            (R' u) (hchar' u hu).1).1) τ hτ
        rw [hP'0] at hP'
        exact ⟨⟨by dsimp only [r_min]; linarith [hconf'.1.1],
          by dsimp only [r_max]; linarith [hconf'.1.2]⟩,
          hP'.trans (by dsimp only [p_max, p_bound]; linarith)⟩
    have heq_flow : EqOn (fun τ ↦ (R' τ, P' τ)) γ (Icc 0 T) :=
      ODE.eq_nonautFlow_of_hasDerivWithinAt (left_mem_Icc.mpr hT.le) hF_cont hF_lip
        (hchar'.continuousOn_R.prodMk hchar'.continuousOn_P)
        (Prod.ext hR'0 hP'0)
        (fun τ hτ ↦ by
          rw [clampedCharField_eq_of_mem hr₁_le_min hmax_le_r₂ hp_max_nn Er Eθ Bbar τ
            (hbox' τ hτ).1 (hbox' τ hτ).2]
          exact (hchar' τ hτ).2.1.prodMk (hchar' τ hτ).2.2)
    have hpt := heq_flow hs
    exact ⟨congrArg Prod.fst hpt, congrArg Prod.snd hpt⟩

end Papers.arxiv_2111_04583
