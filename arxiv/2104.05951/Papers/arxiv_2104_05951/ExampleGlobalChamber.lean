module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.ExampleExplicitFlow
public import Papers.arxiv_2104_05951.ExamplePreservedMeasure

/-!
# Global-in-Time Smooth Measure-Preserving Flow on an Open Invariant Chamber

Formalization under standard Lean axioms of the open invariant chamber `exampleGlobalChamber`,
global-in-time nonvanishing of the closed-form solution denominator `explicitSolDenom`, global
invariance and exact time-reversal group inversion of `exampleFlow`, `ContDiffOn ℝ 2` smoothness
and ODE satisfaction along `exampleFlow`, setwise and global `MeasurePreserving` theorems for
`examplePreservedMeasure`, and an explicit positive-finite-measure open-ball non-vacuity witness
from Section 4 (Eqs. 20–23) of `main.tex` (`arXiv:2104.05951v1`).

## Main declarations

- **Open invariant chamber and nonvanishing**: `exampleGlobalChamber`, `exampleGlobalChamber_def`,
  `mem_exampleGlobalChamber_iff`, `darboux_ne_zero_of_mem_exampleGlobalChamber`,
  `isOpen_exampleGlobalChamber`, `witness_mem_exampleGlobalChamber`,
  `nonempty_exampleGlobalChamber`, `explicitSolDenom_neg_of_mem_exampleGlobalChamber`.
- **Global flow invariance, time-reversal, smoothness, and ODE**: `ivpParams_exampleFlow`,
  `exampleFlow_mem_exampleGlobalChamber`, `exampleFlow_neg_exampleFlow`, `contDiffOn_exampleFlow`,
  `hasDerivAt_exampleFlow`.
- **Measure preservation and open-ball non-vacuity**: `invDensityMeasure_image_exampleFlow_eq`,
  `measurePreserving_restrict_exampleFlow`, `exists_open_ball_exampleFlow_measurePreserving`.

## Source correspondence

- `main.tex` (`arXiv:2104.05951v1`), Section 4, Eqs. (20)–(23)
  (lines 199–209): global-in-time smooth flow and preservation of `|P₁ P₂ P₃ P₄|⁻¹ dx dy dz` on
  the chamber `k₂ < 0`, `k₃ > 0`, `P₄ ≠ 0`.

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Open Invariant Chamber and Global Nonvanishing of `explicitSolDenom` -/

section GlobalChamberFlow

/-- Open invariant chamber `{ u | k₂(u) < 0 ∧ 0 < k₃(u) ∧ P₄(u) ≠ 0 }` on which all three terms
of `explicitSolDenom` are strictly negative for every `t : ℝ`, making `exampleFlow` a global-in-time
smooth measure-preserving flow. -/
def exampleGlobalChamber : Set (Fin 3 → ℝ) :=
  { u | ivpParamK2 u < 0 ∧ 0 < ivpParamK3 u ∧ darbouxP4 u ≠ 0 }

lemma exampleGlobalChamber_def :
    exampleGlobalChamber = { u | ivpParamK2 u < 0 ∧ 0 < ivpParamK3 u ∧ darbouxP4 u ≠ 0 } := by
  rfl

@[simp, grind =] lemma mem_exampleGlobalChamber_iff {u : Fin 3 → ℝ} :
    u ∈ exampleGlobalChamber ↔ ivpParamK2 u < 0 ∧ 0 < ivpParamK3 u ∧ darbouxP4 u ≠ 0 := by
  exact Iff.rfl

/-- Every point `u ∈ exampleGlobalChamber` has nonvanishing `P₁(u), P₂(u), P₃(u), P₄(u)`. -/
theorem darboux_ne_zero_of_mem_exampleGlobalChamber {u : Fin 3 → ℝ}
    (hu : u ∈ exampleGlobalChamber) :
    darbouxP1 u ≠ 0 ∧ darbouxP2 u ≠ 0 ∧ darbouxP3 u ≠ 0 ∧ darbouxP4 u ≠ 0 := by
  obtain ⟨hk2, hk3, hP4⟩ := mem_exampleGlobalChamber_iff.mp hu
  have hk2_ne : ivpParamK2 u ≠ 0 := hk2.ne
  have hk3_ne : ivpParamK3 u ≠ 0 := hk3.ne'
  refine ⟨fun hP1 ↦ hk3_ne (by rw [ivpParamK3_apply, hP1, zero_div]),
    fun hP2 ↦ hk2_ne (by rw [ivpParamK2_apply, hP2, div_zero]),
    fun hP3 ↦ hk3_ne (by rw [ivpParamK3_apply, hP3, div_zero]), hP4⟩

/-- Openness of `exampleGlobalChamber`. -/
theorem isOpen_exampleGlobalChamber : IsOpen exampleGlobalChamber := by
  have h1 : IsOpen { u : Fin 3 → ℝ | ivpParamK2 u < 0 } := by
    rw [isOpen_iff_eventually]
    intro u (hu : ivpParamK2 u < 0)
    have hP2 : darbouxP2 u ≠ 0 := fun h0 ↦ hu.ne (by rw [ivpParamK2_apply, h0, div_zero])
    have hcont : ContinuousAt ivpParamK2 u := by
      change ContinuousAt (fun v ↦ ivpParamK2 v) u
      simp only [ivpParamK2_apply]
      exact continuous_darbouxP1.continuousAt.div continuous_darbouxP2.continuousAt hP2
    exact hcont.eventually (isOpen_Iio.mem_nhds hu)
  have h2 : IsOpen { u : Fin 3 → ℝ | 0 < ivpParamK3 u } := by
    rw [isOpen_iff_eventually]
    intro u (hu : 0 < ivpParamK3 u)
    have hP3 : darbouxP3 u ≠ 0 := fun h0 ↦ hu.ne' (by rw [ivpParamK3_apply, h0, div_zero])
    have hcont : ContinuousAt ivpParamK3 u := by
      change ContinuousAt (fun v ↦ ivpParamK3 v) u
      simp only [ivpParamK3_apply]
      exact continuous_darbouxP1.continuousAt.div continuous_darbouxP3.continuousAt hP3
    exact hcont.eventually (isOpen_Ioi.mem_nhds hu)
  have h3 : IsOpen { u : Fin 3 → ℝ | darbouxP4 u ≠ 0 } :=
    isOpen_ne_fun continuous_darbouxP4 continuous_const
  convert (h1.inter h2).inter h3 using 1
  ext u
  simp only [mem_exampleGlobalChamber_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- Non-vacuity witness: `![0, -1, 1]` lies in `exampleGlobalChamber`. -/
theorem witness_mem_exampleGlobalChamber :
    (![0, -1, 1] : Fin 3 → ℝ) ∈ exampleGlobalChamber := by
  rw [mem_exampleGlobalChamber_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [ivpParamK2_apply, ivpParamK3_apply, darbouxP1_apply, darbouxP2_apply,
      darbouxP3_apply, darbouxP4_apply]

/-- Nonemptiness of `exampleGlobalChamber`. -/
theorem nonempty_exampleGlobalChamber : exampleGlobalChamber.Nonempty :=
  ⟨![0, -1, 1], witness_mem_exampleGlobalChamber⟩

/-- For every `u ∈ exampleGlobalChamber` and every time `t : ℝ`, `explicitSolDenom` is strictly
negative and hence nonvanishing. -/
theorem explicitSolDenom_neg_of_mem_exampleGlobalChamber {u : Fin 3 → ℝ}
    (hu : u ∈ exampleGlobalChamber) (t : ℝ) :
    explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t < 0 ∧
      explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0 := by
  obtain ⟨hk2, hk3, _⟩ := mem_exampleGlobalChamber_iff.mp hu
  have ht1 : 2 * Real.exp (3 * t) * ivpParamK2 u * ivpParamK3 u < 0 := by
    have hprod : 0 < 2 * Real.exp (3 * t) * (-ivpParamK2 u) * ivpParamK3 u :=
      mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (neg_pos.mpr hk2)) hk3
    linarith
  have ht2 : 3 * Real.exp (2 * t) * ivpParamK2 u < 0 := by
    have hprod : 0 < 3 * Real.exp (2 * t) * (-ivpParamK2 u) :=
      mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (neg_pos.mpr hk2)
    linarith
  have hlt : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t < 0 := by
    simp only [explicitSolDenom_apply]; linarith
  exact ⟨hlt, hlt.ne⟩

/-! ### 2. Global Flow Invariance, Time-Reversal, Smoothness, and ODE Satisfaction -/

/-- Transformation of the three Darboux ratio parameters `(k₂, k₃, k₄)` along `exampleFlow t u`. -/
theorem ivpParams_exampleFlow {u : Fin 3 → ℝ} (hu : u ∈ exampleGlobalChamber) (t : ℝ) :
    ivpParamK2 (exampleFlow t u) = ivpParamK2 u * Real.exp (3 * t) ∧
      ivpParamK3 (exampleFlow t u) = ivpParamK3 u * Real.exp t ∧
      ivpParamK4 (exampleFlow t u) = ivpParamK4 u * Real.exp (2 * t) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
  have hk2 : ivpParamK2 u ≠ 0 := by rw [ivpParamK2_apply]; exact div_ne_zero hP1 hP2
  have hk3 : ivpParamK3 u ≠ 0 := by rw [ivpParamK3_apply]; exact div_ne_zero hP1 hP3
  have hk4 : ivpParamK4 u ≠ 0 := by rw [ivpParamK4_apply]; exact div_ne_zero hP1 hP4
  have hD : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0 :=
    (explicitSolDenom_neg_of_mem_exampleGlobalChamber hu t).2
  rw [exampleFlow_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [ivpParamK2_apply]
    exact darbouxP1_div_darbouxP2_explicitSol _ hk3 hD
  · rw [ivpParamK3_apply]
    exact darbouxP1_div_darbouxP3_explicitSol _ hk2 hD
  · rw [ivpParamK4_apply]
    exact darbouxP1_div_darbouxP4_explicitSol hk2 hk3 hk4 hD

/-- Global forward and backward invariance of `exampleGlobalChamber` under `exampleFlow t`. -/
theorem exampleFlow_mem_exampleGlobalChamber {u : Fin 3 → ℝ}
    (hu : u ∈ exampleGlobalChamber) (t : ℝ) :
    exampleFlow t u ∈ exampleGlobalChamber := by
  obtain ⟨hk2, hk3, _⟩ := mem_exampleGlobalChamber_iff.mp hu
  obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
  have hk2_ne : ivpParamK2 u ≠ 0 := by rw [ivpParamK2_apply]; exact div_ne_zero hP1 hP2
  have hk3_ne : ivpParamK3 u ≠ 0 := by rw [ivpParamK3_apply]; exact div_ne_zero hP1 hP3
  have hk4_ne : ivpParamK4 u ≠ 0 := by rw [ivpParamK4_apply]; exact div_ne_zero hP1 hP4
  have hD : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0 :=
    (explicitSolDenom_neg_of_mem_exampleGlobalChamber hu t).2
  obtain ⟨hk2t, hk3t, _⟩ := ivpParams_exampleFlow hu t
  rw [mem_exampleGlobalChamber_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk2t]; exact mul_neg_of_neg_of_pos hk2 (Real.exp_pos _)
  · rw [hk3t]; exact mul_pos hk3 (Real.exp_pos _)
  · rw [exampleFlow_apply]
    exact (darboux_ne_zero_explicitSol hk2_ne hk3_ne hk4_ne hD).2.2.2

/-- Exact time-reversal group inverse `exampleFlow (-t) (exampleFlow t u) = u` on
`exampleGlobalChamber`. -/
theorem exampleFlow_neg_exampleFlow {u : Fin 3 → ℝ}
    (hu : u ∈ exampleGlobalChamber) (t : ℝ) :
    exampleFlow (-t) (exampleFlow t u) = u := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
  obtain ⟨hk2t, hk3t, hk4t⟩ := ivpParams_exampleFlow hu t
  have hk4 : ivpParamK4 u ≠ 0 := by rw [ivpParamK4_apply]; exact div_ne_zero hP1 hP4
  have hD0 : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 ≠ 0 :=
    (explicitSolDenom_ivp_zero hP1 hP2 hP3).2
  have hDt_neg :
      explicitSolDenom (ivpParamK2 (exampleFlow t u)) (ivpParamK3 (exampleFlow t u)) (-t) ≠ 0 :=
    (explicitSolDenom_neg_of_mem_exampleGlobalChamber
      (exampleFlow_mem_exampleGlobalChamber hu t) (-t)).2
  set E : ℝ := Real.exp t
  have hE : E ≠ 0 := Real.exp_ne_zero t
  have he2 : Real.exp (2 * t) = E ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add]; ring
  have he3 : Real.exp (3 * t) = E ^ 3 := by
    rw [show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; ring
  have hen1 : Real.exp (-t) = E⁻¹ := Real.exp_neg t
  have hen2 : Real.exp (2 * -t) = (E⁻¹) ^ 2 := by
    rw [show 2 * -t = -t + -t by ring, Real.exp_add, hen1]; ring
  have hen3 : Real.exp (3 * -t) = (E⁻¹) ^ 3 := by
    rw [show 3 * -t = -t + -t + -t by ring, Real.exp_add, Real.exp_add, hen1]; ring
  have hflow_eq : exampleFlow (-t) (exampleFlow t u) = exampleFlow 0 u := by
    conv_lhs => rw [exampleFlow_apply, hk2t, hk3t, hk4t]
    conv_rhs => rw [exampleFlow_apply]
    ext i
    fin_cases i
    · change explicitSol (ivpParamK2 u * Real.exp (3 * t)) (ivpParamK3 u * Real.exp t)
          (ivpParamK4 u * Real.exp (2 * t)) (-t) 0 =
        explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) 0 0
      rw [explicitSol_zero, explicitSol_zero]
      have hk4e : ivpParamK4 u * Real.exp (2 * t) ≠ 0 := mul_ne_zero hk4 (Real.exp_ne_zero _)
      simp only [explicitSolDenom_apply, mul_zero, Real.exp_zero] at hDt_neg hD0 ⊢
      rw [hk2t, hk3t] at hDt_neg
      rw [he2, he3, hen1, hen2, hen3, show Real.exp t = E from rfl]
      field_simp [hk4e, hDt_neg, hk4, hD0, hE]
    · change explicitSol (ivpParamK2 u * Real.exp (3 * t)) (ivpParamK3 u * Real.exp t)
          (ivpParamK4 u * Real.exp (2 * t)) (-t) 1 =
        explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) 0 1
      rw [explicitSol_one, explicitSol_one]
      simp only [explicitSolDenom_apply, mul_zero, Real.exp_zero] at hDt_neg hD0 ⊢
      rw [hk2t, hk3t] at hDt_neg
      rw [he3, hen2, hen3, show Real.exp t = E from rfl]
      field_simp [hDt_neg, hD0, hE]
    · change explicitSol (ivpParamK2 u * Real.exp (3 * t)) (ivpParamK3 u * Real.exp t)
          (ivpParamK4 u * Real.exp (2 * t)) (-t) 2 =
        explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) 0 2
      rw [explicitSol_two, explicitSol_two]
      simp only [explicitSolDenom_apply, mul_zero, Real.exp_zero] at hDt_neg hD0 ⊢
      rw [hk2t, hk3t] at hDt_neg
      rw [he3, hen2, hen3, show Real.exp t = E from rfl]
      field_simp [hDt_neg, hD0, hE]
  rw [hflow_eq, exampleFlow_zero hP1 hP2 hP3 hP4]

/-- Smoothness (`ContDiffOn ℝ 2`) of `(t, u) ↦ exampleFlow t u` on
`Set.univ ×ˢ exampleGlobalChamber`. -/
theorem contDiffOn_exampleFlow :
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ exampleFlow q.1 q.2)
      (Set.univ ×ˢ exampleGlobalChamber) := by
  have hP1 : ContDiff ℝ 2 darbouxP1 := by
    rw [darbouxP1_def]; fun_prop
  have hP2 : ContDiff ℝ 2 darbouxP2 := by
    rw [darbouxP2_def]; fun_prop
  have hP3 : ContDiff ℝ 2 darbouxP3 := by
    rw [darbouxP3_def]; fun_prop
  have hP4 : ContDiff ℝ 2 darbouxP4 := by
    rw [darbouxP4_def]; fun_prop
  intro q hq
  obtain ⟨_, hu⟩ := hq
  obtain ⟨hP1₀, hP2₀, hP3₀, hP4₀⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
  have hk2_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ ivpParamK2 p.2) q := by
    simp only [ivpParamK2_apply]
    exact (hP1.contDiffAt.comp q contDiffAt_snd).div (hP2.contDiffAt.comp q contDiffAt_snd) hP2₀
  have hk3_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ ivpParamK3 p.2) q := by
    simp only [ivpParamK3_apply]
    exact (hP1.contDiffAt.comp q contDiffAt_snd).div (hP3.contDiffAt.comp q contDiffAt_snd) hP3₀
  have hk4_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ ivpParamK4 p.2) q := by
    simp only [ivpParamK4_apply]
    exact (hP1.contDiffAt.comp q contDiffAt_snd).div (hP4.contDiffAt.comp q contDiffAt_snd) hP4₀
  have he1_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ Real.exp p.1) q :=
    Real.contDiff_exp.contDiffAt.comp q contDiffAt_fst
  have he2_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ Real.exp (2 * p.1)) q :=
    Real.contDiff_exp.contDiffAt.comp q (contDiffAt_const.mul contDiffAt_fst)
  have he3_at : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦ Real.exp (3 * p.1)) q :=
    Real.contDiff_exp.contDiffAt.comp q (contDiffAt_const.mul contDiffAt_fst)
  have hD_at : ContDiffAt ℝ 2
      (fun p : ℝ × (Fin 3 → ℝ) ↦ explicitSolDenom (ivpParamK2 p.2) (ivpParamK3 p.2) p.1) q := by
    simp only [explicitSolDenom_apply]
    exact (((contDiffAt_const.mul he3_at).mul hk2_at).mul hk3_at).add
      ((contDiffAt_const.mul he2_at).mul hk2_at) |>.sub hk3_at
  have hD_ne : explicitSolDenom (ivpParamK2 q.2) (ivpParamK3 q.2) q.1 ≠ 0 :=
    (explicitSolDenom_neg_of_mem_exampleGlobalChamber hu q.1).2
  have hk4_ne : ivpParamK4 q.2 ≠ 0 := by
    rw [ivpParamK4_apply]
    exact div_ne_zero hP1₀ hP4₀
  have hcomp : ∀ i : Fin 3, ContDiffAt ℝ 2
      (fun p : ℝ × (Fin 3 → ℝ) ↦ exampleFlow p.1 p.2 i) q := by
    intro i; fin_cases i <;> dsimp only
    · have hnum : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) ↦
          6 * Real.exp (2 * p.1) * ivpParamK4 p.2 * ivpParamK2 p.2 +
            2 * (-3 * Real.exp p.1 * ivpParamK2 p.2 +
              (1 + ivpParamK2 p.2 * Real.exp (3 * p.1)) * ivpParamK4 p.2) * ivpParamK3 p.2) q :=
        (((contDiffAt_const.mul he2_at).mul hk4_at).mul hk2_at).add
          ((contDiffAt_const.mul
            (((contDiffAt_const.mul he1_at).mul hk2_at).add
              ((contDiffAt_const.add (hk2_at.mul he3_at)).mul hk4_at))).mul hk3_at)
      convert hnum.div (hk4_at.mul hD_at) (mul_ne_zero hk4_ne hD_ne) using 1
      ext p
      rw [exampleFlow_apply]
      change explicitSol (ivpParamK2 p.2) (ivpParamK3 p.2) (ivpParamK4 p.2) p.1 0 = _
      rw [explicitSol_zero]
      rfl
    · have hnum : ContDiffAt ℝ 2
          (fun p : ℝ × (Fin 3 → ℝ) ↦ -6 * Real.exp (2 * p.1) * ivpParamK2 p.2) q :=
        (contDiffAt_const.mul he2_at).mul hk2_at
      convert hnum.div hD_at hD_ne using 1
      ext p
      rw [exampleFlow_apply]
      change explicitSol (ivpParamK2 p.2) (ivpParamK3 p.2) (ivpParamK4 p.2) p.1 1 = _
      rw [explicitSol_one]
      rfl
    · have hnum : ContDiffAt ℝ 2
          (fun p : ℝ × (Fin 3 → ℝ) ↦ -3 * ivpParamK3 p.2 + 3 * Real.exp (2 * p.1) * ivpParamK2 p.2)
          q :=
        (contDiffAt_const.mul hk3_at).add ((contDiffAt_const.mul he2_at).mul hk2_at)
      convert hnum.div hD_at hD_ne using 1
      ext p
      rw [exampleFlow_apply]
      change explicitSol (ivpParamK2 p.2) (ivpParamK3 p.2) (ivpParamK4 p.2) p.1 2 = _
      rw [explicitSol_two]
      rfl
  exact (contDiffAt_pi.mpr hcomp).contDiffWithinAt

/-- ODE satisfaction `HasDerivAt (fun s ↦ exampleFlow s u) (exampleOde (exampleFlow t u)) t`
for every `u ∈ exampleGlobalChamber` and every `t : ℝ`. -/
theorem hasDerivAt_exampleFlow {u : Fin 3 → ℝ} (hu : u ∈ exampleGlobalChamber) (t : ℝ) :
    HasDerivAt (fun s ↦ exampleFlow s u) (exampleOde (exampleFlow t u)) t := by
  obtain ⟨hP1, _, _, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
  have hk4 : ivpParamK4 u ≠ 0 := by rw [ivpParamK4_apply]; exact div_ne_zero hP1 hP4
  simp only [exampleFlow_apply]
  exact hasDerivAt_explicitSol hk4
    (explicitSolDenom_neg_of_mem_exampleGlobalChamber hu t).2

/-! ### 3. Measure Preservation on `exampleGlobalChamber` and Open-Ball Witness -/

/-- Setwise preservation of `examplePreservedMeasure` along `exampleFlow t` on every measurable
subset `s ⊆ exampleGlobalChamber`. -/
theorem invDensityMeasure_image_exampleFlow_eq (t : ℝ) {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s) (hs_sub : s ⊆ exampleGlobalChamber) :
    MeasurableSet (exampleFlow t '' s) ∧
      examplePreservedMeasure (exampleFlow t '' s) = examplePreservedMeasure s := by
  have hf_smooth : ContDiffOn ℝ 1 exampleOde Set.univ := by
    rw [exampleOde_eq_polyVectorField]
    exact ((contDiff_polyVectorField examplePolyField).of_le le_top).contDiffOn
  have hinj : Set.InjOn (exampleFlow t) s := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h := congrArg (exampleFlow (-t)) heq
    rwa [exampleFlow_neg_exampleFlow (hs_sub hu₁) t,
      exampleFlow_neg_exampleFlow (hs_sub hu₂) t] at h
  rw [examplePreservedMeasure_def]
  exact invDensityMeasure_image_flow_eq isOpen_exampleGlobalChamber
    (hf_smooth.mono (Set.subset_univ _))
    (isContinuousDarbouxOn_exampleDensityPoly.mono (Set.subset_univ _))
    isOpen_univ Set.ordConnected_univ (Set.mem_univ 0) contDiffOn_exampleFlow
    (fun u hu ↦ by
      obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
      exact exampleFlow_zero hP1 hP2 hP3 hP4)
    (fun s _ _ hu ↦ exampleFlow_mem_exampleGlobalChamber hu s)
    (fun _ hu s _ ↦ (hasDerivAt_exampleFlow hu s).hasDerivWithinAt)
    (Set.mem_univ t) hs
    (fun u hu ↦ ⟨hs_sub hu, by
      obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber (hs_sub hu)
      simp only [exampleDensityPoly_apply]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 hP2) hP3) hP4⟩)
    hinj

/-- **Global measure-preservation of the closed-form flow on `exampleGlobalChamber`.** For every
`t : ℝ`, restricting `exampleFlow t` to the nonempty open invariant chamber `exampleGlobalChamber`
is `MeasurePreserving` for `examplePreservedMeasure.comap Subtype.val`, and pushing forward
`examplePreservedMeasure.restrict exampleGlobalChamber` along `exampleFlow t` preserves it. -/
theorem measurePreserving_restrict_exampleFlow (t : ℝ) :
    MeasurePreserving
        (Set.MapsTo.restrict (exampleFlow t) exampleGlobalChamber exampleGlobalChamber
          (fun _ hu ↦ exampleFlow_mem_exampleGlobalChamber hu t))
        (examplePreservedMeasure.comap Subtype.val)
        (examplePreservedMeasure.comap Subtype.val) ∧
      Measure.map (exampleFlow t) (examplePreservedMeasure.restrict exampleGlobalChamber) =
        examplePreservedMeasure.restrict exampleGlobalChamber := by
  have hf_smooth : ContDiffOn ℝ 1 exampleOde Set.univ := by
    rw [exampleOde_eq_polyVectorField]
    exact ((contDiff_polyVectorField examplePolyField).of_le le_top).contDiffOn
  rw [examplePreservedMeasure_def]
  exact measurePreserving_restrict_flow_invDensityMeasure isOpen_exampleGlobalChamber
    (hf_smooth.mono (Set.subset_univ _))
    (isContinuousDarbouxOn_exampleDensityPoly.mono (Set.subset_univ _))
    (fun u hu ↦ by
      obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
      simp only [exampleDensityPoly_apply]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 hP2) hP3) hP4)
    contDiffOn_exampleFlow
    (fun u hu ↦ by
      obtain ⟨hP1, hP2, hP3, hP4⟩ := darboux_ne_zero_of_mem_exampleGlobalChamber hu
      exact exampleFlow_zero hP1 hP2 hP3 hP4)
    (fun s _ hu ↦ exampleFlow_mem_exampleGlobalChamber hu s)
    (fun s _ hu ↦ exampleFlow_neg_exampleFlow hu s)
    (fun _ hu s ↦ hasDerivAt_exampleFlow hu s)
    t

/-- Non-vacuity of continuous measure preservation on `exampleGlobalChamber`: around
`![0, -1, 1] ∈ exampleGlobalChamber`, there exists a nonempty open ball
`s = Metric.ball ![0, -1, 1] r ⊆ exampleGlobalChamber` with `0 < examplePreservedMeasure s < ⊤`
whose image under `exampleFlow t` is measurable and has the same measure for every `t : ℝ`. -/
theorem exists_open_ball_exampleFlow_measurePreserving :
    let u₀ : Fin 3 → ℝ := ![0, -1, 1]
    ∃ r > (0 : ℝ),
      let s := Metric.ball u₀ r
      IsOpen s ∧ s.Nonempty ∧ s ⊆ exampleGlobalChamber ∧
        0 < examplePreservedMeasure s ∧ examplePreservedMeasure s < ⊤ ∧
        ∀ t : ℝ, MeasurableSet (exampleFlow t '' s) ∧
          examplePreservedMeasure (exampleFlow t '' s) = examplePreservedMeasure s := by
  intro u₀
  have hdens_val : |exampleDensityPoly u₀| = 1 := by
    norm_num [u₀, exampleDensityPoly_apply, darbouxP1_apply, darbouxP2_apply, darbouxP3_apply,
      darbouxP4_apply]
  have hmem_loc : ∀ᶠ u in 𝓝 u₀, u ∈ exampleGlobalChamber :=
    isOpen_exampleGlobalChamber.mem_nhds witness_mem_exampleGlobalChamber
  have hmem_half : ∀ᶠ u in 𝓝 u₀, (1 / 2 : ℝ) < |exampleDensityPoly u| :=
    continuous_exampleDensityPoly.abs.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by change (1 / 2 : ℝ) < |exampleDensityPoly u₀|; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hmem_loc.and hmem_half)
  let s : Set (Fin 3 → ℝ) := Metric.ball u₀ r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_ne : s.Nonempty := Metric.nonempty_ball.mpr hr
  have hs_sub : s ⊆ exampleGlobalChamber := fun u hu ↦ (hball u hu).1
  have hg_meas : Measurable (fun u : Fin 3 → ℝ ↦ ENNReal.ofReal (|exampleDensityPoly u|)⁻¹) :=
    ENNReal.measurable_ofReal.comp continuous_exampleDensityPoly.abs.measurable.inv
  have hs_pos : 0 < examplePreservedMeasure s := by
    rw [examplePreservedMeasure_apply hs_open.measurableSet, setLIntegral_pos_iff hg_meas]
    have hinter :
        (Function.support fun u ↦ ENNReal.ofReal (|exampleDensityPoly u|)⁻¹) ∩ s = s :=
      Set.inter_eq_self_of_subset_right fun u hu ↦
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith [(hball u hu).2]))).ne'
    rw [hinter]
    exact hs_open.measure_pos volume hs_ne
  have hs_lt_top : examplePreservedMeasure s < ⊤ := by
    rw [examplePreservedMeasure_apply hs_open.measurableSet]
    have hle : ∫⁻ u in s, ENNReal.ofReal (|exampleDensityPoly u|)⁻¹ ≤
        ∫⁻ _ in s, ENNReal.ofReal 2 := by
      refine setLIntegral_mono measurable_const fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      have hhalf : (1 / 2 : ℝ) < |exampleDensityPoly u| := (hball u hu).2
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  exact ⟨r, hr, hs_open, hs_ne, hs_sub, hs_pos, hs_lt_top, fun t ↦
    invDensityMeasure_image_exampleFlow_eq t hs_open.measurableSet hs_sub⟩

end GlobalChamberFlow

end

end Papers.arxiv_2104_05951
