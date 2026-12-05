module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.BoundarySpaces
public import Papers.arxiv_2103_08260.Representatives

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weighted Friedrichs Inequalities on `V¹_{a,0}(Ω)`

This module formalizes the intermediate zero-trace spaces `V¹_{a,0}(Ω)` (`H¹_{a,0}(Ω) ⊆ V¹_{a,0}(Ω)
⊆ W¹_{a,0}(Ω)`), the two weighted Friedrichs inequalities (`Prop 1.0b` and `Prop 1.0c`), and their
combined sharp form (`Th 2.0.1`) from Section 2 of Kogut, Kupenko, and Leugering
(`arXiv:2103.08260`). The Hilbert-space inner product structure on `V¹_{a,0}(Ω)` (`Cor 1.0.0`) is
constructed in `Papers.«arxiv-2103.08260».EnergySpace`.

## Main declarations

* `Papers.«arxiv-2103.08260».V1a0Space`: closed intermediate subspace
  `H¹_{a,0}(Ω) ≤ V¹_{a,0}(Ω) ≤ W¹_{a,0}(Ω)`, with canonical instances `ofH1a0`, `ofW1a0`, and
  `spanAdd` (`main.tex:293, 702`).
* `Papers.«arxiv-2103.08260».DegenerateWeight.friedrichsD1`, `friedrichsD2`, `friedrichsD`,
  `friedrichsCSq`, `friedrichsC`: explicit constants `D_{1,a}`, `D_{2,a}`, `D_a`, `C_a²`, `C_a`
  (`(2.4ab)`–`(2.4b)`, `(1.0.1dd)`).
* `Papers.«arxiv-2103.08260».norm_value_le_friedrichsD_mul_norm_deriv`: first weighted Friedrichs
  inequality (`Prop 1.0b`, `(2.2.a)`, under `μ_{1,a} < 2` and `μ_{2,a} < 2`).
* `Papers.«arxiv-2103.08260».norm_value_le_friedrichsC_mul_norm_deriv` and
  `norm_value_sq_le_endpoint_friedrichs`: Hardy-type weighted Friedrichs inequality
  (`Prop 1.0c`, `(2.6a)` and `(2.6aa)`).
* `Papers.«arxiv-2103.08260».norm_value_le_min_friedrichs`: combined Friedrichs inequality
  (`Th 2.0.1`, `(1.0.1ddd)`).

## Source correspondence

* `main.tex`:
  * Intermediate space `V¹_{a,0}(Ω)` (lines 293–298, 702).
  * Lemma `\label{Prop 1.0b}` (`(2.2.a)`, `(2.4ab)`–`(2.4b)`, lines 301–364).
  * Lemma `\label{Prop 1.0c}` (`(2.6a)`, `(1.0.1dd)`, `(2.6aa)`, lines 368–441).
  * Theorem `\label{Th 2.0.1}` (`(1.0.1ddd)`, lines 445–454).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### Intermediate zero-trace spaces `H¹_{a,0}(Ω) ⊆ V¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)` -/

/-- Closed intermediate space `V¹_{a,0}(Ω)` satisfying
`H¹_{a,0}(Ω) ≤ V¹_{a,0}(Ω) ≤ W¹_{a,0}(Ω)` (`main.tex:293, 702`). -/
structure V1a0Space (D : SpatialDomain) (W : DegenerateWeight D) where
  /-- Closed submodule of `WeightedH1Jet D W` representing `V¹_{a,0}(Ω)`. -/
  submodule : ClosedSubmodule ℝ (WeightedH1Jet D W)
  /-- Lower sandwich bound `H¹_{a,0}(Ω) ⊆ V¹_{a,0}(Ω)`. -/
  h1a0_le : h1a0Submodule D W ≤ submodule
  /-- Upper sandwich bound `V¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)`. -/
  le_w1a0 : submodule ≤ w1a0Submodule D W

namespace V1a0Space

variable (D : SpatialDomain) (W : DegenerateWeight D)

/-- Minimal intermediate space `V¹_{a,0}(Ω) = H¹_{a,0}(Ω)`. -/
def ofH1a0 : V1a0Space D W where
  submodule := h1a0Submodule D W
  h1a0_le := le_rfl
  le_w1a0 := h1a0Submodule_le_w1a0Submodule

/-- Maximal intermediate space `V¹_{a,0}(Ω) = W¹_{a,0}(Ω)`. -/
def ofW1a0 : V1a0Space D W where
  submodule := w1a0Submodule D W
  h1a0_le := h1a0Submodule_le_w1a0Submodule
  le_w1a0 := le_rfl

/-- Explicit intermediate space constructed as the `‖·‖_a`-closure of `H¹_{a,0}(Ω) + ℝ ∙ y*` for
any element `y* ∈ W¹_{a,0}(Ω)` (`main.tex:702`). -/
def spanAdd (yStar : WeightedH1Jet D W) (hy : yStar ∈ w1a0Submodule D W) : V1a0Space D W where
  submodule := ((h1a0Submodule D W).toSubmodule ⊔ Submodule.span ℝ {yStar}).closure
  h1a0_le := fun _ hJ ↦ Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hJ)
  le_w1a0 := by
    intro u hu
    refine (w1a0Submodule D W).isClosed.closure_subset_iff.2 (fun v hv ↦ ?_) hu
    rcases Submodule.mem_sup.1 hv with ⟨x, hx, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
    exact (w1a0Submodule D W).toSubmodule.add_mem (h1a0Submodule_le_w1a0Submodule hx)
      ((w1a0Submodule D W).toSubmodule.smul_mem c hy)

lemma le_w1a {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W) :
    V.submodule ≤ w1aSubmodule D W := by
  exact V.le_w1a0.trans w1a0Submodule_le_w1aSubmodule

end V1a0Space

/-! ### Explicit Friedrichs constants (`(2.4ab)`–`(2.4b)` and `(1.0.1dd)`) -/

namespace DegenerateWeight

variable {D : SpatialDomain} (W : DegenerateWeight D)

/-- Minimum of `a(x)` on `[c, x₁*]` appearing in `(2.4a)` and `(1.0.1dd)`. -/
def minLeft : ℝ := sInf (W.a '' Icc D.c W.x1Star)

/-- Minimum of `a(x)` on `[x₂*, d]` appearing in `(2.4b)` and `(1.0.1dd)`. -/
def minRight : ℝ := sInf (W.a '' Icc W.x2Star D.d)

lemma minLeft_def : W.minLeft = sInf (W.a '' Icc D.c W.x1Star) := by rfl

lemma minRight_def : W.minRight = sInf (W.a '' Icc W.x2Star D.d) := by rfl

lemma minLeft_pos : 0 < W.minLeft := by
  have hne : (Icc D.c W.x1Star).Nonempty := ⟨D.c, left_mem_Icc.2 W.hx1Star.1⟩
  have hsub : Icc D.c W.x1Star ⊆ D.omegaClosure :=
    Icc_subset_Icc_right (W.hx1Star.2.le.trans D.one_lt_hd.le)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (W.a_continuousOn.mono hsub)
  have hpos : 0 < W.a x₀ := W.a_pos x₀ (hsub hx₀) (hx₀.2.trans_lt W.hx1Star.2).ne
  refine lt_of_lt_of_le hpos (le_csInf (hne.image W.a) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hmin hx

lemma minRight_pos : 0 < W.minRight := by
  have hne : (Icc W.x2Star D.d).Nonempty := ⟨D.d, right_mem_Icc.2 W.hx2Star.2⟩
  have hsub : Icc W.x2Star D.d ⊆ D.omegaClosure :=
    Icc_subset_Icc_left (D.hc_lt_one.le.trans W.hx2Star.1.le)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (W.a_continuousOn.mono hsub)
  have hpos : 0 < W.a x₀ := W.a_pos x₀ (hsub hx₀) (W.hx2Star.1.trans_le hx₀.1).ne'
  refine lt_of_lt_of_le hpos (le_csInf (hne.image W.a) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hmin hx

lemma minLeft_le {x : ℝ} (hx : x ∈ Icc D.c W.x1Star) : W.minLeft ≤ W.a x := by
  have hsub : Icc D.c W.x1Star ⊆ D.omegaClosure :=
    Icc_subset_Icc_right (W.hx1Star.2.le.trans D.one_lt_hd.le)
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact W.a_nonneg_omegaClosure (hsub hy)

lemma minRight_le {x : ℝ} (hx : x ∈ Icc W.x2Star D.d) : W.minRight ≤ W.a x := by
  have hsub : Icc W.x2Star D.d ⊆ D.omegaClosure :=
    Icc_subset_Icc_left (D.hc_lt_one.le.trans W.hx2Star.1.le)
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact W.a_nonneg_omegaClosure (hsub hy)

lemma minLeft_eq_a_c (h : W.x1Star = D.c) : W.minLeft = W.a D.c := by
  rw [minLeft_def, h, Icc_self, image_singleton, csInf_singleton]

lemma minRight_eq_a_d (h : W.x2Star = D.d) : W.minRight = W.a D.d := by
  rw [minRight_def, h, Icc_self, image_singleton, csInf_singleton]

/-- Left Friedrichs constant `D_{1,a}` from `(2.4a)`. -/
def friedrichsD1 : ℝ :=
  (W.x1Star - D.c) * (2 - W.x1Star - D.c) / (2 * W.minLeft) +
    (1 - W.x1Star) ^ 2 / (W.a W.x1Star * (2 - W.mu1))

/-- Right Friedrichs constant `D_{2,a}` from `(2.4b)`. -/
def friedrichsD2 : ℝ :=
  (D.d - W.x2Star) * (D.d + W.x2Star - 2) / (2 * W.minRight) +
    (W.x2Star - 1) ^ 2 / (W.a W.x2Star * (2 - W.mu2))

/-- First Friedrichs constant `D_a = √(max{D_{1,a}, D_{2,a}})` from `(2.4ab)`. -/
def friedrichsD : ℝ := Real.sqrt (max W.friedrichsD1 W.friedrichsD2)

/-- Squared Hardy-Friedrichs constant `C_a²` from `(1.0.1dd)`. -/
def friedrichsCSq : ℝ :=
  4 * max
    (max ((1 - D.c) ^ W.mu1 / W.minLeft) ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star))
    (max ((D.d - 1) ^ W.mu2 / W.minRight) ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star))

/-- Second (Hardy-type) Friedrichs constant `C_a` from `(1.0.1dd)`. -/
def friedrichsC : ℝ := Real.sqrt W.friedrichsCSq

lemma friedrichsD1_def :
    W.friedrichsD1 =
      (W.x1Star - D.c) * (2 - W.x1Star - D.c) / (2 * W.minLeft) +
        (1 - W.x1Star) ^ 2 / (W.a W.x1Star * (2 - W.mu1)) := by rfl

lemma friedrichsD2_def :
    W.friedrichsD2 =
      (D.d - W.x2Star) * (D.d + W.x2Star - 2) / (2 * W.minRight) +
        (W.x2Star - 1) ^ 2 / (W.a W.x2Star * (2 - W.mu2)) := by rfl

lemma friedrichsD_def : W.friedrichsD = Real.sqrt (max W.friedrichsD1 W.friedrichsD2) := by rfl

lemma friedrichsCSq_def :
    W.friedrichsCSq =
      4 * max
        (max ((1 - D.c) ^ W.mu1 / W.minLeft) ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star))
        (max ((D.d - 1) ^ W.mu2 / W.minRight) ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star)) := by
  rfl

lemma friedrichsC_def : W.friedrichsC = Real.sqrt W.friedrichsCSq := by rfl

lemma a_x1Star_pos : 0 < W.a W.x1Star := by
  exact W.a_pos W.x1Star ⟨W.hx1Star.1, W.hx1Star.2.le.trans D.one_lt_hd.le⟩ W.hx1Star.2.ne

lemma a_x2Star_pos : 0 < W.a W.x2Star := by
  exact W.a_pos W.x2Star ⟨D.hc_lt_one.le.trans W.hx2Star.1.le, W.hx2Star.2⟩ W.hx2Star.1.ne'

lemma friedrichsD1_pos (hμ1 : W.mu1 < 2) : 0 < W.friedrichsD1 := by
  rw [friedrichsD1_def]
  have h1 : 0 ≤ (W.x1Star - D.c) * (2 - W.x1Star - D.c) / (2 * W.minLeft) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 W.hx1Star.1) (by linarith [W.hx1Star.2, D.hc_lt_one]))
      (mul_nonneg zero_le_two W.minLeft_pos.le)
  have h2 : 0 < (1 - W.x1Star) ^ 2 / (W.a W.x1Star * (2 - W.mu1)) :=
    div_pos (sq_pos_of_pos (sub_pos.2 W.hx1Star.2))
      (mul_pos W.a_x1Star_pos (sub_pos.2 hμ1))
  linarith

lemma friedrichsD2_pos (hμ2 : W.mu2 < 2) : 0 < W.friedrichsD2 := by
  rw [friedrichsD2_def]
  have h1 : 0 ≤ (D.d - W.x2Star) * (D.d + W.x2Star - 2) / (2 * W.minRight) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 W.hx2Star.2) (by linarith [W.hx2Star.1, D.one_lt_hd]))
      (mul_nonneg zero_le_two W.minRight_pos.le)
  have h2 : 0 < (W.x2Star - 1) ^ 2 / (W.a W.x2Star * (2 - W.mu2)) :=
    div_pos (sq_pos_of_pos (sub_pos.2 W.hx2Star.1))
      (mul_pos W.a_x2Star_pos (sub_pos.2 hμ2))
  linarith

lemma friedrichsD_pos (hμ1 : W.mu1 < 2) : 0 < W.friedrichsD := by
  rw [friedrichsD_def]
  exact Real.sqrt_pos.2 ((W.friedrichsD1_pos hμ1).trans_le (le_max_left _ _))

lemma friedrichsD_sq (hμ1 : W.mu1 < 2) :
    W.friedrichsD ^ 2 = max W.friedrichsD1 W.friedrichsD2 := by
  rw [friedrichsD_def]
  exact Real.sq_sqrt ((W.friedrichsD1_pos hμ1).le.trans (le_max_left _ _))

lemma friedrichsD_eq_max_sqrt :
    W.friedrichsD = max (Real.sqrt W.friedrichsD1) (Real.sqrt W.friedrichsD2) := by
  rw [friedrichsD_def]
  rcases le_total W.friedrichsD1 W.friedrichsD2 with h | h
  · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
  · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]

lemma friedrichsCSq_pos : 0 < W.friedrichsCSq := by
  rw [friedrichsCSq_def]
  have hpos : 0 < (1 - W.x1Star) ^ W.mu1 / W.a W.x1Star :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.2 W.hx1Star.2) _) W.a_x1Star_pos
  have hmax : 0 < max
      (max ((1 - D.c) ^ W.mu1 / W.minLeft) ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star))
      (max ((D.d - 1) ^ W.mu2 / W.minRight) ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star)) :=
    hpos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  linarith

lemma friedrichsC_pos : 0 < W.friedrichsC := by
  rw [friedrichsC_def]
  exact Real.sqrt_pos.2 W.friedrichsCSq_pos

lemma friedrichsC_sq : W.friedrichsC ^ 2 = W.friedrichsCSq := by
  rw [friedrichsC_def]
  exact Real.sq_sqrt W.friedrichsCSq_pos.le

lemma friedrichsCSq_eq_of_star_eq_endpoints (h1 : W.x1Star = D.c) (h2 : W.x2Star = D.d) :
    W.friedrichsCSq =
      4 * max ((1 - D.c) ^ W.mu1 / W.a D.c) ((D.d - 1) ^ W.mu2 / W.a D.d) := by
  rw [friedrichsCSq_def, W.minLeft_eq_a_c h1, W.minRight_eq_a_d h2, h1, h2, max_self, max_self]

/-- Pointwise quadratic lower bound `(x - 1)² ≤ (C_a² / 4) a(x)` on `Ω̄ = [c, d]`. -/
lemma sq_sub_one_le_friedrichsCSq_div_four_mul_a {x : ℝ} (hx : x ∈ D.omegaClosure) :
    (x - 1) ^ 2 ≤ W.friedrichsCSq / 4 * W.a x := by
  let M : ℝ := W.friedrichsCSq / 4
  have hM_def : M = max
      (max ((1 - D.c) ^ W.mu1 / W.minLeft) ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star))
      (max ((D.d - 1) ^ W.mu2 / W.minRight) ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star)) := by
    dsimp only [M, friedrichsCSq]; ring
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have h1x_pos : 0 < 1 - x := sub_pos.2 hx1
    have h1x_le_one : 1 - x ≤ 1 := by linarith [D.hc_nonneg, hx.1]
    have hsq : (x - 1) ^ 2 ≤ (1 - x) ^ W.mu1 := by
      have h2 : (x - 1) ^ 2 = (1 - x) ^ (2 : ℝ) := by
        rw [show (x - 1) ^ 2 = (1 - x) ^ 2 by ring]; exact (Real.rpow_two (1 - x)).symm
      rw [h2]
      exact Real.rpow_le_rpow_of_exponent_ge h1x_pos h1x_le_one W.mu1_le_two
    rcases le_total x W.x1Star with hxs | hxs
    · have h1c : (1 - x) ^ W.mu1 ≤ (1 - D.c) ^ W.mu1 :=
        Real.rpow_le_rpow h1x_pos.le (by linarith [hx.1]) W.mu1_pos.le
      have ha_ge : W.minLeft ≤ W.a x := W.minLeft_le ⟨hx.1, hxs⟩
      have hM1 : (1 - D.c) ^ W.mu1 / W.minLeft ≤ M := by
        rw [hM_def]; exact (le_max_left _ _).trans (le_max_left _ _)
      calc
        (x - 1) ^ 2 ≤ (1 - D.c) ^ W.mu1 := hsq.trans h1c
        _ = ((1 - D.c) ^ W.mu1 / W.minLeft) * W.minLeft :=
            (div_mul_cancel₀ _ W.minLeft_pos.ne').symm
        _ ≤ M * W.a x := mul_le_mul hM1 ha_ge W.minLeft_pos.le
            ((div_pos (Real.rpow_pos_of_pos (sub_pos.2 D.hc_lt_one) _) W.minLeft_pos).le.trans hM1)
    · have ha_ge := W.ge_star_left_rpow ⟨hxs, hx1.le⟩
      rw [Real.div_rpow h1x_pos.le (sub_pos.2 W.hx1Star.2).le] at ha_ge
      have hbound : (1 - x) ^ W.mu1 ≤ ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star) * W.a x := by
        have hpos1 : 0 < (1 - W.x1Star) ^ W.mu1 := Real.rpow_pos_of_pos (sub_pos.2 W.hx1Star.2) _
        rw [div_mul_eq_mul_div, le_div_iff₀ W.a_x1Star_pos]
        have hmul := mul_le_mul_of_nonneg_right ha_ge hpos1.le
        have hrw : W.a W.x1Star * ((1 - x) ^ W.mu1 / (1 - W.x1Star) ^ W.mu1) *
            (1 - W.x1Star) ^ W.mu1 = (1 - x) ^ W.mu1 * W.a W.x1Star := by
          field_simp [hpos1.ne']
        linarith
      have hM2 : (1 - W.x1Star) ^ W.mu1 / W.a W.x1Star ≤ M := by
        rw [hM_def]; exact (le_max_right _ _).trans (le_max_left _ _)
      exact hsq.trans (hbound.trans
        (mul_le_mul_of_nonneg_right hM2 (W.a_nonneg_omegaClosure hx)))
  · simp [W.a_one]
  · have hx1_pos : 0 < x - 1 := sub_pos.2 hx1
    have hx1_le_one : x - 1 ≤ 1 := by linarith [D.hd_le_two, hx.2]
    have hsq : (x - 1) ^ 2 ≤ (x - 1) ^ W.mu2 := by
      rw [← Real.rpow_two (x - 1)]
      exact Real.rpow_le_rpow_of_exponent_ge hx1_pos hx1_le_one W.mu2_le_two
    rcases le_total x W.x2Star with hxs | hxs
    · have ha_ge := W.ge_star_right_rpow ⟨hx1.le, hxs⟩
      rw [Real.div_rpow hx1_pos.le (sub_pos.2 W.hx2Star.1).le] at ha_ge
      have hbound : (x - 1) ^ W.mu2 ≤ ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star) * W.a x := by
        have hpos2 : 0 < (W.x2Star - 1) ^ W.mu2 := Real.rpow_pos_of_pos (sub_pos.2 W.hx2Star.1) _
        rw [div_mul_eq_mul_div, le_div_iff₀ W.a_x2Star_pos]
        have hmul := mul_le_mul_of_nonneg_right ha_ge hpos2.le
        have hrw : W.a W.x2Star * ((x - 1) ^ W.mu2 / (W.x2Star - 1) ^ W.mu2) *
            (W.x2Star - 1) ^ W.mu2 = (x - 1) ^ W.mu2 * W.a W.x2Star := by
          field_simp [hpos2.ne']
        linarith
      have hM3 : (W.x2Star - 1) ^ W.mu2 / W.a W.x2Star ≤ M := by
        rw [hM_def]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact hsq.trans (hbound.trans
        (mul_le_mul_of_nonneg_right hM3 (W.a_nonneg_omegaClosure hx)))
    · have hd1 : (x - 1) ^ W.mu2 ≤ (D.d - 1) ^ W.mu2 :=
        Real.rpow_le_rpow hx1_pos.le (by linarith [hx.2]) W.mu2_pos.le
      have ha_ge : W.minRight ≤ W.a x := W.minRight_le ⟨hxs, hx.2⟩
      have hM4 : (D.d - 1) ^ W.mu2 / W.minRight ≤ M := by
        rw [hM_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      calc
        (x - 1) ^ 2 ≤ (D.d - 1) ^ W.mu2 := hsq.trans hd1
        _ = ((D.d - 1) ^ W.mu2 / W.minRight) * W.minRight :=
            (div_mul_cancel₀ _ W.minRight_pos.ne').symm
        _ ≤ M * W.a x := mul_le_mul hM4 ha_ge W.minRight_pos.le
            ((div_pos (Real.rpow_pos_of_pos (sub_pos.2 D.one_lt_hd) _) W.minRight_pos).le.trans hM4)

end DegenerateWeight

/-! ### Exhaustion helpers on `(c, 1)` and `(1, d)` -/

section ExhaustionHelpers

lemma integral_omega_eq_add_halves {D : SpatialDomain} {f : ℝ → ℝ}
    (hf : IntegrableOn f D.omega) :
    ∫ x in D.omega, f x = (∫ x in Ioo D.c 1, f x) + ∫ x in Ioo 1 D.d, f x := by
  have hsplit : volume.restrict D.omega = volume.restrict (Ioo D.c 1 ∪ Ioo 1 D.d) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    rw [SpatialDomain.omega_def]
    exact ⟨fun ⟨hc, hd⟩ ↦ (lt_or_gt_of_ne hx).imp (⟨hc, ·⟩) (⟨·, hd⟩),
      fun h ↦ h.elim (fun ⟨hc, h1⟩ ↦ ⟨hc, h1.trans D.one_lt_hd⟩)
        (fun ⟨h1, hd⟩ ↦ ⟨D.hc_lt_one.trans h1, hd⟩)⟩
  have hdisj : Disjoint (Ioo D.c 1) (Ioo 1 D.d) :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ (hx1.2.trans hx2.1).false
  have hf_union : IntegrableOn f (Ioo D.c 1 ∪ Ioo 1 D.d) := by
    change Integrable f (volume.restrict (Ioo D.c 1 ∪ Ioo 1 D.d))
    rwa [← hsplit]
  change ∫ x, f x ∂volume.restrict D.omega = _
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo
    (hf_union.mono_set subset_union_left) (hf_union.mono_set subset_union_right)]

private lemma integral_Ioo_left_le_of_subintervals {D : SpatialDomain} {f : ℝ → ℝ} {B x₀ : ℝ}
    (hx₀1 : x₀ < 1) (hf_int : IntegrableOn f (Ioo D.c 1))
    (hf_nn : ∀ x ∈ Ioo D.c 1, 0 ≤ f x)
    (hbound : ∀ b ∈ Ioo x₀ 1, ∫ x in Ioo D.c b, f x ≤ B) :
    ∫ x in Ioo D.c 1, f x ≤ B := by
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - x₀) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo x₀ 1 := fun n ↦ by
    have hpos : 0 < (1 - x₀) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hx₀1) (by positivity)
    have hlt : (1 - x₀) / ((n : ℝ) + 2) < 1 - x₀ :=
      div_lt_self (sub_pos.2 hx₀1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have htend_b : Tendsto b atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - x₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have htend_int :
      Tendsto (fun n ↦ ∫ x in Ioo D.c (b n), f x) atTop (𝓝 (∫ x in Ioo D.c 1, f x)) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (Ioo D.c 1).indicator f x)
      (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).2
        (hf_int.mono_set (Ioo_subset_Ioo_right (hb_mem n).2.le))).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_Ioo).2 hf_int)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioo D.c (b n)
      · have hx1 : x ∈ Ioo D.c 1 := ⟨hx.1, hx.2.trans (hb_mem n).2⟩
        rw [indicator_of_mem hx, indicator_of_mem hx1, abs_of_nonneg (hf_nn x hx1)]
      · rw [indicator_of_notMem hx, abs_zero]
        by_cases hx1 : x ∈ Ioo D.c 1
        · rw [indicator_of_mem hx1]; exact hf_nn x hx1
        · rw [indicator_of_notMem hx1]
    · by_cases hx1 : x ∈ Ioo D.c 1
      · rw [indicator_of_mem hx1]
        have hev : ∀ᶠ n in atTop, x < b n := htend_b.eventually (lt_mem_nhds hx1.2)
        exact tendsto_const_nhds.congr' (hev.mono fun n hxb ↦
          (indicator_of_mem (s := Ioo D.c (b n)) ⟨hx1.1, hxb⟩ f).symm)
      · rw [indicator_of_notMem hx1]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
          (indicator_of_notMem (s := Ioo D.c (b n)) (fun hx : x ∈ Ioo D.c (b n) ↦
            hx1 ⟨hx.1, hx.2.trans (hb_mem n).2⟩) f).symm)
  exact le_of_tendsto htend_int (Eventually.of_forall fun n ↦ hbound (b n) (hb_mem n))

private lemma integral_Ioo_right_le_of_subintervals {D : SpatialDomain} {f : ℝ → ℝ} {B x₀ : ℝ}
    (hx₀1 : 1 < x₀) (hf_int : IntegrableOn f (Ioo 1 D.d))
    (hf_nn : ∀ x ∈ Ioo 1 D.d, 0 ≤ f x)
    (hbound : ∀ a ∈ Ioo 1 x₀, ∫ x in Ioo a D.d, f x ≤ B) :
    ∫ x in Ioo 1 D.d, f x ≤ B := by
  let a : ℕ → ℝ := fun n ↦ 1 + (x₀ - 1) / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 1 x₀ := fun n ↦ by
    have hpos : 0 < (x₀ - 1) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hx₀1) (by positivity)
    have hlt : (x₀ - 1) / ((n : ℝ) + 2) < x₀ - 1 :=
      div_lt_self (sub_pos.2 hx₀1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have htend_a : Tendsto a atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (x₀ - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have htend_int :
      Tendsto (fun n ↦ ∫ x in Ioo (a n) D.d, f x) atTop (𝓝 (∫ x in Ioo 1 D.d, f x)) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (Ioo 1 D.d).indicator f x)
      (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).2
        (hf_int.mono_set (Ioo_subset_Ioo_left (ha_mem n).1.le))).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_Ioo).2 hf_int)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioo (a n) D.d
      · have hx1 : x ∈ Ioo 1 D.d := ⟨(ha_mem n).1.trans hx.1, hx.2⟩
        rw [indicator_of_mem hx, indicator_of_mem hx1, abs_of_nonneg (hf_nn x hx1)]
      · rw [indicator_of_notMem hx, abs_zero]
        by_cases hx1 : x ∈ Ioo 1 D.d
        · rw [indicator_of_mem hx1]; exact hf_nn x hx1
        · rw [indicator_of_notMem hx1]
    · by_cases hx1 : x ∈ Ioo 1 D.d
      · rw [indicator_of_mem hx1]
        have hev : ∀ᶠ n in atTop, a n < x := htend_a.eventually (gt_mem_nhds hx1.1)
        exact tendsto_const_nhds.congr' (hev.mono fun n hax ↦
          (indicator_of_mem (s := Ioo (a n) D.d) ⟨hax, hx1.2⟩ f).symm)
      · rw [indicator_of_notMem hx1]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
          (indicator_of_notMem (s := Ioo (a n) D.d) (fun hx : x ∈ Ioo (a n) D.d ↦
            hx1 ⟨(ha_mem n).1.trans hx.1, hx.2⟩) f).symm)
  exact le_of_tendsto htend_int (Eventually.of_forall fun n ↦ hbound (a n) (ha_mem n))

end ExhaustionHelpers

/-! ### Lemma `Prop 1.0c` (Hardy-type Friedrichs inequality, `(2.6a)` and `(2.6aa)`) -/

section Prop10c

variable {D : SpatialDomain} {W : DegenerateWeight D}

private lemma hardy_left_subinterval {u : WeightedH1Jet D W} (hu : u ∈ w1a0Submodule D W)
    {b : ℝ} (hb : b ∈ Ioo W.x1Star 1) :
    ∫ x in Ioo D.c b, (leftRep D W ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩ x) ^ 2 ≤
      W.friedrichsCSq * ∫ x in Ioo D.c 1, W.a x * (u.deriv x) ^ 2 := by
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩
  have hcb : D.c < b := W.hx1Star.1.trans_lt hb.1
  have htrL : traceLeftL D W uW = 0 := traceLeftL_eq_zero_of_mem_w1a0 hu
  have hac_u : AbsolutelyContinuousOnInterval (leftRep D W uW) D.c b :=
    leftRep_absolutelyContinuousOnInterval D W le_rfl hcb.le hb.2 uW
  let linFun : ℝ → ℝ := fun s ↦ 1 - s
  have hac_lin : AbsolutelyContinuousOnInterval linFun D.c b :=
    ((LipschitzWith.const 1).sub LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_prod : AbsolutelyContinuousOnInterval (fun s ↦ linFun s * leftRep D W uW s) D.c b :=
    hac_lin.mul hac_u
  have hae_u := ae_hasDerivAt_leftRep D W le_rfl hcb hb.2 uW
  have hae_prod : ∀ᵐ s, s ∈ uIoc D.c b → HasDerivAt (fun t ↦ linFun t * leftRep D W uW t)
      (-leftRep D W uW s + (1 - s) * u.deriv s) s := by
    filter_upwards [hae_u] with s hs hmem
    exact (((hasDerivAt_id s).const_sub 1).mul (hs hmem)).congr_deriv (by dsimp [linFun, uW]; ring)
  have hint_ibp :
      ∫ s in D.c..b, leftRep D W uW s * (-leftRep D W uW s + (1 - s) * u.deriv s) =
        leftRep D W uW b * (linFun b * leftRep D W uW b) -
          leftRep D W uW D.c * (linFun D.c * leftRep D W uW D.c) -
          ∫ s in D.c..b, u.deriv s * (linFun s * leftRep D W uW s) :=
    AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hac_u hac_prod hae_u hae_prod
  rw [leftRep_c, htrL, zero_mul, sub_zero] at hint_ibp
  have hsub_cb : Icc D.c b ⊆ D.omegaClosure \ {1} := fun _ hx ↦
    ⟨⟨hx.1, hx.2.trans (hb.2.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hx.2, hb.2]⟩
  have hmem_der_cb : MemLp (u.deriv : ℝ → ℝ) 2 (volume.restrict (Ioo D.c b)) :=
    (Lp.memLp (W1p.gradient (toLocalW1pL D W hcb hsub_cb uW))).ae_eq
      (toLocalW1pL_gradient_ae D W hcb hsub_cb uW)
  have hcont_u : ContinuousOn (leftRep D W uW) (Icc D.c b) :=
    (leftRep_continuousOn D W uW).mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hint_u2 : IntervalIntegrable (fun s ↦ (leftRep D W uW s) ^ 2) volume D.c b :=
    (hcont_u.pow 2).intervalIntegrable_of_Icc hcb.le
  have hint_der2 : IntervalIntegrable (fun s ↦ (1 - s) ^ 2 * (u.deriv s) ^ 2) volume D.c b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le]
    have hbd : IntegrableOn (fun s ↦ 1 * (u.deriv s) ^ 2) (Ioo D.c b) :=
      (hmem_der_cb.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)).const_mul 1
    have hmeas : AEStronglyMeasurable (fun s ↦ (1 - s) ^ 2 * (u.deriv s) ^ 2)
        (volume.restrict (Ioo D.c b)) :=
      (((continuousOn_const.sub continuousOn_id).pow 2).aestronglyMeasurable
        measurableSet_Ioo).mul (hmem_der_cb.aestronglyMeasurable.pow 2)
    refine hbd.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 ≤ 1 - s := by linarith [hs.2, hb.2]
    have h1s_le : 1 - s ≤ 1 := by linarith [hs.1, D.hc_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hint_cross :
      IntervalIntegrable (fun s ↦ (1 - s) * leftRep D W uW s * u.deriv s) volume D.c b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le]
    have hsum : IntegrableOn
        (fun s ↦ (1 / 2 : ℝ) * ((1 - s) ^ 2 * (u.deriv s) ^ 2 + (leftRep D W uW s) ^ 2))
        (Ioo D.c b) :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le).1 hint_der2).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le).1 hint_u2)).const_mul (1 / 2)
    have hmeas : AEStronglyMeasurable (fun s ↦ (1 - s) * leftRep D W uW s * u.deriv s)
        (volume.restrict (Ioo D.c b)) :=
      ((((continuousOn_const.sub continuousOn_id).mul (hcont_u.mono Ioo_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_Ioo).mul hmem_der_cb.aestronglyMeasurable)
    refine hsum.mono' hmeas ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg ((1 - s) * u.deriv s - leftRep D W uW s),
        sq_nonneg ((1 - s) * u.deriv s + leftRep D W uW s)]
  have hcross_eq :
      2 * ∫ s in D.c..b, (1 - s) * leftRep D W uW s * u.deriv s =
        (1 - b) * (leftRep D W uW b) ^ 2 + ∫ s in D.c..b, (leftRep D W uW s) ^ 2 := by
    have h1 : (fun s ↦ leftRep D W uW s * (-leftRep D W uW s + (1 - s) * u.deriv s)) =
        fun s ↦ (1 - s) * leftRep D W uW s * u.deriv s - (leftRep D W uW s) ^ 2 :=
      funext fun s ↦ by ring
    have h2 : (fun s ↦ u.deriv s * (linFun s * leftRep D W uW s)) =
        fun s ↦ (1 - s) * leftRep D W uW s * u.deriv s :=
      funext fun s ↦ by dsimp [linFun]; ring
    rw [h1, h2, intervalIntegral.integral_sub hint_cross hint_u2] at hint_ibp
    have hb_eq : leftRep D W uW b * (linFun b * leftRep D W uW b) =
        (1 - b) * (leftRep D W uW b) ^ 2 := by dsimp [linFun]; ring
    linarith
  have hsq_nonneg : 0 ≤ ∫ s in D.c..b, ((1 - s) * u.deriv s - (1 / 2 : ℝ) * leftRep D W uW s) ^ 2 :=
    intervalIntegral.integral_nonneg hcb.le fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∫ s in D.c..b, ((1 - s) * u.deriv s - (1 / 2 : ℝ) * leftRep D W uW s) ^ 2 =
        (∫ s in D.c..b, (1 - s) ^ 2 * (u.deriv s) ^ 2) +
          (1 / 4 : ℝ) * (∫ s in D.c..b, (leftRep D W uW s) ^ 2) -
          ∫ s in D.c..b, (1 - s) * leftRep D W uW s * u.deriv s := by
    have hfun : (fun s ↦ ((1 - s) * u.deriv s - (1 / 2 : ℝ) * leftRep D W uW s) ^ 2) =
        fun s ↦ ((1 - s) ^ 2 * (u.deriv s) ^ 2 + (1 / 4 : ℝ) * (leftRep D W uW s) ^ 2) -
          (1 - s) * leftRep D W uW s * u.deriv s := funext fun s ↦ by ring
    rw [hfun, intervalIntegral.integral_sub (hint_der2.add (hint_u2.const_mul _)) hint_cross,
      intervalIntegral.integral_add hint_der2 (hint_u2.const_mul _),
      intervalIntegral.integral_const_mul]
  have hhardy : ∫ s in D.c..b, (leftRep D W uW s) ^ 2 ≤
      4 * ∫ s in D.c..b, (1 - s) ^ 2 * (u.deriv s) ^ 2 := by
    have hb_nn : 0 ≤ (1 - b) * (leftRep D W uW b) ^ 2 :=
      mul_nonneg (sub_pos.2 hb.2).le (sq_nonneg _)
    linarith
  rw [intervalIntegral.integral_of_le hcb.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hcb.le, integral_Ioc_eq_integral_Ioo] at hhardy
  have hint_w : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_w_left : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) (Ioo D.c 1) :=
    hint_w.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le)
  have hdom : ∫ s in Ioo D.c b, (1 - s) ^ 2 * (u.deriv s) ^ 2 ≤
      (W.friedrichsCSq / 4) * ∫ s in Ioo D.c b, W.a s * (u.deriv s) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le).1 hint_der2)
      ((hint_w_left.mono_set (Ioo_subset_Ioo_right hb.2.le)).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_cl : s ∈ D.omegaClosure := ⟨hs.1.le, (hs.2.trans hb.2).le.trans D.one_lt_hd.le⟩
    rw [show (1 - s) ^ 2 = (s - 1) ^ 2 by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W.sq_sub_one_le_friedrichsCSq_div_four_mul_a hs_cl)
      (sq_nonneg _)
  have hmono_set : ∫ s in Ioo D.c b, W.a s * (u.deriv s) ^ 2 ≤
      ∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2 := by
    refine setIntegral_mono_set hint_w_left ?_
      (Eventually.of_forall (Ioo_subset_Ioo_right hb.2.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (W.a_nonneg_omegaClosure ⟨hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩) (sq_nonneg _)
  have hcsq_nn : 0 ≤ W.friedrichsCSq := W.friedrichsCSq_pos.le
  linarith [mul_le_mul_of_nonneg_left hmono_set hcsq_nn]

private lemma hardy_right_subinterval {u : WeightedH1Jet D W} (hu : u ∈ w1a0Submodule D W)
    {a : ℝ} (ha : a ∈ Ioo 1 W.x2Star) :
    ∫ x in Ioo a D.d, (rightRep D W ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩ x) ^ 2 ≤
      W.friedrichsCSq * ∫ x in Ioo 1 D.d, W.a x * (u.deriv x) ^ 2 := by
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩
  have had : a < D.d := ha.2.trans_le W.hx2Star.2
  have htrR : traceRightL D W uW = 0 := traceRightL_eq_zero_of_mem_w1a0 hu
  have hac_u : AbsolutelyContinuousOnInterval (rightRep D W uW) a D.d :=
    rightRep_absolutelyContinuousOnInterval D W ha.1 had.le le_rfl uW
  let linFun : ℝ → ℝ := fun s ↦ s - 1
  have hac_lin : AbsolutelyContinuousOnInterval linFun a D.d :=
    (LipschitzWith.id.sub (LipschitzWith.const 1)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_prod : AbsolutelyContinuousOnInterval (fun s ↦ linFun s * rightRep D W uW s) a D.d :=
    hac_lin.mul hac_u
  have hae_u := ae_hasDerivAt_rightRep D W ha.1 had le_rfl uW
  have hae_prod : ∀ᵐ s, s ∈ uIoc a D.d → HasDerivAt (fun t ↦ linFun t * rightRep D W uW t)
      (rightRep D W uW s + (s - 1) * u.deriv s) s := by
    filter_upwards [hae_u] with s hs hmem
    exact (((hasDerivAt_id s).sub_const 1).mul (hs hmem)).congr_deriv (by dsimp [linFun, uW]; ring)
  have hint_ibp :
      ∫ s in a..D.d, rightRep D W uW s * (rightRep D W uW s + (s - 1) * u.deriv s) =
        rightRep D W uW D.d * (linFun D.d * rightRep D W uW D.d) -
          rightRep D W uW a * (linFun a * rightRep D W uW a) -
          ∫ s in a..D.d, u.deriv s * (linFun s * rightRep D W uW s) :=
    AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hac_u hac_prod hae_u hae_prod
  rw [rightRep_d, htrR, zero_mul, zero_sub] at hint_ibp
  have hsub_ad : Icc a D.d ⊆ D.omegaClosure \ {1} := fun _ hx ↦
    ⟨⟨(D.hc_lt_one.le.trans ha.1.le).trans hx.1, hx.2⟩, fun h ↦ by linarith [h ▸ hx.1, ha.1]⟩
  have hmem_der_ad : MemLp (u.deriv : ℝ → ℝ) 2 (volume.restrict (Ioo a D.d)) :=
    (Lp.memLp (W1p.gradient (toLocalW1pL D W had hsub_ad uW))).ae_eq
      (toLocalW1pL_gradient_ae D W had hsub_ad uW)
  have hcont_u : ContinuousOn (rightRep D W uW) (Icc a D.d) :=
    (rightRep_continuousOn D W uW).mono fun _ hx ↦ ⟨ha.1.trans_le hx.1, hx.2⟩
  have hint_u2 : IntervalIntegrable (fun s ↦ (rightRep D W uW s) ^ 2) volume a D.d :=
    (hcont_u.pow 2).intervalIntegrable_of_Icc had.le
  have hint_der2 : IntervalIntegrable (fun s ↦ (s - 1) ^ 2 * (u.deriv s) ^ 2) volume a D.d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le had.le]
    have hbd : IntegrableOn (fun s ↦ 1 * (u.deriv s) ^ 2) (Ioo a D.d) :=
      (hmem_der_ad.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)).const_mul 1
    have hmeas : AEStronglyMeasurable (fun s ↦ (s - 1) ^ 2 * (u.deriv s) ^ 2)
        (volume.restrict (Ioo a D.d)) :=
      (((continuousOn_id.sub continuousOn_const).pow 2).aestronglyMeasurable
        measurableSet_Ioo).mul (hmem_der_ad.aestronglyMeasurable.pow 2)
    refine hbd.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs1 : 0 ≤ s - 1 := by linarith [hs.1, ha.1]
    have hs1_le : s - 1 ≤ 1 := by linarith [hs.2, D.hd_le_two]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hint_cross :
      IntervalIntegrable (fun s ↦ (s - 1) * rightRep D W uW s * u.deriv s) volume a D.d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le had.le]
    have hsum : IntegrableOn
        (fun s ↦ (1 / 2 : ℝ) * ((s - 1) ^ 2 * (u.deriv s) ^ 2 + (rightRep D W uW s) ^ 2))
        (Ioo a D.d) :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le had.le).1 hint_der2).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le had.le).1 hint_u2)).const_mul (1 / 2)
    have hmeas : AEStronglyMeasurable (fun s ↦ (s - 1) * rightRep D W uW s * u.deriv s)
        (volume.restrict (Ioo a D.d)) :=
      ((((continuousOn_id.sub continuousOn_const).mul (hcont_u.mono Ioo_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_Ioo).mul hmem_der_ad.aestronglyMeasurable)
    refine hsum.mono' hmeas ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg ((s - 1) * u.deriv s - rightRep D W uW s),
        sq_nonneg ((s - 1) * u.deriv s + rightRep D W uW s)]
  have hcross_eq :
      2 * ∫ s in a..D.d, (s - 1) * rightRep D W uW s * u.deriv s =
        -((a - 1) * (rightRep D W uW a) ^ 2) - ∫ s in a..D.d, (rightRep D W uW s) ^ 2 := by
    have h1 : (fun s ↦ rightRep D W uW s * (rightRep D W uW s + (s - 1) * u.deriv s)) =
        fun s ↦ (rightRep D W uW s) ^ 2 + (s - 1) * rightRep D W uW s * u.deriv s :=
      funext fun s ↦ by ring
    have h2 : (fun s ↦ u.deriv s * (linFun s * rightRep D W uW s)) =
        fun s ↦ (s - 1) * rightRep D W uW s * u.deriv s :=
      funext fun s ↦ by dsimp [linFun]; ring
    rw [h1, h2, intervalIntegral.integral_add hint_u2 hint_cross] at hint_ibp
    have ha_eq : rightRep D W uW a * (linFun a * rightRep D W uW a) =
        (a - 1) * (rightRep D W uW a) ^ 2 := by dsimp [linFun]; ring
    linarith
  have hsq_nonneg :
      0 ≤ ∫ s in a..D.d, ((s - 1) * u.deriv s + (1 / 2 : ℝ) * rightRep D W uW s) ^ 2 :=
    intervalIntegral.integral_nonneg had.le fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∫ s in a..D.d, ((s - 1) * u.deriv s + (1 / 2 : ℝ) * rightRep D W uW s) ^ 2 =
        (∫ s in a..D.d, (s - 1) ^ 2 * (u.deriv s) ^ 2) +
          (1 / 4 : ℝ) * (∫ s in a..D.d, (rightRep D W uW s) ^ 2) +
          ∫ s in a..D.d, (s - 1) * rightRep D W uW s * u.deriv s := by
    have hfun : (fun s ↦ ((s - 1) * u.deriv s + (1 / 2 : ℝ) * rightRep D W uW s) ^ 2) =
        fun s ↦ ((s - 1) ^ 2 * (u.deriv s) ^ 2 + (1 / 4 : ℝ) * (rightRep D W uW s) ^ 2) +
          (s - 1) * rightRep D W uW s * u.deriv s := funext fun s ↦ by ring
    rw [hfun, intervalIntegral.integral_add (hint_der2.add (hint_u2.const_mul _)) hint_cross,
      intervalIntegral.integral_add hint_der2 (hint_u2.const_mul _),
      intervalIntegral.integral_const_mul]
  have hhardy : ∫ s in a..D.d, (rightRep D W uW s) ^ 2 ≤
      4 * ∫ s in a..D.d, (s - 1) ^ 2 * (u.deriv s) ^ 2 := by
    have ha_nn : 0 ≤ (a - 1) * (rightRep D W uW a) ^ 2 :=
      mul_nonneg (sub_pos.2 ha.1).le (sq_nonneg _)
    linarith
  rw [intervalIntegral.integral_of_le had.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le had.le, integral_Ioc_eq_integral_Ioo] at hhardy
  have hint_w : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_w_right : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) (Ioo 1 D.d) :=
    hint_w.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le)
  have hdom : ∫ s in Ioo a D.d, (s - 1) ^ 2 * (u.deriv s) ^ 2 ≤
      (W.friedrichsCSq / 4) * ∫ s in Ioo a D.d, W.a s * (u.deriv s) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le had.le).1 hint_der2)
      ((hint_w_right.mono_set (Ioo_subset_Ioo_left ha.1.le)).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_cl : s ∈ D.omegaClosure := ⟨D.hc_lt_one.le.trans (ha.1.trans hs.1).le, hs.2.le⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W.sq_sub_one_le_friedrichsCSq_div_four_mul_a hs_cl)
      (sq_nonneg _)
  have hmono_set : ∫ s in Ioo a D.d, W.a s * (u.deriv s) ^ 2 ≤
      ∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2 := by
    refine setIntegral_mono_set hint_w_right ?_
      (Eventually.of_forall (Ioo_subset_Ioo_left ha.1.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (W.a_nonneg_omegaClosure ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le⟩) (sq_nonneg _)
  have hcsq_nn : 0 ≤ W.friedrichsCSq := W.friedrichsCSq_pos.le
  linarith [mul_le_mul_of_nonneg_left hmono_set hcsq_nn]

/-- Squared Hardy-Friedrichs inequality (`Prop 1.0c`, `(2.6a)` squared):
`‖u‖²_{L²(Ω)} ≤ C_a² ‖u'‖²_{L²(Ω, a dx)}` for every `u ∈ V¹_{a,0}(Ω)`. -/
theorem norm_value_sq_le_friedrichsCSq_mul_norm_deriv_sq (V : V1a0Space D W)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ^ 2 ≤ W.friedrichsCSq * ‖u.deriv‖ ^ 2 := by
  have hu0 : u ∈ w1a0Submodule D W := V.le_w1a0 hu
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu0⟩
  rw [WeightedH1Jet.norm_value_sq_eq_integral, WeightedH1Jet.norm_deriv_sq_eq_integral]
  have hint_val : IntegrableOn (fun x ↦ (u.value x) ^ 2) D.omega :=
    (Lp.memLp u.value).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_der : IntegrableOn (fun x ↦ W.a x * (u.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  rw [integral_omega_eq_add_halves hint_val, integral_omega_eq_add_halves hint_der, mul_add]
  have haeL : (fun x ↦ (u.value x) ^ 2) =ᵐ[volume.restrict (Ioo D.c 1)]
      fun x ↦ (leftRep D W uW x) ^ 2 :=
    (leftRep_ae_eq_value D W uW).symm.mono fun _ hx ↦ congrArg (· ^ 2) hx
  have haeR : (fun x ↦ (u.value x) ^ 2) =ᵐ[volume.restrict (Ioo 1 D.d)]
      fun x ↦ (rightRep D W uW x) ^ 2 :=
    (rightRep_ae_eq_value D W uW).symm.mono fun _ hx ↦ congrArg (· ^ 2) hx
  have hL : ∫ x in Ioo D.c 1, (u.value x) ^ 2 ≤
      W.friedrichsCSq * ∫ x in Ioo D.c 1, W.a x * (u.deriv x) ^ 2 := by
    rw [integral_congr_ae haeL]
    refine integral_Ioo_left_le_of_subintervals W.hx1Star.2
      ((hint_val.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le)).congr haeL)
      (fun _ _ ↦ sq_nonneg _) fun b hb ↦ hardy_left_subinterval hu0 hb
  have hR : ∫ x in Ioo 1 D.d, (u.value x) ^ 2 ≤
      W.friedrichsCSq * ∫ x in Ioo 1 D.d, W.a x * (u.deriv x) ^ 2 := by
    rw [integral_congr_ae haeR]
    refine integral_Ioo_right_le_of_subintervals W.hx2Star.1
      ((hint_val.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le)).congr haeR)
      (fun _ _ ↦ sq_nonneg _) fun a ha ↦ hardy_right_subinterval hu0 ha
  exact add_le_add hL hR

/-- Lemma `Prop 1.0c` (`(2.6a)`, `main.tex:368-379`):
`‖u‖_{L²(Ω)} ≤ C_a ‖u'‖_{L²(Ω, a dx)}` for all `u ∈ V¹_{a,0}(Ω)`. -/
theorem norm_value_le_friedrichsC_mul_norm_deriv (V : V1a0Space D W)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ≤ W.friedrichsC * ‖u.deriv‖ := by
  have hsq := norm_value_sq_le_friedrichsCSq_mul_norm_deriv_sq V hu
  rw [← W.friedrichsC_sq, ← mul_pow] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg W.friedrichsC_pos.le (norm_nonneg _))] at hsqrt

/-- Specialized Hardy-Friedrichs bound `(2.6aa)` (`main.tex:380-384`) when `x₁* = c` and
`x₂* = d`. -/
theorem norm_value_sq_le_endpoint_friedrichs (V : V1a0Space D W)
    (h1 : W.x1Star = D.c) (h2 : W.x2Star = D.d)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ^ 2 ≤
      4 * max ((1 - D.c) ^ W.mu1 / W.a D.c) ((D.d - 1) ^ W.mu2 / W.a D.d) * ‖u.deriv‖ ^ 2 := by
  rw [← W.friedrichsCSq_eq_of_star_eq_endpoints h1 h2]
  exact norm_value_sq_le_friedrichsCSq_mul_norm_deriv_sq V hu

end Prop10c

/-! ### Lemma `Prop 1.0b` (First weighted Friedrichs inequality, `(2.2.a)`) -/

section Prop10b

variable {D : SpatialDomain} {W : DegenerateWeight D}

private lemma continuousOn_primitive_left {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ s in a..x, g s) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((hg.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) (left_mem_Icc.2 hab)

private lemma continuousOn_primitive_right {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ s in x..b, g s) (Icc a b) := by
  have hc : ContinuousOn (fun x ↦ -∫ s in b..x, g s) (Icc a b) :=
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((hg.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) (right_mem_Icc.2 hab)).neg
  exact hc.congr fun x _ ↦ intervalIntegral.integral_symm b x

private lemma hasDerivAt_primitive_left {a b x : ℝ} (hx : x ∈ Ioo a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun t ↦ ∫ s in a..t, g s) (g x) x := by
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hg.aestronglyMeasurable measurableSet_Icc) hnhds)
    (hg.continuousAt hnhds)

private lemma hasDerivAt_primitive_right {a b x : ℝ} (hx : x ∈ Ioo a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun t ↦ ∫ s in t..b, g s) (-g x) x := by
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hint_bx : IntervalIntegrable g volume b x :=
    ((hg.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le).symm
  have hd := (intervalIntegral.integral_hasDerivAt_right hint_bx
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hg.aestronglyMeasurable measurableSet_Icc) hnhds)
    (hg.continuousAt hnhds)).neg
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ intervalIntegral.integral_symm b t)

private lemma integral_sq_le_mul_inv_integral {a b : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hfw : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ s ∈ Icc a b, 0 < w s) :
    (∫ s in a..b, f s) ^ 2 ≤
      (∫ s in a..b, w s * (f s) ^ 2) * (∫ s in a..b, (w s)⁻¹) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hw_inv_cont : ContinuousOn (fun s ↦ (w s)⁻¹) (Icc a b) :=
    hw_cont.inv₀ fun s hs ↦ (hw_pos s hs).ne'
  have hw_inv_int : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume a b :=
    hw_inv_cont.intervalIntegrable_of_Icc hab
  let I₁ : ℝ := ∫ s in a..b, w s * (f s) ^ 2
  let I₂ : ℝ := ∫ s in a..b, (w s)⁻¹
  have hI₁_nn : 0 ≤ I₁ :=
    intervalIntegral.integral_nonneg hab fun s hs ↦ mul_nonneg (hw_pos s hs).le (sq_nonneg _)
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab⟩ hw_cont
  have hM_pos : 0 < w x_max := hw_pos x_max hx_max
  have hI₂_pos : 0 < I₂ := by
    have hlow : (b - a) * (w x_max)⁻¹ ≤ I₂ := by
      have hc_int : ∫ _ in a..b, (w x_max)⁻¹ = (b - a) * (w x_max)⁻¹ := by
        simp [smul_eq_mul]
      rw [← hc_int]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hw_inv_int
        fun s hs ↦ inv_anti₀ (hw_pos s hs) (hmax hs)
    exact lt_of_lt_of_le (mul_pos (sub_pos.2 hlt) (inv_pos.2 hM_pos)) hlow
  have hforall_eps : ∀ ε > 0, (∫ s in a..b, f s) ^ 2 ≤ (I₁ + ε) * I₂ := by
    intro ε hε
    let lam : ℝ := Real.sqrt (I₂ / (I₁ + ε))
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hI₂_pos (by linarith))
    have h1 : ∀ sign : ℝ, sign ^ 2 = 1 →
        2 * (sign * ∫ s in a..b, f s) ≤ lam * I₁ + lam⁻¹ * I₂ := by
      intro sign hsign
      have hlhs : 2 * (sign * ∫ s in a..b, f s) = ∫ s in a..b, 2 * sign * f s := by
        have hrw : (fun s ↦ 2 * sign * f s) = fun s ↦ (2 * sign) * f s := funext fun _ ↦ by ring
        rw [hrw, intervalIntegral.integral_const_mul]; ring
      have hrhs : lam * I₁ + lam⁻¹ * I₂ =
          ∫ s in a..b, (lam * (w s * (f s) ^ 2) + lam⁻¹ * (w s)⁻¹) := by
        rw [intervalIntegral.integral_add (hfw.const_mul lam) (hw_inv_int.const_mul lam⁻¹),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hlhs, hrhs]
      refine intervalIntegral.integral_mono_on hab (hf.const_mul (2 * sign))
        ((hfw.const_mul lam).add (hw_inv_int.const_mul lam⁻¹)) fun s hs ↦ ?_
      have hws : 0 < w s := hw_pos s hs
      have hsq : 0 ≤ (Real.sqrt (lam * w s) * f s -
          sign * (Real.sqrt (lam * w s))⁻¹) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (lam * w s) * f s - sign * (Real.sqrt (lam * w s))⁻¹) ^ 2 =
          lam * (w s * (f s) ^ 2) + sign ^ 2 * (lam⁻¹ * (w s)⁻¹) - 2 * sign * f s := by
        have hpos_lw : 0 < lam * w s := mul_pos hlam_pos hws
        have hne : Real.sqrt (lam * w s) ≠ 0 := (Real.sqrt_pos.2 hpos_lw).ne'
        calc
          (Real.sqrt (lam * w s) * f s - sign * (Real.sqrt (lam * w s))⁻¹) ^ 2
              = (Real.sqrt (lam * w s)) ^ 2 * (f s) ^ 2 +
                sign ^ 2 * ((Real.sqrt (lam * w s)) ^ 2)⁻¹ -
                2 * sign * f s * (Real.sqrt (lam * w s) * (Real.sqrt (lam * w s))⁻¹) := by ring
          _ = (lam * w s) * (f s) ^ 2 + sign ^ 2 * (lam * w s)⁻¹ - 2 * sign * f s * 1 := by
                rw [Real.sq_sqrt hpos_lw.le, mul_inv_cancel₀ hne]
          _ = lam * (w s * (f s) ^ 2) + sign ^ 2 * (lam⁻¹ * (w s)⁻¹) - 2 * sign * f s := by
                rw [mul_inv]; ring
      rw [hsign, one_mul] at hexp
      linarith
    have habs : 2 * |∫ s in a..b, f s| ≤ lam * (I₁ + ε) + lam⁻¹ * I₂ := by
      rcases le_total 0 (∫ s in a..b, f s) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        have := h1 1 (by norm_num)
        linarith [mul_pos hlam_pos hε]
      · rw [abs_of_nonpos hnp]
        have := h1 (-1) (by norm_num)
        linarith [mul_pos hlam_pos hε]
    have hprod : lam * (I₁ + ε) + lam⁻¹ * I₂ = 2 * Real.sqrt ((I₁ + ε) * I₂) := by
      have hpos1 : 0 < I₁ + ε := by linarith
      dsimp only [lam]
      rw [Real.sqrt_div hI₂_pos.le, inv_div, Real.sqrt_mul hpos1.le]
      have hne1 : Real.sqrt (I₁ + ε) ≠ 0 := (Real.sqrt_pos.2 hpos1).ne'
      have hne2 : Real.sqrt I₂ ≠ 0 := (Real.sqrt_pos.2 hI₂_pos).ne'
      field_simp
      rw [Real.sq_sqrt hpos1.le, Real.sq_sqrt hI₂_pos.le]
      ring
    rw [hprod] at habs
    have hle_sqrt : |∫ s in a..b, f s| ≤ Real.sqrt ((I₁ + ε) * I₂) := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
    rwa [sq_abs, Real.sq_sqrt (mul_nonneg (by linarith) hI₂_pos.le)] at hsq
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have h1 := hforall_eps (δ / (2 * I₂)) (div_pos hδ (by positivity))
  have hrw : (I₁ + δ / (2 * I₂)) * I₂ = I₁ * I₂ + δ / 2 := by
    have hne : I₂ ≠ 0 := hI₂_pos.ne'
    field_simp
  linarith

private lemma friedrichsD_left_subinterval (hμ1 : W.mu1 < 2) {u : WeightedH1Jet D W}
    (hu : u ∈ w1a0Submodule D W) {b : ℝ} (hb : b ∈ Ioo W.x1Star 1) :
    ∫ x in Ioo D.c b, (leftRep D W ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩ x) ^ 2 ≤
      W.friedrichsD1 * ∫ x in Ioo D.c 1, W.a x * (u.deriv x) ^ 2 := by
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩
  have hcb : D.c < b := W.hx1Star.1.trans_lt hb.1
  have htrL : traceLeftL D W uW = 0 := traceLeftL_eq_zero_of_mem_w1a0 hu
  have hsub_cb : Icc D.c b ⊆ D.omegaClosure \ {1} := fun _ hx ↦
    ⟨⟨hx.1, hx.2.trans (hb.2.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hx.2, hb.2]⟩
  have ha_cont_cb : ContinuousOn W.a (Icc D.c b) :=
    W.a_continuousOn.mono (hsub_cb.trans sdiff_subset)
  have ha_pos_cb : ∀ s ∈ Icc D.c b, 0 < W.a s := fun s hs ↦
    W.a_pos s (hsub_cb hs).1 (hsub_cb hs).2
  have ha_inv_cont : ContinuousOn (fun s ↦ (W.a s)⁻¹) (Icc D.c b) :=
    ha_cont_cb.inv₀ fun s hs ↦ (ha_pos_cb s hs).ne'
  have hint_w : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_w_left : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) (Ioo D.c 1) :=
    hint_w.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le)
  let H : ℝ → ℝ := fun x ↦ ∫ s in D.c..x, (W.a s)⁻¹
  have hpt : ∀ x ∈ Icc D.c b,
      (leftRep D W uW x) ^ 2 ≤ (∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2) * H x := by
    intro x hx
    rw [leftRep_def, htrL, zero_add]
    have hsub_cx : Icc D.c x ⊆ Icc D.c b := Icc_subset_Icc_right hx.2
    have hder_int : IntervalIntegrable (u.deriv : ℝ → ℝ) volume D.c x := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
      exact integrableOn_deriv_of_icc D W (hsub_cx.trans hsub_cb) uW
    have hfw_int : IntervalIntegrable (fun s ↦ W.a s * (u.deriv s) ^ 2) volume D.c x := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
      exact hint_w_left.mono_set (Ioo_subset_Ioo_right (hx.2.trans_lt hb.2).le)
    have hcs := integral_sq_le_mul_inv_integral hx.1 hder_int hfw_int
      (ha_cont_cb.mono hsub_cx) (fun s hs ↦ ha_pos_cb s (hsub_cx hs))
    have hmono : ∫ s in D.c..x, W.a s * (u.deriv s) ^ 2 ≤
        ∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2 := by
      rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set hint_w_left ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right (hx.2.trans_lt hb.2).le))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (W.a_nonneg_omegaClosure ⟨hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩)
        (sq_nonneg _)
    have hHx_nn : 0 ≤ H x :=
      intervalIntegral.integral_nonneg hx.1 fun s hs ↦
        inv_nonneg.2 (ha_pos_cb s (hsub_cx hs)).le
    exact hcs.trans (mul_le_mul_of_nonneg_right hmono hHx_nn)
  have hH_cont : ContinuousOn H (Icc D.c b) := continuousOn_primitive_left hcb.le ha_inv_cont
  have h1_sub_cont : ContinuousOn (fun s ↦ (1 - s) / W.a s) (Icc D.c b) :=
    (continuousOn_const.sub continuousOn_id).div ha_cont_cb fun s hs ↦ (ha_pos_cb s hs).ne'
  have hH_int_le : ∫ x in D.c..b, H x ≤ ∫ s in D.c..b, (1 - s) / W.a s := by
    let K : ℝ → ℝ := fun x ↦ (x - 1) * H x + ∫ s in D.c..x, (1 - s) / W.a s
    have hK_cont : ContinuousOn K (Icc D.c b) :=
      ((continuousOn_id.sub continuousOn_const).mul hH_cont).add
        (continuousOn_primitive_left hcb.le h1_sub_cont)
    have hK_deriv : ∀ x ∈ Ioo D.c b, HasDerivAt K (H x) x := by
      intro x hx
      have hH_d := hasDerivAt_primitive_left hx ha_inv_cont
      have hG_d := hasDerivAt_primitive_left hx h1_sub_cont
      exact ((((hasDerivAt_id x).sub_const 1).mul hH_d).add hG_d).congr_deriv
        (by dsimp only [H, id_eq]; rw [div_eq_mul_inv]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb.le hK_cont hK_deriv
      (hH_cont.intervalIntegrable_of_Icc hcb.le)
    have hKc : K D.c = 0 := by simp [K, H]
    have hHb_nn : 0 ≤ H b :=
      intervalIntegral.integral_nonneg hcb.le fun s hs ↦ inv_nonneg.2 (ha_pos_cb s hs).le
    have hb_np : (b - 1) * H b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hb.2]) hHb_nn
    rw [hftc, hKc, sub_zero]
    dsimp only [K]
    linarith
  have hsplit_D1 : ∫ s in D.c..b, (1 - s) / W.a s ≤ W.friedrichsD1 := by
    have h1_int1 : IntervalIntegrable (fun s ↦ (1 - s) / W.a s) volume D.c W.x1Star :=
      (h1_sub_cont.mono (Icc_subset_Icc_right hb.1.le)).intervalIntegrable_of_Icc W.hx1Star.1
    have h1_int2 : IntervalIntegrable (fun s ↦ (1 - s) / W.a s) volume W.x1Star b :=
      (h1_sub_cont.mono (Icc_subset_Icc_left W.hx1Star.1)).intervalIntegrable_of_Icc hb.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int1 h1_int2,
      DegenerateWeight.friedrichsD1_def]
    have hpart1 : ∫ s in D.c..W.x1Star, (1 - s) / W.a s ≤
        (W.x1Star - D.c) * (2 - W.x1Star - D.c) / (2 * W.minLeft) := by
      have hmono1 : ∫ s in D.c..W.x1Star, (1 - s) / W.a s ≤
          ∫ s in D.c..W.x1Star, (1 - s) / W.minLeft := by
        refine intervalIntegral.integral_mono_on W.hx1Star.1 h1_int1
          (((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _) fun s hs ↦ ?_
        have h1s : 0 ≤ 1 - s := by linarith [hs.2, W.hx1Star.2]
        exact div_le_div_of_nonneg_left h1s W.minLeft_pos (W.minLeft_le hs)
      have hlin_int : ∫ s in D.c..W.x1Star, (1 - s) / W.minLeft =
          (W.x1Star - D.c) * (2 - W.x1Star - D.c) / (2 * W.minLeft) := by
        let P : ℝ → ℝ := fun s ↦ (s - s * s / 2) / W.minLeft
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := D.c) (b := W.x1Star) (f := P) (f' := fun s ↦ (1 - s) / W.minLeft)
          (fun s _ ↦ (((hasDerivAt_id s).sub
            (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2)).div_const
            W.minLeft).congr_deriv (by dsimp only [id_eq]; ring))
          (((continuous_const.sub continuous_id).div_const _).intervalIntegrable D.c W.x1Star)
        rw [hftc]; dsimp only [P]; field_simp [W.minLeft_pos.ne']; ring
      exact hmono1.trans_eq hlin_int
    have hpart2 : ∫ s in W.x1Star..b, (1 - s) / W.a s ≤
        (1 - W.x1Star) ^ 2 / (W.a W.x1Star * (2 - W.mu1)) := by
      let C₁ : ℝ := (1 - W.x1Star) ^ W.mu1 / W.a W.x1Star
      have hpow_cont : ContinuousOn (fun s ↦ C₁ * (1 - s) ^ (1 - W.mu1)) (Icc W.x1Star b) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hb.2]))
      have hmono2 : ∫ s in W.x1Star..b, (1 - s) / W.a s ≤
          ∫ s in W.x1Star..b, C₁ * (1 - s) ^ (1 - W.mu1) := by
        refine intervalIntegral.integral_mono_on hb.1.le h1_int2
          (hpow_cont.intervalIntegrable_of_Icc hb.1.le) fun s hs ↦ ?_
        have h1s : 0 < 1 - s := by linarith [hs.2, hb.2]
        have ha_s : 0 < W.a s := ha_pos_cb s ⟨W.hx1Star.1.trans hs.1, hs.2⟩
        have hge := W.ge_star_left_rpow ⟨hs.1, hs.2.trans hb.2.le⟩
        rw [Real.div_rpow h1s.le (sub_pos.2 W.hx1Star.2).le] at hge
        rw [div_le_iff₀ ha_s]
        have hrw : C₁ * (1 - s) ^ (1 - W.mu1) * W.a s =
            ((1 - W.x1Star) ^ W.mu1 / W.a W.x1Star) * (1 - s) * (1 - s) ^ (-W.mu1) * W.a s := by
          have hp : (1 - s) ^ (1 - W.mu1) = (1 - s) * (1 - s) ^ (-W.mu1) := by
            rw [show (1 - W.mu1 : ℝ) = 1 + (-W.mu1) by ring, Real.rpow_add h1s, Real.rpow_one]
          dsimp only [C₁]; rw [hp]; ring
        rw [hrw]
        have h1 : W.a W.x1Star * (1 - s) ^ W.mu1 ≤ (1 - W.x1Star) ^ W.mu1 * W.a s := by
          have hp_pos : 0 < (1 - W.x1Star) ^ W.mu1 := Real.rpow_pos_of_pos (sub_pos.2 W.hx1Star.2) _
          have hmul0 := mul_le_mul_of_nonneg_right hge hp_pos.le
          have hsimp : W.a W.x1Star * ((1 - s) ^ W.mu1 / (1 - W.x1Star) ^ W.mu1) *
              (1 - W.x1Star) ^ W.mu1 = W.a W.x1Star * (1 - s) ^ W.mu1 := by
            field_simp [hp_pos.ne']
          have hrhs0 : W.a s * (1 - W.x1Star) ^ W.mu1 = (1 - W.x1Star) ^ W.mu1 * W.a s :=
            mul_comm _ _
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (inv_nonneg.2 W.a_x1Star_pos.le)
            (mul_nonneg h1s.le (Real.rpow_nonneg h1s.le (-W.mu1))))
        have hlhs : W.a W.x1Star * (1 - s) ^ W.mu1 *
            ((W.a W.x1Star)⁻¹ * ((1 - s) * (1 - s) ^ (-W.mu1))) = 1 - s := by
          have hcanc : (1 - s) ^ W.mu1 * (1 - s) ^ (-W.mu1) = 1 := by
            rw [← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero]
          calc
            W.a W.x1Star * (1 - s) ^ W.mu1 *
                ((W.a W.x1Star)⁻¹ * ((1 - s) * (1 - s) ^ (-W.mu1)))
                = (W.a W.x1Star * (W.a W.x1Star)⁻¹) *
                  ((1 - s) ^ W.mu1 * (1 - s) ^ (-W.mu1)) * (1 - s) := by ring
            _ = 1 * 1 * (1 - s) := by rw [mul_inv_cancel₀ W.a_x1Star_pos.ne', hcanc]
            _ = 1 - s := by ring
        rw [hlhs] at hmul
        exact hmul.trans_eq (by ring)
      let Q : ℝ → ℝ := fun s ↦ -C₁ * (1 - s) ^ (2 - W.mu1) / (2 - W.mu1)
      have hQ_cont : ContinuousOn Q (Icc W.x1Star b) :=
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hb.2]))).div_const
          _
      have hQ_deriv : ∀ s ∈ Ioo W.x1Star b, HasDerivAt Q (C₁ * (1 - s) ^ (1 - W.mu1)) s := by
        intro s hs
        have h1s : 0 < 1 - s := by linarith [hs.2, hb.2]
        have hd := (((Real.hasDerivAt_rpow_const (p := 2 - W.mu1) (Or.inl h1s.ne')).comp s
          ((hasDerivAt_id s).const_sub 1)).const_mul (-C₁)).div_const (2 - W.mu1)
        refine hd.congr_deriv ?_
        have hne : 2 - W.mu1 ≠ 0 := (sub_pos.2 hμ1).ne'
        have hexp : 2 - W.mu1 - 1 = 1 - W.mu1 := by ring
        rw [hexp]; field_simp [hne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hQ_cont hQ_deriv
        (hpow_cont.intervalIntegrable_of_Icc hb.1.le)
      have hQb_le : Q b - Q W.x1Star ≤ C₁ * (1 - W.x1Star) ^ (2 - W.mu1) / (2 - W.mu1) := by
        dsimp only [Q]
        have hC₁_nn : 0 ≤ C₁ :=
          div_nonneg (Real.rpow_nonneg (sub_pos.2 W.hx1Star.2).le _) W.a_x1Star_pos.le
        have hterm_nn : 0 ≤ C₁ * (1 - b) ^ (2 - W.mu1) / (2 - W.mu1) :=
          div_nonneg (mul_nonneg hC₁_nn (Real.rpow_nonneg (sub_pos.2 hb.2).le _)) (sub_pos.2 hμ1).le
        have hrw : -C₁ * (1 - b) ^ (2 - W.mu1) / (2 - W.mu1) -
            (-C₁ * (1 - W.x1Star) ^ (2 - W.mu1) / (2 - W.mu1)) =
            C₁ * (1 - W.x1Star) ^ (2 - W.mu1) / (2 - W.mu1) -
              C₁ * (1 - b) ^ (2 - W.mu1) / (2 - W.mu1) := by ring
        rw [hrw]; linarith
      have hsimp : C₁ * (1 - W.x1Star) ^ (2 - W.mu1) / (2 - W.mu1) =
          (1 - W.x1Star) ^ 2 / (W.a W.x1Star * (2 - W.mu1)) := by
        dsimp only [C₁]
        have h1x : 0 < 1 - W.x1Star := sub_pos.2 W.hx1Star.2
        have hp : (1 - W.x1Star) ^ W.mu1 * (1 - W.x1Star) ^ (2 - W.mu1) = (1 - W.x1Star) ^ 2 := by
          rw [← Real.rpow_add h1x, show W.mu1 + (2 - W.mu1) = 2 by ring, Real.rpow_two]
        rw [div_mul_eq_mul_div, hp, div_div]
      exact hmono2.trans ((hftc.le.trans hQb_le).trans_eq hsimp)
    exact add_le_add hpart1 hpart2
  have hcont_u : ContinuousOn (leftRep D W uW) (Icc D.c b) :=
    (leftRep_continuousOn D W uW).mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hint_u2 : ∫ x in Ioo D.c b, (leftRep D W uW x) ^ 2 ≤
      (∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2) * ∫ x in D.c..b, H x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcb.le,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hcb.le
      ((hcont_u.pow 2).intervalIntegrable_of_Icc hcb.le)
      ((hH_cont.intervalIntegrable_of_Icc hcb.le).const_mul _) hpt
  have hder_nn : 0 ≤ ∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (W.a_nonneg_omegaClosure ⟨hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩) (sq_nonneg _)
  calc
    ∫ x in Ioo D.c b, (leftRep D W uW x) ^ 2
        ≤ (∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2) * ∫ x in D.c..b, H x := hint_u2
    _ ≤ (∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2) * W.friedrichsD1 :=
        mul_le_mul_of_nonneg_left (hH_int_le.trans hsplit_D1) hder_nn
    _ = W.friedrichsD1 * ∫ s in Ioo D.c 1, W.a s * (u.deriv s) ^ 2 := mul_comm _ _

private lemma friedrichsD_right_subinterval (hμ2 : W.mu2 < 2) {u : WeightedH1Jet D W}
    (hu : u ∈ w1a0Submodule D W) {a : ℝ} (ha : a ∈ Ioo 1 W.x2Star) :
    ∫ x in Ioo a D.d, (rightRep D W ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩ x) ^ 2 ≤
      W.friedrichsD2 * ∫ x in Ioo 1 D.d, W.a x * (u.deriv x) ^ 2 := by
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu⟩
  have had : a < D.d := ha.2.trans_le W.hx2Star.2
  have htrR : traceRightL D W uW = 0 := traceRightL_eq_zero_of_mem_w1a0 hu
  have hsub_ad : Icc a D.d ⊆ D.omegaClosure \ {1} := fun _ hx ↦
    ⟨⟨(D.hc_lt_one.le.trans ha.1.le).trans hx.1, hx.2⟩, fun h ↦ by linarith [h ▸ hx.1, ha.1]⟩
  have ha_cont_ad : ContinuousOn W.a (Icc a D.d) :=
    W.a_continuousOn.mono (hsub_ad.trans sdiff_subset)
  have ha_pos_ad : ∀ s ∈ Icc a D.d, 0 < W.a s := fun s hs ↦
    W.a_pos s (hsub_ad hs).1 (hsub_ad hs).2
  have ha_inv_cont : ContinuousOn (fun s ↦ (W.a s)⁻¹) (Icc a D.d) :=
    ha_cont_ad.inv₀ fun s hs ↦ (ha_pos_ad s hs).ne'
  have hint_w : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_w_right : IntegrableOn (fun s ↦ W.a s * (u.deriv s) ^ 2) (Ioo 1 D.d) :=
    hint_w.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le)
  let H : ℝ → ℝ := fun x ↦ ∫ s in x..D.d, (W.a s)⁻¹
  have hpt : ∀ x ∈ Icc a D.d,
      (rightRep D W uW x) ^ 2 ≤ (∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2) * H x := by
    intro x hx
    rw [rightRep_def, htrR, zero_sub, neg_sq]
    have hsub_xd : Icc x D.d ⊆ Icc a D.d := Icc_subset_Icc_left hx.1
    have hder_int : IntervalIntegrable (u.deriv : ℝ → ℝ) volume x D.d := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2]
      exact integrableOn_deriv_of_icc D W (hsub_xd.trans hsub_ad) uW
    have hfw_int : IntervalIntegrable (fun s ↦ W.a s * (u.deriv s) ^ 2) volume x D.d := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2]
      exact hint_w_right.mono_set (Ioo_subset_Ioo_left (ha.1.trans_le hx.1).le)
    have hcs := integral_sq_le_mul_inv_integral hx.2 hder_int hfw_int
      (ha_cont_ad.mono hsub_xd) (fun s hs ↦ ha_pos_ad s (hsub_xd hs))
    have hmono : ∫ s in x..D.d, W.a s * (u.deriv s) ^ 2 ≤
        ∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2 := by
      rw [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set hint_w_right ?_
        (Eventually.of_forall (Ioo_subset_Ioo_left (ha.1.trans_le hx.1).le))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (W.a_nonneg_omegaClosure ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le⟩)
        (sq_nonneg _)
    have hHx_nn : 0 ≤ H x :=
      intervalIntegral.integral_nonneg hx.2 fun s hs ↦
        inv_nonneg.2 (ha_pos_ad s (hsub_xd hs)).le
    exact hcs.trans (mul_le_mul_of_nonneg_right hmono hHx_nn)
  have hH_cont : ContinuousOn H (Icc a D.d) := continuousOn_primitive_right had.le ha_inv_cont
  have hs1_cont : ContinuousOn (fun s ↦ (s - 1) / W.a s) (Icc a D.d) :=
    (continuousOn_id.sub continuousOn_const).div ha_cont_ad fun s hs ↦ (ha_pos_ad s hs).ne'
  have hH_int_le : ∫ x in a..D.d, H x ≤ ∫ s in a..D.d, (s - 1) / W.a s := by
    let K : ℝ → ℝ := fun x ↦ (x - 1) * H x - ∫ s in x..D.d, (s - 1) / W.a s
    have hK_cont : ContinuousOn K (Icc a D.d) :=
      ((continuousOn_id.sub continuousOn_const).mul hH_cont).sub
        (continuousOn_primitive_right had.le hs1_cont)
    have hK_deriv : ∀ x ∈ Ioo a D.d, HasDerivAt K (H x) x := by
      intro x hx
      have hH_d := hasDerivAt_primitive_right hx ha_inv_cont
      have hG_d := hasDerivAt_primitive_right hx hs1_cont
      exact ((((hasDerivAt_id x).sub_const 1).mul hH_d).sub hG_d).congr_deriv
        (by dsimp only [H, id_eq]; rw [div_eq_mul_inv]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le had.le hK_cont hK_deriv
      (hH_cont.intervalIntegrable_of_Icc had.le)
    have hKd : K D.d = 0 := by simp [K, H]
    have hHa_nn : 0 ≤ H a :=
      intervalIntegral.integral_nonneg had.le fun s hs ↦ inv_nonneg.2 (ha_pos_ad s hs).le
    have ha_nn : 0 ≤ (a - 1) * H a := mul_nonneg (by linarith [ha.1]) hHa_nn
    rw [hftc, hKd, zero_sub]
    dsimp only [K]
    linarith
  have hsplit_D2 : ∫ s in a..D.d, (s - 1) / W.a s ≤ W.friedrichsD2 := by
    have h1_int1 : IntervalIntegrable (fun s ↦ (s - 1) / W.a s) volume a W.x2Star :=
      (hs1_cont.mono (Icc_subset_Icc_right W.hx2Star.2)).intervalIntegrable_of_Icc ha.2.le
    have h1_int2 : IntervalIntegrable (fun s ↦ (s - 1) / W.a s) volume W.x2Star D.d :=
      (hs1_cont.mono (Icc_subset_Icc_left ha.2.le)).intervalIntegrable_of_Icc W.hx2Star.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int1 h1_int2,
      DegenerateWeight.friedrichsD2_def, add_comm]
    have hpart2 : ∫ s in W.x2Star..D.d, (s - 1) / W.a s ≤
        (D.d - W.x2Star) * (D.d + W.x2Star - 2) / (2 * W.minRight) := by
      have hmono2 : ∫ s in W.x2Star..D.d, (s - 1) / W.a s ≤
          ∫ s in W.x2Star..D.d, (s - 1) / W.minRight := by
        refine intervalIntegral.integral_mono_on W.hx2Star.2 h1_int2
          (((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _) fun s hs ↦ ?_
        have hs1 : 0 ≤ s - 1 := by linarith [hs.1, W.hx2Star.1]
        exact div_le_div_of_nonneg_left hs1 W.minRight_pos (W.minRight_le hs)
      have hlin_int : ∫ s in W.x2Star..D.d, (s - 1) / W.minRight =
          (D.d - W.x2Star) * (D.d + W.x2Star - 2) / (2 * W.minRight) := by
        let P : ℝ → ℝ := fun s ↦ (s * s / 2 - s) / W.minRight
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := W.x2Star) (b := D.d) (f := P) (f' := fun s ↦ (s - 1) / W.minRight)
          (fun s _ ↦ (((((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2).sub
            (hasDerivAt_id s)).div_const W.minRight).congr_deriv (by dsimp only [id_eq]; ring))
          (((continuous_id.sub continuous_const).div_const _).intervalIntegrable W.x2Star D.d)
        rw [hftc]; dsimp only [P]; field_simp [W.minRight_pos.ne']; ring
      exact hmono2.trans_eq hlin_int
    have hpart1 : ∫ s in a..W.x2Star, (s - 1) / W.a s ≤
        (W.x2Star - 1) ^ 2 / (W.a W.x2Star * (2 - W.mu2)) := by
      let C₂ : ℝ := (W.x2Star - 1) ^ W.mu2 / W.a W.x2Star
      have hpow_cont : ContinuousOn (fun s ↦ C₂ * (s - 1) ^ (1 - W.mu2)) (Icc a W.x2Star) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
          Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1, ha.1]))
      have hmono1 : ∫ s in a..W.x2Star, (s - 1) / W.a s ≤
          ∫ s in a..W.x2Star, C₂ * (s - 1) ^ (1 - W.mu2) := by
        refine intervalIntegral.integral_mono_on ha.2.le h1_int1
          (hpow_cont.intervalIntegrable_of_Icc ha.2.le) fun s hs ↦ ?_
        have hs1 : 0 < s - 1 := by linarith [hs.1, ha.1]
        have ha_s : 0 < W.a s := ha_pos_ad s ⟨hs.1, hs.2.trans W.hx2Star.2⟩
        have hge := W.ge_star_right_rpow ⟨ha.1.le.trans hs.1, hs.2⟩
        rw [Real.div_rpow hs1.le (sub_pos.2 W.hx2Star.1).le] at hge
        rw [div_le_iff₀ ha_s]
        have hrw : C₂ * (s - 1) ^ (1 - W.mu2) * W.a s =
            ((W.x2Star - 1) ^ W.mu2 / W.a W.x2Star) * (s - 1) * (s - 1) ^ (-W.mu2) * W.a s := by
          have hp : (s - 1) ^ (1 - W.mu2) = (s - 1) * (s - 1) ^ (-W.mu2) := by
            rw [show (1 - W.mu2 : ℝ) = 1 + (-W.mu2) by ring, Real.rpow_add hs1, Real.rpow_one]
          dsimp only [C₂]; rw [hp]; ring
        rw [hrw]
        have h1 : W.a W.x2Star * (s - 1) ^ W.mu2 ≤ (W.x2Star - 1) ^ W.mu2 * W.a s := by
          have hp_pos : 0 < (W.x2Star - 1) ^ W.mu2 := Real.rpow_pos_of_pos (sub_pos.2 W.hx2Star.1) _
          have hmul0 := mul_le_mul_of_nonneg_right hge hp_pos.le
          have hsimp : W.a W.x2Star * ((s - 1) ^ W.mu2 / (W.x2Star - 1) ^ W.mu2) *
              (W.x2Star - 1) ^ W.mu2 = W.a W.x2Star * (s - 1) ^ W.mu2 := by
            field_simp [hp_pos.ne']
          have hrhs0 : W.a s * (W.x2Star - 1) ^ W.mu2 = (W.x2Star - 1) ^ W.mu2 * W.a s :=
            mul_comm _ _
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (inv_nonneg.2 W.a_x2Star_pos.le)
            (mul_nonneg hs1.le (Real.rpow_nonneg hs1.le (-W.mu2))))
        have hlhs : W.a W.x2Star * (s - 1) ^ W.mu2 *
            ((W.a W.x2Star)⁻¹ * ((s - 1) * (s - 1) ^ (-W.mu2))) = s - 1 := by
          have hcanc : (s - 1) ^ W.mu2 * (s - 1) ^ (-W.mu2) = 1 := by
            rw [← Real.rpow_add hs1, add_neg_cancel, Real.rpow_zero]
          calc
            W.a W.x2Star * (s - 1) ^ W.mu2 *
                ((W.a W.x2Star)⁻¹ * ((s - 1) * (s - 1) ^ (-W.mu2)))
                = (W.a W.x2Star * (W.a W.x2Star)⁻¹) *
                  ((s - 1) ^ W.mu2 * (s - 1) ^ (-W.mu2)) * (s - 1) := by ring
            _ = 1 * 1 * (s - 1) := by rw [mul_inv_cancel₀ W.a_x2Star_pos.ne', hcanc]
            _ = s - 1 := by ring
        rw [hlhs] at hmul
        exact hmul.trans_eq (by ring)
      let Q : ℝ → ℝ := fun s ↦ C₂ * (s - 1) ^ (2 - W.mu2) / (2 - W.mu2)
      have hQ_cont : ContinuousOn Q (Icc a W.x2Star) :=
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun s hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1, ha.1]))).div_const
          _
      have hQ_deriv : ∀ s ∈ Ioo a W.x2Star, HasDerivAt Q (C₂ * (s - 1) ^ (1 - W.mu2)) s := by
        intro s hs
        have hs1 : 0 < s - 1 := by linarith [hs.1, ha.1]
        have hd := (((Real.hasDerivAt_rpow_const (p := 2 - W.mu2) (Or.inl hs1.ne')).comp s
          ((hasDerivAt_id s).sub_const 1)).const_mul C₂).div_const (2 - W.mu2)
        refine hd.congr_deriv ?_
        have hne : 2 - W.mu2 ≠ 0 := (sub_pos.2 hμ2).ne'
        have hexp : 2 - W.mu2 - 1 = 1 - W.mu2 := by ring
        rw [hexp]; field_simp [hne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hQ_cont hQ_deriv
        (hpow_cont.intervalIntegrable_of_Icc ha.2.le)
      have hQa_le : Q W.x2Star - Q a ≤ C₂ * (W.x2Star - 1) ^ (2 - W.mu2) / (2 - W.mu2) := by
        dsimp only [Q]
        have hC₂_nn : 0 ≤ C₂ :=
          div_nonneg (Real.rpow_nonneg (sub_pos.2 W.hx2Star.1).le _) W.a_x2Star_pos.le
        have hterm_nn : 0 ≤ C₂ * (a - 1) ^ (2 - W.mu2) / (2 - W.mu2) :=
          div_nonneg (mul_nonneg hC₂_nn (Real.rpow_nonneg (sub_pos.2 ha.1).le _)) (sub_pos.2 hμ2).le
        linarith
      have hsimp : C₂ * (W.x2Star - 1) ^ (2 - W.mu2) / (2 - W.mu2) =
          (W.x2Star - 1) ^ 2 / (W.a W.x2Star * (2 - W.mu2)) := by
        dsimp only [C₂]
        have hx2 : 0 < W.x2Star - 1 := sub_pos.2 W.hx2Star.1
        have hp : (W.x2Star - 1) ^ W.mu2 * (W.x2Star - 1) ^ (2 - W.mu2) = (W.x2Star - 1) ^ 2 := by
          rw [← Real.rpow_add hx2, show W.mu2 + (2 - W.mu2) = 2 by ring, Real.rpow_two]
        rw [div_mul_eq_mul_div, hp, div_div]
      exact hmono1.trans ((hftc.le.trans hQa_le).trans_eq hsimp)
    exact add_le_add hpart2 hpart1
  have hcont_u : ContinuousOn (rightRep D W uW) (Icc a D.d) :=
    (rightRep_continuousOn D W uW).mono fun _ hx ↦ ⟨ha.1.trans_le hx.1, hx.2⟩
  have hint_u2 : ∫ x in Ioo a D.d, (rightRep D W uW x) ^ 2 ≤
      (∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2) * ∫ x in a..D.d, H x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le had.le,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on had.le
      ((hcont_u.pow 2).intervalIntegrable_of_Icc had.le)
      ((hH_cont.intervalIntegrable_of_Icc had.le).const_mul _) hpt
  have hder_nn : 0 ≤ ∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (W.a_nonneg_omegaClosure ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le⟩) (sq_nonneg _)
  calc
    ∫ x in Ioo a D.d, (rightRep D W uW x) ^ 2
        ≤ (∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2) * ∫ x in a..D.d, H x := hint_u2
    _ ≤ (∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2) * W.friedrichsD2 :=
        mul_le_mul_of_nonneg_left (hH_int_le.trans hsplit_D2) hder_nn
    _ = W.friedrichsD2 * ∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2 := mul_comm _ _

/-- Squared first Friedrichs inequality (`Prop 1.0b`, `(2.2.a)` squared) under `μ_{1,a} < 2` and
`μ_{2,a} < 2`. -/
theorem norm_value_sq_le_friedrichsD_sq_mul_norm_deriv_sq (V : V1a0Space D W)
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ^ 2 ≤ W.friedrichsD ^ 2 * ‖u.deriv‖ ^ 2 := by
  have hu0 : u ∈ w1a0Submodule D W := V.le_w1a0 hu
  let uW : W1a D W := ⟨u, w1a0Submodule_le_w1aSubmodule hu0⟩
  rw [WeightedH1Jet.norm_value_sq_eq_integral, WeightedH1Jet.norm_deriv_sq_eq_integral,
    W.friedrichsD_sq hμ1]
  have hint_val : IntegrableOn (fun x ↦ (u.value x) ^ 2) D.omega :=
    (Lp.memLp u.value).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_der : IntegrableOn (fun x ↦ W.a x * (u.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  rw [integral_omega_eq_add_halves hint_val, integral_omega_eq_add_halves hint_der, mul_add]
  have haeL : (fun x ↦ (u.value x) ^ 2) =ᵐ[volume.restrict (Ioo D.c 1)]
      fun x ↦ (leftRep D W uW x) ^ 2 :=
    (leftRep_ae_eq_value D W uW).symm.mono fun _ hx ↦ congrArg (· ^ 2) hx
  have haeR : (fun x ↦ (u.value x) ^ 2) =ᵐ[volume.restrict (Ioo 1 D.d)]
      fun x ↦ (rightRep D W uW x) ^ 2 :=
    (rightRep_ae_eq_value D W uW).symm.mono fun _ hx ↦ congrArg (· ^ 2) hx
  have hderL_nn : 0 ≤ ∫ x in Ioo D.c 1, W.a x * (u.deriv x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (W.a_nonneg_omegaClosure ⟨hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩) (sq_nonneg _)
  have hderR_nn : 0 ≤ ∫ s in Ioo 1 D.d, W.a s * (u.deriv s) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (W.a_nonneg_omegaClosure ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le⟩) (sq_nonneg _)
  have hL : ∫ x in Ioo D.c 1, (u.value x) ^ 2 ≤
      max W.friedrichsD1 W.friedrichsD2 * ∫ x in Ioo D.c 1, W.a x * (u.deriv x) ^ 2 := by
    rw [integral_congr_ae haeL]
    refine (integral_Ioo_left_le_of_subintervals W.hx1Star.2
      ((hint_val.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le)).congr haeL)
      (fun _ _ ↦ sq_nonneg _) fun b hb ↦ friedrichsD_left_subinterval hμ1 hu0 hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hderL_nn)
  have hR : ∫ x in Ioo 1 D.d, (u.value x) ^ 2 ≤
      max W.friedrichsD1 W.friedrichsD2 * ∫ x in Ioo 1 D.d, W.a x * (u.deriv x) ^ 2 := by
    rw [integral_congr_ae haeR]
    refine (integral_Ioo_right_le_of_subintervals W.hx2Star.1
      ((hint_val.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le)).congr haeR)
      (fun _ _ ↦ sq_nonneg _) fun a ha ↦ friedrichsD_right_subinterval hμ2 hu0 ha).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hderR_nn)
  exact add_le_add hL hR

/-- Lemma `Prop 1.0b` (`(2.2.a)`, `main.tex:301-318`): under `μ_{1,a} < 2` and `μ_{2,a} < 2`,
`‖u‖_{L²(Ω)} ≤ D_a ‖u'‖_{L²(Ω, a dx)}` for all `u ∈ V¹_{a,0}(Ω)`. -/
theorem norm_value_le_friedrichsD_mul_norm_deriv (V : V1a0Space D W)
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ≤ W.friedrichsD * ‖u.deriv‖ := by
  have hsq := norm_value_sq_le_friedrichsD_sq_mul_norm_deriv_sq V hμ1 hμ2 hu
  rw [← mul_pow] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (W.friedrichsD_pos hμ1).le (norm_nonneg _))] at hsqrt

/-- Theorem `Th 2.0.1` (`(1.0.1ddd)`, Friedrichs's inequality, `main.tex:445-454`):
under `μ_{1,a} < 2` and `μ_{2,a} < 2`,
`‖u‖_{L²(Ω)} ≤ min{D_a, C_a} ‖u'‖_{L²(Ω, a dx)} = min{max{√D_{1,a}, √D_{2,a}}, C_a} ‖u'‖_{L²(a)}`
for every `u ∈ V¹_{a,0}(Ω)`. -/
theorem norm_value_le_min_friedrichs (V : V1a0Space D W)
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2)
    {u : WeightedH1Jet D W} (hu : u ∈ V.submodule) :
    ‖u.value‖ ≤ min W.friedrichsD W.friedrichsC * ‖u.deriv‖ ∧
      min W.friedrichsD W.friedrichsC =
        min (max (Real.sqrt W.friedrichsD1) (Real.sqrt W.friedrichsD2)) W.friedrichsC := by
  refine ⟨?_, by rw [W.friedrichsD_eq_max_sqrt]⟩
  rcases le_total W.friedrichsD W.friedrichsC with h | h
  · rw [min_eq_left h]
    exact norm_value_le_friedrichsD_mul_norm_deriv V hμ1 hμ2 hu
  · rw [min_eq_right h]
    exact norm_value_le_friedrichsC_mul_norm_deriv V hu

end Prop10b

end Papers.arxiv_2103_08260
