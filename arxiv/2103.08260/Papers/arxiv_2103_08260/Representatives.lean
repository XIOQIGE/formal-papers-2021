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

public import Papers.arxiv_2103_08260.SpaceTraces
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Canonical Continuous Representatives on `[c, 1)` and `(1, d]`

This module defines canonical continuous representatives `leftRep` on `Ω₁ = [c, 1)` and
`rightRep` on `Ω₂ = (1, d]` for every element `u ∈ W¹_a(Ω)` by integrating its weak derivative from
the boundary traces `traceLeftL` and `traceRightL`. It establishes agreement with the local
`W^{1,2}` interval representatives on `[a, b] ⊆ Ω̄ \ {1}`, continuity on `Ω₁` and `Ω₂`, almost
everywhere equality with `u` on `Ω`, agreement with smooth functions `C^∞(Ω̄)`, linearity on `Ω₁`
and `Ω₂`, local `L¹`-integrability of `u_x`, absolute continuity on compact subintervals away from
`1`, almost everywhere differentiability, and integration by parts.

## Main declarations

* `Papers.«arxiv-2103.08260».leftRep`, `Papers.«arxiv-2103.08260».rightRep`: canonical continuous
  representatives on `[c, 1)` and `(1, d]`.
* `Papers.«arxiv-2103.08260».leftRep_continuousOn`,
  `Papers.«arxiv-2103.08260».rightRep_continuousOn`: continuity on `D.omega1` and `D.omega2`.
* `Papers.«arxiv-2103.08260».leftRep_ae_eq_value`,
  `Papers.«arxiv-2103.08260».rightRep_ae_eq_value`,
  `Papers.«arxiv-2103.08260».piecewiseRep_ae_eq_value`: almost-everywhere agreement with `u.value`.
* `Papers.«arxiv-2103.08260».integrableOn_deriv_of_icc`: local integrability of `u.deriv` on
  `(a, b)` for `[a, b] ⊆ Ω̄ \ {1}`.
* `Papers.«arxiv-2103.08260».leftRep_absolutelyContinuousOnInterval`,
  `Papers.«arxiv-2103.08260».rightRep_absolutelyContinuousOnInterval`: absolute continuity on
  compact subintervals of `[c, 1)` and `(1, d]`.
* `Papers.«arxiv-2103.08260».ae_hasDerivAt_leftRep`,
  `Papers.«arxiv-2103.08260».ae_hasDerivAt_rightRep`: almost-everywhere classical differentiability
  with derivative `u.deriv`.
* `Papers.«arxiv-2103.08260».integral_leftRep_mul_deriv_eq_sub`,
  `Papers.«arxiv-2103.08260».integral_rightRep_mul_deriv_eq_sub`: integration by parts on
  subintervals of `[c, 1)` and `(1, d]`.

## Source correspondence

* `main.tex`:
  * Section 1 continuous representatives on `Ω̄ \ {1}` and boundary evaluation (lines 147–158).
  * Fundamental theorem representation `u(x) = u(c) + \int_c^x u'(s)\,ds` and
    `u(x) = u(d) - \int_x^d u'(s)\,ds`, plus integration by parts on `[c, x]` and `[x, d]`
    (lines 320–362, 389–435).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

section Helpers

variable (D : SpatialDomain) (W : DegenerateWeight D)

private lemma ioo_subset_omega0_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1}) :
    Ioo a b ⊆ D.omega0 := by
  intro x hx
  have hx_cc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hmem := hsub hx_cc
  have hle : a ≤ b := le_of_lt (lt_trans hx.1 hx.2)
  have hac : D.c ≤ a := (hsub (left_mem_Icc.2 hle)).1.1
  have hbd : b ≤ D.d := (hsub (right_mem_Icc.2 hle)).1.2
  exact ⟨⟨lt_of_le_of_lt hac hx.1, lt_of_lt_of_le hx.2 hbd⟩, hmem.2⟩

private lemma icc_left_subset_sdiff {b : ℝ} (hb1 : b < 1) :
    Icc D.c b ⊆ D.omegaClosure \ {1} := fun _ hx ↦
  ⟨⟨hx.1, hx.2.trans (hb1.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hx.2]⟩

private lemma icc_right_subset_sdiff {a : ℝ} (ha1 : 1 < a) :
    Icc a D.d ⊆ D.omegaClosure \ {1} := fun _ hx ↦
  ⟨⟨(D.hc_lt_one.le.trans ha1.le).trans hx.1, hx.2⟩, fun h ↦ by linarith [h ▸ hx.1]⟩

private lemma exists_right_endpoint_omega1 {x : ℝ} (hx : x ∈ D.omega1) :
    ∃ b : ℝ, x < b ∧ D.c < b ∧ b < 1 ∧ Icc D.c b ⊆ D.omegaClosure \ {1} := by
  let b : ℝ := (x + 1) / 2
  have hxb : x < b := by dsimp only [b]; linarith [hx.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hx.2]
  exact ⟨b, hxb, hx.1.trans_lt hxb, hb1, icc_left_subset_sdiff D hb1⟩

private lemma exists_left_endpoint_omega2 {x : ℝ} (hx : x ∈ D.omega2) :
    ∃ a : ℝ, 1 < a ∧ a < x ∧ a < D.d ∧ Icc a D.d ⊆ D.omegaClosure \ {1} := by
  let a : ℝ := (1 + x) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  exact ⟨a, ha1, hax, hax.trans_le hx.2, icc_right_subset_sdiff D ha1⟩

/-- Local integrability of the weak derivative `u_x` on `(a, b)` for `[a, b] ⊆ Ω̄ \ {1}`. -/
lemma integrableOn_deriv_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1})
    (u : W1a D W) :
    IntegrableOn ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) (Ioo a b) := by
  obtain ⟨m, hm, hmle⟩ := W.exists_lower_bound_of_compact isCompact_Icc hsub
  have hsub_omega : Ioo a b ⊆ D.omega :=
    (ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega
  have hmem : MemLp ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) 2 (weightedMeasure D W) :=
    Lp.memLp _
  have hmeas : AEStronglyMeasurable ((u : WeightedH1Jet D W).deriv : ℝ → ℝ)
      (volume.restrict (Ioo a b)) :=
    (hmem.aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)).mono_measure
      (Measure.restrict_mono hsub_omega le_rfl)
  have hmem2 : MemLp ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
    refine (memLp_two_iff_integrable_sq hmeas).2 ?_
    have hint_w : IntegrableOn
        (fun x ↦ W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) D.omega := by
      rw [← integrable_weightedMeasure_iff]
      exact hmem.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp)
    have hint_sub : IntegrableOn
        (fun x ↦ m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2)) (Ioo a b) :=
      (hint_w.mono_set hsub_omega).const_mul m⁻¹
    refine hint_sub.mono' (hmeas.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 1 ≤ m⁻¹ * W.a x := by
      rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
      exact hmle x (Ioo_subset_Icc_self hx)
    calc
      ((u : WeightedH1Jet D W).deriv x) ^ 2
          = 1 * ((u : WeightedH1Jet D W).deriv x) ^ 2 := (one_mul _).symm
      _ ≤ (m⁻¹ * W.a x) * ((u : WeightedH1Jet D W).deriv x) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) := mul_assoc _ _ _
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact hmem2.integrable one_le_two

private lemma intervalIntegrable_deriv_of_icc {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ D.omegaClosure \ {1}) (u : W1a D W) :
    IntervalIntegrable ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_deriv_of_icc D W hsub u)

end Helpers

/-! ### Canonical continuous representatives on `Ω₁ = [c, 1)` and `Ω₂ = (1, d]` -/

section Representatives

variable (D : SpatialDomain) (W : DegenerateWeight D)

/-- Canonical continuous representative of `u ∈ W¹_a(Ω)` on `Ω₁ = [c, 1)`. -/
def leftRep (u : W1a D W) (x : ℝ) : ℝ :=
  traceLeftL D W u + ∫ s in D.c..x, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s

/-- Canonical continuous representative of `u ∈ W¹_a(Ω)` on `Ω₂ = (1, d]`. -/
def rightRep (u : W1a D W) (x : ℝ) : ℝ :=
  traceRightL D W u - ∫ s in x..D.d, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s

lemma leftRep_def (u : W1a D W) (x : ℝ) :
    leftRep D W u x =
      traceLeftL D W u + ∫ s in D.c..x, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s := by
  rfl

lemma rightRep_def (u : W1a D W) (x : ℝ) :
    rightRep D W u x =
      traceRightL D W u - ∫ s in x..D.d, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s := by
  rfl

@[simp]
lemma leftRep_c (u : W1a D W) : leftRep D W u D.c = traceLeftL D W u := by
  rw [leftRep_def, intervalIntegral.integral_same, add_zero]

@[simp]
lemma rightRep_d (u : W1a D W) : rightRep D W u D.d = traceRightL D W u := by
  rw [rightRep_def, intervalIntegral.integral_same, sub_zero]

lemma leftRep_eq_intervalRepresentativeL {a b : ℝ} (hca : D.c ≤ a) (hab : a < b) (hb1 : b < 1)
    (hsub : Icc a b ⊆ D.omegaClosure \ {1}) (u : W1a D W) {x : ℝ} (hx : x ∈ Icc a b) :
    leftRep D W u x =
      W1p.intervalRepresentativeL hab (toLocalW1pL D W hab hsub u) ⟨x, hx⟩ := by
  have hcb : D.c < b := hca.trans_lt hab
  have hsub_cb : Icc D.c b ⊆ D.omegaClosure \ {1} := icc_left_subset_sdiff D hb1
  have htr : traceLeftL D W u =
      W1p.intervalRepresentativeL hcb (toLocalW1pL D W hcb hsub_cb u)
        ⟨D.c, left_mem_Icc.2 hcb.le⟩ :=
    traceLeftL_eq_intervalRepresentativeL D W hcb hsub_cb u
  have hx_cb : x ∈ Icc D.c b := Icc_subset_Icc_left hca hx
  have hloc : W1p.intervalRepresentativeL hab (toLocalW1pL D W hab hsub u) ⟨x, hx⟩ =
      W1p.intervalRepresentativeL hcb (toLocalW1pL D W hcb hsub_cb u) ⟨x, hx_cb⟩ :=
    intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hab hcb hsub hsub_cb
      (Icc_subset_Icc_left hca) u hx
  have hftc :
      ∫ r in D.c..x, W1p.gradient (toLocalW1pL D W hcb hsub_cb u) r =
        W1p.intervalRepresentativeL hcb (toLocalW1pL D W hcb hsub_cb u) ⟨x, hx_cb⟩ -
          W1p.intervalRepresentativeL hcb (toLocalW1pL D W hcb hsub_cb u)
            ⟨D.c, left_mem_Icc.2 hcb.le⟩ :=
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hcb (toLocalW1pL D W hcb hsub_cb u)
      ⟨D.c, left_mem_Icc.2 hcb.le⟩ ⟨x, hx_cb⟩
  have hint_eq :
      ∫ s in D.c..x, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s =
        ∫ r in D.c..x, W1p.gradient (toLocalW1pL D W hcb hsub_cb u) r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (toLocalW1pL_gradient_ae D W hcb hsub_cb u).symm
    filter_upwards [hae, volume.ae_ne b] with s hs hsb hmem
    rw [uIoc_of_le hx_cb.1] at hmem
    exact hs ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hx_cb.2) hsb⟩
  rw [leftRep_def, hint_eq, hftc, htr, hloc]
  exact add_sub_cancel _ _

lemma rightRep_eq_intervalRepresentativeL {a b : ℝ} (ha1 : 1 < a) (hab : a < b) (hbd : b ≤ D.d)
    (hsub : Icc a b ⊆ D.omegaClosure \ {1}) (u : W1a D W) {x : ℝ} (hx : x ∈ Icc a b) :
    rightRep D W u x =
      W1p.intervalRepresentativeL hab (toLocalW1pL D W hab hsub u) ⟨x, hx⟩ := by
  have had : a < D.d := hab.trans_le hbd
  have hsub_ad : Icc a D.d ⊆ D.omegaClosure \ {1} := icc_right_subset_sdiff D ha1
  have htr : traceRightL D W u =
      W1p.intervalRepresentativeL had (toLocalW1pL D W had hsub_ad u)
        ⟨D.d, right_mem_Icc.2 had.le⟩ :=
    traceRightL_eq_intervalRepresentativeL D W had hsub_ad u
  have hx_ad : x ∈ Icc a D.d := Icc_subset_Icc_right hbd hx
  have hloc : W1p.intervalRepresentativeL hab (toLocalW1pL D W hab hsub u) ⟨x, hx⟩ =
      W1p.intervalRepresentativeL had (toLocalW1pL D W had hsub_ad u) ⟨x, hx_ad⟩ :=
    intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hab had hsub hsub_ad
      (Icc_subset_Icc_right hbd) u hx
  have hftc :
      ∫ r in x..D.d, W1p.gradient (toLocalW1pL D W had hsub_ad u) r =
        W1p.intervalRepresentativeL had (toLocalW1pL D W had hsub_ad u)
          ⟨D.d, right_mem_Icc.2 had.le⟩ -
          W1p.intervalRepresentativeL had (toLocalW1pL D W had hsub_ad u) ⟨x, hx_ad⟩ :=
    W1p.integral_gradient_eq_intervalRepresentativeL_sub had (toLocalW1pL D W had hsub_ad u)
      ⟨x, hx_ad⟩ ⟨D.d, right_mem_Icc.2 had.le⟩
  have hint_eq :
      ∫ s in x..D.d, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s =
        ∫ r in x..D.d, W1p.gradient (toLocalW1pL D W had hsub_ad u) r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (toLocalW1pL_gradient_ae D W had hsub_ad u).symm
    filter_upwards [hae, volume.ae_ne D.d] with s hs hsd hmem
    rw [uIoc_of_le hx_ad.2] at hmem
    exact hs ⟨lt_of_le_of_lt hx_ad.1 hmem.1, lt_of_le_of_ne hmem.2 hsd⟩
  rw [rightRep_def, hint_eq, hftc, htr, hloc]
  exact sub_sub_cancel _ _

lemma leftRep_continuousOn (u : W1a D W) : ContinuousOn (leftRep D W u) D.omega1 := by
  intro x hx
  obtain ⟨b, hxb, hcb, _, hsub⟩ := exists_right_endpoint_omega1 D hx
  have hint : IntegrableOn ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) (Ioo D.c b) :=
    integrableOn_deriv_of_icc D W hsub u
  have hc_prim : ContinuousOn
      (fun t ↦ ∫ s in D.c..t, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s) (Icc D.c b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      (left_mem_Icc.2 hcb.le)
  have hc_icc : ContinuousOn (leftRep D W u) (Icc D.c b) := by
    refine ((continuousOn_const (c := traceLeftL D W u)).add hc_prim).congr fun t _ ↦ ?_
    exact (leftRep_def D W u t).symm
  have hsub_nhds : D.omega1 ∩ Iio b ⊆ Icc D.c b := fun t ht ↦ ⟨ht.1.1, ht.2.le⟩
  have hwa : ContinuousWithinAt (leftRep D W u) (D.omega1 ∩ Iio b) x :=
    (hc_icc x ⟨hx.1, hxb.le⟩).mono hsub_nhds
  exact (continuousWithinAt_inter (isOpen_Iio.mem_nhds hxb)).1 hwa

lemma rightRep_continuousOn (u : W1a D W) : ContinuousOn (rightRep D W u) D.omega2 := by
  intro x hx
  obtain ⟨a, _, hax, had, hsub⟩ := exists_left_endpoint_omega2 D hx
  have hint : IntegrableOn ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) (Ioo a D.d) :=
    integrableOn_deriv_of_icc D W hsub u
  have hc_prim : ContinuousOn
      (fun t ↦ ∫ s in D.d..t, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) s) (Icc a D.d) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      (right_mem_Icc.2 had.le)
  have hc_icc : ContinuousOn (rightRep D W u) (Icc a D.d) := by
    refine ((continuousOn_const (c := traceRightL D W u)).add hc_prim).congr fun t _ ↦ ?_
    dsimp only [Pi.add_apply]
    rw [rightRep_def, intervalIntegral.integral_symm D.d t, sub_neg_eq_add]
  have hsub_nhds : D.omega2 ∩ Ioi a ⊆ Icc a D.d := fun t ht ↦ ⟨ht.2.le, ht.1.2⟩
  have hwa : ContinuousWithinAt (rightRep D W u) (D.omega2 ∩ Ioi a) x :=
    (hc_icc x ⟨hax.le, hx.2⟩).mono hsub_nhds
  exact (continuousWithinAt_inter (isOpen_Ioi.mem_nhds hax)).1 hwa

lemma leftRep_ae_eq_value (u : W1a D W) :
    leftRep D W u =ᵐ[volume.restrict (Ioo D.c 1)] ((u : WeightedH1Jet D W).value : ℝ → ℝ) := by
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - D.c) / ((n : ℝ) + 2)
  have hcb : ∀ n : ℕ, D.c < b n := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    have hlt : (1 - D.c) / ((n : ℝ) + 2) < 1 - D.c :=
      div_lt_self (sub_pos.2 D.hc_lt_one) hn
    dsimp only [b]; linarith
  have hb1 : ∀ n : ℕ, b n < 1 := fun n ↦ by
    have hpos : 0 < (1 - D.c) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.2 D.hc_lt_one) (by positivity)
    dsimp only [b]; linarith
  have hU : (⋃ n : ℕ, Ioo D.c (b n)) = Ioo D.c 1 := by
    refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo_right (hb1 n).le) ?_
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - D.c) / (1 - t))
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have hlt : (1 - D.c) / ((n : ℝ) + 2) < 1 - t := by
      rw [div_lt_comm₀ (by positivity) ht1]
      exact hn.trans (by linarith)
    exact mem_iUnion.2 ⟨n, ht.1, by dsimp only [b]; linarith⟩
  rw [← hU]
  refine (ae_restrict_iUnion_iff (fun n ↦ Ioo D.c (b n)) _).2 fun n ↦ ?_
  have hsub := icc_left_subset_sdiff D (hb1 n)
  have hae := (W1p.value_ae_eq_intervalRepresentativeL (hcb n)
    (toLocalW1pL D W (hcb n) hsub u)).symm.trans (toLocalW1pL_value_ae D W (hcb n) hsub u)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have ht_cc : t ∈ Icc D.c (b n) := Ioo_subset_Icc_self hmem
  rw [leftRep_eq_intervalRepresentativeL D W le_rfl (hcb n) (hb1 n) hsub u ht_cc]
  simpa only [projIcc_of_mem (hcb n).le ht_cc] using ht

lemma rightRep_ae_eq_value (u : W1a D W) :
    rightRep D W u =ᵐ[volume.restrict (Ioo 1 D.d)] ((u : WeightedH1Jet D W).value : ℝ → ℝ) := by
  let a : ℕ → ℝ := fun n ↦ 1 + (D.d - 1) / ((n : ℝ) + 2)
  have ha1 : ∀ n : ℕ, 1 < a n := fun n ↦ by
    have hpos : 0 < (D.d - 1) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.2 D.one_lt_hd) (by positivity)
    dsimp only [a]; linarith
  have had : ∀ n : ℕ, a n < D.d := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    have hlt : (D.d - 1) / ((n : ℝ) + 2) < D.d - 1 :=
      div_lt_self (sub_pos.2 D.one_lt_hd) hn
    dsimp only [a]; linarith
  have hU : (⋃ n : ℕ, Ioo (a n) D.d) = Ioo 1 D.d := by
    refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo_left (ha1 n).le) ?_
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt ((D.d - 1) / (t - 1))
    have ht1 : 0 < t - 1 := sub_pos.2 ht.1
    have hlt : (D.d - 1) / ((n : ℝ) + 2) < t - 1 := by
      rw [div_lt_comm₀ (by positivity) ht1]
      exact hn.trans (by linarith)
    exact mem_iUnion.2 ⟨n, by dsimp only [a]; linarith, ht.2⟩
  rw [← hU]
  refine (ae_restrict_iUnion_iff (fun n ↦ Ioo (a n) D.d) _).2 fun n ↦ ?_
  have hsub := icc_right_subset_sdiff D (ha1 n)
  have hae := (W1p.value_ae_eq_intervalRepresentativeL (had n)
    (toLocalW1pL D W (had n) hsub u)).symm.trans (toLocalW1pL_value_ae D W (had n) hsub u)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have ht_cc : t ∈ Icc (a n) D.d := Ioo_subset_Icc_self hmem
  rw [rightRep_eq_intervalRepresentativeL D W (ha1 n) (had n) le_rfl hsub u ht_cc]
  simpa only [projIcc_of_mem (had n).le ht_cc] using ht

lemma piecewiseRep_ae_eq_value (u : W1a D W) :
    (fun x ↦ if x < 1 then leftRep D W u x else rightRep D W u x) =ᵐ[volume.restrict D.omega]
      ((u : WeightedH1Jet D W).value : ℝ → ℝ) := by
  have hL := (ae_restrict_iff' measurableSet_Ioo).1 (leftRep_ae_eq_value D W u)
  have hR := (ae_restrict_iff' measurableSet_Ioo).1 (rightRep_ae_eq_value D W u)
  have hmeas : MeasurableSet D.omega := isOpen_Ioo.measurableSet
  rw [EventuallyEq, ae_restrict_iff' hmeas]
  filter_upwards [hL, hR, volume.ae_ne (1 : ℝ)] with x hxL hxR hx1 hx_om
  rw [SpatialDomain.omega_def] at hx_om
  split_ifs with hlt
  · exact hxL ⟨hx_om.1, hlt⟩
  · exact hxR ⟨lt_of_le_of_ne (not_lt.1 hlt) hx1.symm, hx_om.2⟩

lemma leftRep_ofSmoothFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure)
    {x : ℝ} (hx : x ∈ D.omega1) :
    leftRep D W ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩ x =
      f x := by
  let uS : W1a D W := ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩
  obtain ⟨b, hxb, hcb, hb1, hsub⟩ := exists_right_endpoint_omega1 D hx
  have hsub_oo : Ioo D.c b ⊆ D.omega := Ioo_subset_Ioo_right (hb1.le.trans D.one_lt_hd.le)
  have hae_oo : leftRep D W uS =ᵐ[volume.restrict (Ioo D.c b)] f := by
    have h1 := (leftRep_ae_eq_value D W uS).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hb1.le) le_rfl))
    have h2 := (WeightedH1Jet.ofSmoothFun_value_ae D W f hf).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae_cc : leftRep D W uS =ᵐ[volume.restrict (Icc D.c b)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae_oo
  have hcl : ContinuousOn (leftRep D W uS) (Icc D.c b) :=
    (leftRep_continuousOn D W uS).mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hb1⟩
  have hcf : ContinuousOn f (Icc D.c b) :=
    hf.continuousOn.mono (hsub.trans sdiff_subset)
  exact Measure.eqOn_Icc_of_ae_eq volume hcb.ne hae_cc hcl hcf ⟨hx.1, hxb.le⟩

lemma rightRep_ofSmoothFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure)
    {x : ℝ} (hx : x ∈ D.omega2) :
    rightRep D W ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩ x =
      f x := by
  let uS : W1a D W := ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩
  obtain ⟨a, ha1, hax, had, hsub⟩ := exists_left_endpoint_omega2 D hx
  have hsub_oo : Ioo a D.d ⊆ D.omega := Ioo_subset_Ioo_left (D.hc_lt_one.le.trans ha1.le)
  have hae_oo : rightRep D W uS =ᵐ[volume.restrict (Ioo a D.d)] f := by
    have h1 := (rightRep_ae_eq_value D W uS).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ha1.le) le_rfl))
    have h2 := (WeightedH1Jet.ofSmoothFun_value_ae D W f hf).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae_cc : rightRep D W uS =ᵐ[volume.restrict (Icc a D.d)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae_oo
  have hcr : ContinuousOn (rightRep D W uS) (Icc a D.d) :=
    (rightRep_continuousOn D W uS).mono fun _ ht ↦ ⟨ha1.trans_le ht.1, ht.2⟩
  have hcf : ContinuousOn f (Icc a D.d) :=
    hf.continuousOn.mono (hsub.trans sdiff_subset)
  exact Measure.eqOn_Icc_of_ae_eq volume had.ne hae_cc hcr hcf ⟨hax.le, hx.2⟩

lemma leftRep_add (u v : W1a D W) {x : ℝ} (hx : x ∈ D.omega1) :
    leftRep D W (u + v) x = leftRep D W u x + leftRep D W v x := by
  obtain ⟨b, hxb, hcb, hb1, hsub⟩ := exists_right_endpoint_omega1 D hx
  have hx_cc : x ∈ Icc D.c b := ⟨hx.1, hxb.le⟩
  rw [leftRep_eq_intervalRepresentativeL D W le_rfl hcb hb1 hsub (u + v) hx_cc,
    leftRep_eq_intervalRepresentativeL D W le_rfl hcb hb1 hsub u hx_cc,
    leftRep_eq_intervalRepresentativeL D W le_rfl hcb hb1 hsub v hx_cc,
    map_add, map_add, ContinuousMap.add_apply]

lemma leftRep_smul (c : ℝ) (u : W1a D W) {x : ℝ} (hx : x ∈ D.omega1) :
    leftRep D W (c • u) x = c * leftRep D W u x := by
  obtain ⟨b, hxb, hcb, hb1, hsub⟩ := exists_right_endpoint_omega1 D hx
  have hx_cc : x ∈ Icc D.c b := ⟨hx.1, hxb.le⟩
  rw [leftRep_eq_intervalRepresentativeL D W le_rfl hcb hb1 hsub (c • u) hx_cc,
    leftRep_eq_intervalRepresentativeL D W le_rfl hcb hb1 hsub u hx_cc,
    map_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

lemma rightRep_add (u v : W1a D W) {x : ℝ} (hx : x ∈ D.omega2) :
    rightRep D W (u + v) x = rightRep D W u x + rightRep D W v x := by
  obtain ⟨a, ha1, hax, had, hsub⟩ := exists_left_endpoint_omega2 D hx
  have hx_cc : x ∈ Icc a D.d := ⟨hax.le, hx.2⟩
  rw [rightRep_eq_intervalRepresentativeL D W ha1 had le_rfl hsub (u + v) hx_cc,
    rightRep_eq_intervalRepresentativeL D W ha1 had le_rfl hsub u hx_cc,
    rightRep_eq_intervalRepresentativeL D W ha1 had le_rfl hsub v hx_cc,
    map_add, map_add, ContinuousMap.add_apply]

lemma rightRep_smul (c : ℝ) (u : W1a D W) {x : ℝ} (hx : x ∈ D.omega2) :
    rightRep D W (c • u) x = c * rightRep D W u x := by
  obtain ⟨a, ha1, hax, had, hsub⟩ := exists_left_endpoint_omega2 D hx
  have hx_cc : x ∈ Icc a D.d := ⟨hax.le, hx.2⟩
  rw [rightRep_eq_intervalRepresentativeL D W ha1 had le_rfl hsub (c • u) hx_cc,
    rightRep_eq_intervalRepresentativeL D W ha1 had le_rfl hsub u hx_cc,
    map_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

end Representatives

/-! ### Absolute continuity, differentiability, and integration by parts -/

section Calculus

variable (D : SpatialDomain) (W : DegenerateWeight D)

lemma leftRep_absolutelyContinuousOnInterval {a b : ℝ} (hca : D.c ≤ a) (hab : a ≤ b)
    (hb1 : b < 1) (u : W1a D W) :
    AbsolutelyContinuousOnInterval (leftRep D W u) a b := by
  let b' : ℝ := (b + 1) / 2
  have hbb' : b < b' := by dsimp only [b']; linarith [hb1]
  have hcb' : D.c ≤ b' := hca.trans (hab.trans hbb'.le)
  have hb'1 : b' < 1 := by dsimp only [b']; linarith [hb1]
  have hint := intervalIntegrable_deriv_of_icc D W hcb' (icc_left_subset_sdiff D hb'1) u
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ traceLeftL D W u) D.c b' :=
    (LipschitzWith.const (traceLeftL D W u)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (leftRep D W u) D.c b' := by
    refine (hconst.add (hint.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc)).congr fun t _ ↦ ?_
    exact (leftRep_def D W u t).symm
  have hsub : uIcc a b ⊆ uIcc D.c b' := by
    rw [uIcc_of_le hab, uIcc_of_le hcb']
    exact Icc_subset_Icc hca hbb'.le
  exact hac.mono hsub

lemma rightRep_absolutelyContinuousOnInterval {a b : ℝ} (ha1 : 1 < a) (hab : a ≤ b)
    (hbd : b ≤ D.d) (u : W1a D W) :
    AbsolutelyContinuousOnInterval (rightRep D W u) a b := by
  let a' : ℝ := (1 + a) / 2
  have ha'1 : 1 < a' := by dsimp only [a']; linarith [ha1]
  have ha'a : a' < a := by dsimp only [a']; linarith [ha1]
  have ha'd : a' ≤ D.d := ha'a.le.trans (hab.trans hbd)
  have hint := intervalIntegrable_deriv_of_icc D W ha'd (icc_right_subset_sdiff D ha'1) u
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ traceRightL D W u) a' D.d :=
    (LipschitzWith.const (traceRightL D W u)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (rightRep D W u) a' D.d := by
    refine (hconst.add (hint.absolutelyContinuousOnInterval_intervalIntegral'
      right_mem_uIcc)).congr fun t _ ↦ ?_
    dsimp only [Pi.add_apply]
    rw [rightRep_def, intervalIntegral.integral_symm D.d t, sub_neg_eq_add]
  have hsub : uIcc a b ⊆ uIcc a' D.d := by
    rw [uIcc_of_le hab, uIcc_of_le ha'd]
    exact Icc_subset_Icc ha'a.le hbd
  exact hac.mono hsub

lemma ae_hasDerivAt_leftRep {a b : ℝ} (hca : D.c ≤ a) (hab : a < b) (hb1 : b < 1)
    (u : W1a D W) :
    ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (leftRep D W u) (((u : WeightedH1Jet D W).deriv : ℝ → ℝ) t) t := by
  have hcb : D.c ≤ b := hca.trans hab.le
  have hint := intervalIntegrable_deriv_of_icc D W hcb (icc_left_subset_sdiff D hb1) u
  have hsub : uIoc a b ⊆ uIcc D.c b := by
    rw [uIoc_of_le hab.le, uIcc_of_le hcb]
    exact fun _ ht ↦ ⟨hca.trans ht.1.le, ht.2⟩
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
  have hd := (ht (hsub hmem) D.c left_mem_uIcc).const_add (traceLeftL D W u)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ leftRep_def D W u s)

lemma ae_hasDerivAt_rightRep {a b : ℝ} (ha1 : 1 < a) (hab : a < b) (hbd : b ≤ D.d)
    (u : W1a D W) :
    ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (rightRep D W u) (((u : WeightedH1Jet D W).deriv : ℝ → ℝ) t) t := by
  have had : a ≤ D.d := hab.le.trans hbd
  have hint := intervalIntegrable_deriv_of_icc D W had (icc_right_subset_sdiff D ha1) u
  have hsub : uIoc a b ⊆ uIcc a D.d := by
    rw [uIoc_of_le hab.le, uIcc_of_le had]
    exact fun _ ht ↦ ⟨ht.1.le, ht.2.trans hbd⟩
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
  have hd := (ht (hsub hmem) D.d right_mem_uIcc).const_add (traceRightL D W u)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [rightRep_def, intervalIntegral.integral_symm D.d s, sub_neg_eq_add]

lemma integral_leftRep_mul_deriv_eq_sub {a b : ℝ} (hca : D.c ≤ a) (hab : a < b) (hb1 : b < 1)
    (u v : W1a D W) :
    ∫ t in a..b, leftRep D W u t * ((v : WeightedH1Jet D W).deriv : ℝ → ℝ) t =
      leftRep D W u b * leftRep D W v b - leftRep D W u a * leftRep D W v a -
        ∫ t in a..b, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) t * leftRep D W v t :=
  AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (leftRep_absolutelyContinuousOnInterval D W hca hab.le hb1 u)
    (leftRep_absolutelyContinuousOnInterval D W hca hab.le hb1 v)
    (ae_hasDerivAt_leftRep D W hca hab hb1 u)
    (ae_hasDerivAt_leftRep D W hca hab hb1 v)

lemma integral_rightRep_mul_deriv_eq_sub {a b : ℝ} (ha1 : 1 < a) (hab : a < b) (hbd : b ≤ D.d)
    (u v : W1a D W) :
    ∫ t in a..b, rightRep D W u t * ((v : WeightedH1Jet D W).deriv : ℝ → ℝ) t =
      rightRep D W u b * rightRep D W v b - rightRep D W u a * rightRep D W v a -
        ∫ t in a..b, ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) t * rightRep D W v t :=
  AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (rightRep_absolutelyContinuousOnInterval D W ha1 hab.le hbd u)
    (rightRep_absolutelyContinuousOnInterval D W ha1 hab.le hbd v)
    (ae_hasDerivAt_rightRep D W ha1 hab hbd u)
    (ae_hasDerivAt_rightRep D W ha1 hab hbd v)

end Calculus

end Papers.arxiv_2103_08260
