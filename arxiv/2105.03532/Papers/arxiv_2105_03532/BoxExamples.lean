/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, "Convex envelopes for ray-concave functions", arXiv:2105.03532 (v1),
   https://arxiv.org/abs/2105.03532, DOI: https://doi.org/10.1007/s11590-022-01852-2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03532.EnvelopeTheory
public import Papers.arxiv_2105_03532.Errata

import PaperLib.Analysis.PolyhedralBanach.FacePoly

/-!
# Box and Locatelli Ray-Concave Examples (Examples 1–3)

Formalizations of Examples 1–3 of
`ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`),
together with shared polytope, tight-hyperplane facet, affine-transport, and ray-secant
evaluation helpers used across the Section 4 worked examples:

* **Example 1 (`\label{ex:probability_function}`, lines 100–102)**:
  `probBox`, `example_prob_isRayConcaveOn`.
* **Example 2 (McCormick envelope of `-x * y`, lines 854–880)**:
  `box2`, `mccormickNegMul`, `example_mccormick_convexEnvelope`.
* **Example 3 (Repaired Locatelli fractional example, lines 882–912)**:
  `locatelliRepairedFormula`, `locatelliRepairedFormula_eq_le`, `example_locatelli_convexEnvelope`.
* **Non-degenerate `0 ∉ P` joint-hypothesis witness**:
  `theorem_main_zero_notMem_witness`.

## Main declarations

* `Papers.arxiv_2105_03532.probBox`, `Papers.arxiv_2105_03532.example_prob_isRayConcaveOn`
* `Papers.arxiv_2105_03532.box2`, `Papers.arxiv_2105_03532.mccormickNegMul`,
  `Papers.arxiv_2105_03532.example_mccormick_convexEnvelope`
* `Papers.arxiv_2105_03532.locatelliRepairedFormula`,
  `Papers.arxiv_2105_03532.locatelliRepairedFormula_eq_le`,
  `Papers.arxiv_2105_03532.example_locatelli_convexEnvelope`
* `Papers.arxiv_2105_03532.theorem_main_zero_notMem_witness`

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`):
* Section 1, Example 1 (`\label{ex:probability_function}`, lines 100–102):
  `example_prob_isRayConcaveOn`.
* Section 4, Example 2 (lines 854–880): `example_mccormick_convexEnvelope`.
* Section 4, Example 3 (lines 882–912): `example_locatelli_convexEnvelope`.

## Formalization notes

In Section 4 (line 908 of `arXiv:2105.03532v1`), the printed formula for the Locatelli example
writes `2 * (x + y + 1)` in the denominator of the first branch rather than `2 * (x + y - 1)`
(`Papers.arxiv_2105_03532.example_locatelli_printed_formula_counterexample`).
`locatelliRepairedFormula` formalizes the repaired formula (using `<` in the branch guard to avoid
`0 / 0` at `(1, 0)`, and matching the `≤`-guarded version everywhere on `locatelliPolytope` in
`locatelliRepairedFormula_eq_le`).
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

/-! ### 0. Shared Polytope, Facet, Envelope, and Elementary Convexity Helpers -/

section SharedHelpers

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def euc2ProdEquiv : E2 ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def translate2 (dx dy : ℝ) : E2 ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := (p 0 + dx, p 1 + dy)
  invFun q := WithLp.toLp 2 ![q.1 - dx, q.2 - dy]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext <;> simp
  linear := euc2ProdEquiv
  map_vadd' p v := by
    change (v 0 + p 0 + dx, v 1 + p 1 + dy) = (v 0 + (p 0 + dx), v 1 + (p 1 + dy))
    ext <;> ring

@[simp]
private lemma translate2_apply (dx dy : ℝ) (p : E2) :
    translate2 dx dy p = (p 0 + dx, p 1 + dy) := rfl

private noncomputable def rayParamMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : E →ₗ[ℝ] ℝ :=
  (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).toLinearMap

private lemma rayParamMap_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (α : ℝ) : rayParamMap x (α • x) = α := by
  simp only [rayParamMap, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  rw [mul_left_comm, inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne', mul_one]

private lemma convexOn_inv_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hden : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hypos
    · nlinarith [mul_pos ha_pos hxpos]
  change (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹
  rw [← sub_nonneg]
  have hid : a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    calc
      a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹
          = (a * b * (x - y) ^ 2 + x * y * ((a + b) ^ 2 - 1)) / (x * y * (a * x + b * y)) := by
            field_simp [hxpos.ne', hypos.ne', hden.ne']; ring
      _ = a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by rw [hab]; ring
  rw [hid]
  positivity

private lemma isConvexEnvelopeOn_comp_affineEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (e : E' ≃ᵃ[ℝ] E) {C : Set E} {f g : E → ℝ}
    (h : Convex.IsConvexEnvelopeOn (e ⁻¹' C) (f ∘ e) (g ∘ e)) :
    Convex.IsConvexEnvelopeOn C f g := by
  have himg : e.symm.toAffineMap ⁻¹' (e ⁻¹' C) = C := by
    ext x; rw [mem_preimage, mem_preimage, AffineEquiv.coe_toAffineMap, e.apply_symm_apply]
  refine ⟨⟨?_, fun x hx ↦ ?_⟩, fun k hk x hx ↦ ?_⟩
  · have hc := h.convexOn.comp_affineMap e.symm.toAffineMap
    rw [himg] at hc
    exact hc.congr fun x _ ↦ by simp
  · simpa using h.le_of_mem (x := e.symm x) (by simpa using hx)
  · have hk_pull : Convex.IsConvexMinorantOn (e ⁻¹' C) (f ∘ e) (k ∘ e) :=
      ⟨hk.1.comp_affineMap e.toAffineMap, fun y hy ↦ hk.2 (e y) hy⟩
    simpa using h.le_of_isConvexMinorantOn hk_pull (x := e.symm x) (by simpa using hx)

private def halfspaceAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := l x - c
  linear := l.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := l.continuous.sub continuous_const

private lemma isPolytope_of_halfspace_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ) {P : Set E}
    (hP : P = {x | ∀ i, l i x ≤ c i}) (hne : P.Nonempty) (hbdd : Bornology.IsBounded P) :
    Convex.IsPolytope P := by
  have hclosed : IsClosed P := by
    rw [hP, show {x : E | ∀ i, l i x ≤ c i} = ⋂ i, {x : E | l i x ≤ c i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (l i).continuous continuous_const
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ?_).2
  refine Convex.isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcomp, r, l, c, ?_⟩
  rw [hP]
  ext x
  simp

private lemma exists_tight_hyperplane_of_isFacet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ) {P F : Set E}
    (hP : P = {x | ∀ i, l i x ≤ c i}) (hF : Convex.IsFacet P F) :
    ∃ i : Fin r, F ⊆ {x ∈ P | l i x = c i} := by
  let g : Fin r → (E →ᴬ[ℝ] ℝ) := fun i ↦ halfspaceAffine (l i) (c i)
  have hPg : P = {x | ∀ i, g i x ≤ 0} := by
    rw [hP]; ext x; simp [g, halfspaceAffine]
  have hF' := Convex.isFacet_iff.mp hF
  have htight := Convex.isFace_eq_inter_tight_defining g hPg hF'.1 hF'.2.1
  by_contra hnone
  push Not at hnone
  have hFP : F = P := by
    rw [htight]
    ext x
    refine ⟨fun hx ↦ hx.1, fun hxP ↦ ⟨hxP, fun i hi ↦ ?_⟩⟩
    obtain ⟨y, hyF, hyne⟩ := Set.not_subset.mp (hnone i)
    exact False.elim
      (hyne ⟨hF'.1.subset hyF, by simpa [g, halfspaceAffine, sub_eq_zero] using hi y hyF⟩)
  exact hF'.2.2.1 hFP

/-- Facet convexity criterion for finitely presented polytopes `{x | ∀ i, l i x ≤ c i}`. -/
lemma convexOn_of_tight_hyperplanes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ) {P : Set E}
    (hP : P = {x | ∀ i, l i x ≤ c i}) (hP_conv : Convex ℝ P) {f : E → ℝ}
    (hf_slices : ∀ i : Fin r, ConvexOn ℝ {x ∈ P | l i x = c i} f) :
    ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f := by
  intro F hF
  obtain ⟨i, hi⟩ := exists_tight_hyperplane_of_isFacet l c hP hF
  exact (hf_slices i).subset hi ((Convex.isFacet_iff.mp hF).1.convex hP_conv)

/-- Facet concavity criterion for finitely presented polytopes `{x | ∀ i, l i x ≤ c i}`. -/
lemma concaveOn_of_tight_hyperplanes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ) {P : Set E}
    (hP : P = {x | ∀ i, l i x ≤ c i}) (hP_conv : Convex ℝ P) {f : E → ℝ}
    (hf_slices : ∀ i : Fin r, ConcaveOn ℝ {x ∈ P | l i x = c i} f) :
    ∀ F, Convex.IsFacet P F → ConcaveOn ℝ F f := fun F hF ↦
  neg_convexOn_iff.mp <| convexOn_of_tight_hyperplanes l c hP hP_conv
    (fun i ↦ neg_convexOn_iff.mpr (hf_slices i)) F hF

private lemma raySecant_eq_of_rayScalarSet_eq_Icc_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (h0 : (0 : E) ∈ P)
    {f : E → ℝ} (hf0 : f 0 = 0) {v : E} (hv : v ≠ 0)
    {M : ℝ} (hM : 0 < M) (hset : rayScalarSet P v = Icc 0 M) :
    raySecant P f v = M⁻¹ * f (M • v) := by
  have hex_sc : rayExitScalar P v = M := by
    rw [rayExitScalar_def, hset]; exact csSup_Icc hM.le
  have hent_sc : rayEntryScalar P v = 0 := rayEntryScalar_eq_zero_of_zero_mem h0 v
  have hent : rayEntry P v = 0 := rayEntry_eq_zero_of_zero_mem h0 v
  have hex : rayExit P v = M • v := by rw [rayExit_def, hex_sc]
  have hne : rayExitScalar P v ≠ rayEntryScalar P v := by rw [hex_sc, hent_sc]; exact hM.ne'
  have hwt : 1 - rayWeight P v = M⁻¹ := by
    rw [rayWeight_def, ite_eq_right (fun h ↦ absurd h hne), hex_sc, hent_sc, sub_zero]
    field_simp [hM.ne']
    ring
  rw [raySecant_of_ne_zero hv, hent, hf0, mul_zero, zero_add, hex, hwt]

private lemma isBounded_e2_of_bound {S : Set E2} {R : ℝ} (hR : 0 ≤ R)
    (hbd : ∀ x ∈ S, |x 0| ≤ R ∧ |x 1| ≤ R) : Bornology.IsBounded S := by
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : E2)).mpr ⟨2 * R + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h0, h1⟩ := hbd x hx
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hle : ‖x‖ ^ 2 ≤ (2 * R + 1) ^ 2 := by
    have h0sq : (x 0) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp h0]
    have h1sq : (x 1) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp h1]
    nlinarith
  nlinarith [norm_nonneg x]

private lemma mem_interior_of_ball {E : Type*} [NormedAddCommGroup E]
    {S : Set E} {z : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball z r ⊆ S) :
    z ∈ interior S :=
  interior_mono hball (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr)

/-- Polytopality of shifted 2D box `[0, a] × [0, b]` (`0 < a, b`). -/
lemma isPolytope_box2_e2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Convex.IsPolytope {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b} := by
  let l : Fin 4 → StrongDual ℝ E2 := ![
    -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
    -EuclideanSpace.proj 1, EuclideanSpace.proj 1]
  let c : Fin 4 → ℝ := ![0, a, 0, b]
  refine isPolytope_of_halfspace_bounded l c ?_ ⟨0, ?_⟩
    (isBounded_e2_of_bound (R := max a b) (le_max_of_le_left ha.le) fun x hx ↦ ?_)
  · ext x
    constructor
    · intro hx i; fin_cases i <;> simp [l, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · intro hx
      exact ⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1,
        by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩
  · simp [ha.le, hb.le]
  · rw [abs_of_nonneg hx.1, abs_of_nonneg hx.2.2.1]
    exact ⟨hx.2.1.trans (le_max_left a b), hx.2.2.2.trans (le_max_right a b)⟩

/-- Nonempty interior of shifted 2D box `[0, a] × [0, b]` (`0 < a, b`). -/
lemma interior_box2_e2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (interior {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b}).Nonempty := by
  let z : E2 := WithLp.toLp 2 ![a / 2, b / 2]
  let r : ℝ := min (a / 2) (b / 2)
  have hr : 0 < r := lt_min (half_pos ha) (half_pos hb)
  refine ⟨z, mem_interior_of_ball hr fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - z 0| < r := lt_of_le_of_lt (PiLp.norm_apply_le (x - z) 0) hx
  have h1 : |x 1 - z 1| < r := lt_of_le_of_lt (PiLp.norm_apply_le (x - z) 1) hx
  obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
  obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
  have hz0 : z 0 = a / 2 := rfl
  have hz1 : z 1 = b / 2 := rfl
  have hr0 : r ≤ a / 2 := min_le_left _ _
  have hr1 : r ≤ b / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit `raySecant` formula on a shifted 2D box `[0, a] × [0, b]` when `f 0 = 0`. -/
lemma raySecant_box2_e2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf0 : f 0 = 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0 ∧ q 0 ≤ a ∧ 0 ≤ q 1 ∧ q 1 ≤ b})
    (hp0 : p ≠ 0) :
    raySecant {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0 ∧ q 0 ≤ a ∧ 0 ≤ q 1 ∧ q 1 ≤ b} f p =
      if b * p 0 ≤ a * p 1 then (p 1 / b) * f (WithLp.toLp 2 ![b * p 0 / p 1, b])
      else (p 0 / a) * f (WithLp.toLp 2 ![a, a * p 1 / p 0]) := by
  let B : Set E2 := {q : E2 | 0 ≤ q 0 ∧ q 0 ≤ a ∧ 0 ≤ q 1 ∧ q 1 ≤ b}
  have h0B : (0 : E2) ∈ B := by simp [B, ha.le, hb.le]
  split_ifs with hle
  · have hp1_pos : 0 < p 1 := by
      by_contra h1
      have hp1_0 : p 1 = 0 := le_antisymm (not_lt.mp h1) hp.2.2.1
      have hp0_0 : p 0 = 0 := by nlinarith [hp.1]
      exact hp0 (by ext i; fin_cases i <;> assumption)
    have hM : 0 < b / p 1 := div_pos hb hp1_pos
    have hset : rayScalarSet B p = Icc 0 (b / p 1) := by
      ext α
      simp only [mem_rayScalarSet_iff, B, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mem_Icc]
      refine and_congr_right fun hα ↦ ⟨fun h ↦ (le_div_iff₀ hp1_pos).mpr h.2.2.2, fun h ↦ ?_⟩
      have hα1 : α * p 1 ≤ b := (le_div_iff₀ hp1_pos).mp h
      have h1 : α * p 0 ≤ (b / p 1) * p 0 := mul_le_mul_of_nonneg_right h hp.1
      have h2 : (b / p 1) * p 0 ≤ a := by rw [div_mul_eq_mul_div, div_le_iff₀ hp1_pos]; linarith
      exact ⟨mul_nonneg hα hp.1, h1.trans h2, mul_nonneg hα hp.2.2.1, hα1⟩
    have hsec := raySecant_eq_of_rayScalarSet_eq_Icc_zero h0B hf0 hp0 hM hset
    have hpt : (b / p 1) • p = WithLp.toLp 2 ![b * p 0 / p 1, b] := by
      ext i; fin_cases i
      · simp; ring
      · simp [div_mul_cancel₀ _ hp1_pos.ne']
    rw [hsec, hpt, inv_div]
  · push Not at hle
    have hp0_pos : 0 < p 0 := by nlinarith [hp.2.2.1]
    have hM : 0 < a / p 0 := div_pos ha hp0_pos
    have hset : rayScalarSet B p = Icc 0 (a / p 0) := by
      ext α
      simp only [mem_rayScalarSet_iff, B, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mem_Icc]
      refine and_congr_right fun hα ↦ ⟨fun h ↦ (le_div_iff₀ hp0_pos).mpr h.2.1, fun h ↦ ?_⟩
      have hα0 : α * p 0 ≤ a := (le_div_iff₀ hp0_pos).mp h
      have h1 : α * p 1 ≤ (a / p 0) * p 1 := mul_le_mul_of_nonneg_right h hp.2.2.1
      have h2 : (a / p 0) * p 1 ≤ b := by rw [div_mul_eq_mul_div, div_le_iff₀ hp0_pos]; linarith
      exact ⟨mul_nonneg hα hp.1, hα0, mul_nonneg hα hp.2.2.1, h1.trans h2⟩
    have hsec := raySecant_eq_of_rayScalarSet_eq_Icc_zero h0B hf0 hp0 hM hset
    have hpt : (a / p 0) • p = WithLp.toLp 2 ![a, a * p 1 / p 0] := by
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hp0_pos.ne']
      · simp; ring
    rw [hsec, hpt, inv_div]

end SharedHelpers

/-! ### 1. Example 1: Ray-Concavity of the Reliability Reduction Function -/

section Example1

/-- Axis-aligned box `[0, ux] × [0, uy]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def probBox (ux uy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (0 : ℝ) ux ∧ p 1 ∈ Icc (0 : ℝ) uy}

theorem probBox_def (ux uy : ℝ) :
    probBox ux uy = {p | p 0 ∈ Icc (0 : ℝ) ux ∧ p 1 ∈ Icc (0 : ℝ) uy} := rfl

@[simp]
theorem mem_probBox_iff {ux uy : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ probBox ux uy ↔ p 0 ∈ Icc (0 : ℝ) ux ∧ p 1 ∈ Icc (0 : ℝ) uy := Iff.rfl

/-- Convexity of `probBox ux uy`. -/
lemma convex_probBox (ux uy : ℝ) : Convex ℝ (probBox ux uy) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_probBox_iff, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

/-- **Example 1 (`\label{ex:probability_function}`)**: the negated reliability function
`probRelNeg (x, y) = -(x * y) / (x + y - x * y)` is ray-concave over any box
`[0, ux] × [0, uy]` with `ux ≤ 1` and `uy ≤ 1`. -/
theorem example_prob_isRayConcaveOn {ux uy : ℝ} (hux : ux ≤ 1) (huy : uy ≤ 1) :
    IsRayConcaveOn (probBox ux uy) probRelNeg := by
  rw [isRayConcaveOn_def]
  intro x hx
  have hx0_nn : 0 ≤ x 0 := hx.1.1
  have hx1_nn : 0 ≤ x 1 := hx.2.1
  have hconv_seg : Convex ℝ (raySet x ∩ probBox ux uy) := by
    refine Convex.inter ?_ (convex_probBox ux uy)
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb _
    refine ⟨a * α + b * β, by positivity, ?_⟩
    rw [add_smul, smul_smul, smul_smul]
  by_cases hx_zero : x 0 = 0 ∨ x 1 = 0
  · refine ⟨hconv_seg, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hval0 : ∀ w ∈ raySet x ∩ probBox ux uy, probRelNeg w = 0 := fun w hw ↦ by
      obtain ⟨α, _, rfl⟩ := hw.1
      rw [probRelNeg_def]
      rcases hx_zero with h0 | h1
      · simp [h0]
      · simp [h1]
    have hw_mem := hconv_seg hu hv ha hb hab
    rw [hval0 _ hw_mem, hval0 _ hu, hval0 _ hv]
    simp
  · push Not at hx_zero
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hx_zero.1)
    have hx1_pos : 0 < x 1 := lt_of_le_of_ne hx1_nn (Ne.symm hx_zero.2)
    have hx_ne : x ≠ 0 := fun h ↦ hx0_pos.ne' (by simp [h])
    let s : ℝ := x 0 + x 1
    let c : ℝ := x 0 * x 1
    have hs_pos : 0 < s := by positivity
    let I : Set ℝ := {α : ℝ | 0 ≤ α ∧ α * x 0 ≤ 1 ∧ α * x 1 ≤ 1}
    have hden_pos : ∀ α ∈ I, 0 < s - α * c := fun α hα ↦ by
      have : s - α * c = x 0 * (1 - α * x 1) + x 1 := by dsimp [s, c]; ring
      rw [this]
      nlinarith [hα.2.2]
    have hψ_conc : ConcaveOn ℝ I (fun α : ℝ ↦ 1 - s / (s - α * c)) := by
      have hI_conv : Convex ℝ I := fun α hα β hβ a b ha hb _ ↦ by
        simp only [I, mem_ofPred_eq, smul_eq_mul]
        exact ⟨add_nonneg (mul_nonneg ha hα.1) (mul_nonneg hb hβ.1),
          by nlinarith [hα.2.1, hβ.2.1], by nlinarith [hα.2.2, hβ.2.2]⟩
      refine ⟨hI_conv, fun α hα β hβ a b ha hb hab ↦ ?_⟩
      have hden_comb : s - (a * α + b * β) * c = a * (s - α * c) + b * (s - β * c) := by
        calc
          s - (a * α + b * β) * c = (a + b) * s - (a * α + b * β) * c := by rw [hab, one_mul]
          _ = a * (s - α * c) + b * (s - β * c) := by ring
      have hinv := convexOn_inv_Ioi.2 (hden_pos α hα) (hden_pos β hβ) ha hb hab
      simp only [smul_eq_mul] at hinv
      rw [← hden_comb] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hs_pos.le
      simp only [smul_eq_mul, div_eq_mul_inv]
      linarith
    have hmaps : MapsTo (rayParamMap x) (raySet x ∩ probBox ux uy) I := fun w hw ↦ by
      obtain ⟨α, hα0, rfl⟩ := hw.1
      rw [rayParamMap_smul hx_ne]
      exact ⟨hα0, hw.2.1.2.trans hux, hw.2.2.2.trans huy⟩
    have hcomp := (hψ_conc.comp_linearMap (rayParamMap x)).subset hmaps hconv_seg
    refine hcomp.congr fun w hw ↦ ?_
    obtain ⟨α, hα0, rfl⟩ := hw.1
    have hα_mem : α ∈ I := ⟨hα0, hw.2.1.2.trans hux, hw.2.2.2.trans huy⟩
    have hd_pos : 0 < s - α * c := hden_pos α hα_mem
    dsimp only [Function.comp_def]
    rw [rayParamMap_smul hx_ne, probRelNeg_def]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · simp only [zero_mul, neg_zero, add_zero, sub_zero, div_zero]
      rw [div_self hs_pos.ne', sub_self]
    · have hden2 : α * x 0 + α * x 1 - α * x 0 * (α * x 1) = α * (s - α * c) := by
        dsimp [s, c]; ring
      rw [hden2]
      field_simp [hα_pos.ne', hd_pos.ne']
      dsimp [s, c]
      ring

end Example1

/-! ### 2. Example 2: McCormick Convex Envelope of `-x * y` -/

section Example2

/-- Axis-aligned rectangle `[lx, ux] × [ly, uy]` in `ℝ × ℝ`. -/
@[expose] def box2 (lx ux ly uy : ℝ) : Set (ℝ × ℝ) :=
  {p | lx ≤ p.1 ∧ p.1 ≤ ux ∧ ly ≤ p.2 ∧ p.2 ≤ uy}

theorem box2_def (lx ux ly uy : ℝ) :
    box2 lx ux ly uy = {p | lx ≤ p.1 ∧ p.1 ≤ ux ∧ ly ≤ p.2 ∧ p.2 ≤ uy} := rfl

@[simp]
theorem mem_box2_iff {lx ux ly uy : ℝ} {p : ℝ × ℝ} :
    p ∈ box2 lx ux ly uy ↔ lx ≤ p.1 ∧ p.1 ≤ ux ∧ ly ≤ p.2 ∧ p.2 ≤ uy := Iff.rfl

/-- McCormick convex envelope of `-(x * y)` on `[lx, ux] × [ly, uy]`. -/
@[expose] noncomputable def mccormickNegMul (lx ux ly uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (uy - ly) * (p.1 - lx) ≤ (ux - lx) * (p.2 - ly) then -uy * p.1 - lx * p.2 + lx * uy
  else -ly * p.1 - ux * p.2 + ly * ux

theorem mccormickNegMul_def (lx ux ly uy : ℝ) (p : ℝ × ℝ) :
    mccormickNegMul lx ux ly uy p =
      if (uy - ly) * (p.1 - lx) ≤ (ux - lx) * (p.2 - ly) then -uy * p.1 - lx * p.2 + lx * uy
      else -ly * p.1 - ux * p.2 + ly * ux := rfl

/-- **Example 2**: the McCormick piecewise linear envelope is the convex envelope of `-(x * y)`
over `[lx, ux] × [ly, uy]` (for `lx < ux` and `ly < uy`). -/
theorem example_mccormick_convexEnvelope {lx ux ly uy : ℝ} (hx : lx < ux) (hy : ly < uy) :
    Convex.IsConvexEnvelopeOn (box2 lx ux ly uy) (fun p ↦ -(p.1 * p.2))
      (mccormickNegMul lx ux ly uy) := by
  let a : ℝ := ux - lx
  let b : ℝ := uy - ly
  have ha : 0 < a := sub_pos.mpr hx
  have hb : 0 < b := sub_pos.mpr hy
  let P : Set E2 := {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b}
  let fHat : E2 → ℝ := fun p ↦ -(p 0 + lx) * (p 1 + ly) + lx * ly
  have hfHat_eq : ∀ p : E2, fHat p = -(p 0 * p 1) - ly * p 0 - lx * p 1 := fun p ↦ by
    dsimp [fHat]; ring
  have hfHat0 : fHat 0 = 0 := by simp [fHat]
  have hP_poly : Convex.IsPolytope P := isPolytope_box2_e2 ha hb
  have hP_int : (interior P).Nonempty := interior_box2_e2 ha hb
  have h0P : (0 : E2) ∈ P := by simp [P, ha.le, hb.le]
  have hfHat_diff : ContDiffOn ℝ 1 fHat P := by
    have hcont : ContDiff ℝ 1 fHat := by
      have heq : fHat = fun p : E2 ↦ -(EuclideanSpace.proj 0 p + lx) *
          (EuclideanSpace.proj 1 p + ly) + lx * ly := rfl
      rw [heq]
      exact (((((EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E2).contDiff.add
        contDiff_const).neg).mul
        ((EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ E2).contDiff.add
          contDiff_const)).add contDiff_const)
    exact hcont.contDiffOn
  have hfHat_ray : IsRayConcaveOn P fHat := by
    rw [isRayConcaveOn_def]
    intro v hvP
    have hconv_seg : Convex ℝ (raySet v ∩ P) := by
      refine Convex.inter ?_ hP_poly.convex
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ s t hs ht _
      exact ⟨s * α + t * β, by positivity, by rw [add_smul, smul_smul, smul_smul]⟩
    by_cases hv : v = 0
    · subst hv
      refine ⟨hconv_seg, fun x hx y hy s t hs ht hst ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := hx.1
      obtain ⟨_, _, rfl⟩ := hy.1
      simp only [smul_zero, add_zero, smul_eq_mul, ← add_mul, hst, one_mul, le_rfl]
    · let q : ℝ := v 0 * v 1
      let r : ℝ := ly * v 0 + lx * v 1
      have hq_nn : 0 ≤ q := mul_nonneg hvP.1 hvP.2.2.1
      have hconc_univ : ConcaveOn ℝ univ (fun α : ℝ ↦ -q * α ^ 2 - r * α) := by
        refine ⟨convex_univ, fun α _ β _ s t hs ht hst ↦ ?_⟩
        simp only [smul_eq_mul]
        rw [← sub_nonneg]
        have hid : (-q * (s * α + t * β) ^ 2 - r * (s * α + t * β)) -
            (s * (-q * α ^ 2 - r * α) + t * (-q * β ^ 2 - r * β)) =
            s * t * q * (α - β) ^ 2 := by
          have hs1 : s = 1 - t := by linarith
          subst hs1
          ring
        rw [hid]
        positivity
      have hcomp := (hconc_univ.comp_linearMap (rayParamMap v)).subset (subset_univ _) hconv_seg
      refine hcomp.congr fun w hw ↦ ?_
      obtain ⟨α, _, rfl⟩ := hw.1
      dsimp only [Function.comp_def]
      rw [rayParamMap_smul hv, hfHat_eq]
      simp only [PiLp.smul_apply, smul_eq_mul, q, r]
      ring
  have hfHat_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F fHat := by
    let l : Fin 4 → StrongDual ℝ E2 := ![
      -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
      -EuclideanSpace.proj 1, EuclideanSpace.proj 1]
    let c : Fin 4 → ℝ := ![0, a, 0, b]
    have hPl : P = {x | ∀ i, l i x ≤ c i} := by
      ext x
      constructor
      · intro hx i; fin_cases i <;> simp [l, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
      · intro hx
        exact ⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1,
          by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩
    refine convexOn_of_tight_hyperplanes l c hPl hP_poly.convex fun i ↦ ?_
    have hconv_s : Convex ℝ {x ∈ P | l i x = c i} :=
      hP_poly.convex.inter ((convex_singleton (c i)).linear_preimage (l i).toLinearMap)
    fin_cases i
    · have haff : Set.EqOn fHat (fun x ↦ -lx * x 1) {x ∈ P | l 0 x = c 0} := fun x hx ↦ by
        have hx0 : x 0 = 0 := by simpa [l, c] using hx.2
        rw [hfHat_eq, hx0]; ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · have haff : Set.EqOn fHat (fun x ↦ -(a + lx) * x 1 - ly * a) {x ∈ P | l 1 x = c 1} :=
        fun x hx ↦ by
          have hxa : x 0 = a := by simpa [l, c] using hx.2
          rw [hfHat_eq, hxa]; ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hst_mul : s * (ly * a) + t * (ly * a) = ly * a := by rw [← add_mul, hst, one_mul]
      linarith
    · have haff : Set.EqOn fHat (fun x ↦ -ly * x 0) {x ∈ P | l 2 x = c 2} := fun x hx ↦ by
        have hx1 : x 1 = 0 := by simpa [l, c] using hx.2
        rw [hfHat_eq, hx1]; ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · have haff : Set.EqOn fHat (fun x ↦ -(b + ly) * x 0 - lx * b) {x ∈ P | l 3 x = c 3} :=
        fun x hx ↦ by
          have hxb : x 1 = b := by simpa [l, c] using hx.2
          rw [hfHat_eq, hxb]; ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hst_mul : s * (lx * b) + t * (lx * b) = lx * b := by rw [← add_mul, hst, one_mul]
      linarith
  have hghom : IsPositivelyHomogeneousOn P (raySecant P fHat) :=
    (isPositivelyHomogeneousOn_raySecant_iff_map_zero hP_poly.isCompact h0P fHat).mpr hfHat0
  have henv := isConvexEnvelopeOn_raySecant_of_contDiffOn hP_poly hP_int
    (Or.inl (by norm_num [finrank_euclideanSpace_fin])) hfHat_diff hfHat_ray hfHat_facet hghom
  let gHat : E2 → ℝ := fun p ↦
    if b * p 0 ≤ a * p 1 then -uy * p 0 - lx * p 1 else -ly * p 0 - ux * p 1
  have hsec_eq : Set.EqOn (raySecant P fHat) gHat P := fun p hpP ↦ by
    by_cases hp0 : p = 0
    · subst hp0; simp [raySecant_zero, hfHat0, gHat]
    · rw [raySecant_box2_e2 ha hb fHat hfHat0 hpP hp0]
      dsimp only [gHat]
      split_ifs with hle
      · have hp1_pos : 0 < p 1 := by
          by_contra h1
          have hp1_0 : p 1 = 0 := le_antisymm (not_lt.mp h1) hpP.2.2.1
          have hp0_0 : p 0 = 0 := by nlinarith [hpP.1]
          exact hp0 (by ext i; fin_cases i <;> assumption)
        rw [hfHat_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hb.ne', hp1_pos.ne']
        dsimp [b]
        ring
      · push Not at hle
        have hp0_pos : 0 < p 0 := by nlinarith [hpP.2.2.1]
        rw [hfHat_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ha.ne', hp0_pos.ne']
        dsimp [a]
        ring
  have henv_gHat : Convex.IsConvexEnvelopeOn P fHat gHat :=
    henv.congr (Set.eqOn_refl _ _) hsec_eq
  have henv_shift : Convex.IsConvexEnvelopeOn P (fun p ↦ -(p 0 + lx) * (p 1 + ly))
      (fun p ↦ gHat p - lx * ly) :=
    (isConvexEnvelopeOn_sub_const_iff (P := P) (fun p ↦ -(p 0 + lx) * (p 1 + ly))
      (fun p ↦ gHat p - lx * ly) (-lx * ly)).mpr
      (henv_gHat.congr (fun p _ ↦ by dsimp [fHat]; ring) (fun p _ ↦ by ring))
  let e : E2 ≃ᵃ[ℝ] (ℝ × ℝ) := translate2 lx ly
  refine isConvexEnvelopeOn_comp_affineEquiv e ?_
  have hpre : e ⁻¹' box2 lx ux ly uy = P := by
    ext p
    simp only [e, mem_preimage, mem_box2_iff, translate2_apply, P, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hpre]
  refine henv_shift.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · dsimp only [Function.comp_def]; rw [translate2_apply]; ring
  · simp only [Function.comp_def, e, translate2_apply, mccormickNegMul_def, gHat,
      add_sub_cancel_right, a, b]
    split_ifs <;> ring

end Example2

/-! ### 3. Example 3: Repaired Locatelli Fractional Example -/

section Example3

/-- Repaired convex envelope of `locatelliFn (x, y) = y / x` on `locatelliPolytope`, fixing the
printed denominator `2 * (x + y + 1)` in line 908 of `arXiv:2105.03532v1` to `2 * (x + y - 1)`
(using strict `<` in the branch guard to avoid `0 / 0` at `(1, 0)`). -/
@[expose] noncomputable def locatelliRepairedFormula (p : ℝ × ℝ) : ℝ :=
  if 2 * (p.1 - 1) < p.2 then p.2 * (1 - p.1 + 2 * p.2) / (2 * (p.1 + p.2 - 1))
  else (1 / 2) * p.2

theorem locatelliRepairedFormula_def (p : ℝ × ℝ) :
    locatelliRepairedFormula p =
      if 2 * (p.1 - 1) < p.2 then p.2 * (1 - p.1 + 2 * p.2) / (2 * (p.1 + p.2 - 1))
      else (1 / 2) * p.2 := rfl

/-- On `locatelliPolytope`, `locatelliRepairedFormula` agrees identically with the `≤`-guarded
version matching the boundary `2 * (x - 1) = y`. -/
theorem locatelliRepairedFormula_eq_le {p : ℝ × ℝ} (hp : p ∈ locatelliPolytope) :
    locatelliRepairedFormula p =
      if 2 * (p.1 - 1) ≤ p.2 then p.2 * (1 - p.1 + 2 * p.2) / (2 * (p.1 + p.2 - 1))
      else (1 / 2) * p.2 := by
  rw [locatelliRepairedFormula_def]
  split_ifs with hlt hle hle
  · rfl
  · exact absurd hlt.le hle
  · have heq : p.2 = 2 * (p.1 - 1) := le_antisymm (not_lt.mp hlt) hle
    by_cases hp2 : p.2 = 0
    · simp [hp2]
    · have hp1 : 1 ≤ p.1 := (locatelliPolytope_def ▸ hp).2.1
      have hp1_gt : 1 < p.1 := lt_of_le_of_ne hp1 fun h ↦ hp2 (by linarith [heq, h])
      have hne : p.1 - 1 ≠ 0 := by linarith
      rw [heq, show 1 - p.1 + 2 * (2 * (p.1 - 1)) = 3 * (p.1 - 1) by ring,
        show 2 * (p.1 + 2 * (p.1 - 1) - 1) = 6 * (p.1 - 1) by ring]
      field_simp [hne]
      ring
  · rfl

private lemma isPolytope_locatelli_e2 :
    Convex.IsPolytope {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ 1 ∧ -p 0 + 2 * p 1 ≤ 3} := by
  let l : Fin 4 → StrongDual ℝ E2 := ![
    -EuclideanSpace.proj 0, -EuclideanSpace.proj 1,
    EuclideanSpace.proj 0, -EuclideanSpace.proj 0 + (2 : ℝ) • EuclideanSpace.proj 1]
  let c : Fin 4 → ℝ := ![0, 0, 1, 3]
  refine isPolytope_of_halfspace_bounded l c ?_ ⟨0, by norm_num⟩
    (isBounded_e2_of_bound (by norm_num : (0 : ℝ) ≤ 2) fun x hx ↦ ?_)
  · ext x
    constructor
    · intro hx i; fin_cases i <;> simp [l, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · intro hx
      exact ⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1,
        by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩
  · rw [abs_of_nonneg hx.1, abs_of_nonneg hx.2.1]
    exact ⟨hx.2.2.1.trans (by norm_num), by linarith [hx.2.2.1, hx.2.2.2]⟩

private lemma interior_locatelli_e2 :
    (interior {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ 1 ∧ -p 0 + 2 * p 1 ≤ 3}).Nonempty := by
  let z : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  refine ⟨z, mem_interior_of_ball (r := 1 / 4) (by norm_num) fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - z 0| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le (x - z) 0) hx
  have h1 : |x 1 - z 1| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le (x - z) 1) hx
  obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
  obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
  have hz0 : z 0 = 1 / 2 := rfl
  have hz1 : z 1 = 1 / 2 := rfl
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Example 3**: `locatelliRepairedFormula` is the convex envelope of `locatelliFn` over
`locatelliPolytope`. -/
theorem example_locatelli_convexEnvelope :
    Convex.IsConvexEnvelopeOn locatelliPolytope locatelliFn locatelliRepairedFormula := by
  let P : Set E2 := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ 1 ∧ -p 0 + 2 * p 1 ≤ 3}
  let fHat : E2 → ℝ := fun p ↦ p 1 / (p 0 + 1)
  have hfHat0 : fHat 0 = 0 := by simp [fHat]
  have hP_poly : Convex.IsPolytope P := isPolytope_locatelli_e2
  have hP_int : (interior P).Nonempty := interior_locatelli_e2
  have h0P : (0 : E2) ∈ P := by norm_num [P]
  have hfHat_diff : ContDiffOn ℝ 1 fHat P := by
    let U : Set E2 := {p | p 0 + 1 ≠ 0}
    have hPU : P ⊆ U := fun p hp ↦ by dsimp [U]; linarith [hp.1]
    have hcd : ContDiffOn ℝ 1 fHat U := by
      have heq :
          fHat = fun p : E2 ↦ (EuclideanSpace.proj 1 p) / (EuclideanSpace.proj 0 p + 1) := rfl
      rw [heq]
      exact ContDiffOn.div (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ E2).contDiff.contDiffOn
        ((EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E2).contDiff.add contDiff_const).contDiffOn
        fun p hp ↦ hp
    exact hcd.mono hPU
  have hfHat_ray : IsRayConcaveOn P fHat := by
    rw [isRayConcaveOn_def]
    intro x hx
    have hconv_seg : Convex ℝ (raySet x ∩ P) := by
      refine Convex.inter ?_ hP_poly.convex
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb _
      exact ⟨a * α + b * β, by positivity, by rw [add_smul, smul_smul, smul_smul]⟩
    by_cases hx0 : x 0 = 0
    · refine ⟨hconv_seg, fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hlin : ∀ w ∈ raySet x ∩ P, fHat w = w 1 := fun w hw ↦ by
        obtain ⟨α, _, rfl⟩ := hw.1
        simp [fHat, hx0]
      rw [hlin _ (hconv_seg hu hv ha hb hab), hlin _ hu, hlin _ hv]
      simp [smul_eq_mul]
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hx_ne : x ≠ 0 := fun h ↦ hx0_pos.ne' (by simp [h])
      let I : Set ℝ := {α : ℝ | 0 ≤ α}
      have hψ_conc : ConcaveOn ℝ I (fun α : ℝ ↦ (x 1 / x 0) * (1 - (α * x 0 + 1)⁻¹)) := by
        refine ⟨convex_Ici 0, fun α hα β hβ a b ha hb hab ↦ ?_⟩
        have hα0 : 0 ≤ α := hα
        have hβ0 : 0 ≤ β := hβ
        have h1 : 0 < α * x 0 + 1 := by positivity
        have h2 : 0 < β * x 0 + 1 := by positivity
        have hcomb : (a * α + b * β) * x 0 + 1 = a * (α * x 0 + 1) + b * (β * x 0 + 1) := by
          calc
            (a * α + b * β) * x 0 + 1 = (a * α + b * β) * x 0 + (a + b) * 1 := by
              rw [hab, one_mul]
            _ = a * (α * x 0 + 1) + b * (β * x 0 + 1) := by ring
        have hinv := convexOn_inv_Ioi.2 h1 h2 ha hb hab
        simp only [smul_eq_mul] at hinv
        rw [← hcomb] at hinv
        have hrat : 0 ≤ x 1 / x 0 := div_nonneg hx.2.1 hx0_pos.le
        have hle : a * (1 - (α * x 0 + 1)⁻¹) + b * (1 - (β * x 0 + 1)⁻¹) ≤
            1 - ((a * α + b * β) * x 0 + 1)⁻¹ := by
          have : a * 1 + b * 1 = 1 := by linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle hrat
        simp only [smul_eq_mul]
        linarith
      have hmaps : MapsTo (rayParamMap x) (raySet x ∩ P) I := fun w hw ↦ by
        obtain ⟨α, hα0, rfl⟩ := hw.1
        rwa [rayParamMap_smul hx_ne]
      have hcomp := (hψ_conc.comp_linearMap (rayParamMap x)).subset hmaps hconv_seg
      refine hcomp.congr fun w hw ↦ ?_
      obtain ⟨α, hα0, rfl⟩ := hw.1
      have hd : α * x 0 + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      rw [rayParamMap_smul hx_ne]
      dsimp only [fHat]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hx0_pos.ne', hd]
      ring
  have hfHat_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F fHat := by
    let l : Fin 4 → StrongDual ℝ E2 := ![
      -EuclideanSpace.proj 0, -EuclideanSpace.proj 1,
      EuclideanSpace.proj 0, -EuclideanSpace.proj 0 + (2 : ℝ) • EuclideanSpace.proj 1]
    let c : Fin 4 → ℝ := ![0, 0, 1, 3]
    have hPl : P = {x | ∀ i, l i x ≤ c i} := by
      ext x
      constructor
      · intro hx i; fin_cases i <;> simp [l, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
      · intro hx
        exact ⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1,
          by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩
    refine convexOn_of_tight_hyperplanes l c hPl hP_poly.convex fun i ↦ ?_
    have hconv_s : Convex ℝ {x ∈ P | l i x = c i} :=
      hP_poly.convex.inter ((convex_singleton (c i)).linear_preimage (l i).toLinearMap)
    fin_cases i
    · have haff : Set.EqOn fHat (fun x ↦ x 1) {x ∈ P | l 0 x = c 0} := fun x hx ↦ by
        have hx0 : x 0 = 0 := by simpa [l, c] using hx.2
        simp [fHat, hx0]
      exact (LinearMap.convexOn (EuclideanSpace.proj (1 : Fin 2)).toLinearMap hconv_s).congr
        fun x hx ↦ (haff hx).symm
    · have haff : Set.EqOn fHat (fun _ ↦ 0) {x ∈ P | l 1 x = c 1} := fun x hx ↦ by
        have hx1 : x 1 = 0 := by simpa [l, c] using hx.2
        simp [fHat, hx1]
      exact (convexOn_const (0 : ℝ) hconv_s).congr fun x hx ↦ (haff hx).symm
    · have haff : Set.EqOn fHat (fun x ↦ (1 / 2 : ℝ) * x 1) {x ∈ P | l 2 x = c 2} := fun x hx ↦ by
        have hx0 : x 0 = 1 := by simpa [l, c] using hx.2
        simp only [fHat, hx0]; ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · have haff : Set.EqOn fHat (fun x ↦ (1 / 2 : ℝ) + (x 0 + 1)⁻¹) {x ∈ P | l 3 x = c 3} :=
        fun x hx ↦ by
          have hlin : -x 0 + 2 * x 1 = 3 := by simpa [l, c, smul_eq_mul] using hx.2
          have hy_eq : x 1 = (x 0 + 3) / 2 := by linarith
          have hd : x 0 + 1 ≠ 0 := by linarith [hx.1.1]
          dsimp [fHat]
          rw [hy_eq]
          field_simp [hd]
          ring
      refine ⟨hconv_s, fun x hx y hy s t hs ht hst ↦ ?_⟩
      rw [haff (hconv_s hx hy hs ht hst), haff hx, haff hy]
      have hx1 : 0 < x 0 + 1 := by linarith [hx.1.1]
      have hy1 : 0 < y 0 + 1 := by linarith [hy.1.1]
      have hinv := convexOn_inv_Ioi.2 hx1 hy1 hs ht hst
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hinv ⊢
      have hcomb : (s * x 0 + t * y 0) + 1 = s * (x 0 + 1) + t * (y 0 + 1) := by
        calc
          (s * x 0 + t * y 0) + 1 = (s * x 0 + t * y 0) + (s + t) * 1 := by rw [hst, one_mul]
          _ = s * (x 0 + 1) + t * (y 0 + 1) := by ring
      rw [hcomb]
      have hc : (1 / 2 : ℝ) = s * (1 / 2) + t * (1 / 2) := by linarith
      linarith
  have hghom : IsPositivelyHomogeneousOn P (raySecant P fHat) :=
    (isPositivelyHomogeneousOn_raySecant_iff_map_zero hP_poly.isCompact h0P fHat).mpr hfHat0
  have henv := isConvexEnvelopeOn_raySecant_of_contDiffOn hP_poly hP_int
    (Or.inl (by norm_num [finrank_euclideanSpace_fin])) hfHat_diff hfHat_ray hfHat_facet hghom
  let gHat : E2 → ℝ := fun p ↦
    if 2 * p 0 < p 1 then p 1 * (-p 0 + 2 * p 1) / (2 * (p 0 + p 1)) else (1 / 2) * p 1
  have hsec_eq : Set.EqOn (raySecant P fHat) gHat P := fun p hpP ↦ by
    by_cases hp0 : p = 0
    · subst hp0; simp [raySecant_zero, hfHat0, gHat]
    · dsimp only [gHat]
      split_ifs with hlt
      · have hden_pos : 0 < -p 0 + 2 * p 1 := by linarith [hpP.1]
        have hM : 0 < 3 / (-p 0 + 2 * p 1) := div_pos (by norm_num) hden_pos
        have hset : rayScalarSet P p = Icc 0 (3 / (-p 0 + 2 * p 1)) := by
          ext α
          simp only [mem_rayScalarSet_iff, P, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mem_Icc]
          refine and_congr_right fun hα ↦
            ⟨fun h ↦ (le_div_iff₀ hden_pos).mpr (by linarith [h.2.2.2]), fun h ↦ ?_⟩
          have hα_le : α * (-p 0 + 2 * p 1) ≤ 3 := (le_div_iff₀ hden_pos).mp h
          have h3p0 : 3 * p 0 ≤ -p 0 + 2 * p 1 := by linarith [hlt]
          have hα0 : α * p 0 ≤ 1 := by
            have h1 : α * (3 * p 0) ≤ α * (-p 0 + 2 * p 1) := mul_le_mul_of_nonneg_left h3p0 hα
            linarith
          exact ⟨mul_nonneg hα hpP.1, mul_nonneg hα hpP.2.1, hα0, by linarith [hα_le]⟩
        have hsec := raySecant_eq_of_rayScalarSet_eq_Icc_zero h0P hfHat0 hp0 hM hset
        rw [hsec, inv_div]
        simp only [fHat, PiLp.smul_apply, smul_eq_mul]
        have hp01_pos : 0 < p 0 + p 1 := by linarith [hpP.1]
        have hden2 : 2 * (p 0 + p 1) ≠ 0 := by linarith
        rw [show 3 / (-p 0 + 2 * p 1) * p 0 + 1 =
          2 * (p 0 + p 1) / (-p 0 + 2 * p 1) by field_simp [hden_pos.ne']; ring]
        field_simp [hden_pos.ne', hden2]
      · push Not at hlt
        have hp0_pos : 0 < p 0 := by
          by_contra h0
          have hp0_0 : p 0 = 0 := le_antisymm (not_lt.mp h0) hpP.1
          have hp1_0 : p 1 = 0 := by nlinarith [hpP.2.1]
          exact hp0 (by ext i; fin_cases i <;> assumption)
        have hM : 0 < 1 / p 0 := div_pos zero_lt_one hp0_pos
        have hset : rayScalarSet P p = Icc 0 (1 / p 0) := by
          ext α
          simp only [mem_rayScalarSet_iff, P, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mem_Icc]
          refine and_congr_right fun hα ↦ ⟨fun h ↦ (le_div_iff₀ hp0_pos).mpr h.2.2.1,
            fun h ↦ ?_⟩
          have hα0 : α * p 0 ≤ 1 := (le_div_iff₀ hp0_pos).mp h
          have hα2 : -(α * p 0) + 2 * (α * p 1) ≤ 3 := by
            have : -(α * p 0) + 2 * (α * p 1) ≤ 3 * (α * p 0) := by nlinarith [hlt]
            linarith
          exact ⟨mul_nonneg hα hpP.1, mul_nonneg hα hpP.2.1, hα0, hα2⟩
        have hsec := raySecant_eq_of_rayScalarSet_eq_Icc_zero h0P hfHat0 hp0 hM hset
        rw [hsec]
        simp only [fHat, PiLp.smul_apply, smul_eq_mul]
        field_simp [hp0_pos.ne']
        ring
  have henv_gHat : Convex.IsConvexEnvelopeOn P fHat gHat :=
    henv.congr (Set.eqOn_refl _ _) hsec_eq
  let e : E2 ≃ᵃ[ℝ] (ℝ × ℝ) := translate2 1 0
  refine isConvexEnvelopeOn_comp_affineEquiv e ?_
  have hpre : e ⁻¹' locatelliPolytope = P := by
    ext p
    simp only [e, mem_preimage, locatelliPolytope_def, mem_ofPred_eq, translate2_apply, add_zero, P]
    constructor
    · rintro ⟨h1, h2, h3, h4, _⟩
      exact ⟨by linarith, h4, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, h2, by linarith⟩
  rw [hpre]
  refine henv_gHat.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · simp [fHat, locatelliFn_def, e, translate2_apply]
  · simp only [Function.comp_def, e, translate2_apply, add_zero, locatelliRepairedFormula_def, gHat,
      add_sub_cancel_right]
    split_ifs <;> ring

end Example3

/-! ### 4. Unconditional Non-Degenerate `0 ∉ P` Joint-Hypothesis Witness -/

section ZeroNotMemWitness

private lemma convexOn_sq_coord (k : Fin 2) {S : Set E2} (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun x : E2 ↦ (x k) ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← sub_nonneg]
  have hid : a * (x k) ^ 2 + b * (y k) ^ 2 - (a * x k + b * y k) ^ 2 =
      a * b * (x k - y k) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    subst ha1
    ring
  rw [hid]
  positivity

/-- Unconditional non-degenerate `0 ∉ P` witness jointly satisfying all hypotheses of
Theorem 1, Lemmas 1–3, Lemma 5, and Corollary 1 on `[1, 2]² ⊆ EuclideanSpace ℝ (Fin 2)` with the
smooth non-affine positively homogeneous function `f (x, y) = y ^ 2 / x`. -/
theorem theorem_main_zero_notMem_witness :
    let P : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ 1 ≤ p 1 ∧ p 1 ≤ 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 1) ^ 2 / p 0
    Convex.IsPolytope P ∧
      (interior P).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ P ∧
      (∀ x ∈ P, ∀ i : Fin 2, 0 ≤ x i) ∧
      ContDiffOn ℝ 1 f P ∧
      IsRayConcaveOn P f ∧
      (∀ F, Convex.IsFacet P F → ConvexOn ℝ F f) ∧
      IsPositivelyHomogeneousOn P (raySecant P f) ∧
      (fullDimRegions P).Nonempty ∧
      Convex.IsConvexEnvelopeOn P f (raySecant P f) ∧
      ConvexOn ℝ P f := by
  dsimp only
  let P : Set E2 := {p | 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ 1 ≤ p 1 ∧ p 1 ≤ 2}
  let f : E2 → ℝ := fun p ↦ (p 1) ^ 2 / p 0
  let l : Fin 4 → StrongDual ℝ E2 := ![
    -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
    -EuclideanSpace.proj 1, EuclideanSpace.proj 1]
  let c : Fin 4 → ℝ := ![-1, 2, -1, 2]
  have hPl : P = {x | ∀ i, l i x ≤ c i} := by
    ext x
    constructor
    · intro hx i; fin_cases i <;> simp [l, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · intro hx
      exact ⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1,
        by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩
  let z₀ : E2 := WithLp.toLp 2 ![3 / 2, 3 / 2]
  have hz₀ : z₀ ∈ P := by norm_num [P, z₀]
  have hP_poly : Convex.IsPolytope P := by
    refine isPolytope_of_halfspace_bounded l c hPl ⟨z₀, hz₀⟩
      (isBounded_e2_of_bound (R := 2) (by norm_num) fun x hx ↦ ?_)
    rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.2.2.1])]
    exact ⟨hx.2.1, hx.2.2.2⟩
  have hz₀_int : z₀ ∈ interior P := by
    refine mem_interior_of_ball (r := 1 / 4) (by norm_num) fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - z₀ 0| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le (x - z₀) 0) hx
    have h1 : |x 1 - z₀ 1| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le (x - z₀) 1) hx
    obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
    obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
    have hz0 : z₀ 0 = 3 / 2 := rfl
    have hz1 : z₀ 1 = 3 / 2 := rfl
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP_int : (interior P).Nonempty := ⟨z₀, hz₀_int⟩
  have h0_not : (0 : E2) ∉ P := by norm_num [P]
  have hnonneg : ∀ x ∈ P, ∀ i : Fin 2, 0 ≤ x i := by
    intro x hx i
    fin_cases i
    · exact zero_le_one.trans hx.1
    · exact zero_le_one.trans hx.2.2.1
  have hf_diff : ContDiffOn ℝ 1 f P := by
    let U : Set E2 := {p | p 0 ≠ 0}
    have hPU : P ⊆ U := fun p hp ↦ by dsimp [U]; linarith [hp.1]
    have hcd : ContDiffOn ℝ 1 f U := by
      have heq : f = fun p : E2 ↦ (EuclideanSpace.proj 1 p) ^ 2 / (EuclideanSpace.proj 0 p) := rfl
      rw [heq]
      exact ContDiffOn.div
        ((EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ E2).contDiff.pow 2).contDiffOn
        (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E2).contDiff.contDiffOn
        fun p hp ↦ hp
    exact hcd.mono hPU
  have hf_hom : IsPositivelyHomogeneousOn P f := by
    intro v hvP t ht _
    have hv0 : v 0 ≠ 0 := by linarith [hvP.1]
    simp only [f, PiLp.smul_apply, smul_eq_mul]
    field_simp [hv0, ht.ne']
  have hf_ray : IsRayConcaveOn P f :=
    isRayConcaveOn_of_isPositivelyHomogeneousOn hP_poly.isCompact hP_poly.convex hf_hom
  have hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f := by
    refine convexOn_of_tight_hyperplanes l c hPl hP_poly.convex fun i ↦ ?_
    have hconv_s : Convex ℝ {x ∈ P | l i x = c i} :=
      hP_poly.convex.inter ((convex_singleton (c i)).linear_preimage (l i).toLinearMap)
    fin_cases i
    · have haff : Set.EqOn f (fun x ↦ (x 1) ^ 2) {x ∈ P | l 0 x = c 0} := fun x hx ↦ by
        have hx0 : x 0 = 1 := by simpa [l, c] using hx.2
        simp [f, hx0]
      exact (convexOn_sq_coord 1 hconv_s).congr fun x hx ↦ (haff hx).symm
    · have haff : Set.EqOn f (fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2) {x ∈ P | l 1 x = c 1} :=
        fun x hx ↦ by
          have hx0 : x 0 = 2 := by simpa [l, c] using hx.2
          simp only [f, hx0]; ring
      exact ((convexOn_sq_coord 1 hconv_s).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr
        fun x hx ↦ (haff hx).symm
    · have haff : Set.EqOn f (fun x ↦ (x 0)⁻¹) {x ∈ P | l 2 x = c 2} := fun x hx ↦ by
        have hx1 : x 1 = 1 := by simpa [l, c] using hx.2
        simp [f, hx1]
      refine ⟨hconv_s, fun x hx y hy a b ha hb hab ↦ ?_⟩
      rw [haff (hconv_s hx hy ha hb hab), haff hx, haff hy]
      have hx0 : 0 < x 0 := by linarith [hx.1.1]
      have hy0 : 0 < y 0 := by linarith [hy.1.1]
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        convexOn_inv_Ioi.2 hx0 hy0 ha hb hab
    · have haff : Set.EqOn f (fun x ↦ 4 * (x 0)⁻¹) {x ∈ P | l 3 x = c 3} := fun x hx ↦ by
        have hx1 : x 1 = 2 := by simpa [l, c] using hx.2
        simp only [f, hx1]; ring
      refine ⟨hconv_s, fun x hx y hy a b ha hb hab ↦ ?_⟩
      rw [haff (hconv_s hx hy ha hb hab), haff hx, haff hy]
      have hx0 : 0 < x 0 := by linarith [hx.1.1]
      have hy0 : 0 < y 0 := by linarith [hy.1.1]
      have hinv := convexOn_inv_Ioi.2 hx0 hy0 ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hinv ⊢
      linarith
  have hghom : IsPositivelyHomogeneousOn P (raySecant P f) :=
    hf_hom.congr (raySecant_eq_self_of_isPositivelyHomogeneousOn hP_poly.isCompact hf_hom).symm
  have hreg_ne : (fullDimRegions P).Nonempty := by
    have hz_mem : z₀ ∈ ⋃ B ∈ fullDimRegions P, B := by
      rw [biUnion_fullDimRegions_eq hP_poly hP_int]
      exact hz₀
    obtain ⟨B, hB, _⟩ := mem_iUnion₂.mp hz_mem
    exact ⟨B, hB⟩
  have henv : Convex.IsConvexEnvelopeOn P f (raySecant P f) :=
    isConvexEnvelopeOn_raySecant_of_contDiffOn hP_poly hP_int
      (Or.inr fun h0int ↦ h0_not (interior_subset h0int)) hf_diff hf_ray hf_facet hghom
  have hconv : ConvexOn ℝ P f :=
    convexOn_of_isPositivelyHomogeneousOn hP_poly hP_int hf_diff hf_facet hf_hom
  exact ⟨hP_poly, hP_int, h0_not, hnonneg, hf_diff, hf_ray, hf_facet, hghom, hreg_ne, henv, hconv⟩

end ZeroNotMemWitness

end Papers.arxiv_2105_03532
