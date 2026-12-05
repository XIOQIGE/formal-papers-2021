module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2105_00323.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III Capacity Polytopes, Extreme-Point Convex Decompositions, and Remarks

This module formalizes all Section III capacity and bound region
polytopes of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai,
*"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"*
(`arXiv:2105.00323v1`), including closedness, convexity, extreme-point convex-hull decompositions
via `quadRegion_subset_of_convex`, Remark 1, Remark 2
(`\label{remark:weakvsstrong}` including the sharp strict-inclusion criterion and boundary
counterexample), and the Section III.B (`main.tex` lines 479–530) illustrative benchmarks.

## Main declarations

- **Canonical 2D rate-quadrilateral geometry**:
  `quadRegion`, `quadCorner`, `isClosed_quadRegion`, `convex_quadRegion`,
  `quadCorner_mem_quadRegion`, `quadRegion_subset_of_convex`.
- **Theorem 1 & Remarks 1–2 no-CSIT regions**:
  `betaNo1`, `betaNo2`, `nonBlindNNCapacityRegion`, `nonBlindNNSimplifiedRegion`,
  `nonBlindNNCorner`, `noSideInfoNNRegion`, `weaker_receiver_higher_rate_benchmark`,
  `nonBlindNNCapacityRegion_eq_noSideInfoNNRegion_of_eps2_eq_one`,
  `noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff`, `remark2_boundary_counterexample`.
- **Lemma 1 & Theorem 2 delayed-CSIT outer-bound/capacity region**:
  `betaDelayed1`, `betaDelayed2`, `delayedCSITOuterRegion`, `delayedCSITCorner`.
- **Theorem 4 no-CSIT blind inner-bound region**:
  `blindNNInnerRegion`, `blindNNInnerCorner`,
  `blindNNInnerRegion_eq_nonBlindNNSimplifiedRegion_of_delta1_eq_zero`.
- **Section III.B illustrative benchmarks**:
  `noSideInfo_half_threeQuarters_benchmark`, `symmetric_noCSIT_max_sumRate`,
  `delayedCSIT_symmetric_benchmarks`.

## Source correspondence

In `main.tex`:
- `\label{THM:Capacity_Out_BIC_No}`, `\label{Eq:Beta_No}`: `betaNo1`, `betaNo2`,
  `nonBlindNNCapacityRegion`, `nonBlindNNCorner`.
- `\label{remark:degraded}`, `\label{Eq:weakerhashigherrate}`: `nonBlindNNSimplifiedRegion`,
  `weaker_receiver_higher_rate_benchmark`.
- `\label{remark:weakvsstrong}`: `noSideInfoNNRegion`,
  `nonBlindNNCapacityRegion_eq_noSideInfoNNRegion_of_eps2_eq_one`,
  `noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff`, `remark2_boundary_counterexample`.
- `\label{LEM:Capacity_Out_BIC_Delayed}`, `\label{Eq:Beta_Delayed}`: `betaDelayed1`,
  `betaDelayed2`, `delayedCSITOuterRegion`, `delayedCSITCorner`.
- `\label{THM:Blind-Ach}`, `\label{Eq:Capacity_Inner_BIC_No}`: `blindNNInnerRegion`,
  `blindNNInnerCorner`.

## Formalization Notes

Remark 2 (`\label{remark:weakvsstrong}`, `main.tex` line 366) states that under $\delta_2 \ge
\delta_1$, any $\epsilon_2 < 1$ yields an outer-bound region strictly larger than the
no-side-information capacity region. At the symmetric boundary $\delta_1 = \delta_2$ with
$\epsilon_1 = 1$ (e.g. $\delta_1 = \delta_2 = 1/2, \epsilon_1 = 1, \epsilon_2 = 0$), both regions
equal $\{R_1, R_2 \ge 0 \mid R_1 + R_2 \le 1 - \delta_1\}$ (`remark2_boundary_counterexample`).
Strict inclusion holds if and only if $\delta_1 < \delta_2 \lor \epsilon_1 < 1$
(`noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_00323

/-! ### 1. Canonical 2D rate-quadrilateral geometry and convex-hull reduction -/

section QuadRegion

/-- Canonical 2D rate quadrilateral
$\{(R_1, R_2) \in \mathbb{R}^2 \mid 0 \le R_1,\; 0 \le R_2,\; a R_1 + R_2 \le C_2,\;
R_1 + b R_2 \le C_1\}$. -/
def quadRegion (C₁ C₂ a b : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ a * R.1 + R.2 ≤ C₂ ∧ R.1 + b * R.2 ≤ C₁}

lemma quadRegion_def (C₁ C₂ a b : ℝ) :
    quadRegion C₁ C₂ a b =
      {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ a * R.1 + R.2 ≤ C₂ ∧ R.1 + b * R.2 ≤ C₁} := by rfl

@[simp, grind =]
theorem mem_quadRegion_iff {C₁ C₂ a b : ℝ} {R : ℝ × ℝ} :
    R ∈ quadRegion C₁ C₂ a b ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧ a * R.1 + R.2 ≤ C₂ ∧ R.1 + b * R.2 ≤ C₁ := Iff.rfl

/-- Non-axial corner point $\bigl(\frac{C_1 - b C_2}{1 - a b},\; \frac{C_2 - a C_1}{1 - a b}\bigr)$
of `quadRegion C₁ C₂ a b` when $a b < 1$. -/
noncomputable def quadCorner (C₁ C₂ a b : ℝ) : ℝ × ℝ :=
  ((C₁ - b * C₂) / (1 - a * b), (C₂ - a * C₁) / (1 - a * b))

lemma quadCorner_def (C₁ C₂ a b : ℝ) :
    quadCorner C₁ C₂ a b = ((C₁ - b * C₂) / (1 - a * b), (C₂ - a * C₁) / (1 - a * b)) := by rfl

@[simp, grind =]
theorem quadCorner_fst (C₁ C₂ a b : ℝ) :
    (quadCorner C₁ C₂ a b).1 = (C₁ - b * C₂) / (1 - a * b) := by rfl

@[simp, grind =]
theorem quadCorner_snd (C₁ C₂ a b : ℝ) :
    (quadCorner C₁ C₂ a b).2 = (C₂ - a * C₁) / (1 - a * b) := by rfl

/-- Topological closedness of `quadRegion C₁ C₂ a b`. -/
theorem isClosed_quadRegion (C₁ C₂ a b : ℝ) : IsClosed (quadRegion C₁ C₂ a b) := by
  rw [quadRegion_def]
  exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_const continuous_snd).inter <|
      (isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd)
        continuous_const).inter
        (isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const)

/-- Convexity of `quadRegion C₁ C₂ a b` over `ℝ`. -/
theorem convex_quadRegion (C₁ C₂ a b : ℝ) : Convex ℝ (quadRegion C₁ C₂ a b) := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, h1x, h2x⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂, h1y, h2y⟩ u v hu hv huv
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · calc
      a * (u * x₁ + v * y₁) + (u * x₂ + v * y₂) =
          u * (a * x₁ + x₂) + v * (a * y₁ + y₂) := by ring
      _ ≤ u * C₂ + v * C₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1x hu) (mul_le_mul_of_nonneg_left h1y hv)
      _ = C₂ := by linear_combination C₂ * huv
  · calc
      (u * x₁ + v * y₁) + b * (u * x₂ + v * y₂) =
          u * (x₁ + b * x₂) + v * (y₁ + b * y₂) := by ring
      _ ≤ u * C₁ + v * C₁ :=
        add_le_add (mul_le_mul_of_nonneg_left h2x hu) (mul_le_mul_of_nonneg_left h2y hv)
      _ = C₁ := by linear_combination C₁ * huv

/-- When $a C_1 \le C_2$, $b C_2 \le C_1$, and $a b < 1$, `quadCorner C₁ C₂ a b` belongs to
`quadRegion C₁ C₂ a b` and satisfies both slanted constraints with equality. -/
theorem quadCorner_mem_quadRegion {C₁ C₂ a b : ℝ}
    (haC₁ : a * C₁ ≤ C₂) (hbC₂ : b * C₂ ≤ C₁) (hab : a * b < 1) :
    quadCorner C₁ C₂ a b ∈ quadRegion C₁ C₂ a b ∧
      a * (quadCorner C₁ C₂ a b).1 + (quadCorner C₁ C₂ a b).2 = C₂ ∧
      (quadCorner C₁ C₂ a b).1 + b * (quadCorner C₁ C₂ a b).2 = C₁ := by
  have hd : 0 < 1 - a * b := sub_pos.mpr hab
  have hd_ne : 1 - a * b ≠ 0 := hd.ne'
  have h1 : a * (quadCorner C₁ C₂ a b).1 + (quadCorner C₁ C₂ a b).2 = C₂ := by
    rw [quadCorner_fst, quadCorner_snd, mul_div_assoc', ← add_div, div_eq_iff hd_ne]; ring
  have h2 : (quadCorner C₁ C₂ a b).1 + b * (quadCorner C₁ C₂ a b).2 = C₁ := by
    rw [quadCorner_fst, quadCorner_snd, mul_div_assoc', ← add_div, div_eq_iff hd_ne]; ring
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hbC₂) hd.le, div_nonneg (sub_nonneg.mpr haC₁) hd.le,
    h1.le, h2.le⟩, h1, h2⟩

private lemma horizontal_segment_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {x M y : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (h0y : (0, y) ∈ S) (hMy : (M, y) ∈ S) :
    (x, y) ∈ S := by
  rcases eq_or_lt_of_le (hx0.trans hxM) with hMeq | hMpos
  · have hx : x = 0 := le_antisymm (hxM.trans hMeq.symm.le) hx0
    rwa [hx]
  · have hconv := hS hMy h0y (a := x / M) (b := 1 - x / M)
      (div_nonneg hx0 hMpos.le) (sub_nonneg.mpr ((div_le_one hMpos).mpr hxM)) (by ring)
    have hpt : (x / M) • (M, y) + (1 - x / M) • ((0 : ℝ), y) = (x, y) := by
      ext <;> dsimp <;> field_simp [hMpos.ne'] <;> ring
    rwa [hpt] at hconv

private lemma vertical_segment_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {y C₂ : ℝ} (hy0 : 0 ≤ y) (hyC : y ≤ C₂) (h00 : ((0 : ℝ), (0 : ℝ)) ∈ S) (h0C : (0, C₂) ∈ S) :
    ((0 : ℝ), y) ∈ S := by
  rcases eq_or_lt_of_le (hy0.trans hyC) with hCeq | hCpos
  · have hy : y = 0 := le_antisymm (hyC.trans hCeq.symm.le) hy0
    rwa [hy]
  · have hconv := hS h0C h00 (a := y / C₂) (b := 1 - y / C₂)
      (div_nonneg hy0 hCpos.le) (sub_nonneg.mpr ((div_le_one hCpos).mpr hyC)) (by ring)
    have hpt : (y / C₂) • ((0 : ℝ), C₂) + (1 - y / C₂) • ((0 : ℝ), (0 : ℝ)) = (0, y) := by
      ext <;> dsimp <;> field_simp [hCpos.ne'] <;> ring
    rwa [hpt] at hconv

/-- **Extreme-point convex-hull reduction for `quadRegion`**: any convex set `S` containing
`(0, 0)`, `(C₁, 0)`, `(0, C₂)`, and (whenever `a * b < 1`) `quadCorner C₁ C₂ a b` contains the
entire `quadRegion C₁ C₂ a b`. -/
theorem quadRegion_subset_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {C₁ C₂ a b : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haC₁ : a * C₁ ≤ C₂) (hbC₂ : b * C₂ ≤ C₁)
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ S) (hC10 : (C₁, (0 : ℝ)) ∈ S) (h0C2 : ((0 : ℝ), C₂) ∈ S)
    (hCorner : a * b < 1 → quadCorner C₁ C₂ a b ∈ S) :
    quadRegion C₁ C₂ a b ⊆ S := by
  rintro ⟨R₁, R₂⟩ ⟨hR₁0, hR₂0, hB1, hB2⟩
  have hR₁C₁ : R₁ ≤ C₁ := by nlinarith
  have hR₂C₂ : R₂ ≤ C₂ := by nlinarith
  have h0R₂ : ((0 : ℝ), R₂) ∈ S := vertical_segment_mem_of_convex hS hR₂0 hR₂C₂ h00 h0C2
  rcases eq_or_lt_of_le hC₁ with rfl | hC₁pos
  · have hR₁z : R₁ = 0 := le_antisymm hR₁C₁ hR₁0
    rwa [hR₁z]
  rcases eq_or_lt_of_le hC₂ with rfl | hC₂pos
  · have hR₂z : R₂ = 0 := le_antisymm hR₂C₂ hR₂0
    rw [hR₂z]
    exact horizontal_segment_mem_of_convex hS hR₁0 hR₁C₁ h00 hC10
  have hab_le : a * b ≤ 1 := by
    have hmul : (a * b) * C₂ ≤ 1 * C₂ := by
      calc
        (a * b) * C₂ = a * (b * C₂) := by ring
        _ ≤ a * C₁ := mul_le_mul_of_nonneg_left hbC₂ ha
        _ ≤ 1 * C₂ := by linarith
    exact le_of_mul_le_mul_right hmul hC₂pos
  rcases lt_or_eq_of_le hab_le with hab_lt | hab_eq
  · obtain ⟨⟨hP₁0, hP₂0, _, _⟩, hPeq1, hPeq2⟩ := quadCorner_mem_quadRegion haC₁ hbC₂ hab_lt
    have hPmem : quadCorner C₁ C₂ a b ∈ S := hCorner hab_lt
    set P₁ := (quadCorner C₁ C₂ a b).1
    set P₂ := (quadCorner C₁ C₂ a b).2
    rcases le_or_gt R₂ P₂ with hle | hgt
    · rcases eq_or_lt_of_le hP₂0 with hP₂z | hP₂pos
      · have hR₂z : R₂ = 0 := le_antisymm (hle.trans hP₂z.symm.le) hR₂0
        rw [hR₂z]
        exact horizontal_segment_mem_of_convex hS hR₁0 hR₁C₁ h00 hC10
      · let t := R₂ / P₂
        have ht0 : 0 ≤ t := div_nonneg hR₂0 hP₂pos.le
        have ht1 : t ≤ 1 := (div_le_one hP₂pos).mpr hle
        have hQmem := hS hPmem hC10 (a := t) (b := 1 - t) ht0 (sub_nonneg.mpr ht1) (by ring)
        have hQ : t • (P₁, P₂) + (1 - t) • (C₁, (0 : ℝ)) = (C₁ - b * R₂, R₂) := by
          ext <;> dsimp [t]
          · have hC₁eq : P₁ = C₁ - b * P₂ := by linarith
            rw [hC₁eq]; field_simp [hP₂pos.ne']; ring
          · field_simp [hP₂pos.ne']; ring
        rw [hQ] at hQmem
        exact horizontal_segment_mem_of_convex hS hR₁0 (by linarith) h0R₂ hQmem
    · have hP₂lt : P₂ < C₂ := hgt.trans_le hR₂C₂
      have ha_pos : 0 < a := by
        by_contra ha0; push Not at ha0
        have haz : a = 0 := le_antisymm ha0 ha
        have : P₂ = C₂ := by
          simp only [P₂, quadCorner_snd, haz, zero_mul, sub_zero, div_one]
        linarith
      let u := (C₂ - R₂) / (C₂ - P₂)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hR₂C₂) (sub_pos.mpr hP₂lt).le
      have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hP₂lt)).mpr (by linarith)
      have hQmem := hS hPmem h0C2 (a := u) (b := 1 - u) hu0 (sub_nonneg.mpr hu1) (by ring)
      have hQ : u • (P₁, P₂) + (1 - u) • ((0 : ℝ), C₂) = ((C₂ - R₂) / a, R₂) := by
        ext <;> dsimp [u]
        · have hC₂eq : C₂ - P₂ = a * P₁ := by linarith
          have hP₁_ne : P₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hC₂eq; linarith
          rw [hC₂eq]; field_simp [ha_pos.ne', hP₁_ne]; ring
        · field_simp [(sub_pos.mpr hP₂lt).ne']; ring
      rw [hQ] at hQmem
      have hR₁_le : R₁ ≤ (C₂ - R₂) / a := (le_div_iff₀' ha_pos).mpr (by linarith)
      exact horizontal_segment_mem_of_convex hS hR₁0 hR₁_le h0R₂ hQmem
  · have ha_pos : 0 < a := by
      by_contra ha0; push Not at ha0
      have haz : a = 0 := le_antisymm ha0 ha
      rw [haz, zero_mul] at hab_eq; norm_num at hab_eq
    have haC₁_eq : C₂ = a * C₁ := by
      have : C₂ ≤ a * C₁ := by
        calc
          C₂ = (a * b) * C₂ := by rw [hab_eq, one_mul]
          _ = a * (b * C₂) := by ring
          _ ≤ a * C₁ := mul_le_mul_of_nonneg_left hbC₂ ha
      exact le_antisymm this haC₁
    let u := (C₂ - R₂) / C₂
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hR₂C₂) hC₂pos.le
    have hu1 : u ≤ 1 := (div_le_one hC₂pos).mpr (by linarith)
    have hQmem := hS hC10 h0C2 (a := u) (b := 1 - u) hu0 (sub_nonneg.mpr hu1) (by ring)
    have hQ : u • (C₁, (0 : ℝ)) + (1 - u) • ((0 : ℝ), C₂) = ((C₂ - R₂) / a, R₂) := by
      ext <;> dsimp [u]
      · rw [haC₁_eq]; field_simp [ha_pos.ne', hC₁pos.ne']; ring
      · field_simp [hC₂pos.ne']; ring
    rw [hQ] at hQmem
    have hR₁_le : R₁ ≤ (C₂ - R₂) / a := (le_div_iff₀' ha_pos).mpr (by linarith)
    exact horizontal_segment_mem_of_convex hS hR₁0 hR₁_le h0R₂ hQmem

end QuadRegion

/-! ### 2. Theorem 1 and Remarks 1–2: No-CSIT regions -/

section NoCSITRegions

/-- Coefficient $\beta_1^{\mathrm{no}} = \epsilon_2 \min\left\{\frac{1 - \delta_2}{1 - \delta_1},
1\right\}$ in Theorem 1 (`\label{Eq:Beta_No}` with $i = 1, \bar{i} = 2$). -/
noncomputable def betaNo1 (δ₁ δ₂ ε₂ : ℝ) : ℝ :=
  ε₂ * min ((1 - δ₂) / (1 - δ₁)) 1

lemma betaNo1_def (δ₁ δ₂ ε₂ : ℝ) :
    betaNo1 δ₁ δ₂ ε₂ = ε₂ * min ((1 - δ₂) / (1 - δ₁)) 1 := by rfl

/-- Coefficient $\beta_2^{\mathrm{no}} = \epsilon_1 \min\left\{\frac{1 - \delta_1}{1 - \delta_2},
1\right\}$ in Theorem 1 (`\label{Eq:Beta_No}` with $i = 2, \bar{i} = 1$). -/
noncomputable def betaNo2 (δ₁ δ₂ ε₁ : ℝ) : ℝ :=
  ε₁ * min ((1 - δ₁) / (1 - δ₂)) 1

lemma betaNo2_def (δ₁ δ₂ ε₁ : ℝ) :
    betaNo2 δ₁ δ₂ ε₁ = ε₁ * min ((1 - δ₁) / (1 - δ₂)) 1 := by rfl

theorem betaNo1_swap (δ₁ δ₂ ε₁ : ℝ) : betaNo1 δ₂ δ₁ ε₁ = betaNo2 δ₁ δ₂ ε₁ := by rfl

theorem betaNo2_swap (δ₁ δ₂ ε₂ : ℝ) : betaNo2 δ₂ δ₁ ε₂ = betaNo1 δ₁ δ₂ ε₂ := by rfl

@[simp, grind =]
theorem betaNo1_of_le {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₁ : δ₁ < 1) (ε₂ : ℝ) :
    betaNo1 δ₁ δ₂ ε₂ = ε₂ * ((1 - δ₂) / (1 - δ₁)) := by
  rw [betaNo1_def, min_eq_left]
  exact (div_le_one (sub_pos.mpr hδ₁)).mpr (by linarith)

@[simp, grind =]
theorem betaNo2_of_le {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) (ε₁ : ℝ) :
    betaNo2 δ₁ δ₂ ε₁ = ε₁ := by
  rw [betaNo2_def, min_eq_right, mul_one]
  exact (one_le_div (sub_pos.mpr hδ₂)).mpr (by linarith)

@[simp, grind =]
theorem betaNo1_of_ge {δ₁ δ₂ : ℝ} (h21 : δ₂ ≤ δ₁) (hδ₁ : δ₁ < 1) (ε₂ : ℝ) :
    betaNo1 δ₁ δ₂ ε₂ = ε₂ :=
  betaNo2_of_le h21 hδ₁ ε₂

@[simp, grind =]
theorem betaNo2_of_ge {δ₁ δ₂ : ℝ} (h21 : δ₂ ≤ δ₁) (hδ₂ : δ₂ < 1) (ε₁ : ℝ) :
    betaNo2 δ₁ δ₂ ε₁ = ε₁ * ((1 - δ₁) / (1 - δ₂)) :=
  betaNo1_of_le h21 hδ₂ ε₁

theorem betaNo1_self {δ : ℝ} (hδ : δ < 1) (ε₂ : ℝ) : betaNo1 δ δ ε₂ = ε₂ := by
  rw [betaNo1_of_le le_rfl hδ, div_self (sub_pos.mpr hδ).ne', mul_one]

theorem betaNo2_self {δ : ℝ} (hδ : δ < 1) (ε₁ : ℝ) : betaNo2 δ δ ε₁ = ε₁ :=
  betaNo2_of_le le_rfl hδ ε₁

@[simp, grind =]
theorem betaNo1_zero_right (δ₁ δ₂ : ℝ) : betaNo1 δ₁ δ₂ 0 = 0 := by simp [betaNo1_def]

@[simp, grind =]
theorem betaNo2_zero_right (δ₁ δ₂ : ℝ) : betaNo2 δ₁ δ₂ 0 = 0 := by simp [betaNo2_def]

theorem betaNo1_nonneg {δ₁ δ₂ ε₂ : ℝ} (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ ≤ 1) (hε₂ : 0 ≤ ε₂) :
    0 ≤ betaNo1 δ₁ δ₂ ε₂ :=
  mul_nonneg hε₂ (le_min (div_nonneg (sub_nonneg.mpr hδ₂) (sub_pos.mpr hδ₁).le) zero_le_one)

theorem betaNo2_nonneg {δ₁ δ₂ ε₁ : ℝ} (hδ₁ : δ₁ ≤ 1) (hδ₂ : δ₂ < 1) (hε₁ : 0 ≤ ε₁) :
    0 ≤ betaNo2 δ₁ δ₂ ε₁ :=
  betaNo1_nonneg hδ₂ hδ₁ hε₁

/-- **No-CSIT non-blind capacity region** $\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$
in Theorem 1. -/
def nonBlindNNCapacityRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      betaNo1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ ∧
      R.1 + betaNo2 δ₁ δ₂ ε₁ * R.2 ≤ 1 - δ₁}

lemma nonBlindNNCapacityRegion_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ =
      quadRegion (1 - δ₁) (1 - δ₂) (betaNo1 δ₁ δ₂ ε₂) (betaNo2 δ₁ δ₂ ε₁) := by rfl

@[simp, grind =]
theorem mem_nonBlindNNCapacityRegion_iff {δ₁ δ₂ ε₁ ε₂ : ℝ} {R : ℝ × ℝ} :
    R ∈ nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        betaNo1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ ∧
        R.1 + betaNo2 δ₁ δ₂ ε₁ * R.2 ≤ 1 - δ₁ := Iff.rfl

theorem isClosed_nonBlindNNCapacityRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    IsClosed (nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂) :=
  isClosed_quadRegion _ _ _ _

theorem convex_nonBlindNNCapacityRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    Convex ℝ (nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂) :=
  convex_quadRegion _ _ _ _

theorem swap_mem_nonBlindNNCapacityRegion {δ₁ δ₂ ε₁ ε₂ : ℝ} {R : ℝ × ℝ}
    (hR : R ∈ nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂) :
    R.swap ∈ nonBlindNNCapacityRegion δ₂ δ₁ ε₂ ε₁ := by
  rcases hR with ⟨hR₁, hR₂, hB1, hB2⟩
  refine ⟨hR₂, hR₁, ?_, ?_⟩
  · dsimp only [Prod.fst_swap, Prod.snd_swap]; rw [betaNo1_swap]; linarith
  · dsimp only [Prod.fst_swap, Prod.snd_swap]; rw [betaNo2_swap]; linarith

/-- **Simplified no-CSIT non-blind capacity region** when $\delta_1 \le \delta_2$ (Remark 1). -/
def nonBlindNNSimplifiedRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ε₂ * ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂ ∧
      R.1 + ε₁ * R.2 ≤ 1 - δ₁}

lemma nonBlindNNSimplifiedRegion_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂ =
      quadRegion (1 - δ₁) (1 - δ₂) (ε₂ * ((1 - δ₂) / (1 - δ₁))) ε₁ := by rfl

@[simp, grind =]
theorem mem_nonBlindNNSimplifiedRegion_iff {δ₁ δ₂ ε₁ ε₂ : ℝ} {R : ℝ × ℝ} :
    R ∈ nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂ ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        ε₂ * ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂ ∧
        R.1 + ε₁ * R.2 ≤ 1 - δ₁ := Iff.rfl

/-- Non-axial corner point of `nonBlindNNSimplifiedRegion`. -/
noncomputable def nonBlindNNCorner (δ₁ δ₂ ε₁ ε₂ : ℝ) : ℝ × ℝ :=
  quadCorner (1 - δ₁) (1 - δ₂) (ε₂ * ((1 - δ₂) / (1 - δ₁))) ε₁

lemma nonBlindNNCorner_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    nonBlindNNCorner δ₁ δ₂ ε₁ ε₂ =
      quadCorner (1 - δ₁) (1 - δ₂) (ε₂ * ((1 - δ₂) / (1 - δ₁))) ε₁ := by rfl

theorem nonBlindNNCapacityRegion_eq_simplified_of_le {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1)
    (ε₁ ε₂ : ℝ) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ = nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂ := by
  ext R; simp [betaNo1_of_le h12 (h12.trans_lt hδ₂), betaNo2_of_le h12 hδ₂]

theorem nonBlindNNSimplifiedRegion_subset_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ S) (hC10 : (1 - δ₁, (0 : ℝ)) ∈ S)
    (h0C2 : ((0 : ℝ), 1 - δ₂) ∈ S)
    (hCorner : ε₂ * ((1 - δ₂) / (1 - δ₁)) * ε₁ < 1 → nonBlindNNCorner δ₁ δ₂ ε₁ ε₂ ∈ S) :
    nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂ ⊆ S := by
  have h1_sub_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr (h12.trans_lt hδ₂1)
  have h1_sub_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  rw [nonBlindNNSimplifiedRegion_def]
  refine quadRegion_subset_of_convex hS h1_sub_δ₁.le h1_sub_δ₂.le
    (mul_nonneg hε₂0 (div_nonneg h1_sub_δ₂.le h1_sub_δ₁.le)) hε₁0 ?_ (by nlinarith)
    h00 hC10 h0C2 hCorner
  rw [mul_assoc, div_mul_cancel₀ _ h1_sub_δ₁.ne']
  nlinarith

/-- **Remark 1**: at $(\delta_1, \delta_2, \epsilon_1,
\epsilon_2) = (1/3, 1/2, 2/3, 1/6)$, $(4/11, 5/11)$ belongs to
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$, gives the weaker receiver a strictly higher
rate ($4/11 < 5/11$), and uniquely maximizes $R_1 + R_2$ at $9/11$. -/
theorem weaker_receiver_higher_rate_benchmark :
    ((4 / 11 : ℝ), (5 / 11 : ℝ)) ∈
      nonBlindNNCapacityRegion (1 / 3) (1 / 2) (2 / 3) (1 / 6) ∧
      (4 / 11 : ℝ) < 5 / 11 ∧
      ∀ R ∈ nonBlindNNCapacityRegion (1 / 3) (1 / 2) (2 / 3) (1 / 6), R.1 + R.2 ≤ 9 / 11 := by
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le (by norm_num) (by norm_num)]
  refine ⟨by rw [mem_nonBlindNNSimplifiedRegion_iff]; norm_num, by norm_num, ?_⟩
  rintro ⟨R₁, R₂⟩ ⟨hR₁0, hR₂0, hB1, hB2⟩
  linarith

/-- **No-CSIT no-side-information degraded capacity region** when $\delta_1 \le \delta_2$. -/
def noSideInfoNNRegion (δ₁ δ₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂}

lemma noSideInfoNNRegion_def (δ₁ δ₂ : ℝ) :
    noSideInfoNNRegion δ₁ δ₂ =
      {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂} := by rfl

@[simp, grind =]
theorem mem_noSideInfoNNRegion_iff {δ₁ δ₂ : ℝ} {R : ℝ × ℝ} :
    R ∈ noSideInfoNNRegion δ₁ δ₂ ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂ := Iff.rfl

theorem noSideInfoNNRegion_subset_nonBlindNNCapacityRegion
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1) (hε₁1 : ε₁ ≤ 1) (hε₂1 : ε₂ ≤ 1) :
    noSideInfoNNRegion δ₁ δ₂ ⊆ nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ := by
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1]
  rintro ⟨R₁, R₂⟩ ⟨hR₁0, hR₂0, hB1⟩
  have h1_sub_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr (h12.trans_lt hδ₂1)
  have h1_sub_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hratio : 0 ≤ (1 - δ₂) / (1 - δ₁) := div_nonneg h1_sub_δ₂.le h1_sub_δ₁.le
  have h1 : ε₂ * ((1 - δ₂) / (1 - δ₁)) * R₁ ≤ ((1 - δ₂) / (1 - δ₁)) * R₁ := by
    nlinarith [mul_nonneg hratio hR₁0]
  have hsum : R₁ + R₂ ≤ 1 - δ₁ := by
    have hmul := mul_le_mul_of_nonneg_left hB1 (div_nonneg h1_sub_δ₁.le h1_sub_δ₂.le)
    rw [mul_add, ← mul_assoc, div_mul_div_cancel₀ h1_sub_δ₂.ne', div_self h1_sub_δ₁.ne', one_mul,
      div_mul_cancel₀ _ h1_sub_δ₂.ne'] at hmul
    have hge1 : 1 ≤ (1 - δ₁) / (1 - δ₂) := (one_le_div h1_sub_δ₂).mpr (by linarith)
    nlinarith
  exact ⟨hR₁0, hR₂0, by linarith, by nlinarith⟩

/-- **Remark 2, part 1**: when $\delta_1 \le \delta_2 < 1$ and the
weaker receiver has no side-information ($\epsilon_2 = 1$),
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}(\delta_1, \delta_2, \epsilon_1, 1) =
\mathrm{noSideInfoNNRegion}\;\delta_1\;\delta_2$. -/
theorem nonBlindNNCapacityRegion_eq_noSideInfoNNRegion_of_eps2_eq_one
    {δ₁ δ₂ ε₁ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1) (hε₁1 : ε₁ ≤ 1) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ 1 = noSideInfoNNRegion δ₁ δ₂ := by
  refine Set.Subset.antisymm ?_
    (noSideInfoNNRegion_subset_nonBlindNNCapacityRegion h12 hδ₂1 hε₁1 le_rfl)
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1]
  rintro ⟨R₁, R₂⟩ ⟨hR₁0, hR₂0, hB1, _⟩
  exact ⟨hR₁0, hR₂0, by linarith⟩

/-- **Remark 2, sharp strict-inclusion criterion**: under
$\delta_1 \le \delta_2 < 1$, $\epsilon_1 \in [0, 1]$, and $\epsilon_2 \in [0, 1)$, the capacity
region `nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂` strictly contains `noSideInfoNNRegion δ₁ δ₂` if and
only if $\delta_1 < \delta_2 \lor \epsilon_1 < 1$. -/
theorem noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ < 1) :
    noSideInfoNNRegion δ₁ δ₂ ⊂ nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ↔
      δ₁ < δ₂ ∨ ε₁ < 1 := by
  have hsub := noSideInfoNNRegion_subset_nonBlindNNCapacityRegion h12 hδ₂1 hε₁1 hε₂1.le
  refine ⟨fun hssub ↦ ?_, fun hor ↦ Set.ssubset_iff_of_subset hsub |>.mpr ?_⟩
  · by_contra hnot
    push Not at hnot
    have hδeq : δ₁ = δ₂ := le_antisymm h12 hnot.1
    have hε₁eq : ε₁ = 1 := le_antisymm hε₁1 hnot.2
    apply hssub.ne
    subst hδeq hε₁eq
    rw [nonBlindNNCapacityRegion_eq_simplified_of_le le_rfl hδ₂1]
    ext ⟨R₁, R₂⟩
    simp only [mem_noSideInfoNNRegion_iff, mem_nonBlindNNSimplifiedRegion_iff,
      div_self (sub_pos.mpr hδ₂1).ne', one_mul, mul_one]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by nlinarith, h3⟩, fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩⟩
  · have h1_sub_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr (h12.trans_lt hδ₂1)
    have h1_sub_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
    have hratio_le : (1 - δ₂) / (1 - δ₁) ≤ 1 := (div_le_one h1_sub_δ₁).mpr (by linarith)
    have hratio_pos : 0 < (1 - δ₂) / (1 - δ₁) := div_pos h1_sub_δ₂ h1_sub_δ₁
    have hab : (ε₂ * ((1 - δ₂) / (1 - δ₁))) * ε₁ < 1 := by
      have hlt1 : ε₂ * ((1 - δ₂) / (1 - δ₁)) < 1 := by nlinarith
      nlinarith [mul_nonneg hε₂0 hratio_pos.le]
    have haC₁ : (ε₂ * ((1 - δ₂) / (1 - δ₁))) * (1 - δ₁) ≤ 1 - δ₂ := by
      rw [mul_assoc, div_mul_cancel₀ _ h1_sub_δ₁.ne']; nlinarith
    have hbC₂ : ε₁ * (1 - δ₂) ≤ 1 - δ₁ := by nlinarith
    obtain ⟨hPmem, hPeq1, _⟩ := quadCorner_mem_quadRegion haC₁ hbC₂ hab
    refine ⟨nonBlindNNCorner δ₁ δ₂ ε₁ ε₂, ?_, ?_⟩
    · rwa [nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1, nonBlindNNSimplifiedRegion_def]
    · rw [mem_noSideInfoNNRegion_iff]; push Not
      intro _ _
      have hnum_pos : 0 < (1 - δ₁) - ε₁ * (1 - δ₂) := by
        rcases hor with hlt | hlt <;> nlinarith
      have hP₁_pos : 0 < (nonBlindNNCorner δ₁ δ₂ ε₁ ε₂).1 :=
        div_pos hnum_pos (sub_pos.mpr hab)
      have hdiff : ((1 - δ₂) / (1 - δ₁)) * (nonBlindNNCorner δ₁ δ₂ ε₁ ε₂).1 +
          (nonBlindNNCorner δ₁ δ₂ ε₁ ε₂).2 =
          (1 - δ₂) + (1 - ε₂) * (((1 - δ₂) / (1 - δ₁)) * (nonBlindNNCorner δ₁ δ₂ ε₁ ε₂).1) := by
        rw [nonBlindNNCorner_def]; linear_combination hPeq1
      have hextra : 0 <
          (1 - ε₂) * (((1 - δ₂) / (1 - δ₁)) * (nonBlindNNCorner δ₁ δ₂ ε₁ ε₂).1) :=
        mul_pos (sub_pos.mpr hε₂1) (mul_pos hratio_pos hP₁_pos)
      linarith

/-- **Boundary counterexample for Remark 2**: at
$\delta_1 = \delta_2 = 1/2$, $\epsilon_1 = 1$, and $\epsilon_2 = 0 < 1$,
`nonBlindNNCapacityRegion (1/2) (1/2) 1 0 = noSideInfoNNRegion (1/2) (1/2)`. -/
theorem remark2_boundary_counterexample :
    nonBlindNNCapacityRegion (1 / 2) (1 / 2) 1 0 = noSideInfoNNRegion (1 / 2) (1 / 2) := by
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le le_rfl (by norm_num)]
  ext ⟨R₁, R₂⟩
  simp only [mem_nonBlindNNSimplifiedRegion_iff, mem_noSideInfoNNRegion_iff]
  constructor <;> intro ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, by linarith [h3.2]⟩
  · exact ⟨h1, h2, by linarith, by linarith⟩

end NoCSITRegions

/-! ### 3. Lemma 1 and Theorem 2: Delayed-CSIT outer/capacity region -/

section DelayedCSITRegions

/-- Coefficient $\beta_1^{\mathrm{delayed}} = \epsilon_2 \frac{1 - \delta_2}{1 - \delta_1 \delta_2}$
in Lemma 1 (`\label{Eq:Beta_Delayed}` with $i = 1, \bar{i} = 2$). -/
noncomputable def betaDelayed1 (δ₁ δ₂ ε₂ : ℝ) : ℝ :=
  ε₂ * ((1 - δ₂) / (1 - δ₁ * δ₂))

lemma betaDelayed1_def (δ₁ δ₂ ε₂ : ℝ) :
    betaDelayed1 δ₁ δ₂ ε₂ = ε₂ * ((1 - δ₂) / (1 - δ₁ * δ₂)) := by rfl

/-- Coefficient $\beta_2^{\mathrm{delayed}} = \epsilon_1 \frac{1 - \delta_1}{1 - \delta_1 \delta_2}$
in Lemma 1 (`\label{Eq:Beta_Delayed}` with $i = 2, \bar{i} = 1$). -/
noncomputable def betaDelayed2 (δ₁ δ₂ ε₁ : ℝ) : ℝ :=
  ε₁ * ((1 - δ₁) / (1 - δ₁ * δ₂))

lemma betaDelayed2_def (δ₁ δ₂ ε₁ : ℝ) :
    betaDelayed2 δ₁ δ₂ ε₁ = ε₁ * ((1 - δ₁) / (1 - δ₁ * δ₂)) := by rfl

theorem betaDelayed1_swap (δ₁ δ₂ ε₁ : ℝ) :
    betaDelayed1 δ₂ δ₁ ε₁ = betaDelayed2 δ₁ δ₂ ε₁ := by
  simp only [betaDelayed1_def, betaDelayed2_def, mul_comm δ₂ δ₁]

theorem betaDelayed2_swap (δ₁ δ₂ ε₂ : ℝ) :
    betaDelayed2 δ₂ δ₁ ε₂ = betaDelayed1 δ₁ δ₂ ε₂ := by
  simp only [betaDelayed1_def, betaDelayed2_def, mul_comm δ₂ δ₁]

@[simp, grind =]
theorem betaDelayed1_zero_right (δ₁ δ₂ : ℝ) : betaDelayed1 δ₁ δ₂ 0 = 0 := by simp [betaDelayed1_def]

@[simp, grind =]
theorem betaDelayed2_zero_right (δ₁ δ₂ : ℝ) : betaDelayed2 δ₁ δ₂ 0 = 0 := by simp [betaDelayed2_def]

theorem betaDelayed1_nonneg {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1)
    (hδ₂1 : δ₂ ≤ 1) (hε₂ : 0 ≤ ε₂) :
    0 ≤ betaDelayed1 δ₁ δ₂ ε₂ := by
  have hprod : δ₁ * δ₂ < 1 := by nlinarith
  exact mul_nonneg hε₂ (div_nonneg (sub_nonneg.mpr hδ₂1) (sub_pos.mpr hprod).le)

theorem betaDelayed2_nonneg {δ₁ δ₂ ε₁ : ℝ} (hδ₁1 : δ₁ ≤ 1)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (hε₁ : 0 ≤ ε₁) :
    0 ≤ betaDelayed2 δ₁ δ₂ ε₁ := by
  rw [← betaDelayed1_swap]
  exact betaDelayed1_nonneg hδ₂0 hδ₂1 hδ₁1 hε₁

/-- **Delayed-CSIT outer-bound and capacity region**. -/
def delayedCSITOuterRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ R.1 ≤ 1 - δ₁ ∧
      0 ≤ R.2 ∧ R.2 ≤ 1 - δ₂ ∧
      betaDelayed1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ ∧
      betaDelayed2 δ₁ δ₂ ε₁ * R.2 + R.1 ≤ 1 - δ₁}

lemma delayedCSITOuterRegion_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ =
      {R : ℝ × ℝ |
        0 ≤ R.1 ∧ R.1 ≤ 1 - δ₁ ∧
          0 ≤ R.2 ∧ R.2 ≤ 1 - δ₂ ∧
          betaDelayed1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ ∧
          betaDelayed2 δ₁ δ₂ ε₁ * R.2 + R.1 ≤ 1 - δ₁} := by rfl

@[simp, grind =]
theorem mem_delayedCSITOuterRegion_iff {δ₁ δ₂ ε₁ ε₂ : ℝ} {R : ℝ × ℝ} :
    R ∈ delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ ↔
      0 ≤ R.1 ∧ R.1 ≤ 1 - δ₁ ∧
        0 ≤ R.2 ∧ R.2 ≤ 1 - δ₂ ∧
        betaDelayed1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ ∧
        betaDelayed2 δ₁ δ₂ ε₁ * R.2 + R.1 ≤ 1 - δ₁ := Iff.rfl

/-- Non-axial corner point of `delayedCSITOuterRegion`. -/
noncomputable def delayedCSITCorner (δ₁ δ₂ ε₁ ε₂ : ℝ) : ℝ × ℝ :=
  quadCorner (1 - δ₁) (1 - δ₂) (betaDelayed1 δ₁ δ₂ ε₂) (betaDelayed2 δ₁ δ₂ ε₁)

lemma delayedCSITCorner_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    delayedCSITCorner δ₁ δ₂ ε₁ ε₂ =
      quadCorner (1 - δ₁) (1 - δ₂) (betaDelayed1 δ₁ δ₂ ε₂) (betaDelayed2 δ₁ δ₂ ε₁) := by rfl

/-- Under standing parameter bounds, `delayedCSITOuterRegion` equals `quadRegion`. -/
theorem delayedCSITOuterRegion_eq_quadRegion {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₂0 : 0 ≤ ε₂) :
    delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ =
      quadRegion (1 - δ₁) (1 - δ₂) (betaDelayed1 δ₁ δ₂ ε₂) (betaDelayed2 δ₁ δ₂ ε₁) := by
  have hb1 := betaDelayed1_nonneg hδ₁0 hδ₁1 hδ₂1.le hε₂0
  have hb2 := betaDelayed2_nonneg hδ₁1.le hδ₂0 hδ₂1 hε₁0
  ext ⟨R₁, R₂⟩
  simp only [mem_delayedCSITOuterRegion_iff, mem_quadRegion_iff]
  refine ⟨fun ⟨h1, _, h3, _, h5, h6⟩ ↦ ⟨h1, h3, h5, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, by nlinarith, h2, by nlinarith, h3, by linarith⟩⟩

theorem isClosed_delayedCSITOuterRegion (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    IsClosed (delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂) := by
  rw [delayedCSITOuterRegion_def]
  exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_const).inter <|
      (isClosed_le continuous_const continuous_snd).inter <|
        (isClosed_le continuous_snd continuous_const).inter <|
          (isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd)
            continuous_const).inter
            (isClosed_le ((continuous_const.mul continuous_snd).add continuous_fst)
              continuous_const)

theorem convex_delayedCSITOuterRegion {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₂0 : 0 ≤ ε₂) :
    Convex ℝ (delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂) := by
  rw [delayedCSITOuterRegion_eq_quadRegion hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₂0]
  exact convex_quadRegion _ _ _ _

theorem swap_mem_delayedCSITOuterRegion {δ₁ δ₂ ε₁ ε₂ : ℝ} {R : ℝ × ℝ}
    (hR : R ∈ delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂) :
    R.swap ∈ delayedCSITOuterRegion δ₂ δ₁ ε₂ ε₁ := by
  rcases hR with ⟨hR₁0, hR₁1, hR₂0, hR₂1, hB1, hB2⟩
  refine ⟨hR₂0, hR₂1, hR₁0, hR₁1, ?_, ?_⟩
  · dsimp only [Prod.fst_swap, Prod.snd_swap]; rw [betaDelayed1_swap]; linarith
  · dsimp only [Prod.fst_swap, Prod.snd_swap]; rw [betaDelayed2_swap]; linarith

theorem delayedCSITOuterRegion_subset_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ S) (hC10 : (1 - δ₁, (0 : ℝ)) ∈ S)
    (h0C2 : ((0 : ℝ), 1 - δ₂) ∈ S)
    (hCorner : betaDelayed1 δ₁ δ₂ ε₂ * betaDelayed2 δ₁ δ₂ ε₁ < 1 →
      delayedCSITCorner δ₁ δ₂ ε₁ ε₂ ∈ S) :
    delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ ⊆ S := by
  rw [delayedCSITOuterRegion_eq_quadRegion hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₂0]
  have hd : 0 < 1 - δ₁ * δ₂ := by nlinarith
  have hle1 : 1 - δ₁ ≤ 1 - δ₁ * δ₂ := by nlinarith
  have hle2 : 1 - δ₂ ≤ 1 - δ₁ * δ₂ := by nlinarith
  have haC₁ : betaDelayed1 δ₁ δ₂ ε₂ * (1 - δ₁) ≤ 1 - δ₂ := by
    rw [betaDelayed1_def]
    have h1 : (1 - δ₂) / (1 - δ₁ * δ₂) * (1 - δ₁) ≤ 1 - δ₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hle1 (sub_pos.mpr hδ₂1).le
    nlinarith [mul_nonneg (div_nonneg (sub_pos.mpr hδ₂1).le hd.le) (sub_pos.mpr hδ₁1).le]
  have hbC₂ : betaDelayed2 δ₁ δ₂ ε₁ * (1 - δ₂) ≤ 1 - δ₁ := by
    rw [betaDelayed2_def]
    have h1 : (1 - δ₁) / (1 - δ₁ * δ₂) * (1 - δ₂) ≤ 1 - δ₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hle2 (sub_pos.mpr hδ₁1).le
    nlinarith [mul_nonneg (div_nonneg (sub_pos.mpr hδ₁1).le hd.le) (sub_pos.mpr hδ₂1).le]
  exact quadRegion_subset_of_convex hS (sub_pos.mpr hδ₁1).le (sub_pos.mpr hδ₂1).le
    (betaDelayed1_nonneg hδ₁0 hδ₁1 hδ₂1.le hε₂0)
    (betaDelayed2_nonneg hδ₁1.le hδ₂0 hδ₂1 hε₁0)
    haC₁ hbC₂ h00 hC10 h0C2 hCorner

end DelayedCSITRegions

/-! ### 4. Theorem 4 blind inner-bound region and Section III.B benchmarks -/

section BlindInnerAndBenchmarks

/-- **No-CSIT blind inner-bound region** $\mathcal{R}^{\mathrm{in}}$ in Theorem 4. -/
def blindNNInnerRegion (δ₁ δ₂ ε₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ R.1 ≤ 1 - δ₁ ∧ 0 ≤ R.2 ∧
      (ε₂ + δ₁ * (1 - ε₂)) * ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂}

lemma blindNNInnerRegion_def (δ₁ δ₂ ε₂ : ℝ) :
    blindNNInnerRegion δ₁ δ₂ ε₂ =
      quadRegion (1 - δ₁) (1 - δ₂) ((ε₂ + δ₁ * (1 - ε₂)) * ((1 - δ₂) / (1 - δ₁))) 0 := by
  ext ⟨R₁, R₂⟩
  simp only [blindNNInnerRegion, mem_quadRegion_iff, Set.mem_ofPred_eq, zero_mul, add_zero]
  tauto

@[simp, grind =]
theorem mem_blindNNInnerRegion_iff {δ₁ δ₂ ε₂ : ℝ} {R : ℝ × ℝ} :
    R ∈ blindNNInnerRegion δ₁ δ₂ ε₂ ↔
      0 ≤ R.1 ∧ R.1 ≤ 1 - δ₁ ∧ 0 ≤ R.2 ∧
        (ε₂ + δ₁ * (1 - ε₂)) * ((1 - δ₂) / (1 - δ₁)) * R.1 + R.2 ≤ 1 - δ₂ := Iff.rfl

/-- Corner point $\bigl(1 - \delta_1,\; (1 - \epsilon_2)(1 - \delta_1)(1 - \delta_2)\bigr)$ of
`blindNNInnerRegion`. -/
def blindNNInnerCorner (δ₁ δ₂ ε₂ : ℝ) : ℝ × ℝ :=
  (1 - δ₁, (1 - ε₂) * (1 - δ₁) * (1 - δ₂))

lemma blindNNInnerCorner_def (δ₁ δ₂ ε₂ : ℝ) :
    blindNNInnerCorner δ₁ δ₂ ε₂ = (1 - δ₁, (1 - ε₂) * (1 - δ₁) * (1 - δ₂)) := by rfl

theorem blindNNInnerRegion_subset_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ S) (hC10 : (1 - δ₁, (0 : ℝ)) ∈ S)
    (h0C2 : ((0 : ℝ), 1 - δ₂) ∈ S)
    (hCorner : blindNNInnerCorner δ₁ δ₂ ε₂ ∈ S) :
    blindNNInnerRegion δ₁ δ₂ ε₂ ⊆ S := by
  have h1_sub_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr (h12.trans_lt hδ₂1)
  have h1_sub_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hc_le : ε₂ + δ₁ * (1 - ε₂) ≤ 1 := by nlinarith
  rw [blindNNInnerRegion_def]
  refine quadRegion_subset_of_convex hS h1_sub_δ₁.le h1_sub_δ₂.le
    (mul_nonneg (by nlinarith) (div_nonneg h1_sub_δ₂.le h1_sub_δ₁.le)) le_rfl ?_
    (by linarith) h00 hC10 h0C2 fun _ ↦ ?_
  · rw [mul_assoc, div_mul_cancel₀ _ h1_sub_δ₁.ne']
    calc (ε₂ + δ₁ * (1 - ε₂)) * (1 - δ₂) ≤ 1 * (1 - δ₂) :=
          mul_le_mul_of_nonneg_right hc_le h1_sub_δ₂.le
      _ = 1 - δ₂ := one_mul _
  · have hceq : quadCorner (1 - δ₁) (1 - δ₂)
        ((ε₂ + δ₁ * (1 - ε₂)) * ((1 - δ₂) / (1 - δ₁))) 0 = blindNNInnerCorner δ₁ δ₂ ε₂ := by
      ext <;> simp only [quadCorner_fst, quadCorner_snd, blindNNInnerCorner_def, mul_zero,
        zero_mul, sub_zero, div_one]
      rw [mul_assoc, div_mul_cancel₀ _ h1_sub_δ₁.ne']; ring
    rwa [hceq]

theorem blindNNInnerRegion_subset_nonBlindNNSimplifiedRegion
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1) (hε₂1 : ε₂ ≤ 1) :
    blindNNInnerRegion δ₁ δ₂ ε₂ ⊆ nonBlindNNSimplifiedRegion δ₁ δ₂ 0 ε₂ := by
  rintro ⟨R₁, R₂⟩ ⟨hR₁0, hR₁1, hR₂0, hB1⟩
  have hratio : 0 ≤ (1 - δ₂) / (1 - δ₁) :=
    div_nonneg (sub_pos.mpr hδ₂1).le (sub_pos.mpr (h12.trans_lt hδ₂1)).le
  have hcoeff : ε₂ * ((1 - δ₂) / (1 - δ₁)) ≤
      (ε₂ + δ₁ * (1 - ε₂)) * ((1 - δ₂) / (1 - δ₁)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hratio
  exact ⟨hR₁0, hR₂0, by linarith [mul_le_mul_of_nonneg_right hcoeff hR₁0], by linarith⟩

theorem blindNNInnerRegion_eq_nonBlindNNSimplifiedRegion_of_delta1_eq_zero (δ₂ ε₂ : ℝ) :
    blindNNInnerRegion 0 δ₂ ε₂ = nonBlindNNSimplifiedRegion 0 δ₂ 0 ε₂ := by
  ext ⟨R₁, R₂⟩
  simp only [mem_blindNNInnerRegion_iff, mem_nonBlindNNSimplifiedRegion_iff, zero_mul, add_zero]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, by linarith, h2, h3⟩⟩

/-- Section III.B Eq.: at $\delta_1 = 1/2, \delta_2 = 3/4$,
`noSideInfoNNRegion (1/2) (3/4) = {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ (1/2) * R.1 + R.2 ≤ 1/4}`. -/
theorem noSideInfo_half_threeQuarters_benchmark :
    noSideInfoNNRegion (1 / 2) (3 / 4) =
      {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ (1 / 2) * R.1 + R.2 ≤ 1 / 4} := by
  ext ⟨R₁, R₂⟩
  simp only [mem_noSideInfoNNRegion_iff, Set.mem_ofPred_eq]
  norm_num

/-- Section III.B Eq. (14) (`main.tex` line 520): in the symmetric no-CSIT setting
$\delta_1 = \delta_2 = \delta < 1$ and $\epsilon_1 = \epsilon_2 = \epsilon \in [0, 1]$, the
maximum sum-rate in `nonBlindNNCapacityRegion δ δ ε ε` is $\frac{2(1 - \delta)}{1 + \epsilon}$,
attained at $\bigl(\frac{1 - \delta}{1 + \epsilon}, \frac{1 - \delta}{1 + \epsilon}\bigr)$. -/
theorem symmetric_noCSIT_max_sumRate {δ ε : ℝ} (hδ1 : δ < 1) (hε0 : 0 ≤ ε) :
    ((1 - δ) / (1 + ε), (1 - δ) / (1 + ε)) ∈ nonBlindNNCapacityRegion δ δ ε ε ∧
      ∀ R ∈ nonBlindNNCapacityRegion δ δ ε ε, R.1 + R.2 ≤ 2 * (1 - δ) / (1 + ε) := by
  have h1ε : 0 < 1 + ε := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le le_rfl hδ1]
  refine ⟨?_, ?_⟩
  · rw [mem_nonBlindNNSimplifiedRegion_iff, div_self h1δ.ne', mul_one]
    refine ⟨div_nonneg h1δ.le h1ε.le, div_nonneg h1δ.le h1ε.le, ?_, ?_⟩ <;>
      · field_simp [h1ε.ne']; linarith
  · rintro ⟨R₁, R₂⟩ ⟨_, _, hB1, hB2⟩
    rw [div_self h1δ.ne', mul_one] at hB1
    rw [le_div_iff₀ h1ε]
    linarith

/-- Section III.B Figure 2 (`\label{Fig:Region-BIC-delayed}`, `main.tex` lines 483–489): for
symmetric $\delta = 1/2$, `delayedCSITCorner (1/2) (1/2) ε ε` equals $(1/2, 1/2)$ at $\epsilon = 0$,
$(3/8, 3/8)$ at $\epsilon = 1/2$, and $(3/10, 3/10)$ at $\epsilon = 1$. -/
theorem delayedCSIT_symmetric_benchmarks :
    delayedCSITCorner (1 / 2) (1 / 2) 0 0 = (1 / 2, 1 / 2) ∧
      delayedCSITCorner (1 / 2) (1 / 2) (1 / 2) (1 / 2) = (3 / 8, 3 / 8) ∧
      delayedCSITCorner (1 / 2) (1 / 2) 1 1 = (3 / 10, 3 / 10) := by
  simp only [delayedCSITCorner_def, quadCorner_def, betaDelayed1_def, betaDelayed2_def,
    Prod.mk.injEq]
  norm_num

end BlindInnerAndBenchmarks

end Papers.arxiv_2105_00323

end
