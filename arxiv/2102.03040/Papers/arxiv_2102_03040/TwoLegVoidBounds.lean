module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.IsolationCampbell

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Self-Similar One-Leg and Repaired Two-Leg Isolation Void Bounds

Non-asymptotic exponential void-probability upper bounds for one-leg and two-leg gNB neighborhoods
(`Section 3.2`, lines 635–681 of `arXiv:2102.03040v1`):

1. **Self-similar dyadic interval counting (`Lemma 4`, lines 635–643)**:
   exact identification of `coveredIntersectionsCount V x R` with the open-interval count
   `dyadicIntervalCount V (max 0 (x - R)) (min 1 (x + R))`, inductive self-similar mass lower
   bound on `[a, b] ⊆ [0, 1]`, infinite-sum bound `tsum_dyadicIntervalCount_ge_rpow`, and the
   one-leg exponential bound `streetIsolationProb_le_exp_rpow` (with all-`R ≥ 0` corollary
   `streetIsolationProb_le_exp_min_rpow`).
2. **Sharp repaired two-leg void bound (`Lemma 5`, lines 650–681)**:
   antitonicity `twoLegIsolationProb_antitone`, the sharp universal upper bound
   `twoLegIsolationProb_le_exp_rpow` (with constant `((1 - p') / 2) ^ 2` for all `0 < p' < 1`,
   `x ∈ [0, 1]`, `0 ≤ R ≤ 1`), its all-`R ≥ 0` extension `twoLegIsolationProb_le_exp_min_rpow`,
   and the joint one-leg/two-leg product bound `streetIsolationProb_mul_twoLegIsolationProb_le`.

## Main declarations

- `Papers.«arxiv-2102.03040».dyadicIntervalCount`,
  `Papers.«arxiv-2102.03040».dyadicIntervalCount_def`,
  `Papers.«arxiv-2102.03040».dyadicIntervalCount_apply`,
  `Papers.«arxiv-2102.03040».dyadicIntervalCount_max_min_eq_coveredIntersectionsCount`,
  `Papers.«arxiv-2102.03040».tsum_dyadicIntervalCount_ge_rpow`.
- `Papers.«arxiv-2102.03040».streetIsolationProb_le_exp_rpow`,
  `Papers.«arxiv-2102.03040».streetIsolationProb_le_exp_min_rpow`.
- `Papers.«arxiv-2102.03040».twoLegIsolationProb_antitone`,
  `Papers.«arxiv-2102.03040».twoLegIsolationProb_le_exp_rpow`,
  `Papers.«arxiv-2102.03040».twoLegIsolationProb_le_exp_min_rpow`,
  `Papers.«arxiv-2102.03040».streetIsolationProb_mul_twoLegIsolationProb_le`.

## Source correspondence

- `Section 3.2` (`lines 635–643`, `Lemma 4`): `dyadicIntervalCount`,
  `tsum_dyadicIntervalCount_ge_rpow`, `streetIsolationProb_le_exp_rpow`,
  `streetIsolationProb_le_exp_min_rpow`.
- `Section 3.2` (`lines 650–681`, `Lemma 5`): `twoLegIsolationProb_antitone`,
  `twoLegIsolationProb_le_exp_rpow`, `twoLegIsolationProb_le_exp_min_rpow`,
  `streetIsolationProb_mul_twoLegIsolationProb_le`.

## Formalization notes

- In `Section 3.2` (`Lemma 5`, lines 650–681), the printed constant `p' * (1 - p') / (1 + d_r / 2)`
  omits a factor of `1 - p'` as `p' → 1` (due to an algebraic drop in the geometric-series bound
  on `(q')^H`) and the unit-square radius bound `R ≤ 1` (since `J(H, R)` saturates on `[0, 1]`).
  The sharp universal bound proved here uses the constant `((1 - p') / 2) ^ 2` for `R ≤ 1` and
  `(min R 1) ^ d_r` for general `R ≥ 0`; see `README.md ## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2102_03040

open Filter Function MeasureTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Self-similar dyadic subinterval lower bound and Lemma 4 -/

section DyadicIntervalMass

/-- Number of level-`V` dyadic coordinates lying in the open interval `(a, b)`. -/
noncomputable def dyadicIntervalCount (V : ℕ) (a b : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 ^ V) ↦ a < dyadicCoord V i ∧ dyadicCoord V i < b).card

/-- Function-level unfolding equation for `dyadicIntervalCount`. -/
theorem dyadicIntervalCount_def :
    dyadicIntervalCount = fun (V : ℕ) (a b : ℝ) ↦
      (Finset.univ.filter fun i : Fin (2 ^ V) ↦
        a < dyadicCoord V i ∧ dyadicCoord V i < b).card := by rfl

/-- Pointwise evaluation of `dyadicIntervalCount`. -/
@[simp, grind =]
theorem dyadicIntervalCount_apply (V : ℕ) (a b : ℝ) :
    dyadicIntervalCount V a b =
      (Finset.univ.filter fun i : Fin (2 ^ V) ↦
        a < dyadicCoord V i ∧ dyadicCoord V i < b).card := by rfl

/-- Exact identification between `dyadicIntervalCount` on `(max 0 (x - R), min 1 (x + R))` and
`coveredIntersectionsCount V x R`. -/
theorem dyadicIntervalCount_max_min_eq_coveredIntersectionsCount (V : ℕ) (x R : ℝ) :
    dyadicIntervalCount V (max 0 (x - R)) (min 1 (x + R)) =
      coveredIntersectionsCount V x R := by
  classical
  rw [dyadicIntervalCount_apply, coveredIntersectionsCount_def]
  dsimp only
  refine congr_arg Finset.card ?_
  ext i
  have h01 := dyadicCoord_mem_Ioo V i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_lt_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have h1 : x - R < dyadicCoord V i := (le_max_right 0 (x - R)).trans_lt hl
    have h2 : dyadicCoord V i < x + R := hr.trans_le (min_le_right 1 (x + R))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr, hl⟩
    exact ⟨max_lt h01.1 (by linarith), lt_min h01.2 (by linarith)⟩

private lemma max_min_sub_ge_of_mem_Icc {x R : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 ≤ max 0 (x - R) ∧ max 0 (x - R) ≤ min 1 (x + R) ∧
      min 1 (x + R) ≤ 1 ∧ R ≤ min 1 (x + R) - max 0 (x - R) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  refine ⟨le_max_left 0 _, ?_, min_le_left 1 _, ?_⟩
  · exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  · rw [le_sub_iff_add_le, add_comm R, max_add, zero_add]
    exact max_le (le_min hR1 (by linarith)) (le_min (by linarith) (by linarith))

private lemma dyadicIntervalCount_le_two_pow (V : ℕ) (a b : ℝ) :
    dyadicIntervalCount V a b ≤ 2 ^ V := by
  rw [dyadicIntervalCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (2 ^ V))

private lemma dyadicCoord_zero_zero : dyadicCoord 0 0 = 1 / 2 := by
  norm_num [dyadicCoord_apply]

private lemma fin_two_pow_zero_eq (i : Fin (2 ^ 0)) : i = 0 := by
  ext
  have hi := i.isLt
  norm_num at hi
  omega

private lemma dyadicIntervalCount_zero_of_le_half {a b : ℝ} (hb : b ≤ 1 / 2) :
    dyadicIntervalCount 0 a b = 0 := by
  rw [dyadicIntervalCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [fin_two_pow_zero_eq i, dyadicCoord_zero_zero]
  exact fun h ↦ absurd h.2 (not_lt.mpr hb)

private lemma dyadicIntervalCount_zero_of_half_le {a b : ℝ} (ha : 1 / 2 ≤ a) :
    dyadicIntervalCount 0 a b = 0 := by
  rw [dyadicIntervalCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [fin_two_pow_zero_eq i, dyadicCoord_zero_zero]
  exact fun h ↦ absurd h.1 (not_lt.mpr ha)

private lemma dyadicIntervalCount_zero_of_mem {a b : ℝ} (ha : a < 1 / 2) (hb : 1 / 2 < b) :
    dyadicIntervalCount 0 a b = 1 := by
  rw [dyadicIntervalCount_apply]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
    ext i; simp [fin_two_pow_zero_eq i]
  rw [huniv, Finset.filter_singleton,
    ite_eq_left_iff.mpr (by rw [dyadicCoord_zero_zero]; exact fun h ↦ absurd ⟨ha, hb⟩ h),
    Finset.card_singleton]

private lemma dyadicIntervalCount_eq_left_one (W : ℕ) (a : ℝ) {b : ℝ} (hb : 1 < b) :
    dyadicIntervalCount W a b = dyadicIntervalCount W a 1 := by
  rw [dyadicIntervalCount_apply, dyadicIntervalCount_apply]
  refine congr_arg Finset.card ?_
  ext m
  have hm := dyadicCoord_mem_Ioo W m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hl, _⟩ ↦ ⟨hl, hm.2⟩, fun ⟨hl, _⟩ ↦ ⟨hl, hm.2.trans hb⟩⟩

private lemma dyadicIntervalCount_eq_zero_right (W : ℕ) {a : ℝ} (b : ℝ) (ha : a < 0) :
    dyadicIntervalCount W a b = dyadicIntervalCount W 0 b := by
  rw [dyadicIntervalCount_apply, dyadicIntervalCount_apply]
  refine congr_arg Finset.card ?_
  ext m
  have hm := dyadicCoord_mem_Ioo W m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hr⟩ ↦ ⟨hm.1, hr⟩, fun ⟨_, hr⟩ ↦ ⟨ha.trans hm.1, hr⟩⟩

private lemma dyadicIntervalCount_eq_zero_of_le_zero (W : ℕ) (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    dyadicIntervalCount W a b = 0 := by
  rw [dyadicIntervalCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _
  exact fun h ↦ absurd (dyadicCoord_mem_Ioo W m).1 (not_lt.mpr (h.2.le.trans hb))

private lemma dyadicIntervalCount_eq_zero_of_one_le (W : ℕ) {a : ℝ} (b : ℝ) (ha : 1 ≤ a) :
    dyadicIntervalCount W a b = 0 := by
  rw [dyadicIntervalCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _
  exact fun h ↦ absurd (dyadicCoord_mem_Ioo W m).2 (not_lt.mpr (ha.trans h.1.le))

private lemma dyadicCoord_castAdd (W : ℕ) (m : Fin (2 ^ W))
    (hpow : 2 ^ W + 2 ^ W = 2 ^ (W + 1)) :
    dyadicCoord (W + 1) (Fin.cast hpow (Fin.castAdd (2 ^ W) m)) = dyadicCoord W m / 2 := by
  rw [dyadicCoord_apply, dyadicCoord_apply]
  simp only [Fin.val_cast, Fin.val_castAdd]
  push_cast
  rw [pow_succ' (2 : ℝ) (W + 1)]
  ring

private lemma dyadicCoord_natAdd (W : ℕ) (m : Fin (2 ^ W))
    (hpow : 2 ^ W + 2 ^ W = 2 ^ (W + 1)) :
    dyadicCoord (W + 1) (Fin.cast hpow (Fin.natAdd (2 ^ W) m)) =
      (1 + dyadicCoord W m) / 2 := by
  rw [dyadicCoord_apply, dyadicCoord_apply]
  simp only [Fin.val_cast, Fin.val_natAdd]
  have hnum : ((2 * (2 ^ W + (m : ℕ)) + 1 : ℕ) : ℝ) =
      (2 ^ (W + 1) : ℝ) + ((2 * (m : ℕ) + 1 : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ' (2 : ℝ) W]
    ring
  rw [hnum, pow_succ' (2 : ℝ) (W + 1)]
  field_simp

private lemma dyadicIntervalCount_succ (W : ℕ) (a b : ℝ) :
    dyadicIntervalCount (W + 1) a b =
      dyadicIntervalCount W (2 * a) (2 * b) +
        dyadicIntervalCount W (2 * a - 1) (2 * b - 1) := by
  have hpow : 2 ^ W + 2 ^ W = 2 ^ (W + 1) := by rw [pow_succ, mul_two]
  let e : Fin (2 ^ W + 2 ^ W) ≃ Fin (2 ^ (W + 1)) := finCongr hpow
  simp only [dyadicIntervalCount_apply, Finset.card_filter]
  rw [← Equiv.sum_comp e fun i : Fin (2 ^ (W + 1)) ↦
    if a < dyadicCoord (W + 1) i ∧ dyadicCoord (W + 1) i < b then 1 else 0, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [finCongr_apply, dyadicCoord_castAdd W m hpow]
    have hiff : (a < dyadicCoord W m / 2 ∧ dyadicCoord W m / 2 < b) ↔
        (2 * a < dyadicCoord W m ∧ dyadicCoord W m < 2 * b) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
       fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [hiff]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [finCongr_apply, dyadicCoord_natAdd W m hpow]
    have hiff : (a < (1 + dyadicCoord W m) / 2 ∧ (1 + dyadicCoord W m) / 2 < b) ↔
        (2 * a - 1 < dyadicCoord W m ∧ dyadicCoord W m < 2 * b - 1) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
       fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [hiff]

private lemma rpow_add_sub_rpow_le {α : ℝ} (hα : 1 ≤ α) {u₁ u₂ c : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hc : 0 ≤ c) :
    (u₁ + c) ^ α - u₁ ^ α ≤ (u₂ + c) ^ α - u₂ ^ α := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · exact le_rfl
  let f : ℝ → ℝ := fun t ↦ t ^ α
  have hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := convexOn_rpow hα
  have h1 : slope f u₁ (u₁ + c) ≤ slope f u₁ (u₂ + c) := by
    refine hf.slope_mono (Set.mem_Ici.mpr hu₁) ?_ ?_ (by linarith)
    · exact ⟨Set.mem_Ici.mpr (by linarith), (lt_add_of_pos_right u₁ hc_pos).ne'⟩
    · exact ⟨Set.mem_Ici.mpr (by linarith), (by linarith : u₁ < u₂ + c).ne'⟩
  have h2 : slope f (u₂ + c) u₁ ≤ slope f (u₂ + c) u₂ := by
    refine hf.slope_mono (Set.mem_Ici.mpr (by linarith)) ?_ ?_ hu
    · exact ⟨Set.mem_Ici.mpr hu₁, (by linarith : u₁ < u₂ + c).ne⟩
    · exact ⟨Set.mem_Ici.mpr (by linarith), (lt_add_of_pos_right u₂ hc_pos).ne⟩
  rw [slope_comm f u₁ (u₂ + c)] at h1
  rw [slope_comm f (u₂ + c) u₂] at h2
  have h3 := h1.trans h2
  simp only [slope_def_field, f, add_sub_cancel_left] at h3
  exact (div_le_div_iff_of_pos_right hc_pos).mp h3

private lemma rpow_sub_two_rpow_le {α u v : ℝ} (hα : 1 ≤ α)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (u + v) ^ α - u ^ α - v ^ α ≤ (2 : ℝ) ^ α - 2 := by
  have h1 : (u + v) ^ α - u ^ α ≤ (1 + v) ^ α - 1 ^ α := rpow_add_sub_rpow_le hα hu0 hu1 hv0
  have h2 : (v + 1) ^ α - v ^ α ≤ (1 + 1) ^ α - 1 ^ α :=
    rpow_add_sub_rpow_le hα hv0 hv1 (by norm_num)
  rw [Real.one_rpow] at h1 h2
  have h12 : (1 + v) ^ α = (v + 1) ^ α := by rw [add_comm]
  have h22 : (1 + 1 : ℝ) ^ α = (2 : ℝ) ^ α := by norm_num
  linarith

private lemma half_sub_mul_two_pow_half_dim {p' : ℝ} (hp' : p' < 1) :
    ((1 - p') / 2) * (2 : ℝ) ^ (gnbFractalDim p' / 2) = 1 := by
  have hq : 0 < 1 - p' := sub_pos.mpr hp'
  let α : ℝ := gnbFractalDim p' / 2
  have hsq : ((1 / 2 : ℝ) ^ α) ^ 2 = ((1 - p') / 2) ^ 2 := by
    rw [← Real.rpow_two ((1 / 2 : ℝ) ^ α), ← Real.rpow_mul (by norm_num),
      show α * (2 : ℝ) = gnbFractalDim p' by dsimp [α]; ring, gnbFractalDim_rpow hp']
  have hhalf : (1 / 2 : ℝ) ^ α = (1 - p') / 2 := by
    have ha0 : 0 ≤ (1 / 2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ α - (1 - p') / 2)]
  have hinv : ((2 : ℝ) ^ α)⁻¹ = (1 - p') / 2 := by
    rw [← Real.inv_rpow (by norm_num), ← one_div, hhalf]
  change ((1 - p') / 2) * (2 : ℝ) ^ α = 1
  rw [← hinv]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) α).ne'

private noncomputable def truncatedDyadicMass (p' : ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  (∑ V ∈ Finset.range N, (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V) +
    (1 - p') ^ N * (b - a)

private lemma truncatedDyadicMass_succ (p' : ℝ) (N : ℕ) (a b : ℝ) :
    truncatedDyadicMass p' (N + 1) a b =
      (dyadicIntervalCount 0 a b : ℝ) * p' +
        ((1 - p') / 2) * ((∑ W ∈ Finset.range N,
          (dyadicIntervalCount (W + 1) a b : ℝ) * p' * ((1 - p') / 2) ^ W) +
          (1 - p') ^ N * (2 * (b - a))) := by
  simp only [truncatedDyadicMass, Finset.sum_range_succ', pow_zero, mul_one, pow_succ' (1 - p') N]
  have hsum : (∑ x ∈ Finset.range N,
      (dyadicIntervalCount (x + 1) a b : ℝ) * p' * ((1 - p') / 2) ^ (x + 1)) =
      ((1 - p') / 2) * ∑ x ∈ Finset.range N,
        (dyadicIntervalCount (x + 1) a b : ℝ) * p' * ((1 - p') / 2) ^ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hsum]
  ring

private lemma truncatedDyadicMass_ge_rpow {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (N : ℕ) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (b - a) ^ (gnbFractalDim p' / 2) ≤ truncatedDyadicMass p' N a b := by
  let α : ℝ := gnbFractalDim p' / 2
  let r : ℝ := (1 - p') / 2
  have hdim : 2 ≤ gnbFractalDim p' := two_le_gnbFractalDim hp'0 hp'1
  have hα : 1 ≤ α := by change 1 ≤ gnbFractalDim p' / 2; linarith
  have hr_pos : 0 < r := by change 0 < (1 - p') / 2; linarith
  have hr_pow : r * (2 : ℝ) ^ α = 1 := half_sub_mul_two_pow_half_dim hp'1
  have hscale : ∀ {x y : ℝ}, x ≤ y → (y - x) ^ α = r * (2 * (y - x)) ^ α := fun {x y} hxy ↦ by
    calc (y - x) ^ α = (r * (2 : ℝ) ^ α) * (y - x) ^ α := by rw [hr_pow, one_mul]
      _ = r * ((2 : ℝ) ^ α * (y - x) ^ α) := by ring
      _ = r * (2 * (y - x)) ^ α := by rw [← Real.mul_rpow (by norm_num) (sub_nonneg.mpr hxy)]
  induction N with
  | zero =>
    intro a b _ hab hb1
    simp only [truncatedDyadicMass, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_mul]
    exact (Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hab) (by linarith)
      (by norm_num) hα).trans_eq (Real.rpow_one _)
  | succ N ih =>
    intro a b ha0 hab hb1
    rw [truncatedDyadicMass_succ, hscale hab]
    by_cases hb_half : b ≤ 1 / 2
    · have hs : ∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W =
          ∑ W ∈ Finset.range N, (dyadicIntervalCount W (2 * a) (2 * b) : ℝ) * p' * r ^ W :=
        Finset.sum_congr rfl fun W _ ↦ by
          rw [dyadicIntervalCount_succ,
            dyadicIntervalCount_eq_zero_of_le_zero W (2 * a - 1) (by linarith), add_zero]
      have heq : (dyadicIntervalCount 0 a b : ℝ) * p' +
          r * ((∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W) +
            (1 - p') ^ N * (2 * (b - a))) = r * truncatedDyadicMass p' N (2 * a) (2 * b) := by
        rw [dyadicIntervalCount_zero_of_le_half hb_half, Nat.cast_zero, zero_mul, zero_add, hs]
        simp only [truncatedDyadicMass, r]; ring
      rw [heq, show 2 * (b - a) = 2 * b - 2 * a by ring]
      exact mul_le_mul_of_nonneg_left (ih (2 * a) (2 * b) (by linarith) (by linarith)
        (by linarith)) hr_pos.le
    · have hb_gt : 1 / 2 < b := lt_of_not_ge hb_half
      by_cases ha_half : 1 / 2 ≤ a
      · have hs : ∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W =
            ∑ W ∈ Finset.range N,
              (dyadicIntervalCount W (2 * a - 1) (2 * b - 1) : ℝ) * p' * r ^ W :=
          Finset.sum_congr rfl fun W _ ↦ by
            rw [dyadicIntervalCount_succ,
              dyadicIntervalCount_eq_zero_of_one_le W (2 * b) (by linarith), zero_add]
        have heq : (dyadicIntervalCount 0 a b : ℝ) * p' +
            r * ((∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W) +
              (1 - p') ^ N * (2 * (b - a))) =
            r * truncatedDyadicMass p' N (2 * a - 1) (2 * b - 1) := by
          rw [dyadicIntervalCount_zero_of_half_le ha_half, Nat.cast_zero, zero_mul, zero_add, hs]
          simp only [truncatedDyadicMass, r]; ring
        rw [heq, show 2 * (b - a) = (2 * b - 1) - (2 * a - 1) by ring]
        exact mul_le_mul_of_nonneg_left
          (ih (2 * a - 1) (2 * b - 1) (by linarith) (by linarith) (by linarith)) hr_pos.le
      · have ha_lt : a < 1 / 2 := lt_of_not_ge ha_half
        have hs : ∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W =
            (∑ W ∈ Finset.range N, (dyadicIntervalCount W (2 * a) 1 : ℝ) * p' * r ^ W) +
            (∑ W ∈ Finset.range N, (dyadicIntervalCount W 0 (2 * b - 1) : ℝ) * p' * r ^ W) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          rw [dyadicIntervalCount_succ, dyadicIntervalCount_eq_left_one W (2 * a) (by linarith),
            dyadicIntervalCount_eq_zero_right W (2 * b - 1) (by linarith)]
          push_cast; ring
        have heq : (dyadicIntervalCount 0 a b : ℝ) * p' +
            r * ((∑ W ∈ Finset.range N, (dyadicIntervalCount (W + 1) a b : ℝ) * p' * r ^ W) +
              (1 - p') ^ N * (2 * (b - a))) =
            p' + r * (truncatedDyadicMass p' N (2 * a) 1 +
              truncatedDyadicMass p' N 0 (2 * b - 1)) := by
          rw [dyadicIntervalCount_zero_of_mem ha_lt hb_gt, Nat.cast_one, one_mul, hs]
          simp only [truncatedDyadicMass, r]; ring
        rw [heq]
        have hIH1 := ih (2 * a) 1 (by linarith) (by linarith) le_rfl
        have hIH2 := ih 0 (2 * b - 1) le_rfl (by linarith) (by linarith)
        rw [sub_zero] at hIH2
        have hconv := rpow_sub_two_rpow_le hα (by linarith : 0 ≤ 1 - 2 * a) (by linarith)
          (by linarith : 0 ≤ 2 * b - 1) (by linarith)
        have hp'_eq : p' = r * ((2 : ℝ) ^ α - 2) := by
          have hr2 : 1 - p' = 2 * r := by dsimp [r]; ring
          calc p' = 1 - 2 * r := by linarith
            _ = r * (2 : ℝ) ^ α - 2 * r := by rw [hr_pow]
            _ = r * ((2 : ℝ) ^ α - 2) := by ring
        rw [show 2 * (b - a) = (1 - 2 * a) + (2 * b - 1) by ring]
        have hstep1 : r * ((1 - 2 * a) + (2 * b - 1)) ^ α ≤
            p' + r * ((1 - 2 * a) ^ α + (2 * b - 1) ^ α) := by
          rw [hp'_eq]
          linarith [mul_nonneg hr_pos.le (sub_nonneg.mpr hconv)]
        linarith [hstep1, mul_le_mul_of_nonneg_left (add_le_add hIH1 hIH2) hr_pos.le]

private lemma summable_dyadicIntervalCount_mul {p' : ℝ}
    (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (a b : ℝ) :
    Summable fun V : ℕ ↦ (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V := by
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · simp [summable_zero]
  · refine Summable.of_nonneg_of_le
      (fun V ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp'0) (pow_nonneg (by linarith) V))
      (fun V ↦ ?_)
      ((summable_geometric_of_lt_one (sub_nonneg.mpr hp'1.le) (sub_lt_self 1 hp'_pos)).mul_left
        p')
    have hcard : (dyadicIntervalCount V a b : ℝ) ≤ (2 ^ V : ℝ) := by
      exact_mod_cast dyadicIntervalCount_le_two_pow V a b
    calc (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V
        ≤ (2 ^ V : ℝ) * p' * ((1 - p') / 2) ^ V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hp'0)
            (pow_nonneg (by linarith) V)
      _ = p' * ((2 : ℝ) ^ V * ((1 - p') / 2) ^ V) := by ring
      _ = p' * (1 - p') ^ V := by rw [← mul_pow]; ring

/-- Infinite self-similar dyadic mass lower bound on `[a, b] ⊆ [0, 1]`:
`(b - a) ^ (gnbFractalDim p' / 2) ≤ ∑' V, (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V`
for `0 < p' < 1`. -/
theorem tsum_dyadicIntervalCount_ge_rpow {p' : ℝ}
    (hp'0 : 0 < p') (hp'1 : p' < 1) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) ^ (gnbFractalDim p' / 2) ≤
      ∑' V : ℕ, (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V := by
  have hs := summable_dyadicIntervalCount_mul hp'0.le hp'1 a b
  have ht2 : Tendsto (fun N : ℕ ↦ (1 - p') ^ N * (b - a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp'1.le)
      (sub_lt_self 1 hp'0)).mul_const (b - a)
  have ht : Tendsto (fun N : ℕ ↦ truncatedDyadicMass p' N a b) atTop
      (𝓝 (∑' V : ℕ, (dyadicIntervalCount V a b : ℝ) * p' * ((1 - p') / 2) ^ V)) := by
    simpa [truncatedDyadicMass] using hs.hasSum.tendsto_sum_nat.add ht2
  exact ge_of_tendsto ht (Eventually.of_forall fun N ↦
    truncatedDyadicMass_ge_rpow hp'0.le hp'1 N a b ha0 hab hb1)

private lemma tsum_coveredIntersectionsCount_ge_rpow {p' : ℝ}
    (hp'0 : 0 < p') (hp'1 : p' < 1) {x R : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    R ^ (gnbFractalDim p' / 2) ≤
      ∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * p' * ((1 - p') / 2) ^ V := by
  obtain ⟨ha0, hab, hb1, hRba⟩ := max_min_sub_ge_of_mem_Icc hx hR0 hR1
  have hrpow := Real.rpow_le_rpow hR0 hRba
    (by linarith [two_le_gnbFractalDim hp'0.le hp'1] : 0 ≤ gnbFractalDim p' / 2)
  have htsum := tsum_dyadicIntervalCount_ge_rpow hp'0 hp'1 ha0 hab hb1
  simp_rw [dyadicIntervalCount_max_min_eq_coveredIntersectionsCount] at htsum
  exact hrpow.trans htsum

/-- One-leg street isolation probability bound
`streetIsolationProb ρ p' H x R ≤ exp(-ρ * p' * ((1 - p') / 2) ^ H * R ^ (d_r / 2))`
for `0 ≤ ρ`, `0 ≤ p' < 1`, `x ∈ [0, 1]`, and `0 ≤ R ≤ 1`. -/
theorem streetIsolationProb_le_exp_rpow {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    (H : ℕ) {x R : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    streetIsolationProb ρ p' H x R ≤
      Real.exp (-ρ * p' * ((1 - p') / 2) ^ H * R ^ (gnbFractalDim p' / 2)) := by
  rw [streetIsolationProb_apply, Real.exp_le_exp]
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · simp [intersectionMean_apply, intersectionProb_apply]
  · have hcoeff0 : 0 ≤ ρ * p' * ((1 - p') / 2) ^ H :=
      mul_nonneg (mul_nonneg hρ hp'_pos.le) (pow_nonneg (by linarith) H)
    have hmul := mul_le_mul_of_nonneg_left
      (tsum_coveredIntersectionsCount_ge_rpow hp'_pos hp'1 hx hR0 hR1) hcoeff0
    have heq : (∑' V : ℕ,
        (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V) =
        (ρ * p' * ((1 - p') / 2) ^ H) *
          ∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * p' * ((1 - p') / 2) ^ V := by
      rw [← tsum_mul_left]
      refine tsum_congr fun V ↦ ?_
      rw [intersectionMean_apply, intersectionProb_apply, pow_add]; ring
    rw [heq]; linarith

/-- All-`R ≥ 0` extension of the one-leg street isolation bound via diameter truncation
`min R 1`. -/
theorem streetIsolationProb_le_exp_min_rpow {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    (H : ℕ) {x R : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) :
    streetIsolationProb ρ p' H x R ≤
      Real.exp (-ρ * p' * ((1 - p') / 2) ^ H * (min R 1) ^ (gnbFractalDim p' / 2)) :=
  (streetIsolationProb_antitone hρ hp'0 hp'1.le H x (min_le_left R 1)).trans
    (streetIsolationProb_le_exp_rpow hρ hp'0 hp'1 H hx
      (le_min hR0 zero_le_one) (min_le_right R 1))

end DyadicIntervalMass

/-! ### 2. Sharp repaired Lemma 5 for two-leg void probabilities -/

section TwoLegVoidBounds

private lemma gnbIntensityMeasure_ne_top {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    gnbIntensityMeasure ρ p' A ≠ ⊤ := by
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · have hzero : gnbIntensityMeasure ρ 0 = 0 := by
      ext s hs; rw [gnbIntensityMeasure_apply ρ 0 hs]; simp
    rw [hzero]; simp
  · exact ((measure_mono (Set.subset_univ A)).trans_lt (by
      rw [gnbIntensityMeasure_univ hρ hp'_pos hp'1]; exact ENNReal.ofReal_lt_top)).ne

/-- Antitonicity of `twoLegIsolationProb ρ p' H j x R` in the radius `R`
for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem twoLegIsolationProb_antitone {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (H : ℕ) (j : Fin (2 ^ H)) (x : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    twoLegIsolationProb ρ p' H j x R₂ ≤ twoLegIsolationProb ρ p' H j x R₁ := by
  rw [twoLegIsolationProb_def]
  dsimp only
  rw [Real.exp_le_exp]
  have hsub : horizTwoLegBall H j x R₁ ⊆ horizTwoLegBall H j x R₂ := by
    rintro z ⟨h, v, i, j', rfl, hne, hdist⟩
    exact ⟨h, v, i, j', rfl, hne, hdist.trans_le hR⟩
  linarith [ENNReal.toReal_mono (gnbIntensityMeasure_ne_top hρ hp'0 hp'1 _) (measure_mono hsub)]

private lemma twoLegIsolationProb_le_one (ρ p' : ℝ) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    twoLegIsolationProb ρ p' H j x R ≤ 1 := by
  rw [twoLegIsolationProb_def]
  dsimp only
  rw [Real.exp_le_one_iff]
  linarith [ENNReal.toReal_nonneg (a := gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R))]

private lemma exists_dyadic_subinterval_avoiding {H : ℕ} (j : Fin (2 ^ H))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∃ a_y b_y : ℝ, 0 ≤ a_y ∧ a_y ≤ b_y ∧ b_y ≤ 1 ∧ b_y - a_y = R / 2 ∧
      dyadicCoord H j ∉ Set.Ioo a_y b_y ∧
      ∀ y ∈ Set.Ioo a_y b_y, |y - dyadicCoord H j| < R / 2 := by
  have hy0 := dyadicCoord_mem_Ioo H j
  by_cases hy : R / 2 ≤ dyadicCoord H j
  · refine ⟨dyadicCoord H j - R / 2, dyadicCoord H j,
      by linarith, by linarith, hy0.2.le, by ring,
      fun h ↦ absurd h.2 (not_lt.mpr le_rfl), ?_⟩
    rintro y ⟨h1, h2⟩; rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
  · refine ⟨dyadicCoord H j, dyadicCoord H j + R / 2,
      hy0.1.le, by linarith, by linarith, by ring,
      fun h ↦ absurd h.1 (not_lt.mpr le_rfl), ?_⟩
    rintro y ⟨h1, h2⟩; rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

private lemma gnbIntensityMeasure_horizTwoLegBall_ge_partial
    {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (H : ℕ) (j : Fin (2 ^ H)) (x R a_y b_y : ℝ)
    (havoid : dyadicCoord H j ∉ Set.Ioo a_y b_y)
    (hdist_y : ∀ y ∈ Set.Ioo a_y b_y, |y - dyadicCoord H j| < R / 2) (N : ℕ) :
    ρ * (∑ h ∈ Finset.range N,
        (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
      (∑ v ∈ Finset.range N,
        (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v) ≤
      (gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal := by
  classical
  have hAm : MeasurableSet (horizTwoLegBall H j x R) :=
    ((Set.countable_range intersectionOfIdx).mono
      (horizTwoLegBall_subset_intersections H j x R)).measurableSet
  let F : Finset IntersectionIdx := (Finset.range N).sigma fun h ↦
    (Finset.range N).sigma fun v ↦ (Finset.univ : Finset (Fin (2 ^ v) × Fin (2 ^ h)))
  let P : IntersectionIdx → Prop := fun q ↦
    dyadicCoord q.1 q.2.2.2 ∈ Set.Ioo a_y b_y ∧ |dyadicCoord q.2.1 q.2.2.1 - x| < R / 2
  let G : Finset IntersectionIdx := F.filter P
  have hG_mem : ∀ q ∈ G, intersectionOfIdx q ∈ horizTwoLegBall H j x R := by
    rintro ⟨h, v, i, j'⟩ hq
    simp only [G, Finset.mem_filter, P] at hq
    rcases hq.2 with ⟨hy, hx'⟩
    have hne : h ≠ H ∨ (j' : ℕ) ≠ (j : ℕ) := by
      by_contra hcon; push Not at hcon; rcases hcon with ⟨rfl, hj'⟩
      exact havoid ((congr_arg (dyadicCoord h) (Fin.ext hj')) ▸ hy)
    exact ⟨h, v, i, j', rfl, hne, by linarith [hdist_y _ hy]⟩
  have htsum_ge : (∑ q ∈ G, ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1)) ≤
      gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R) := by
    rw [gnbIntensityMeasure_apply ρ p' hAm]
    refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans_le (sum_le_tsum G)
    rw [Set.indicator_of_mem (hG_mem q hq)]
  have hsum_real_eq : (∑ q ∈ G, intersectionMean ρ p' q.1 q.2.1) =
      ρ * (∑ h ∈ Finset.range N,
          (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
        (∑ v ∈ Finset.range N,
          (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v) := by
    rw [Finset.sum_filter]
    simp only [F, Finset.sum_sigma]
    have hinner : ∀ h v : ℕ,
        (∑ p : Fin (2 ^ v) × Fin (2 ^ h),
          if dyadicCoord h p.2 ∈ Set.Ioo a_y b_y ∧ |dyadicCoord v p.1 - x| < R / 2 then
            intersectionMean ρ p' h v else 0) =
        ρ * (((dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
          ((coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v)) := by
      intro h v
      rw [Fintype.sum_prod_type]
      have hfact : ∀ i : Fin (2 ^ v),
          (∑ j' : Fin (2 ^ h),
            if dyadicCoord h j' ∈ Set.Ioo a_y b_y ∧ |dyadicCoord v i - x| < R / 2 then
              intersectionMean ρ p' h v else 0) =
          (if |dyadicCoord v i - x| < R / 2 then
            (dyadicIntervalCount h a_y b_y : ℝ) * intersectionMean ρ p' h v else 0) := by
        intro i
        by_cases hi : |dyadicCoord v i - x| < R / 2
        · simp only [hi, and_true, ↓reduceIte, Set.mem_Ioo, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, dyadicIntervalCount_apply]
        · simp only [hi, and_false, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hfact, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        coveredIntersectionsCount_def]
      rw [intersectionMean_apply, intersectionProb_apply, pow_add]; ring
    have hsum2 : (∑ h ∈ Finset.range N, ∑ v ∈ Finset.range N,
        ∑ p : Fin (2 ^ v) × Fin (2 ^ h),
          if P ⟨h, v, p⟩ then intersectionMean ρ p' h v else 0) =
        ρ * ((∑ h ∈ Finset.range N,
          (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
        (∑ v ∈ Finset.range N,
          (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v)) := by
      calc (∑ h ∈ Finset.range N, ∑ v ∈ Finset.range N,
            ∑ p : Fin (2 ^ v) × Fin (2 ^ h),
              if P ⟨h, v, p⟩ then intersectionMean ρ p' h v else 0)
          = ∑ h ∈ Finset.range N, ∑ v ∈ Finset.range N,
              ρ * (((dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
                ((coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v)) :=
            Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun v _ ↦ hinner h v
        _ = ρ * ((∑ h ∈ Finset.range N,
              (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
            (∑ v ∈ Finset.range N,
              (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v)) := by
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    rw [hsum2]; ring
  have hofReal : ∑ q ∈ G, ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1) =
      ENNReal.ofReal (∑ q ∈ G, intersectionMean ρ p' q.1 q.2.1) :=
    (ENNReal.ofReal_sum_of_nonneg fun q _ ↦ intersectionMean_nonneg hρ hp'1.le q.1 q.2.1).symm
  rw [hofReal, hsum_real_eq] at htsum_ge
  have hnonneg : 0 ≤ ρ * (∑ h ∈ Finset.range N,
      (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h) *
      (∑ v ∈ Finset.range N,
        (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v) :=
    mul_nonneg (mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp'0.le) (pow_nonneg (by linarith) _)))
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp'0.le) (pow_nonneg (by linarith) _))
  have htoReal := ENNReal.toReal_mono (gnbIntensityMeasure_ne_top hρ hp'0.le hp'1.le _) htsum_ge
  rwa [ENNReal.toReal_ofReal hnonneg] at htoReal

/-- Sharp universal two-leg void probability upper bound valid for all `0 ≤ ρ`, `0 < p' < 1`,
`H : ℕ`, `j : Fin (2 ^ H)`, `x ∈ [0, 1]`, and `0 ≤ R ≤ 1`:
`twoLegIsolationProb ρ p' H j x R ≤ exp(-ρ * ((1 - p') / 2) ^ 2 * R ^ d_r)`. -/
theorem twoLegIsolationProb_le_exp_rpow {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (H : ℕ) (j : Fin (2 ^ H)) {x R : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    twoLegIsolationProb ρ p' H j x R ≤
      Real.exp (-ρ * ((1 - p') / 2) ^ 2 * R ^ gnbFractalDim p') := by
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · have hdim_pos : 0 < gnbFractalDim p' := by linarith [two_lt_gnbFractalDim hp'0 hp'1]
    rw [Real.zero_rpow hdim_pos.ne', mul_zero, Real.exp_zero]
    exact twoLegIsolationProb_le_one ρ p' H j x 0
  · obtain ⟨a_y, b_y, ha0, hab, hb1, hba, havoid, hdist_y⟩ :=
      exists_dyadic_subinterval_avoiding j hR_pos hR1
    have hR2_0 : 0 ≤ R / 2 := by linarith
    have hR2_1 : R / 2 ≤ 1 := by linarith
    have hs1 := summable_dyadicIntervalCount_mul hp'0.le hp'1 a_y b_y
    have hs2 : Summable fun v : ℕ ↦
        (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v := by
      simpa only [dyadicIntervalCount_max_min_eq_coveredIntersectionsCount] using
        summable_dyadicIntervalCount_mul hp'0.le hp'1 (max 0 (x - R / 2)) (min 1 (x + R / 2))
    let T₁ : ℝ := ∑' h : ℕ, (dyadicIntervalCount h a_y b_y : ℝ) * p' * ((1 - p') / 2) ^ h
    let T₂ : ℝ := ∑' v : ℕ, (coveredIntersectionsCount v x (R / 2) : ℝ) * p' * ((1 - p') / 2) ^ v
    have htsum_le : ρ * T₁ * T₂ ≤
        (gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal :=
      le_of_tendsto ((tendsto_const_nhds.mul hs1.hasSum.tendsto_sum_nat).mul
        hs2.hasSum.tendsto_sum_nat) (Eventually.of_forall fun N ↦
          gnbIntensityMeasure_horizTwoLegBall_ge_partial hρ hp'0 hp'1 H j x R a_y b_y
            havoid hdist_y N)
    have hT₁_ge : (R / 2) ^ (gnbFractalDim p' / 2) ≤ T₁ :=
      hba ▸ tsum_dyadicIntervalCount_ge_rpow hp'0 hp'1 ha0 hab hb1
    have hT₂_ge : (R / 2) ^ (gnbFractalDim p' / 2) ≤ T₂ :=
      tsum_coveredIntersectionsCount_ge_rpow hp'0 hp'1 hx hR2_0 hR2_1
    have h1 : 0 ≤ (R / 2) ^ (gnbFractalDim p' / 2) := Real.rpow_nonneg hR2_0 _
    have hprod_ge : ρ * (R / 2) ^ (gnbFractalDim p' / 2) * (R / 2) ^ (gnbFractalDim p' / 2) ≤
        ρ * T₁ * T₂ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₁_ge hρ) h1).trans
        (mul_le_mul_of_nonneg_left hT₂_ge (mul_nonneg hρ (h1.trans hT₁_ge)))
    have hrpow_id : (R / 2) ^ (gnbFractalDim p' / 2) * (R / 2) ^ (gnbFractalDim p' / 2) =
        ((1 - p') / 2) ^ 2 * R ^ gnbFractalDim p' := by
      rw [← Real.rpow_add (by linarith : 0 < R / 2),
        show gnbFractalDim p' / 2 + gnbFractalDim p' / 2 = gnbFractalDim p' by ring,
        show R / 2 = R * (1 / 2) by ring,
        Real.mul_rpow hR0 (by norm_num), gnbFractalDim_rpow hp'1, mul_comm]
    have hfinal : ρ * ((1 - p') / 2) ^ 2 * R ^ gnbFractalDim p' ≤
        (gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal := by
      calc ρ * ((1 - p') / 2) ^ 2 * R ^ gnbFractalDim p'
          = ρ * (((1 - p') / 2) ^ 2 * R ^ gnbFractalDim p') := by ring
        _ = ρ * (R / 2) ^ (gnbFractalDim p' / 2) * (R / 2) ^ (gnbFractalDim p' / 2) := by
            rw [← hrpow_id]; ring
        _ ≤ ρ * T₁ * T₂ := hprod_ge
        _ ≤ (gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal := htsum_le
    rw [twoLegIsolationProb_def]
    dsimp only
    rw [Real.exp_le_exp]
    linarith

/-- All-`R ≥ 0` extension of the two-leg void probability bound via diameter truncation
`min R 1`. -/
theorem twoLegIsolationProb_le_exp_min_rpow {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (H : ℕ) (j : Fin (2 ^ H)) {x R : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 ≤ R) :
    twoLegIsolationProb ρ p' H j x R ≤
      Real.exp (-ρ * ((1 - p') / 2) ^ 2 * (min R 1) ^ gnbFractalDim p') :=
  (twoLegIsolationProb_antitone hρ hp'0.le hp'1.le H j x (min_le_left R 1)).trans
    (twoLegIsolationProb_le_exp_rpow hρ hp'0 hp'1 H j hx
      (le_min hR0 zero_le_one) (min_le_right R 1))

/-- Joint one-leg and two-leg exponential isolation upper bound for general `R₁, R₂ ≥ 0`. -/
theorem streetIsolationProb_mul_twoLegIsolationProb_le {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (H : ℕ) (j : Fin (2 ^ H)) {x R₁ R₂ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    streetIsolationProb ρ p' H x R₁ * twoLegIsolationProb ρ p' H j x R₂ ≤
      Real.exp (-ρ * p' * ((1 - p') / 2) ^ H * (min R₁ 1) ^ (gnbFractalDim p' / 2) -
        ρ * ((1 - p') / 2) ^ 2 * (min R₂ 1) ^ gnbFractalDim p') := by
  have h1 := streetIsolationProb_le_exp_min_rpow hρ hp'0.le hp'1 H hx hR₁
  have h2 := twoLegIsolationProb_le_exp_min_rpow hρ hp'0 hp'1 H j hx hR₂
  have hpos2 : 0 ≤ twoLegIsolationProb ρ p' H j x R₂ := by
    rw [twoLegIsolationProb_def]
    exact (Real.exp_pos _).le
  calc streetIsolationProb ρ p' H x R₁ * twoLegIsolationProb ρ p' H j x R₂
      ≤ Real.exp (-ρ * p' * ((1 - p') / 2) ^ H * (min R₁ 1) ^ (gnbFractalDim p' / 2)) *
          Real.exp (-ρ * ((1 - p') / 2) ^ 2 * (min R₂ 1) ^ gnbFractalDim p') :=
        mul_le_mul h1 h2 hpos2 (Real.exp_pos _).le
    _ = Real.exp (-ρ * p' * ((1 - p') / 2) ^ H * (min R₁ 1) ^ (gnbFractalDim p' / 2) -
          ρ * ((1 - p') / 2) ^ 2 * (min R₂ 1) ^ gnbFractalDim p') := by
        rw [← Real.exp_add]; ring_nf

end TwoLegVoidBounds

end Papers.arxiv_2102_03040
