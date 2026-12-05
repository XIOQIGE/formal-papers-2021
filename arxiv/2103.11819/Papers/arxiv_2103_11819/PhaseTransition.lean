module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.CriticalAsymptotics
public import Papers.arxiv_2103_11819.Interpolating
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous-Parameter Phase Transition and Critical Exponents in Decorated AKLT States

This module formalizes Section 4.3 of Nicholas Pomata, *Order, Disorder, and Transitions in
Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`), proven under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- The critical parameter `γ_c = (z - 4) / (z + 2)` (`Γ_c = (z - 1) / 3`) and the exact
  disordered-fixed-point derivative `f'_{γ,z}(1) = ((z - 1) / 3) * ((1 - γ) / (1 + γ))`.
- Stability thresholds `f'_{γ,z}(1) = 1 ↔ γ = γ_c` and `1 < f'_{γ,z}(1) ↔ γ < γ_c`.
- Existence of an antiferromagnetically ordered fixed point `W₀ ∈ (0, 1)` with `m_z(W₀) > 0` for
  `0 ≤ γ < γ_c` (`z ≥ 5`), and of a dual ferromagnetic 2-cycle `f_{γ,z}(W₀) = W₀⁻¹` for
  `γ > γ_c⁻¹`.
- Inverse correlation length `ξ⁻¹ = log(Γ(γ) / Γ(γ_c))` and its linear divergence
  `ξ⁻¹(γ_c + Δγ) = (2 / (1 - γ_c^2)) Δγ + o(Δγ)` (`eq:xi-divergence`).
- Third-order numerator expansion of `f_{γ,z}(1 - ε) - (1 - ε)` around `W = 1`, the marginal
  cubic asymptotic `f_{γ_c,z}(1 - ε) - (1 - ε) = ((z^2 - 4) / 60) ε^3 + O(ε^4)`, and the
  critical power-law decay `m_z(W_M) ≃ (z / 2) sqrt((z + 2) / (z - 2) * 5 / (6 M))` at `γ = γ_c`
  (`eq:mz-power-law`).
- The quadratic truncation approximation `ε_c` (`eq:orderedapprox`) and its mean-field `β = 1/2`
  scaling `ε_c ≃ (γ_c - γ)^{1/2} sqrt(10 (z + 2) / ((z - 1)(z - 2)))` (`eq:orderedorder1`).

## Source correspondence

- `critGamma`, `gammaParam_critGamma`: Section 4.3, display `Γ_c = (z - 1)/3`,
  `γ_c = (z - 4)/(z + 2)`.
- `deriv_contRecurMap_one`, `deriv_contRecurMap_one_eq_one_iff`,
  `one_lt_deriv_contRecurMap_one_iff`: Section 4.3, linear instability analysis of `W = 1`.
- `exists_cont_ordered_fixedPoint`, `exists_cont_ferro_twoCycle`: Section 4.3, ordered fixed point
  for `γ < γ_c` and dual 2-cycle for `γ > γ_c⁻¹`.
- `contInvCorrLength`, `contInvCorrLength_eq_log_gammaParam`, `contInvCorrLength_linearization`:
  Section 4.3, `eq:xi-divergence`.
- `contRecurDiffNum`, `contRecurMap_numerator_expansion`, `marginal_contRecurMap_asymptotics`,
  `marginal_contRecurMap_iteration_step`, `marginal_cont_magnetization_asymptotics`: Section 4.3,
  critical power-law decay `eq:mz-power-law` at `γ = γ_c`.
- `hasDerivAt_gammaParam_critGamma`, `orderedFixedPointApprox`,
  `orderedFixedPointApprox_is_root`, `orderedFixedPointApprox_leading`,
  `orderedFixedPointApprox_gamma_amplitude`, `orderedFixedPointApprox_gamma_leading`:
  Section 4.3, `eq:orderedapprox` and `eq:orderedorder1`.

## Formalization notes

Two typographical sign/factor discrepancies in `arXiv:2103.11819v1` Section 4.3 (`eq:xi-divergence`
and `eq:orderedapprox`) are corrected here and documented in `Papers/arxiv_2103_11819/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_11819

open Asymptotics Filter Finset Topology

private lemma sum_range_id_cast (z : ℕ) :
    2 * ∑ i ∈ range z, (i : ℝ) = (z : ℝ) * ((z : ℝ) - 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_range_sq_cast (z : ℕ) :
    6 * ∑ i ∈ range z, (i : ℝ) ^ 2 = (z : ℝ) * ((z : ℝ) - 1) * (2 * (z : ℝ) - 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_weighted_offset (z : ℕ) :
    6 * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) =
      (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) + 1) := by
  have hexp :
      ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) =
        2 * ∑ i ∈ range z, (i : ℝ) ^ 2 + (1 - (z : ℝ)) * ∑ i ∈ range z, (i : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  have h1 := sum_range_id_cast z
  have h2 := sum_range_sq_cast z
  linear_combination 2 * h2 + 3 * (1 - (z : ℝ)) * h1

private lemma contRecurDen_one (γ : ℝ) (z : ℕ) :
    contRecurDen γ z 1 = (1 + γ) * ((z : ℝ) * ((z : ℝ) + 1) / 2) := by
  rw [contRecurDen_def]
  simp only [one_pow, mul_one]
  have hsum :
      ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) =
        (γ - 1) * (∑ i ∈ range z, (i : ℝ)) + (γ + (z : ℝ)) * (z : ℝ) := by
    have hpt : ∀ i ∈ range z,
        ((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ)) =
          (γ - 1) * (i : ℝ) + (γ + (z : ℝ)) := fun i _ ↦ by ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  have h1 := sum_range_id_cast z
  linear_combination ((γ - 1) / 2) * h1

private lemma contRecurNum_one (γ : ℝ) (z : ℕ) :
    contRecurNum γ z 1 = (1 + γ) * ((z : ℝ) * ((z : ℝ) + 1) / 2) := by
  rw [contRecurNum_def]
  simp only [one_pow, mul_one]
  have hsum :
      ∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) =
        (1 - γ) * (∑ i ∈ range z, (i : ℝ)) + ((z : ℝ) * γ + 1) * (z : ℝ) := by
    have hpt : ∀ i ∈ range z,
        ((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1) =
          (1 - γ) * (i : ℝ) + ((z : ℝ) * γ + 1) := fun i _ ↦ by ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  have h1 := sum_range_id_cast z
  linear_combination ((1 - γ) / 2) * h1

private lemma hasDerivAt_poly_sum (z : ℕ) (c : ℕ → ℝ) (W : ℝ) :
    HasDerivAt (fun x ↦ ∑ i ∈ range z, c i * x ^ i)
      (∑ i ∈ range z, c i * ((i : ℝ) * W ^ (i - 1))) W := by
  have hterm : ∀ i ∈ range z,
      HasDerivAt (fun x ↦ c i * x ^ i) (c i * ((i : ℝ) * W ^ (i - 1))) W := fun i _ ↦
    (hasDerivAt_pow i W).const_mul (c i)
  convert HasDerivAt.sum hterm using 1
  ext x
  simp

private lemma hasDerivAt_contRecurMap_of_den_ne (γ : ℝ) (z : ℕ) {W : ℝ}
    (hden_ne : contRecurDen γ z W ≠ 0) :
    HasDerivAt (contRecurMap γ z)
      (((∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) *
          ((i : ℝ) * W ^ (i - 1))) * contRecurDen γ z W -
        contRecurNum γ z W *
          ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) *
            ((i : ℝ) * W ^ (i - 1))) /
        (contRecurDen γ z W) ^ 2) W := by
  have hnum := hasDerivAt_poly_sum z
    (fun i ↦ ((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) W
  have hden := hasDerivAt_poly_sum z
    (fun i ↦ ((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) W
  exact hnum.div hden hden_ne

/-- Critical interpolation parameter `γ_c = (z - 4) / (z + 2)` (Section 4.3). -/
@[expose] noncomputable def critGamma (z : ℕ) : ℝ :=
  ((z : ℝ) - 4) / ((z : ℝ) + 2)

lemma critGamma_def (z : ℕ) :
    critGamma z = ((z : ℝ) - 4) / ((z : ℝ) + 2) :=
  rfl

/-- At `γ = γ_c`, the fugacity equals the critical threshold `Γ(γ_c) = (z - 1) / 3`
(Section 4.3). -/
theorem gammaParam_critGamma (z : ℕ) :
    gammaParam (critGamma z) = ((z : ℝ) - 1) / 3 := by
  have hz2 : (z : ℝ) + 2 ≠ 0 := by positivity
  rw [gammaParam_def, critGamma_def]
  field_simp [hz2]
  ring

/-- Derivative of the continuous-`γ` recurrence map at the disordered fixed point `W = 1`:
`f'_{γ,z}(1) = ((z - 1) / 3) * ((1 - γ) / (1 + γ))` (Section 4.3). -/
theorem deriv_contRecurMap_one {γ : ℝ} (hγ : γ ≠ -1) {z : ℕ} (hz : 1 ≤ z) :
    deriv (contRecurMap γ z) 1 = (((z : ℝ) - 1) / 3) * ((1 - γ) / (1 + γ)) := by
  have h1γ : 1 + γ ≠ 0 := fun h0 ↦ hγ (by linarith)
  have hz0 : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by linarith
  set D : ℝ := (1 + γ) * ((z : ℝ) * ((z : ℝ) + 1) / 2)
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    positivity
  have hden1 : contRecurDen γ z 1 = D := contRecurDen_one γ z
  have hnum1 : contRecurNum γ z 1 = D := contRecurNum_one γ z
  have hden_ne : contRecurDen γ z 1 ≠ 0 := hden1 ▸ hD_ne
  rw [(hasDerivAt_contRecurMap_of_den_ne γ z hden_ne).deriv, hnum1, hden1]
  simp only [one_pow, mul_one]
  have hdiff_sum :
      (∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) * (i : ℝ)) -
        ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) * (i : ℝ) =
      (1 - γ) * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hnum_eq :
      (∑ i ∈ range z, (((z : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) * (i : ℝ)) * D -
        D * ∑ i ∈ range z, (((i : ℝ) + 1) * γ + ((z : ℝ) - (i : ℝ))) * (i : ℝ) =
      D * ((1 - γ) * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) := by
    linear_combination D * hdiff_sum
  rw [hnum_eq, pow_two, mul_div_mul_left _ _ hD_ne]
  have hw := sum_weighted_offset z
  rw [div_eq_iff hD_ne]
  dsimp [D]
  have hrhs :
      (((z : ℝ) - 1) / 3) * ((1 - γ) / (1 + γ)) *
          ((1 + γ) * ((z : ℝ) * ((z : ℝ) + 1) / 2)) =
        ((1 - γ) / 6) * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) + 1)) := by
    field_simp [h1γ]
    ring
  rw [hrhs]
  linear_combination ((1 - γ) / 6) * hw

/-- Marginal stability characterization `f'_{γ,z}(1) = 1 ↔ γ = γ_c` for `γ ≠ -1` and `z ≥ 2`
(Section 4.3). -/
theorem deriv_contRecurMap_one_eq_one_iff {γ : ℝ} (hγ : γ ≠ -1) {z : ℕ} (hz : 2 ≤ z) :
    deriv (contRecurMap γ z) 1 = 1 ↔ γ = critGamma z := by
  have hz1 : 1 ≤ z := by omega
  have h1γ : 1 + γ ≠ 0 := fun h0 ↦ hγ (by linarith)
  have hz2 : (z : ℝ) + 2 ≠ 0 := by positivity
  rw [deriv_contRecurMap_one hγ hz1, critGamma_def, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (by norm_num) h1γ), eq_div_iff hz2]
  constructor <;> intro h <;> linear_combination -h

/-- Linear instability criterion `1 < f'_{γ,z}(1) ↔ γ < γ_c` for `γ > -1` and `z ≥ 2`
(Section 4.3). -/
theorem one_lt_deriv_contRecurMap_one_iff {γ : ℝ} (hγ : -1 < γ) {z : ℕ} (hz : 2 ≤ z) :
    1 < deriv (contRecurMap γ z) 1 ↔ γ < critGamma z := by
  have hz1 : 1 ≤ z := by omega
  have h1γ : 0 < 1 + γ := by linarith
  have hz2 : 0 < (z : ℝ) + 2 := by positivity
  rw [deriv_contRecurMap_one (ne_of_gt hγ) hz1, critGamma_def, div_mul_div_comm,
    one_lt_div (by positivity), lt_div_iff₀ hz2]
  have hid : ((z : ℝ) - 1) * (1 - γ) - 3 * (1 + γ) =
      ((z : ℝ) - 4) - γ * ((z : ℝ) + 2) := by ring
  constructor <;> intro h <;> linarith

/-- Existence of an antiferromagnetically ordered fixed point `W₀ ∈ (0, 1)` with `m_z(W₀) > 0`
in the ordered regime `0 ≤ γ < γ_c` for `z ≥ 5` (Section 4.3). -/
theorem exists_cont_ordered_fixedPoint {z : ℕ} (hz : 5 ≤ z) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγc : γ < critGamma z) :
    ∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ z W₀ = W₀ ∧ 0 < magnetization z W₀ := by
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hγ_gt : -1 < γ := by linarith
  have hderiv : 1 < deriv (contRecurMap γ z) 1 :=
    (one_lt_deriv_contRecurMap_one_iff hγ_gt hz2).mpr hγc
  have hden1_ne : contRecurDen γ z 1 ≠ 0 := ne_of_gt (contRecurDen_pos hγ0 hz1 zero_le_one)
  have hd_raw := hasDerivAt_contRecurMap_of_den_ne γ z hden1_ne
  have hd : HasDerivAt (contRecurMap γ z) (deriv (contRecurMap γ z) 1) 1 :=
    hd_raw.congr_deriv hd_raw.deriv.symm
  have hev : ∀ᶠ W in nhdsWithin 1 {1}ᶜ, 1 < slope (contRecurMap γ z) 1 W :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hderiv)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  set η : ℝ := min (δ / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (half_pos hδpos) (by norm_num)
  have hηlt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set W₁ : ℝ := 1 - η
  have hW₁_pos : 0 < W₁ := by dsimp [W₁]; linarith
  have hW₁_lt1 : W₁ < 1 := by dsimp [W₁]; linarith
  have hdist : dist W₁ 1 < δ := by
    rw [Real.dist_eq, show W₁ - 1 = -η by dsimp [W₁]; ring, abs_neg, abs_of_pos hηpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hsl₁ : 1 < slope (contRecurMap γ z) 1 W₁ := hδ hdist (ne_of_lt hW₁_lt1)
  rw [slope_def_field, contRecurMap_one (ne_of_gt hγ_gt) hz1] at hsl₁
  have hfW₁ : contRecurMap γ z W₁ < W₁ := by
    have hmul := (lt_div_iff_of_neg (sub_neg.mpr hW₁_lt1)).mp hsl₁
    linarith
  have hf0 : 0 < contRecurMap γ z 0 := contRecurMap_pos hγ0 hz1 le_rfl
  set g : ℝ → ℝ := fun W ↦ W - contRecurMap γ z W
  have hg_cont : ContinuousOn g (Set.Icc 0 W₁) := by
    have hnum_cont : Continuous (fun W ↦ contRecurNum γ z W) := by
      simp_rw [contRecurNum_def]; fun_prop
    have hden_cont : Continuous (fun W ↦ contRecurDen γ z W) := by
      simp_rw [contRecurDen_def]; fun_prop
    refine continuousOn_id.sub (ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn ?_)
    exact fun W hW ↦ ne_of_gt (contRecurDen_pos hγ0 hz1 hW.1)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g W₁) :=
    ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  obtain ⟨W₀, hW₀_mem, hW₀_eq⟩ := intermediate_value_Icc (le_of_lt hW₁_pos) hg_cont hmem0
  have hfix : contRecurMap γ z W₀ = W₀ := (sub_eq_zero.mp (by simpa [g] using hW₀_eq)).symm
  have hW₀_ne0 : W₀ ≠ 0 := by rintro rfl; linarith
  have hW₀_pos : 0 < W₀ := lt_of_le_of_ne hW₀_mem.1 hW₀_ne0.symm
  have hW₀_lt1 : W₀ < 1 := lt_of_le_of_lt hW₀_mem.2 hW₁_lt1
  exact ⟨W₀, ⟨hW₀_pos, hW₀_lt1⟩, hfix, magnetization_pos_of_lt_one hz1 (le_of_lt hW₀_pos) hW₀_lt1⟩

/-- Existence of a dual ferromagnetic 2-cycle `f_{γ,z}(W₀) = W₀⁻¹` in the regime `γ > γ_c⁻¹`
for `z ≥ 5` (Section 4.3). -/
theorem exists_cont_ferro_twoCycle {z : ℕ} (hz : 5 ≤ z) {γ : ℝ} (hγ : (critGamma z)⁻¹ < γ) :
    ∃ W₀ ∈ Set.Ioo (0 : ℝ) 1,
      contRecurMap γ z W₀ = W₀⁻¹ ∧ contRecurMap γ z (contRecurMap γ z W₀) = W₀ := by
  have hz5 : (5 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hγc_pos : 0 < critGamma z := by
    rw [critGamma_def]
    exact div_pos (by linarith) (by linarith)
  have hinv_pos : 0 < (critGamma z)⁻¹ := inv_pos.mpr hγc_pos
  have hγ_pos : 0 < γ := lt_trans hinv_pos hγ
  have hγinv_lt : γ⁻¹ < critGamma z := by
    simpa only [inv_inv] using (inv_lt_inv₀ hγ_pos hinv_pos).mpr hγ
  obtain ⟨W₀, hW₀_mem, hW₀_fix, _⟩ :=
    exists_cont_ordered_fixedPoint hz (inv_nonneg.mpr (le_of_lt hγ_pos)) hγinv_lt
  have hinv_eq : (contRecurMap γ z W₀)⁻¹ = W₀ := by
    rw [← contRecurMap_inv_gamma (ne_of_gt hγ_pos) z W₀, hW₀_fix]
  have hstep1 : contRecurMap γ z W₀ = W₀⁻¹ := by
    conv_lhs => rw [← inv_inv (contRecurMap γ z W₀), hinv_eq]
  have hstep2 : contRecurMap γ z (contRecurMap γ z W₀) = W₀ := by
    rw [hstep1, contRecurMap_inv_arg γ z (ne_of_gt hW₀_mem.1), hstep1, inv_inv]
  exact ⟨W₀, hW₀_mem, hstep1, hstep2⟩

/-- Inverse correlation length `ξ⁻¹ = log(1 + γ) - log(1 - γ) + log(1 - γ_c) - log(1 + γ_c)`
in the disordered regime `γ_c < γ < 1` (`eq:xi-divergence`). -/
@[expose] noncomputable def contInvCorrLength (γ : ℝ) (z : ℕ) : ℝ :=
  Real.log (1 + γ) - Real.log (1 - γ) + Real.log (1 - critGamma z) - Real.log (1 + critGamma z)

lemma contInvCorrLength_def (γ : ℝ) (z : ℕ) :
    contInvCorrLength γ z =
      Real.log (1 + γ) - Real.log (1 - γ) +
        Real.log (1 - critGamma z) - Real.log (1 + critGamma z) :=
  rfl

/-- Exact identity `ξ⁻¹ = log(Γ(γ) / Γ(γ_c))` and positivity of `ξ⁻¹` in the disordered phase
`γ_c < γ < 1` (`z ≥ 4`) (`eq:xi-divergence`). -/
theorem contInvCorrLength_eq_log_gammaParam {z : ℕ} (hz : 4 ≤ z) {γ : ℝ}
    (hγ_gt : critGamma z < γ) (hγ_lt : γ < 1) :
    0 < contInvCorrLength γ z ∧
      contInvCorrLength γ z = Real.log (gammaParam γ / gammaParam (critGamma z)) := by
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hγc_nonneg : 0 ≤ critGamma z := by
    rw [critGamma_def]; exact div_nonneg (by linarith) (by linarith)
  have hγc_lt1 : critGamma z < 1 := by
    rw [critGamma_def, div_lt_one (by linarith)]; linarith
  have h1pγ : 0 < 1 + γ := by linarith
  have h1mγ : 0 < 1 - γ := by linarith
  have h1pγc : 0 < 1 + critGamma z := by linarith
  have h1mγc : 0 < 1 - critGamma z := by linarith
  have hlog_γ : Real.log (gammaParam γ) = Real.log (1 + γ) - Real.log (1 - γ) :=
    Real.log_div (ne_of_gt h1pγ) (ne_of_gt h1mγ)
  have hlog_γc :
      Real.log (gammaParam (critGamma z)) =
        Real.log (1 + critGamma z) - Real.log (1 - critGamma z) :=
    Real.log_div (ne_of_gt h1pγc) (ne_of_gt h1mγc)
  have hΓ_pos : 0 < gammaParam (critGamma z) := div_pos h1pγc h1mγc
  have hΓ_lt : gammaParam (critGamma z) < gammaParam γ := by
    rw [gammaParam_def, gammaParam_def]
    rw [div_lt_div_iff₀ h1mγc h1mγ]
    nlinarith
  have heq : contInvCorrLength γ z = Real.log (gammaParam γ / gammaParam (critGamma z)) := by
    rw [Real.log_div (ne_of_gt (lt_trans hΓ_pos hΓ_lt)) (ne_of_gt hΓ_pos),
      hlog_γ, hlog_γc, contInvCorrLength_def]
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  exact Real.log_pos ((one_lt_div hΓ_pos).mpr hΓ_lt)

/-- Linearization of the inverse correlation length near `γ_c`:
`ξ⁻¹(γ_c + Δγ) = (2 / (1 - γ_c^2)) Δγ + o(Δγ)` (`eq:xi-divergence`). -/
theorem contInvCorrLength_linearization {z : ℕ} (hz : 2 ≤ z) :
    (fun Δγ ↦ contInvCorrLength (critGamma z + Δγ) z -
      (2 / (1 - (critGamma z) ^ 2)) * Δγ)
      =o[nhds 0] (fun Δγ ↦ Δγ) := by
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have h1p : 0 < 1 + critGamma z := by
    rw [critGamma_def, one_add_div (by linarith)]
    exact div_pos (by linarith) (by linarith)
  have h1m : 0 < 1 - critGamma z := by
    rw [critGamma_def, one_sub_div (by linarith)]
    exact div_pos (by norm_num) (by linarith)
  have h1p_ne : 1 + critGamma z ≠ 0 := ne_of_gt h1p
  have h1m_ne : 1 - critGamma z ≠ 0 := ne_of_gt h1m
  have hd_plus :
      HasDerivAt (fun Δγ : ℝ ↦ Real.log (1 + (critGamma z + Δγ)))
        ((1 + critGamma z)⁻¹ * 1) 0 := by
    have hlin : HasDerivAt (fun Δγ : ℝ ↦ 1 + (critGamma z + Δγ)) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (critGamma z)).const_add 1).congr_deriv (by ring)
    have hlog := Real.hasDerivAt_log (x := 1 + (critGamma z + 0)) (by simpa using h1p_ne)
    simpa only [Function.comp_def, add_zero] using hlog.comp (0 : ℝ) hlin
  have hd_minus :
      HasDerivAt (fun Δγ : ℝ ↦ Real.log (1 - (critGamma z + Δγ)))
        ((1 - critGamma z)⁻¹ * (-1)) 0 := by
    have hlin : HasDerivAt (fun Δγ : ℝ ↦ 1 - (critGamma z + Δγ)) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (critGamma z)).const_sub 1).congr_deriv (by ring)
    have hlog := Real.hasDerivAt_log (x := 1 - (critGamma z + 0)) (by simpa using h1m_ne)
    simpa only [Function.comp_def, add_zero] using hlog.comp (0 : ℝ) hlin
  have h1p1m : (1 + critGamma z) * (1 - critGamma z) = 1 - (critGamma z) ^ 2 := by ring
  have hsq_ne : 1 - (critGamma z) ^ 2 ≠ 0 := h1p1m ▸ mul_ne_zero h1p_ne h1m_ne
  have hderiv_val :
      (1 + critGamma z)⁻¹ * 1 - (1 - critGamma z)⁻¹ * (-1) =
        2 / (1 - (critGamma z) ^ 2) := by
    field_simp [h1p_ne, h1m_ne, hsq_ne]
    ring
  have hd_total :
      HasDerivAt (fun Δγ ↦ contInvCorrLength (critGamma z + Δγ) z)
        (2 / (1 - (critGamma z) ^ 2)) 0 := by
    rw [← hderiv_val]
    have hsub := hd_plus.sub hd_minus
    exact ((hsub.add_const (Real.log (1 - critGamma z))).sub_const
      (Real.log (1 + critGamma z))).congr_deriv (by ring)
  have h0 : contInvCorrLength (critGamma z + 0) z = 0 := by
    rw [contInvCorrLength_def]; simp only [add_zero]; ring
  refine hd_total.isLittleO.congr'
    (Eventually.of_forall fun Δγ ↦ ?_) (Eventually.of_forall fun Δγ ↦ ?_)
  · rw [h0]; simp [sub_zero, smul_eq_mul, mul_comm]
  · simp [sub_zero]

/-- Numerator of `f_{γ,z}(1 - ε) - (1 - ε)` (Section 4.3). -/
@[expose] def contRecurDiffNum (γ : ℝ) (z : ℕ) (ε : ℝ) : ℝ :=
  contRecurNum γ z (1 - ε) - (1 - ε) * contRecurDen γ z (1 - ε)

lemma contRecurDiffNum_def (γ : ℝ) (z : ℕ) (ε : ℝ) :
    contRecurDiffNum γ z ε =
      contRecurNum γ z (1 - ε) - (1 - ε) * contRecurDen γ z (1 - ε) :=
  rfl

private lemma contRecurDiffNum_affine_comb {γ : ℝ} (hγ : γ ≠ 1) (z : ℕ) (ε : ℝ) :
    (2 / (1 - γ)) * contRecurDiffNum γ z ε =
      ((3 - gammaParam γ) / 2) * recurDiffNum 0 z ε +
        ((gammaParam γ - 1) / 2) * recurDiffNum 1 z ε := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [contRecurDiffNum_def, recurDiffNum_def, recurDiffNum_def, contRecurNum_def, contRecurDen_def,
    recurNum_def, recurNum_def, recurDen_def, recurDen_def]
  simp only [mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [gammaParam_def]
  field_simp [h1γ]
  ring

/-- Third-order expansion of the numerator of `f_{γ,z}(1 - ε) - (1 - ε)` in terms of
`ΔΓ = Γ(γ) - (z - 1) / 3` (Section 4.3). -/
theorem contRecurMap_numerator_expansion {γ : ℝ} (hγ : γ ≠ 1) (z : ℕ) :
    let ΔΓ : ℝ := gammaParam γ - ((z : ℝ) - 1) / 3
    (fun ε ↦ (2 / (1 - γ)) * contRecurDiffNum γ z ε -
      ((z : ℝ) * ((z : ℝ) + 1) * ΔΓ * ε -
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (ΔΓ / 2) * ε ^ 2 +
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
          (ΔΓ / 6 + ((z : ℝ) + 2) / 180) * ε ^ 3))
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
  dsimp only
  set Γ : ℝ := gammaParam γ
  have h0 := (recurMap_numerator_expansion 0 z).const_mul_left ((3 - Γ) / 2)
  have h1 := (recurMap_numerator_expansion 1 z).const_mul_left ((Γ - 1) / 2)
  refine (h0.add h1).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [contRecurDiffNum_affine_comb hγ z ε]
  dsimp [Γ]
  ring

/-- Derivative of the fugacity parameter `Γ(γ) = (1 + γ) / (1 - γ)` at the critical point:
`Γ'(γ_c) = (z + 2)^2 / 18` (Section 4.3). -/
theorem hasDerivAt_gammaParam_critGamma (z : ℕ) :
    HasDerivAt gammaParam (((z : ℝ) + 2) ^ 2 / 18) (critGamma z) := by
  have hz2 : (z : ℝ) + 2 ≠ 0 := by positivity
  have h1m : 1 - critGamma z = 6 / ((z : ℝ) + 2) := by
    rw [critGamma_def]; field_simp [hz2]; ring
  have h1m_ne : 1 - critGamma z ≠ 0 := by rw [h1m]; exact div_ne_zero (by norm_num) hz2
  have hnum : HasDerivAt (fun γ : ℝ ↦ 1 + γ) 1 (critGamma z) :=
    ((hasDerivAt_id (critGamma z)).const_add 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun γ : ℝ ↦ 1 - γ) (-1) (critGamma z) :=
    ((hasDerivAt_id (critGamma z)).const_sub 1).congr_deriv (by ring)
  refine (hnum.div hden h1m_ne).congr_deriv ?_
  have hnum_val : 1 * (1 - critGamma z) - (1 + critGamma z) * (-1) = 2 := by ring
  rw [hnum_val, h1m]
  field_simp [hz2]
  ring

/-- Cubic-truncation approximation `ε_c` to the ordered fixed point `W_∞ ≈ 1 - ε_c` for
`ΔΓ = Γ - Γ_c ≤ 0` (`eq:orderedapprox`, with corrected denominator `(z - 2)(30 ΔΓ + z + 2)`). -/
@[expose] noncomputable def orderedFixedPointApprox (z : ℕ) (ΔΓ : ℝ) : ℝ :=
  (45 * ΔΓ +
    6 * Real.sqrt (-5 * ΔΓ / ((z : ℝ) - 1)) *
      Real.sqrt ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))) /
    (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))

lemma orderedFixedPointApprox_def (z : ℕ) (ΔΓ : ℝ) :
    orderedFixedPointApprox z ΔΓ =
      (45 * ΔΓ +
        6 * Real.sqrt (-5 * ΔΓ / ((z : ℝ) - 1)) *
          Real.sqrt ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))) /
        (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2)) :=
  rfl

/-- `ε_c = orderedFixedPointApprox z ΔΓ` solves the quadratic truncation equation from
Section 4.3 (`(z+1) ΔΓ - (z^2-1)(ΔΓ/2) ε_c + (z^2-1)(z-2)(ΔΓ/6 + (z+2)/180) ε_c^2 = 0`). -/
theorem orderedFixedPointApprox_is_root {z : ℕ} (hz : 3 ≤ z) {ΔΓ : ℝ}
    (hΔΓ : ΔΓ ≤ 0)
    (hdisc : 0 ≤ (15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))
    (hden : 30 * ΔΓ + (z : ℝ) + 2 ≠ 0) :
    let εc := orderedFixedPointApprox z ΔΓ
    (z : ℝ) * ((z : ℝ) + 1) * ΔΓ -
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (ΔΓ / 2) * εc +
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
        (ΔΓ / 6 + ((z : ℝ) + 2) / 180) * εc ^ 2 = 0 := by
  dsimp only
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz1_ne : (z : ℝ) - 1 ≠ 0 := by linarith
  have hz2_ne : (z : ℝ) - 2 ≠ 0 := by linarith
  have hsq1 : Real.sqrt (-5 * ΔΓ / ((z : ℝ) - 1)) ^ 2 = -5 * ΔΓ / ((z : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hsq2 :
      Real.sqrt ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4)) ^ 2 =
        (15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4) :=
    Real.sq_sqrt hdisc
  set s1 := Real.sqrt (-5 * ΔΓ / ((z : ℝ) - 1))
  set s2 := Real.sqrt ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))
  rw [orderedFixedPointApprox_def]
  change (z : ℝ) * ((z : ℝ) + 1) * ΔΓ -
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (ΔΓ / 2) *
        ((45 * ΔΓ + 6 * s1 * s2) / (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))) +
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
        (ΔΓ / 6 + ((z : ℝ) + 2) / 180) *
        ((45 * ΔΓ + 6 * s1 * s2) / (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))) ^ 2 = 0
  have hscale_ne :
      5 * ((z : ℝ) - 1) * ((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz1_ne) hz2_ne) (pow_ne_zero 2 hden)
  have hident :
      (z : ℝ) * ((z : ℝ) + 1) * ΔΓ -
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (ΔΓ / 2) *
          ((45 * ΔΓ + 6 * s1 * s2) / (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))) +
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
          (ΔΓ / 6 + ((z : ℝ) + 2) / 180) *
          ((45 * ΔΓ + 6 * s1 * s2) / (((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))) ^ 2 =
      ((z : ℝ) * ((z : ℝ) ^ 2 - 1) / (5 * ((z : ℝ) - 2) * (30 * ΔΓ + (z : ℝ) + 2))) *
        (s1 ^ 2 * s2 ^ 2 -
          (-5 * ΔΓ / ((z : ℝ) - 1)) *
            ((15 / 4) * (5 * (z : ℝ) - 13) * ΔΓ + ((z : ℝ) ^ 2 - 4))) := by
    apply mul_left_cancel₀ hscale_ne
    field_simp [hz1_ne, hz2_ne, hden]
    ring
  rw [hident, hsq1, hsq2]
  ring

/-- Leading `β = 1/2` critical scaling of `ε_c` as `ΔΓ → 0⁻` (`eq:orderedorder1`):
`ε_c(ΔΓ) ≃ 6 (-ΔΓ)^{1/2} sqrt(5 / ((z - 1)(z^2 - 4)))
= (γ_c - γ)^{1/2} sqrt(10 (z + 2) / ((z - 1)(z - 2)))`. -/
theorem orderedFixedPointApprox_leading {z : ℕ} (hz : 3 ≤ z) :
    (fun u : ℝ ↦ orderedFixedPointApprox z (-u ^ 2) -
      (6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4)))) * u)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u ^ 2) := by
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz_sub1 : 0 < (z : ℝ) - 1 := by linarith
  have hz_sub2 : 0 < (z : ℝ) - 2 := by linarith
  have hz_add2 : 0 < (z : ℝ) + 2 := by linarith
  have hz2_sub4 : 0 < (z : ℝ) ^ 2 - 4 := by nlinarith
  set A : ℝ := 5 / ((z : ℝ) - 1)
  set B : ℝ := (z : ℝ) ^ 2 - 4
  set K : ℝ := (15 / 4) * (5 * (z : ℝ) - 13)
  have hA_pos : 0 < A := div_pos (by norm_num) hz_sub1
  have hB_pos : 0 < B := hz2_sub4
  set g : ℝ → ℝ := fun u ↦ K * (-u ^ 2) + B
  set d : ℝ → ℝ := fun u ↦ 30 * (-u ^ 2) + (z : ℝ) + 2
  have hg_ev : ∀ᶠ u in nhds 0, B / 2 ≤ g u :=
    (by dsimp [g]; fun_prop : Continuous g).continuousAt.eventually
      (by simp only [g, neg_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add];
          exact le_mem_nhds (half_lt_self hB_pos))
  have hd_ev : ∀ᶠ u in nhds 0, ((z : ℝ) + 2) / 2 ≤ d u :=
    (by dsimp [d]; fun_prop : Continuous d).continuousAt.eventually
      (by simp only [d, neg_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add];
          exact le_mem_nhds (half_lt_self hz_add2))
  have hval0 :
      6 * Real.sqrt A * Real.sqrt B / (((z : ℝ) - 2) * ((z : ℝ) + 2)) =
        6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4))) := by
    dsimp [A, B]
    have hfac : (z : ℝ) ^ 2 - 4 = ((z : ℝ) - 2) * ((z : ℝ) + 2) := by ring
    have hsq_denom : ((z : ℝ) - 2) * ((z : ℝ) + 2) =
        Real.sqrt ((((z : ℝ) - 2) * ((z : ℝ) + 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [mul_assoc 6, ← Real.sqrt_mul (by positivity), div_eq_iff (by positivity)]
    conv_rhs => rw [hsq_denom, mul_assoc 6, ← Real.sqrt_mul (by positivity)]
    congr 2; rw [hfac]
    field_simp [ne_of_gt hz_sub1, ne_of_gt hz_sub2, ne_of_gt hz_add2]
  obtain ⟨U₁, hU₁, hU₁o, h0U₁⟩ := eventually_nhds_iff.mp hg_ev
  obtain ⟨U₂, hU₂, hU₂o, h0U₂⟩ := eventually_nhds_iff.mp hd_ev
  set M₀ : ℝ :=
    45 + 6 * Real.sqrt A * |K| / Real.sqrt B + 6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2)
  set C : ℝ := M₀ / (((z : ℝ) - 2) * (((z : ℝ) + 2) / 2))
  have hnhds :
      (fun u : ℝ ↦
        45 * (-u ^ 2) / (((z : ℝ) - 2) * d u) +
          u * (6 * Real.sqrt A * Real.sqrt (g u) / (((z : ℝ) - 2) * d u) -
            6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4)))))
      =O[nhds 0] (fun u : ℝ ↦ u ^ 2) := by
    refine IsBigO.of_bound C (eventually_nhds_iff.mpr
      ⟨(U₁ ∩ U₂) ∩ Metric.ball 0 1, fun u hu ↦ ?_,
        (hU₁o.inter hU₂o).inter Metric.isOpen_ball,
        ⟨⟨h0U₁, h0U₂⟩, Metric.mem_ball_self zero_lt_one⟩⟩)
    have hg_pos : 0 < g u := lt_of_lt_of_le (half_pos hB_pos) (hU₁ u hu.1.1)
    have hd_ge : ((z : ℝ) + 2) / 2 ≤ d u := hU₂ u hu.1.2
    have hd_pos : 0 < d u := lt_of_lt_of_le (half_pos hz_add2) hd_ge
    have hu_lt1 : |u| ≤ 1 := by
      have hb := Metric.mem_ball.mp hu.2; rw [Real.dist_eq, sub_zero] at hb; exact le_of_lt hb
    have hden_ge : ((z : ℝ) - 2) * (((z : ℝ) + 2) / 2) ≤ ((z : ℝ) - 2) * d u :=
      mul_le_mul_of_nonneg_left hd_ge (le_of_lt hz_sub2)
    have hden_pos : 0 < ((z : ℝ) - 2) * (((z : ℝ) + 2) / 2) := by positivity
    have hsqrt_diff : |Real.sqrt (g u) - Real.sqrt B| ≤ |K| / Real.sqrt B * |u ^ 2| := by
      have hsum_pos : 0 < Real.sqrt (g u) + Real.sqrt B := by positivity
      have hmul : (Real.sqrt (g u) - Real.sqrt B) * (Real.sqrt (g u) + Real.sqrt B) =
          K * (-u ^ 2) := by
        have h1 := Real.sq_sqrt (le_of_lt hg_pos); have h2 := Real.sq_sqrt (le_of_lt hB_pos)
        dsimp [g] at h1 ⊢; linear_combination h1 - h2
      rw [eq_div_of_mul_eq (ne_of_gt hsum_pos) hmul, abs_div, abs_of_pos hsum_pos,
        show |K * -u ^ 2| = |K| * |u ^ 2| by rw [abs_mul, abs_neg]]
      have hsum_ge : Real.sqrt B ≤ Real.sqrt (g u) + Real.sqrt B := by
        linarith [Real.sqrt_nonneg (g u)]
      calc |K| * |u ^ 2| / (Real.sqrt (g u) + Real.sqrt B)
          ≤ |K| * |u ^ 2| / Real.sqrt B :=
            div_le_div₀ (by positivity) le_rfl (Real.sqrt_pos.mpr hB_pos) hsum_ge
        _ = |K| / Real.sqrt B * |u ^ 2| := by ring
    have hquot_split :
        6 * Real.sqrt A * Real.sqrt (g u) / (((z : ℝ) - 2) * d u) -
          6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4))) =
        (6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B) +
          6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2)) /
          (((z : ℝ) - 2) * d u) := by
      have hd_sub : ((z : ℝ) + 2) - d u = 30 * u ^ 2 := by dsimp [d]; ring
      have hden_lhs : (((z : ℝ) - 2) * d u) * (((z : ℝ) - 2) * ((z : ℝ) + 2)) ≠ 0 := by positivity
      rw [← hval0, div_sub_div _ _ (by positivity) (by positivity), div_eq_iff hden_lhs, ← hd_sub]
      field_simp [ne_of_gt hz_sub2, ne_of_gt hd_pos, ne_of_gt hz_add2]; ring
    have htotal_eq :
        45 * (-u ^ 2) / (((z : ℝ) - 2) * d u) +
          u * (6 * Real.sqrt A * Real.sqrt (g u) / (((z : ℝ) - 2) * d u) -
            6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4)))) =
        (45 * (-u ^ 2) +
          u * (6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B) +
            6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2))) /
          (((z : ℝ) - 2) * d u) := by rw [hquot_split]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, htotal_eq, abs_div,
      abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
    have ha1 : |45 * (-u ^ 2)| = 45 * |u ^ 2| := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
    have ha2 : |6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B)| ≤
        6 * Real.sqrt A * (|K| / Real.sqrt B * |u ^ 2|) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hsqrt_diff (by positivity)
    have ha3 : |6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2)| =
        6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2) * |u ^ 2| := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hz_add2, abs_of_pos (by norm_num),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
        abs_mul, abs_of_pos (by norm_num)]; ring
    have hinner :
        |6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B) +
          6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2)| ≤
        (6 * Real.sqrt A * |K| / Real.sqrt B +
          6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2)) * |u ^ 2| := by
      have htri := abs_add_le (6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B))
        (6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2))
      have hdistr : 6 * Real.sqrt A * (|K| / Real.sqrt B * |u ^ 2|) +
          6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2) * |u ^ 2| =
        (6 * Real.sqrt A * |K| / Real.sqrt B +
          6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2)) * |u ^ 2| := by ring
      linarith
    have hnonneg_c : 0 ≤ 6 * Real.sqrt A * |K| / Real.sqrt B +
        6 * Real.sqrt A * Real.sqrt B * 30 / ((z : ℝ) + 2) := by dsimp [A, B]; positivity
    have hnum_bound :
        |45 * (-u ^ 2) +
          u * (6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B) +
            6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2))| ≤
        M₀ * |u ^ 2| := by
      have htri := abs_add_le (45 * (-u ^ 2))
        (u * (6 * Real.sqrt A * (Real.sqrt (g u) - Real.sqrt B) +
          6 * Real.sqrt A * Real.sqrt B * (30 * u ^ 2) / ((z : ℝ) + 2)))
      rw [ha1, abs_mul] at htri
      have hmul := mul_le_mul hu_lt1 hinner (abs_nonneg _) zero_le_one
      dsimp [M₀]; linarith
    calc _ ≤ (M₀ * |u ^ 2|) / (((z : ℝ) - 2) * (((z : ℝ) + 2) / 2)) :=
          div_le_div₀ (by positivity) hnum_bound hden_pos hden_ge
      _ = C * |u ^ 2| := by dsimp [C]; ring
  refine (hnhds.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hsqrt_u : Real.sqrt (-5 * -u ^ 2 / ((z : ℝ) - 1)) = Real.sqrt A * u := by
    rw [show -5 * -u ^ 2 / ((z : ℝ) - 1) = A * u ^ 2 by dsimp [A]; ring,
      Real.sqrt_mul (le_of_lt hA_pos), Real.sqrt_sq (le_of_lt hu)]
  rw [orderedFixedPointApprox_def]; dsimp only [g, d]; rw [hsqrt_u]; ring

/-- Algebraic conversion between `ΔΓ = -((z + 2)^2 / 18) (γ_c - γ)` and the `γ`-parametrized
critical amplitude `sqrt(10 (z + 2) / ((z - 1)(z - 2)))` (`eq:orderedorder1`). -/
theorem orderedFixedPointApprox_gamma_amplitude {z : ℕ} (hz : 3 ≤ z) :
    6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4))) *
        Real.sqrt (((z : ℝ) + 2) ^ 2 / 18) =
      Real.sqrt (10 * ((z : ℝ) + 2) / (((z : ℝ) - 1) * ((z : ℝ) - 2))) := by
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz_sub1 : 0 < (z : ℝ) - 1 := by linarith
  have hz_sub2 : 0 < (z : ℝ) - 2 := by linarith
  have hz_add2 : 0 < (z : ℝ) + 2 := by linarith
  have h6 : (6 : ℝ) = Real.sqrt 36 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnonneg1 : 0 ≤ 5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4)) := by
    have : 0 < (z : ℝ) ^ 2 - 4 := by nlinarith
    positivity
  rw [h6, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  congr 1
  have hfac : (z : ℝ) ^ 2 - 4 = ((z : ℝ) - 2) * ((z : ℝ) + 2) := by ring
  rw [hfac]
  field_simp [ne_of_gt hz_sub1, ne_of_gt hz_sub2, ne_of_gt hz_add2]
  ring

/-- Leading `β = 1/2` critical scaling of `ε_c` directly in terms of `γ = γ_c - u^2`
(`eq:orderedorder1`):
`ε_c(Γ(γ_c - u^2) - Γ_c) = sqrt(10 (z + 2) / ((z - 1)(z - 2))) u + o(u)` as `u → 0⁺`. -/
theorem orderedFixedPointApprox_gamma_leading {z : ℕ} (hz : 3 ≤ z) :
    (fun u : ℝ ↦
      orderedFixedPointApprox z (gammaParam (critGamma z - u ^ 2) - ((z : ℝ) - 1) / 3) -
        Real.sqrt (10 * ((z : ℝ) + 2) / (((z : ℝ) - 1) * ((z : ℝ) - 2))) * u)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u) := by
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz_add2 : 0 < (z : ℝ) + 2 := by linarith
  set C₁ : ℝ := 6 * Real.sqrt (5 / (((z : ℝ) - 1) * ((z : ℝ) ^ 2 - 4)))
  set C₂ : ℝ := Real.sqrt (((z : ℝ) + 2) ^ 2 / 18)
  set q : ℝ → ℝ := fun u ↦ 3 * (6 + ((z : ℝ) + 2) * u ^ 2)
  have hq_pos : ∀ u : ℝ, 0 < q u := fun u ↦ by dsimp [q]; positivity
  set v : ℝ → ℝ := fun u ↦ ((z : ℝ) + 2) * u / Real.sqrt (q u)
  have hv_sq : ∀ u : ℝ,
      gammaParam (critGamma z - u ^ 2) - ((z : ℝ) - 1) / 3 = -(v u) ^ 2 := by
    intro u
    have hq_ne : q u ≠ 0 := ne_of_gt (hq_pos u)
    have h6_pos : 0 < 6 + ((z : ℝ) + 2) * u ^ 2 := by positivity
    have h1m : 1 - (critGamma z - u ^ 2) = (6 + ((z : ℝ) + 2) * u ^ 2) / ((z : ℝ) + 2) := by
      rw [critGamma_def]; field_simp [ne_of_gt hz_add2]; ring
    have h1p : 1 + (critGamma z - u ^ 2) =
        (2 * ((z : ℝ) - 1) - ((z : ℝ) + 2) * u ^ 2) / ((z : ℝ) + 2) := by
      rw [critGamma_def]; field_simp [ne_of_gt hz_add2]; ring
    have hsq : Real.sqrt (q u) ^ 2 = q u := Real.sq_sqrt (le_of_lt (hq_pos u))
    dsimp [v]
    rw [div_pow, hsq, gammaParam_def, h1p, h1m]
    dsimp [q] at hq_ne ⊢
    field_simp [ne_of_gt hz_add2, ne_of_gt h6_pos, hq_ne]
    ring
  have hv_cont : Continuous v := by
    dsimp [v, q]
    fun_prop (disch := intro u; positivity)
  have hv0 : v 0 = 0 := by simp [v]
  have hv_tendsto : Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hlim : Tendsto v (nhds 0) (nhds 0) := by
        simpa only [hv0] using (hv_cont.continuousAt (x := 0)).tendsto
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp [v]
      exact div_pos (mul_pos hz_add2 hu) (Real.sqrt_pos.mpr (hq_pos u))
  have hv_bigO : v =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u) := by
    refine IsBigO.of_bound (((z : ℝ) + 2) / Real.sqrt 18) (Eventually.of_forall fun u ↦ ?_)
    have hq_ge : 18 ≤ q u := by dsimp [q]; nlinarith [sq_nonneg u]
    have hsq_ge : Real.sqrt 18 ≤ Real.sqrt (q u) := Real.sqrt_le_sqrt hq_ge
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [v]
    rw [abs_div, abs_mul, abs_of_pos hz_add2, abs_of_pos (Real.sqrt_pos.mpr (hq_pos u))]
    have hdiv : ((z : ℝ) + 2) * |u| / Real.sqrt (q u) ≤ ((z : ℝ) + 2) * |u| / Real.sqrt 18 :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsq_ge
    linarith [show ((z : ℝ) + 2) * |u| / Real.sqrt 18 =
      ((z : ℝ) + 2) / Real.sqrt 18 * |u| by ring]
  have h1_bigO := (orderedFixedPointApprox_leading hz).comp_tendsto hv_tendsto
  have hsq_littleO : (fun w : ℝ ↦ w ^ 2) =o[nhdsWithin 0 (Set.Ioi 0)] (fun w : ℝ ↦ w) := by
    have h0 : (fun w : ℝ ↦ w ^ 2) =o[nhds 0] (fun w : ℝ ↦ w) := by
      simpa using (isLittleO_pow_id (by decide : 1 < 2) :
        (fun w : ℝ ↦ w ^ 2) =o[nhds 0] (fun w : ℝ ↦ w))
    exact h0.mono nhdsWithin_le_nhds
  have h1_littleO :
      (fun u : ℝ ↦
        orderedFixedPointApprox z (gammaParam (critGamma z - u ^ 2) - ((z : ℝ) - 1) / 3) -
          C₁ * v u)
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u) := by
    have hcomp :=
      (h1_bigO.trans_isLittleO (hsq_littleO.comp_tendsto hv_tendsto)).trans_isBigO hv_bigO
    refine hcomp.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, hv_sq]
    dsimp [C₁]
  have hC₂_eq : ((z : ℝ) + 2) / Real.sqrt 18 = C₂ := by
    dsimp [C₂]
    have hnum : (z : ℝ) + 2 = Real.sqrt (((z : ℝ) + 2) ^ 2) :=
      (Real.sqrt_sq (le_of_lt hz_add2)).symm
    rw [hnum, ← Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hz_add2)]
  have hdiff_tendsto :
      Tendsto (fun u : ℝ ↦ ((z : ℝ) + 2) / Real.sqrt (q u) - C₂)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun u : ℝ ↦ ((z : ℝ) + 2) / Real.sqrt (q u) - C₂) := by
      dsimp [q]; fun_prop (disch := intro u; positivity)
    have h0 : ((z : ℝ) + 2) / Real.sqrt (q 0) - C₂ = 0 := by
      have hq0 : q 0 = 18 := by dsimp [q]; norm_num
      rw [hq0, hC₂_eq, sub_self]
    have hlim : Tendsto (fun u : ℝ ↦ ((z : ℝ) + 2) / Real.sqrt (q u) - C₂) (nhds 0) (nhds 0) := by
      simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  have hv_lin : (fun u : ℝ ↦ v u - C₂ * u) =o[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u) := by
    have h1 := (isLittleO_one_iff ℝ).mpr hdiff_tendsto
    have h2 := h1.mul_isBigO (isBigO_refl (fun u : ℝ ↦ u) (nhdsWithin 0 (Set.Ioi 0)))
    refine h2.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun _ ↦ one_mul _)
    dsimp [v]
    ring
  have h2_littleO :
      (fun u : ℝ ↦ C₁ * (v u - C₂ * u)) =o[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ ↦ u) :=
    hv_lin.const_mul_left C₁
  refine (h1_littleO.add h2_littleO).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  have hamp := orderedFixedPointApprox_gamma_amplitude hz
  dsimp [C₁, C₂] at hamp ⊢
  rw [← hamp]
  ring

/-- Leading cubic asymptotic `f_{γ_c,z}(1 - ε) - (1 - ε) = ((z^2 - 4) / 60) ε^3 + O(ε^4)` at
the continuous-parameter critical point `γ_c = (z - 4) / (z + 2)` (Section 4.3). -/
theorem marginal_contRecurMap_asymptotics {z : ℕ} (hz : 2 ≤ z) :
    (fun ε ↦ contRecurMap (critGamma z) z (1 - ε) - (1 - ε) -
        ((z : ℝ) ^ 2 - 4) / 60 * ε ^ 3) =O[nhds 0] (fun ε ↦ ε ^ 4) := by
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz_sub1 : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  have hz_add1 : (0 : ℝ) < (z : ℝ) + 1 := by linarith
  have hz_add2 : (0 : ℝ) < (z : ℝ) + 2 := by linarith
  set γc : ℝ := critGamma z
  have h1m : 1 - γc = 6 / ((z : ℝ) + 2) := by
    dsimp [γc]
    rw [critGamma_def]
    field_simp [ne_of_gt hz_add2]
    ring
  have h1p : 1 + γc = 2 * ((z : ℝ) - 1) / ((z : ℝ) + 2) := by
    dsimp [γc]
    rw [critGamma_def]
    field_simp [ne_of_gt hz_add2]
    ring
  have hγc_ne1 : γc ≠ 1 := by
    intro h
    have h0 : 1 - γc = 0 := sub_eq_zero.mpr h.symm
    rw [h1m] at h0
    have hpos : 0 < 6 / ((z : ℝ) + 2) := div_pos (by norm_num) hz_add2
    linarith
  set D₀ : ℝ := contRecurDen γc z 1
  have hD₀_eq : D₀ = (z : ℝ) * ((z : ℝ) ^ 2 - 1) / ((z : ℝ) + 2) := by
    dsimp [D₀]
    rw [contRecurDen_one, h1p]
    field_simp [ne_of_gt hz_add2]
    ring
  have hD₀_pos : 0 < D₀ := by
    rw [hD₀_eq]
    have hz2_sub1 : 0 < (z : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hnum := contRecurMap_numerator_expansion hγc_ne1 z
  dsimp only at hnum
  have hnum' : (fun ε ↦ contRecurDiffNum γc z ε -
      D₀ * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3) =O[nhds 0] (fun ε ↦ ε ^ 4) := by
    have hscaled := hnum.const_mul_left ((1 - γc) / 2)
    refine hscaled.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    have hΔΓ : gammaParam γc - ((z : ℝ) - 1) / 3 = 0 := by
      dsimp [γc]
      rw [gammaParam_critGamma, sub_self]
    rw [hΔΓ]
    have h1m_ne : 1 - γc ≠ 0 := sub_ne_zero.mpr hγc_ne1.symm
    rw [hD₀_eq]
    calc
      ((1 - γc) / 2) *
          ((2 / (1 - γc)) * contRecurDiffNum γc z ε -
            ((z : ℝ) * ((z : ℝ) + 1) * 0 * ε -
              (z : ℝ) * ((z : ℝ) ^ 2 - 1) * (0 / 2) * ε ^ 2 +
              (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
                (0 / 6 + ((z : ℝ) + 2) / 180) * ε ^ 3))
        = contRecurDiffNum γc z ε -
            ((1 - γc) / 2) * ((z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) *
              (((z : ℝ) + 2) / 180) * ε ^ 3) := by
          field_simp [h1m_ne]
          ring
      _ = contRecurDiffNum γc z ε -
            ((z : ℝ) * ((z : ℝ) ^ 2 - 1) / ((z : ℝ) + 2)) *
              (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 := by
          rw [h1m]
          field_simp [ne_of_gt hz_add2]
          ring
  have hden_cont : Continuous (fun ε ↦ contRecurDen γc z (1 - ε)) := by
    simp_rw [contRecurDen_def]
    fun_prop
  have hden_at0 : contRecurDen γc z (1 - 0) = D₀ := by
    simp [D₀]
  have hden_lim : Tendsto (fun ε ↦ contRecurDen γc z (1 - ε)) (nhds 0) (nhds D₀) := by
    rw [← hden_at0]
    exact hden_cont.continuousAt
  have hden_ev : ∀ᶠ ε in nhds 0, D₀ / 2 ≤ contRecurDen γc z (1 - ε) :=
    hden_lim.eventually (le_mem_nhds (half_lt_self hD₀_pos))
  have hden_diff : (fun ε ↦ contRecurDen γc z (1 - ε) - D₀) =O[nhds 0] (fun ε ↦ ε) := by
    have hterm : ∀ i : ℕ,
        HasDerivAt (fun ε : ℝ ↦
            (((i : ℝ) + 1) * γc + ((z : ℝ) - (i : ℝ))) * (1 - ε) ^ i)
          ((((i : ℝ) + 1) * γc + ((z : ℝ) - (i : ℝ))) *
            ((i : ℝ) * (1 - (0 : ℝ)) ^ (i - 1) * (-1))) 0 := by
      intro i
      have hpow := (hasDerivAt_pow i (1 - (0 : ℝ))).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_sub 1)
      simpa [mul_assoc] using hpow.const_mul
        (((i : ℝ) + 1) * γc + ((z : ℝ) - (i : ℝ)))
    have hsum := HasDerivAt.sum fun i (_ : i ∈ range z) ↦ hterm i
    have hd : HasDerivAt (fun ε ↦ contRecurDen γc z (1 - ε))
        (∑ i ∈ range z, (((i : ℝ) + 1) * γc + ((z : ℝ) - (i : ℝ))) *
          ((i : ℝ) * (1 - (0 : ℝ)) ^ (i - 1) * (-1))) 0 := by
      convert hsum using 1
      ext ε
      simp [contRecurDen_def]
    simpa [D₀] using hd.isBigO_sub
  have hcubic :
      (fun ε : ℝ ↦ (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - contRecurDen γc z (1 - ε)))
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
    have h1 : (fun ε : ℝ ↦ (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3) =O[nhds 0] (fun ε ↦ ε ^ 3) :=
      (isBigO_refl _ _).const_mul_left _
    have h2 : (fun ε : ℝ ↦ D₀ - contRecurDen γc z (1 - ε)) =O[nhds 0] (fun ε ↦ ε) :=
      hden_diff.neg_left.congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    refine (h1.mul h2).congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ by ring)
  have hcomb := hnum'.add hcubic
  obtain ⟨C, hC⟩ := hcomb.bound
  rw [eventually_nhds_iff] at hC hden_ev
  obtain ⟨U₁, hU₁, hU₁o, h0U₁⟩ := hC
  obtain ⟨U₂, hU₂, hU₂o, h0U₂⟩ := hden_ev
  refine IsBigO.of_bound (C / (D₀ / 2)) (eventually_nhds_iff.mpr
    ⟨U₁ ∩ U₂, fun ε hε ↦ ?_, hU₁o.inter hU₂o, ⟨h0U₁, h0U₂⟩⟩)
  have hden_ge : D₀ / 2 ≤ contRecurDen γc z (1 - ε) := hU₂ ε hε.2
  have hden_pos : 0 < contRecurDen γc z (1 - ε) := lt_of_lt_of_le (half_pos hD₀_pos) hden_ge
  have hden_ne : contRecurDen γc z (1 - ε) ≠ 0 := ne_of_gt hden_pos
  have hid :
      contRecurMap γc z (1 - ε) - (1 - ε) - ((z : ℝ) ^ 2 - 4) / 60 * ε ^ 3 =
        (contRecurDiffNum γc z ε - D₀ * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 +
          (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - contRecurDen γc z (1 - ε))) /
          contRecurDen γc z (1 - ε) := by
    rw [contRecurMap_def, contRecurDiffNum_def]
    field_simp [hden_ne]
    ring
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |contRecurDiffNum γc z ε - D₀ * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 +
        (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - contRecurDen γc z (1 - ε))| /
        contRecurDen γc z (1 - ε)
      ≤ (C * ‖ε ^ 4‖) / (D₀ / 2) := by
        refine div_le_div₀ (le_trans (abs_nonneg _) (hU₁ ε hε.1))
          (hU₁ ε hε.1) (half_pos hD₀_pos) hden_ge
    _ = C / (D₀ / 2) * ‖ε ^ 4‖ := by ring

/-- Critical power-law iteration step for `1 - f_{γ_c,z}(1 - x_M)` at `γ_c = (z - 4) / (z + 2)`
with `x_M = sqrt(30 / ((z^2 - 4) M))` (Section 4.3, `eq:mz-power-law`). -/
theorem marginal_contRecurMap_iteration_step {z : ℕ} (hz : 3 ≤ z) :
    let x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
    (fun M : ℕ ↦ (1 - contRecurMap (critGamma z) z (1 - x M)) - x (M + 1))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-(3 : ℝ) / 2)) := by
  dsimp only
  have hz2 : 2 ≤ z := by omega
  set C : ℝ := ((z : ℝ) ^ 2 - 4) / 60
  have hC : 0 < C := by
    have hz3r : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
    dsimp [C]
    nlinarith
  have hg : (fun ε ↦ (1 - contRecurMap (critGamma z) z (1 - ε)) - (ε - C * ε ^ 3))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (3 + 1)) := by
    have h0 := (marginal_contRecurMap_asymptotics hz2).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine h0.neg_left.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp [C]
    ring
  have hstep := marginal_iteration_step hC (by omega : 2 ≤ 3) hg
  have hansatz_eq : ∀ {M : ℕ}, 1 ≤ M →
      marginalAnsatz 3 C M = Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [marginalAnsatz_def]
    have hbase : 0 ≤ 2 * C * (M : ℝ) := by positivity
    have hrpow : (2 * C * (M : ℝ)) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (2 * C * (M : ℝ)) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hbase,
        ← Real.sqrt_eq_rpow, one_div]
    have hcast : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast, hrpow]
    exact (marginal_asymptotic_coeffs hz hM).1
  refine hstep.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [hansatz_eq hM, hansatz_eq (Nat.le_succ_of_le hM)]
  · refine Eventually.of_forall fun M ↦ ?_
    dsimp only
    congr 1
    norm_num

/-- Critical power-law magnetization asymptotics along `x_M = sqrt(30 / ((z^2 - 4) M))` at
`γ = γ_c`: `m_z(1 - x_M) = (z / 2) sqrt((z + 2) / (z - 2) * 5 / (6 M)) + O(M⁻¹)`
(Section 4.3, `eq:mz-power-law`). -/
theorem marginal_cont_magnetization_asymptotics {z : ℕ} (hz : 3 ≤ z) :
    let x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
    (fun M : ℕ ↦
      magnetization z (1 - x M) -
        ((z : ℝ) / 2) * Real.sqrt (((z : ℝ) + 2) / ((z : ℝ) - 2) * (5 / (6 * (M : ℝ)))))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) := by
  dsimp only
  have hz2_sub4 : 0 < (z : ℝ) ^ 2 - 4 := by
    have hz3r : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
    nlinarith
  set x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
  have hx_tendsto : Tendsto x atTop (nhds 0) := by
    have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinner : Tendsto (fun M : ℕ ↦ 30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) atTop (nhds 0) := by
      have hmul :
          Tendsto (fun M : ℕ ↦ (30 / ((z : ℝ) ^ 2 - 4)) * (M : ℝ)⁻¹) atTop (nhds 0) := by
        simpa using hinv.const_mul (30 / ((z : ℝ) ^ 2 - 4))
      refine hmul.congr fun M ↦ ?_
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    have hcomp_sqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))))
        atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa only [Real.sqrt_zero] using hcomp_sqrt
  have hcomp := (magnetization_linearization z).comp_tendsto hx_tendsto
  have hx_sq : (fun M : ℕ ↦ (x M) ^ 2) =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) := by
    have hmul : (fun M : ℕ ↦ (30 / ((z : ℝ) ^ 2 - 4)) * (M : ℝ)⁻¹)
        =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) :=
      (isBigO_refl _ _).const_mul_left _
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [x]
    rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  refine (hcomp.trans hx_sq).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with M hM
  dsimp [Function.comp_def, x]
  rw [(marginal_asymptotic_coeffs hz hM).2]

end Papers.arxiv_2103_11819
