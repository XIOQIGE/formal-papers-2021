module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cubic Hermite `C¹` Cutoffs and Polytropic Energy Regularizations

Constructs the explicit cubic Hermite `C¹` spline cutoff `hermiteCutoff` (`1` on `(-∞, 0]`,
`1 - 3 t² + 2 t³` on `[0, 1]`, `0` on `[1, ∞)`) and the smooth `C¹` monotone-bounded approximations
`smoothPolytropicEnergyCutoff` converging pointwise everywhere to `(E₀ - E)_+^k` for all `k ≥ 0`
(including the discontinuous step cutoff `k = 0`).

## Main declarations

- `hermiteCutoff`, `hermiteCutoff_of_nonpos`, `hermiteCutoff_of_one_le`, `hermiteCutoff_nonneg`,
  `hermiteCutoff_le_one`, `hasDerivAt_hermiteCutoff`, `contDiff_hermiteCutoff`.
- `smoothPolytropicEnergyCutoff`, `contDiff_smoothPolytropicEnergyCutoff`,
  `smoothPolytropicEnergyCutoff_bounds`, `tendsto_smoothPolytropicEnergyCutoff`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2–3):
polytropic ansatz (8) and `(k = 0, l = 1 / 2)` step-energy cutoff used in Theorem 3.5.

## Formalization notes

Used to pass from smooth `C¹` Vlasov ansatz solutions to the weak distributional Vlasov equation for
`(E₀ - E)_+^k (L - L₀)_+^l` (`k ≥ 0`) via dominated convergence and to build `C¹` radial partitions
of unity across vacuum gaps in multi-shell spacetimes.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_08170

section HermiteSplineCutoff

/-- Smooth `C¹` Hermite spline cutoff `θ : ℝ → ℝ` equal to `1` on `(-∞, 0]`, `1 - 3 t² + 2 t³`
on `[0, 1]`, and `0` on `[1, ∞)`, taking values in `[0, 1]`. -/
noncomputable def hermiteCutoff (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if t < 1 then 1 - 3 * t ^ 2 + 2 * t ^ 3 else 0

theorem hermiteCutoff_of_nonpos {t : ℝ} (ht : t ≤ 0) : hermiteCutoff t = 1 := by
  rw [hermiteCutoff, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

theorem hermiteCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteCutoff t = 0 := by
  have hnot_le : ¬ t ≤ 0 := by linarith
  have hnot_lt : ¬ t < 1 := not_lt.mpr ht
  rw [hermiteCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]

theorem hermiteCutoff_nonneg (t : ℝ) : 0 ≤ hermiteCutoff t := by
  rw [hermiteCutoff]
  split_ifs with h1
  · exact zero_le_one
  · have hpos : 0 < t := not_le.mp h1
    have hfact : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    rw [hfact]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · exact le_rfl

theorem hermiteCutoff_le_one (t : ℝ) : hermiteCutoff t ≤ 1 := by
  rw [hermiteCutoff]
  split_ifs with h1 h2
  · exact le_rfl
  · have h3 : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith
  · exact zero_le_one

private theorem hasDerivAt_hermitePoly (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3) (6 * t * (t - 1)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t)) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul 3
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (2 * (3 * t ^ 2)) t := by
    simpa [show 3 - 1 = 2 by rfl] using (hasDerivAt_pow 3 t).const_mul 2
  exact (((hasDerivAt_const t (1 : ℝ)).sub h2).add h3).congr_deriv (by ring)

/-- Explicit continuous derivative of `hermiteCutoff` on all of `ℝ`. -/
theorem hasDerivAt_hermiteCutoff (t : ℝ) :
    HasDerivAt hermiteCutoff (6 * min (max t 0) 1 * (min (max t 0) 1 - 1)) t := by
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · have hev : hermiteCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt0] with s hs using hermiteCutoff_of_nonpos hs.le
    rw [max_eq_right hlt0.le, min_eq_left zero_le_one, mul_zero, zero_mul]
    exact (hasDerivAt_const t 1).congr_of_eventuallyEq hev
  · rw [max_self, min_eq_left zero_le_one, mul_zero, zero_mul, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (0 : ℝ))]
    have hL : HasDerivWithinAt hermiteCutoff 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) 1).congr (fun _ hs ↦ hermiteCutoff_of_nonpos hs)
        (hermiteCutoff_of_nonpos le_rfl)
    have hp := (hasDerivAt_hermitePoly 0).hasDerivWithinAt (s := Ici 0)
    rw [mul_zero, zero_mul] at hp
    have hR : HasDerivWithinAt hermiteCutoff 0 (Ici 0) 0 := by
      refine hp.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs1 hs0
        rcases eq_or_lt_of_le hs0 with rfl | hpos
        · norm_num [hermiteCutoff_of_nonpos le_rfl]
        · rw [hermiteCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
            ite_eq_left_iff.mpr fun h ↦ absurd hs1.out h]
      · norm_num [hermiteCutoff_of_nonpos le_rfl]
    exact hL.union hR
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · rw [max_eq_left hgt0.le, min_eq_left hlt1.le]
      have hev : hermiteCutoff =ᶠ[𝓝 t] fun s ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with s hs
        rw [hermiteCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1),
          ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      exact (hasDerivAt_hermitePoly t).congr_of_eventuallyEq hev
    · rw [max_eq_left zero_le_one, min_self, sub_self, mul_zero, ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (1 : ℝ))]
      have hp := (hasDerivAt_hermitePoly 1).hasDerivWithinAt (s := Iic 1)
      rw [sub_self, mul_zero] at hp
      have hL : HasDerivWithinAt hermiteCutoff 0 (Iic 1) 1 := by
        refine hp.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
            with s hs0 hs1
          rcases eq_or_lt_of_le hs1 with rfl | hlt
          · norm_num [hermiteCutoff_of_one_le le_rfl]
          · rw [hermiteCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0.out),
              ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        · norm_num [hermiteCutoff_of_one_le le_rfl]
      have hR : HasDerivWithinAt hermiteCutoff 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) 0).congr (fun _ hs ↦ hermiteCutoff_of_one_le hs)
          (hermiteCutoff_of_one_le le_rfl)
      exact hL.union hR
    · have hev : hermiteCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hgt1] with s hs using hermiteCutoff_of_one_le hs.le
      rw [max_eq_left hgt0.le, min_eq_right hgt1.le, sub_self, mul_zero]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev

/-- Global `C¹` smoothness of `hermiteCutoff`. -/
theorem contDiff_hermiteCutoff : ContDiff ℝ 1 hermiteCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteCutoff t).differentiableAt, ?_⟩
  have hderiv_eq : deriv hermiteCutoff =
      fun t ↦ 6 * min (max t 0) 1 * (min (max t 0) 1 - 1) := by
    ext t
    exact (hasDerivAt_hermiteCutoff t).deriv
  rw [hderiv_eq]
  fun_prop

/-- Smooth `C¹` approximation to `(E₀ - E)_+^k` (`E ↦ if E ≤ E₀ then (E₀ - E) ^ k else 0`). -/
noncomputable def smoothPolytropicEnergyCutoff (E₀ k : ℝ) (n : ℕ) (E : ℝ) : ℝ :=
  hermiteCutoff (2 * ((n : ℝ) + 1) * (E - E₀)) *
    (max (E₀ + 1 / ((n : ℝ) + 1) - E) 0) ^ k

theorem contDiff_smoothPolytropicEnergyCutoff (E₀ k : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (smoothPolytropicEnergyCutoff E₀ k n) := by
  rw [contDiff_iff_contDiffAt]
  intro E
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  by_cases hlt : E < E₀ + 3 * δ / 4
  · have hcut : ContDiffAt ℝ 1
        (fun x : ℝ ↦ hermiteCutoff (2 * ((n : ℝ) + 1) * (x - E₀))) E :=
      (contDiff_hermiteCutoff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
    have hpos_sub : E₀ + δ - E ≠ 0 := by linarith
    have hrpow : ContDiffAt ℝ 1 (fun x : ℝ ↦ (E₀ + δ - x) ^ k) E :=
      (Real.contDiffAt_rpow_const (Or.inl hpos_sub)).comp E
        (contDiffAt_const.sub contDiffAt_id)
    refine (hcut.mul hrpow).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    have hnn : 0 ≤ E₀ + δ - x := by linarith
    simp only [smoothPolytropicEnergyCutoff, δ, max_eq_left hnn]
  · have hgt : E₀ + δ / 2 < E := by linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    have h1 : 1 ≤ 2 * ((n : ℝ) + 1) * (x - E₀) := by
      have hsub : δ / 2 < x - E₀ := by linarith
      have hmul : 2 * ((n : ℝ) + 1) * (δ / 2) = 1 := by
        dsimp only [δ]
        field_simp [hn_pos.ne']
      nlinarith
    simp [smoothPolytropicEnergyCutoff, hermiteCutoff_of_one_le h1]

theorem smoothPolytropicEnergyCutoff_bounds (E₀ : ℝ) {k : ℝ} (hk : 0 ≤ k) (n : ℕ)
    {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ smoothPolytropicEnergyCutoff E₀ k n E ∧
      smoothPolytropicEnergyCutoff E₀ k n E ≤ (max E₀ 0 + 1) ^ k := by
  have hnn : 0 ≤ smoothPolytropicEnergyCutoff E₀ k n E :=
    mul_nonneg (hermiteCutoff_nonneg _) (Real.rpow_nonneg (le_max_right _ _) k)
  refine ⟨hnn, ?_⟩
  by_cases hbig : E₀ + 1 ≤ E
  · have h1 : 1 ≤ 2 * ((n : ℝ) + 1) * (E - E₀) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [smoothPolytropicEnergyCutoff, hermiteCutoff_of_one_le h1, zero_mul]
    exact Real.rpow_nonneg (by positivity) k
  · have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hmax_le : max (E₀ + 1 / ((n : ℝ) + 1) - E) 0 ≤ max E₀ 0 + 1 :=
      max_le (by linarith [le_max_left E₀ 0]) (by positivity)
    have hrpow_le : (max (E₀ + 1 / ((n : ℝ) + 1) - E) 0) ^ k ≤ (max E₀ 0 + 1) ^ k :=
      Real.rpow_le_rpow (le_max_right _ _) hmax_le hk
    calc smoothPolytropicEnergyCutoff E₀ k n E
        ≤ 1 * (max E₀ 0 + 1) ^ k :=
          mul_le_mul (hermiteCutoff_le_one _) hrpow_le
            (Real.rpow_nonneg (le_max_right _ _) k) zero_le_one
      _ = (max E₀ 0 + 1) ^ k := one_mul _

theorem tendsto_smoothPolytropicEnergyCutoff (E₀ : ℝ) {k : ℝ} (hk : 0 ≤ k) (E : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothPolytropicEnergyCutoff E₀ k n E) atTop
      (𝓝 (if E ≤ E₀ then (E₀ - E) ^ k else 0)) := by
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  split_ifs with hE
  · have hcut : ∀ n : ℕ, hermiteCutoff (2 * ((n : ℝ) + 1) * (E - E₀)) = 1 := fun n ↦ by
      refine hermiteCutoff_of_nonpos ?_
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hE)
    have hmax_eq : ∀ n : ℕ,
        max (E₀ + 1 / ((n : ℝ) + 1) - E) 0 = (E₀ - E) + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : 0 ≤ E₀ + 1 / ((n : ℝ) + 1) - E := by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [max_eq_left hpos]
      ring
    have hfun : (fun n : ℕ ↦ smoothPolytropicEnergyCutoff E₀ k n E) =
        fun n : ℕ ↦ ((E₀ - E) + 1 / ((n : ℝ) + 1)) ^ k := by
      ext n
      rw [smoothPolytropicEnergyCutoff, hcut n, one_mul, hmax_eq n]
    rw [hfun]
    have hbase : Tendsto (fun n : ℕ ↦ (E₀ - E) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (E₀ - E)) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact (Real.continuousAt_rpow_const (E₀ - E) k (Or.inr hk)).tendsto.comp hbase
  · have hgt : 0 < E - E₀ := sub_pos.mpr (not_le.mp hE)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * (E - E₀)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 ≤ 2 * ((n : ℝ) + 1) * (E - E₀) := by
      have hN' : 1 < 2 * (E - E₀) * (N : ℝ) := (div_lt_iff₀' (by positivity)).mp hN
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    simp [smoothPolytropicEnergyCutoff, hermiteCutoff_of_one_le h1]

end HermiteSplineCutoff

end Papers.arxiv_2102_08170
