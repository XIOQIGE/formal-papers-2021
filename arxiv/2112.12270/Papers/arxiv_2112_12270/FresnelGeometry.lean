module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka,
   "High-resolution, quantitative signal subspace imaging for synthetic aperture radar",
   arXiv:2112.12270, https://arxiv.org/abs/2112.12270. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2112_12270.Resolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Flight Path Fresnel Expansion and Resolution Asymptotic Helpers (`arXiv:2112.12270`, §5)

Formalization of the linear flight path Fresnel quadratic travel-time expansion, non-asymptotic and
asymptotic squared distance ratio estimates, and filter-convergence helpers supporting the
cross-range and range resolution asymptotics in Kim and Tsogka (`arXiv:2112.12270`, §5).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Fresnel expansion and squared distance ratio: `fresnelTravelTimeApprox`,
  `fresnelTravelTimeApprox_def`, `linearFlightPos_fresnel_bound`,
  `linearFlightPos_sq_dist_ratio_bound`, `linearFlightPos_sq_dist_ratio_isBigO`.
* Filter and unit-vector helpers for resolution asymptotics:
  `sliceErrorBound_tendsto_zero_of_dominators`, `eX_norm`, `eY_norm`,
  `squeeze_ratio_from_inv_bounds`, `inv_one_add_sq_tendsto_one`, `inv_one_sub_sq_tendsto_one`,
  `sqrt_tendsto_one`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:resolution}` (`\label{eq:Fresnel}`, line 646):
  `fresnelTravelTimeApprox`, `linearFlightPos_fresnel_bound`,
  `linearFlightPos_sq_dist_ratio_bound`, `linearFlightPos_sq_dist_ratio_isBigO`.

## Formalization Notes

* On line 646 of `KimTsogka2021-arxiv.tex`, the ratio `|x_n - y₀| / |x_n - y|` is written without
  squares on the left-hand side of the squared coordinate fraction matching `\label{eq:F-epsilon}`;
  `linearFlightPos_sq_dist_ratio_bound` and `linearFlightPos_sq_dist_ratio_isBigO` establish the
  `1 + O(L⁻¹)` bound for the squared ratio.
-/

public section

open Finset Filter
open scoped Topology

noncomputable section

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Fresnel expansion and range-ratio bounds along a linear flight path -/

section FresnelAndRatios

/-- Corrected Fresnel quadratic approximation to the round-trip travel-time difference
`2 (‖x_n - y‖ - ‖x_n - y₀‖) / c` along `linearFlightPos a R H N` (with `L = √(R² + H²)`,
`sin θ = R / L`, and `cos θ = H / L`). -/
@[expose] def fresnelTravelTimeApprox (a R H x₀ y₀c x y_c c : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  let L := Real.sqrt (R ^ 2 + H ^ 2);
  let x_n := linearFlightPos a R H N n 0;
  -2 * (R / L) * ((y_c - y₀c) / c) +
    ((x - x₀) ^ 2 - 2 * (x - x₀) * (x_n - x₀)) / (c * L) +
    (H / L) ^ 2 * ((y_c - y₀c) ^ 2 + 2 * (y_c - y₀c) * y₀c) / (c * L)

/-- Definitional unfolding of `fresnelTravelTimeApprox`. -/
lemma fresnelTravelTimeApprox_def (a R H x₀ y₀c x y_c c : ℝ) (N : ℕ) (n : Fin N) :
    fresnelTravelTimeApprox a R H x₀ y₀c x y_c c N n =
      let L := Real.sqrt (R ^ 2 + H ^ 2);
      let x_n := linearFlightPos a R H N n 0;
      -2 * (R / L) * ((y_c - y₀c) / c) +
        ((x - x₀) ^ 2 - 2 * (x - x₀) * (x_n - x₀)) / (c * L) +
        (H / L) ^ 2 * ((y_c - y₀c) ^ 2 + 2 * (y_c - y₀c) * y₀c) / (c * L) := rfl

private lemma sqrt_sq_add_rem_le {s w L : ℝ} (hs : L / 2 ≤ s) (hL : 0 < L) (hw : 0 ≤ w) :
    |Real.sqrt (s ^ 2 + w) - (s + w / (2 * L))| ≤
      w ^ 2 / L ^ 3 + w * |L - s| / L ^ 2 := by
  have hs_pos : 0 < s := by linarith
  have hrad_nn : 0 ≤ s ^ 2 + w := by positivity
  have hlin_pos : 0 < Real.sqrt (s ^ 2 + w) + (s + w / (2 * s)) := by positivity
  have hquad : Real.sqrt (s ^ 2 + w) - (s + w / (2 * s)) =
      -(w ^ 2 / (4 * s ^ 2)) / (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s))) := by
    have hsq : Real.sqrt (s ^ 2 + w) ^ 2 = s ^ 2 + w := Real.sq_sqrt hrad_nn
    have hdiff : (Real.sqrt (s ^ 2 + w) - (s + w / (2 * s))) *
        (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s))) = -(w ^ 2 / (4 * s ^ 2)) := by
      calc (Real.sqrt (s ^ 2 + w) - (s + w / (2 * s))) *
            (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s)))
          = Real.sqrt (s ^ 2 + w) ^ 2 - (s + w / (2 * s)) ^ 2 := by ring
        _ = (s ^ 2 + w) - (s + w / (2 * s)) ^ 2 := by rw [hsq]
        _ = -(w ^ 2 / (4 * s ^ 2)) := by field_simp [hs_pos.ne']; ring
    exact eq_div_of_mul_eq hlin_pos.ne' hdiff
  have h1 : |Real.sqrt (s ^ 2 + w) - (s + w / (2 * s))| ≤ w ^ 2 / L ^ 3 := by
    rw [hquad, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hlin_pos]
    have hden_ge : 4 * s ^ 2 * (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s))) ≥ L ^ 3 := by
      have hrt_ge : s ≤ Real.sqrt (s ^ 2 + w) := by
        conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsum_ge : 2 * s ≤ Real.sqrt (s ^ 2 + w) + (s + w / (2 * s)) := by
        linarith [show 0 ≤ w / (2 * s) from by positivity]
      calc L ^ 3 = 8 * (L / 2) ^ 3 := by ring
        _ ≤ 8 * s ^ 3 := by gcongr
        _ = 4 * s ^ 2 * (2 * s) := by ring
        _ ≤ 4 * s ^ 2 * (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s))) := by gcongr
    have hrew : w ^ 2 / (4 * s ^ 2) / (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s))) =
        w ^ 2 / (4 * s ^ 2 * (Real.sqrt (s ^ 2 + w) + (s + w / (2 * s)))) := by
      field_simp [hs_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) hden_ge
  have h2 : |w / (2 * s) - w / (2 * L)| ≤ w * |L - s| / L ^ 2 := by
    have hid : w / (2 * s) - w / (2 * L) = w * (L - s) / (2 * s * L) := by
      field_simp [hs_pos.ne', hL.ne']
    rw [hid, abs_div, abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity : 0 < 2 * s * L)]
    have hden : L ^ 2 ≤ 2 * s * L := by nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg hw (abs_nonneg _)) (by positivity) hden
  calc |Real.sqrt (s ^ 2 + w) - (s + w / (2 * L))|
      = |(Real.sqrt (s ^ 2 + w) - (s + w / (2 * s))) + (w / (2 * s) - w / (2 * L))| := by
        congr 1; ring
    _ ≤ |Real.sqrt (s ^ 2 + w) - (s + w / (2 * s))| + |w / (2 * s) - w / (2 * L)| :=
        abs_add_le _ _
    _ ≤ w ^ 2 / L ^ 3 + w * |L - s| / L ^ 2 := add_le_add h1 h2

/-- Non-asymptotic Fresnel expansion remainder bound along `linearFlightPos` for
`\label{eq:Fresnel}` with corrected round-trip factor `2` and look-angle projections
`-2 (R / L)` and `(H / L)²`. -/
theorem linearFlightPos_fresnel_bound {a R H x₀ y₀c x y_c c : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (ha : 0 ≤ a) (hc : 0 < c) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x_vec := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y_c, 0]
    0 < L → |y₀c| ≤ L / 2 → |y_c| ≤ L / 2 →
      let w₀ := (a / 2 + |x₀|) ^ 2 + y₀c ^ 2
      let w₁ := (a / 2 + |x|) ^ 2 + y_c ^ 2
      ∀ n : Fin N,
        |2 * (‖x_vec n - y‖ - ‖x_vec n - y₀‖) / c -
            fresnelTravelTimeApprox a R H x₀ y₀c x y_c c N n| ≤
          (2 / c) * ((w₁ ^ 2 + w₀ ^ 2) / L ^ 3 + (w₁ * |y_c| + w₀ * |y₀c|) / L ^ 2) := by
  intro L x_vec y₀ y hL hy₀ hy w₀ w₁ n
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hxn_bd : |x_vec n 0| ≤ a / 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n.val
    have hn1 : (n : ℝ) ≤ (N : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
      linarith
    have hfrac0 : 0 ≤ (n : ℝ) / ((N : ℝ) - 1) := div_nonneg hn0 hN1.le
    have hfrac1 : (n : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1).mpr hn1
    dsimp only [x_vec]
    rw [linearFlightPos_x, abs_le, mul_div_assoc]
    have ha0 : 0 ≤ a * ((n : ℝ) / ((N : ℝ) - 1)) := mul_nonneg ha hfrac0
    have ha1 : a * ((n : ℝ) / ((N : ℝ) - 1)) ≤ a := mul_le_of_le_one_right ha hfrac1
    constructor <;> linarith
  have hR_le : |R| ≤ L := by
    rw [← Real.sqrt_sq_eq_abs R]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg H])
  have hRH_sq : (R / L) ^ 2 + (H / L) ^ 2 = 1 := by
    have hLsq : L ^ 2 = R ^ 2 + H ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hL.ne']; exact hLsq.symm
  have hpt : ∀ (px py : ℝ) (pvec : EuclideanSpace ℝ (Fin 3)),
      pvec = WithLp.toLp 2 ![px, py, 0] → |py| ≤ L / 2 →
      let w_p := (x_vec n 0 - px) ^ 2 + py ^ 2 * (H / L) ^ 2
      |‖x_vec n - pvec‖ - (L - py * (R / L) + w_p / (2 * L))| ≤
        ((a / 2 + |px|) ^ 2 + py ^ 2) ^ 2 / L ^ 3 +
          ((a / 2 + |px|) ^ 2 + py ^ 2) * |py| / L ^ 2 := by
    intro px py pvec hpvec hpy w_p
    let s := L - py * (R / L)
    have hR_div : |R / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL]; exact (div_le_one hL).mpr hR_le
    have hs_diff : |L - s| ≤ |py| := by
      rw [show L - s = py * (R / L) by dsimp [s]; ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hR_div
    have hs_ge : L / 2 ≤ s := by linarith [(abs_le.mp (hs_diff.trans hpy)).2]
    have hnorm_sq : ‖x_vec n - pvec‖ ^ 2 = s ^ 2 + w_p := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      dsimp only [x_vec]; rw [hpvec]
      simp only [PiLp.sub_apply, linearFlightPos_x, linearFlightPos_y, linearFlightPos_z,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      have hLsq : L ^ 2 = R ^ 2 + H ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [s, w_p]; rw [linearFlightPos_x]
      calc (-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) - px) ^ 2 + (R - py) ^ 2 + (H - 0) ^ 2
          = (-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) - px) ^ 2 +
              (R ^ 2 + H ^ 2 - 2 * R * py + py ^ 2 * 1) := by ring
        _ = (-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) - px) ^ 2 +
              (L ^ 2 - 2 * R * py + py ^ 2 * ((R / L) ^ 2 + (H / L) ^ 2)) := by
            rw [hLsq, hRH_sq]
        _ = (L - py * (R / L)) ^ 2 + ((-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) - px) ^ 2 +
              py ^ 2 * (H / L) ^ 2) := by field_simp [hL.ne']; ring
    have hnorm_eq : ‖x_vec n - pvec‖ = Real.sqrt (s ^ 2 + w_p) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    have hw_nn : 0 ≤ w_p := by dsimp [w_p]; positivity
    have hw_le : w_p ≤ (a / 2 + |px|) ^ 2 + py ^ 2 := by
      have hx1 : |x_vec n 0 - px| ≤ a / 2 + |px| :=
        (abs_sub _ _).trans (add_le_add hxn_bd le_rfl)
      have hx2 : (x_vec n 0 - px) ^ 2 ≤ (a / 2 + |px|) ^ 2 := by
        rw [← sq_abs (x_vec n 0 - px)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
      have hH_div : (H / L) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hL)]
        calc H ^ 2 ≤ R ^ 2 + H ^ 2 := le_add_of_nonneg_left (sq_nonneg R)
          _ = L ^ 2 := (Real.sq_sqrt (by positivity)).symm
      exact add_le_add hx2 (mul_le_of_le_one_right (sq_nonneg _) hH_div)
    have hrem := sqrt_sq_add_rem_le hs_ge hL hw_nn
    rw [← hnorm_eq] at hrem
    refine hrem.trans ?_
    have hsq1 : w_p ^ 2 / L ^ 3 ≤ ((a / 2 + |px|) ^ 2 + py ^ 2) ^ 2 / L ^ 3 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hw_nn hw_le 2) (by positivity)
    have hsq2 : w_p * |L - s| / L ^ 2 ≤ ((a / 2 + |px|) ^ 2 + py ^ 2) * |py| / L ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hw_le hs_diff (abs_nonneg _) (by positivity))
        (by positivity)
    exact add_le_add hsq1 hsq2
  have hb0 := hpt x₀ y₀c y₀ rfl hy₀
  have hb1 := hpt x y_c y rfl hy
  have hid : 2 * (‖x_vec n - y‖ - ‖x_vec n - y₀‖) / c -
        fresnelTravelTimeApprox a R H x₀ y₀c x y_c c N n =
      (2 / c) * ((‖x_vec n - y‖ - (L - y_c * (R / L) +
          ((x_vec n 0 - x) ^ 2 + y_c ^ 2 * (H / L) ^ 2) / (2 * L))) -
        (‖x_vec n - y₀‖ - (L - y₀c * (R / L) +
          ((x_vec n 0 - x₀) ^ 2 + y₀c ^ 2 * (H / L) ^ 2) / (2 * L)))) := by
    have hL' : Real.sqrt (R ^ 2 + H ^ 2) ≠ 0 := hL.ne'
    rw [fresnelTravelTimeApprox_def]
    dsimp only [x_vec]; rw [show L = Real.sqrt (R ^ 2 + H ^ 2) from rfl]
    field_simp [hc.ne', hL']; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 2 / c)]
  have hsub := (abs_sub _ _).trans (add_le_add hb1 hb0)
  calc (2 / c) * |_ - _| ≤ (2 / c) * _ := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (2 / c) * ((w₁ ^ 2 + w₀ ^ 2) / L ^ 3 + (w₁ * |y_c| + w₀ * |y₀c|) / L ^ 2) := by
        dsimp only [w₀, w₁]; ring

/-- Non-asymptotic `O(L⁻¹)` error bound for the squared distance ratio
`‖x_n - y₀‖² / ‖x_n - y‖²` along `linearFlightPos` (cf. `KimTsogka2021-arxiv.tex`, line 646). -/
theorem linearFlightPos_sq_dist_ratio_bound {a R H x₀ y₀c x y_c : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (ha : 0 ≤ a) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x_vec := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y_c, 0]
    let d₀ := a / 2 + |x₀| + |y₀c|
    let d₁ := a / 2 + |x| + |y_c|
    0 < L → d₀ ≤ L / 2 → d₁ ≤ L / 2 → ∀ n : Fin N,
      |‖x_vec n - y₀‖ ^ 2 / ‖x_vec n - y‖ ^ 2 - 1| ≤ 12 * (d₀ + d₁) / L := by
  intro L x_vec y₀ y d₀ d₁ hL hd₀ hd₁ n
  obtain ⟨hdev₀, hbd₀⟩ := linearFlightPos_dist_bounds (R := R) (H := H) (x₀ := x₀) (y₀c := y₀c)
    hN ha
  obtain ⟨hdev₁, hbd₁⟩ := linearFlightPos_dist_bounds (R := R) (H := H) (x₀ := x) (y₀c := y_c)
    hN ha
  obtain ⟨r₀_lo, r₀_hi⟩ := hbd₀ hd₀ n
  obtain ⟨r₁_lo, r₁_hi⟩ := hbd₁ hd₁ n
  have hr₁_pos : 0 < ‖x_vec n - y‖ := lt_of_lt_of_le (by linarith) r₁_lo
  have hdiff : |‖x_vec n - y₀‖ - ‖x_vec n - y‖| ≤ d₀ + d₁ := by
    calc |‖x_vec n - y₀‖ - ‖x_vec n - y‖|
        = |(‖x_vec n - y₀‖ - L) - (‖x_vec n - y‖ - L)| := by congr 1; ring
      _ ≤ |‖x_vec n - y₀‖ - L| + |‖x_vec n - y‖ - L| := abs_sub _ _
      _ ≤ d₀ + d₁ := add_le_add (hdev₀ n) (hdev₁ n)
  have hsum : ‖x_vec n - y₀‖ + ‖x_vec n - y‖ ≤ 3 * L := by linarith
  have hid : ‖x_vec n - y₀‖ ^ 2 / ‖x_vec n - y‖ ^ 2 - 1 =
      (‖x_vec n - y₀‖ - ‖x_vec n - y‖) * (‖x_vec n - y₀‖ + ‖x_vec n - y‖) /
        ‖x_vec n - y‖ ^ 2 := by
    field_simp [hr₁_pos.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x_vec n - y‖),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hnum : |‖x_vec n - y₀‖ - ‖x_vec n - y‖| * (‖x_vec n - y₀‖ + ‖x_vec n - y‖) ≤
      (d₀ + d₁) * (3 * L) :=
    mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (by dsimp [d₀, d₁]; positivity)
  have hden : (L / 2) ^ 2 ≤ ‖x_vec n - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) r₁_lo 2
  calc (|‖x_vec n - y₀‖ - ‖x_vec n - y‖| * (‖x_vec n - y₀‖ + ‖x_vec n - y‖)) /
        ‖x_vec n - y‖ ^ 2
      ≤ ((d₀ + d₁) * (3 * L)) / (L / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 12 * (d₀ + d₁) / L := by field_simp [hL.ne']; ring

/-- Asymptotic `O(L⁻¹)` error rate for the squared distance ratio along `linearFlightPos` when
aperture and target/search coordinates stay uniformly bounded as `L → ∞`. -/
theorem linearFlightPos_sq_dist_ratio_isBigO {ι : Type*} {l : Filter ι}
    {a R H x₀ y₀c x y_c : ι → ℝ} {N : ι → ℕ} {n : ∀ i, Fin (N i)} {C : ℝ}
    (hN : ∀ᶠ i in l, 2 ≤ N i) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hd₀_bd : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ C)
    (hd₁_bd : ∀ᶠ i in l, a i / 2 + |x i| + |y_c i| ≤ C)
    (hCL : ∀ᶠ i in l, C ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2) :
    (fun i ↦ ‖linearFlightPos (a i) (R i) (H i) (N i) (n i) -
        WithLp.toLp 2 ![x₀ i, y₀c i, 0]‖ ^ 2 /
      ‖linearFlightPos (a i) (R i) (H i) (N i) (n i) -
        WithLp.toLp 2 ![x i, y_c i, 0]‖ ^ 2 - 1) =O[l]
      (fun i ↦ (Real.sqrt (R i ^ 2 + H i ^ 2))⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨24 * C, ?_⟩
  filter_upwards [hN, ha, hL_pos, hd₀_bd, hd₁_bd, hCL] with i hNi hai hLi hd₀i hd₁i hCLi
  have hb := linearFlightPos_sq_dist_ratio_bound (x₀ := x₀ i) (y₀c := y₀c i)
    (x := x i) (y_c := y_c i) hNi hai hLi (hd₀i.trans hCLi) (hd₁i.trans hCLi) (n i)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLi)]
  calc |‖linearFlightPos (a i) (R i) (H i) (N i) (n i) -
          WithLp.toLp 2 ![x₀ i, y₀c i, 0]‖ ^ 2 /
        ‖linearFlightPos (a i) (R i) (H i) (N i) (n i) -
          WithLp.toLp 2 ![x i, y_c i, 0]‖ ^ 2 - 1|
      ≤ 12 * ((a i / 2 + |x₀ i| + |y₀c i|) + (a i / 2 + |x i| + |y_c i|)) /
          Real.sqrt (R i ^ 2 + H i ^ 2) := hb
    _ ≤ 12 * (C + C) / Real.sqrt (R i ^ 2 + H i ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hd₀i hd₁i) (by norm_num))
          hLi.le
    _ = 24 * C * (Real.sqrt (R i ^ 2 + H i ^ 2))⁻¹ := by ring

end FresnelAndRatios

/-! ### Section 2: Shared filter-level slice error dominator and ratio helpers -/

section SharedHelpers

/-- Filter-level convergence of `sliceErrorBound + 2 ε` to `0` from upper dominators `s_up`
for the step scale and `u₂_up` for the dimensionless projection parameter. -/
lemma sliceErrorBound_tendsto_zero_of_dominators {ι : Type*} {l : Filter ι}
    {M : ι → ℕ} {B c r_min μ_max s_max ε s_up u₂_up : ι → ℝ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i)
    (hr : ∀ᶠ i in l, 0 < r_min i) (hμ : ∀ᶠ i in l, 0 ≤ μ_max i)
    (hs_nn : ∀ᶠ i in l, 0 ≤ s_max i) (hs_dom : ∀ᶠ i in l, s_max i ≤ s_up i)
    (hu₂_dom : ∀ᶠ i in l, |B i| * s_max i * μ_max i / c i ≤ u₂_up i)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hε_lim : Tendsto ε l (𝓝 0))
    (hu₁_lim : Tendsto (fun i ↦ s_up i * Real.sqrt (ε i) / r_min i) l (𝓝 0))
    (hu₃_lim : Tendsto (fun i ↦
      B i * (8 / (3 * c i * r_min i)) * s_up i ^ 2 * Real.sqrt (ε i)) l (𝓝 0))
    (hu₂₁_lim : Tendsto (fun i ↦
      u₂_up i ^ 2 * (s_up i * Real.sqrt (ε i) / r_min i)) l (𝓝 0))
    (hu₂₃_lim : Tendsto (fun i ↦
      u₂_up i * (B i * (8 / (3 * c i * r_min i)) * s_up i ^ 2 * Real.sqrt (ε i))) l (𝓝 0))
    (hu₂ε_lim : Tendsto (fun i ↦ u₂_up i ^ 4 * ε i) l (𝓝 0)) :
    Tendsto (fun i ↦ sliceErrorBound (B i) (c i) (M i) (r_min i) (μ_max i) (s_max i) (ε i) +
        2 * ε i) l (𝓝 0) := by
  have hu₁ : Tendsto (fun i ↦ s_max i * Real.sqrt (ε i) / r_min i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu₁_lim ?_ ?_
    · filter_upwards [hs_nn, hε_pos, hr] with i hsi hεi hri; positivity
    · filter_upwards [hs_dom, hε_pos, hr] with i hsi hεi hri; gcongr
  have hu₃ : Tendsto (fun i ↦
      |B i| * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu₃_lim ?_ ?_
    · filter_upwards [hc, hr, hε_pos] with i hci hri hεi; positivity
    · filter_upwards [hB, hc, hr, hs_nn, hs_dom, hε_pos] with i hBi hci hri hsnni hsi hεi
      rw [abs_of_pos hBi]; gcongr
  have hu₂₁ : Tendsto (fun i ↦
      (|B i| * s_max i * μ_max i / c i) ^ 2 * (s_max i * Real.sqrt (ε i) / r_min i))
      l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu₂₁_lim ?_ ?_
    · filter_upwards [hs_nn, hε_pos, hr] with i hsi hεi hri; positivity
    · filter_upwards [hB, hc, hr, hμ, hs_nn, hs_dom, hu₂_dom, hε_pos] with
        i hBi hci hri hμi hsnni hsi hu₂i hεi
      have hnn : 0 ≤ |B i| * s_max i * μ_max i / c i := by positivity
      gcongr
  have hu₂₃ : Tendsto (fun i ↦
      (|B i| * s_max i * μ_max i / c i) *
        (|B i| * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i))) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu₂₃_lim ?_ ?_
    · filter_upwards [hc, hr, hμ, hs_nn, hε_pos] with i hci hri hμi hsnni hεi; positivity
    · filter_upwards [hB, hc, hr, hμ, hs_nn, hs_dom, hu₂_dom, hε_pos] with
        i hBi hci hri hμi hsnni hsi hu₂i hεi
      rw [abs_of_pos hBi] at hu₂i ⊢
      have hnn : 0 ≤ B i * s_max i * μ_max i / c i := by positivity
      have hsec : B i * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i) ≤
          B i * (8 / (3 * c i * r_min i)) * s_up i ^ 2 * Real.sqrt (ε i) := by gcongr
      exact mul_le_mul hu₂i hsec (by positivity) (hnn.trans hu₂i)
  have hu₂ε : Tendsto (fun i ↦ (|B i| * s_max i * μ_max i / c i) ^ 4 * ε i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu₂ε_lim ?_ ?_
    · filter_upwards [hε_pos] with i hεi; positivity
    · filter_upwards [hc, hμ, hs_nn, hu₂_dom, hε_pos] with i hci hμi hsnni hu₂i hεi
      have hnn : 0 ≤ |B i| * s_max i * μ_max i / c i := by positivity
      gcongr
  have hseb := sliceErrorBound_tendsto_zero hM hc hr hμ hs_nn hε_pos hε_lim hu₁ hu₃ hu₂₁ hu₂₃ hu₂ε
  have h2ε : Tendsto (fun i ↦ 2 * ε i) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hε_lim
  simpa only [add_zero] using hseb.add h2ε

/-- Unit Euclidean norm of the cross-range basis vector `(1, 0, 0)` in `ℝ³`. -/
lemma eX_norm : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

/-- Unit Euclidean norm of the range basis vector `(0, 1, 0)` in `ℝ³`. -/
lemma eY_norm : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))]

/-- Two-sided ratio bounds for `(L² κ) / V` derived from inverse-square bounds `V / (L ± d)²`. -/
lemma squeeze_ratio_from_inv_bounds {κ V L d : ℝ} (hL : 0 < L) (hd : d ≤ L / 2)
    (hV : 0 < V) (hlo : V / (L + d) ^ 2 ≤ κ) (hhi : κ ≤ V / (L - d) ^ 2) :
    (1 / (1 + d / L) ^ 2) ≤ (L ^ 2 * κ) / V ∧ (L ^ 2 * κ) / V ≤ (1 / (1 - d / L) ^ 2) := by
  have hLd_pos : 0 < L - d := by linarith
  have h1pd : 1 + d / L = (L + d) / L := by field_simp [hL.ne']
  have h1md : 1 - d / L = (L - d) / L := by field_simp [hL.ne']
  constructor
  · rw [h1pd, div_pow, one_div_div, le_div_iff₀ hV]
    calc L ^ 2 / (L + d) ^ 2 * V = L ^ 2 * (V / (L + d) ^ 2) := by ring
      _ ≤ L ^ 2 * κ := mul_le_mul_of_nonneg_left hlo (sq_nonneg L)
  · rw [h1md, div_pow, one_div_div, div_le_iff₀ hV]
    calc L ^ 2 * κ ≤ L ^ 2 * (V / (L - d) ^ 2) := mul_le_mul_of_nonneg_left hhi (sq_nonneg L)
      _ = L ^ 2 / (L - d) ^ 2 * V := by ring

/-- Limit `1 / (1 + u i)² → 1` along any filter where `u i → 0`. -/
lemma inv_one_add_sq_tendsto_one {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i ↦ 1 / (1 + u i) ^ 2) l (𝓝 1) := by
  have h1 : Tendsto (fun i ↦ 1 + u i) l (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hu
  have h2 : Tendsto (fun i ↦ (1 + u i) ^ 2) l (𝓝 1) := by
    simpa only [one_pow] using h1.pow 2
  simpa only [one_div, inv_one] using h2.inv₀ (by norm_num)

/-- Limit `1 / (1 - u i)² → 1` along any filter where `u i → 0`. -/
lemma inv_one_sub_sq_tendsto_one {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i ↦ 1 / (1 - u i) ^ 2) l (𝓝 1) := by
  have h1 : Tendsto (fun i ↦ 1 - u i) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have h2 : Tendsto (fun i ↦ (1 - u i) ^ 2) l (𝓝 1) := by
    simpa only [one_pow] using h1.pow 2
  simpa only [one_div, inv_one] using h2.inv₀ (by norm_num)

/-- Limit `√(f i) → 1` along any filter where `f i → 1`. -/
lemma sqrt_tendsto_one {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 1)) :
    Tendsto (fun i ↦ Real.sqrt (f i)) l (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp hf
  rwa [Real.sqrt_one] at h

end SharedHelpers

end Papers.arxiv_2112_12270
