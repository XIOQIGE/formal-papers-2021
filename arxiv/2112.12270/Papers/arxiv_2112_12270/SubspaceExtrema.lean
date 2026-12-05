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

public import Papers.arxiv_2112_12270.PronySAR
public import Papers.arxiv_2112_12270.RandomMedia
public import Papers.arxiv_2112_12270.Resolution

/-!
# Subspace Imaging Extrema, Two-Stage Recovery, and Pseudoinverse Witnesses (`arXiv:2112.12270`)

Formalization of the single-target maximum and strict-peak properties of the signal-subspace
imaging functional `1 / F_ε(y)`, the global-maximum counterexample on
the GOTCHA geometry when a search point lies farther from the flight path than the target, the
two-stage quantitative recovery method with independent regularization parameters `ε₁, ε₂`
(`\label{sec:resolution}` and `\label{sec:results}`), and the `M = 3` two-target regularized
pseudoinverse witness, following Kim and Tsogka (`arXiv:2112.12270`).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Single-target extrema of `1 / F_ε(y)`: `imagingFunctionalFOfData_re_ge_inv_norm`,
  `inv_imagingFunctionalFOfData_le_norm`, `inv_imagingFunctionalFOfData_lt_norm`,
  `thmResolution_global_maximum_counterexample`.
* Two-stage quantitative recovery: `twoStageRecovery_exact`,
  `twoStageRecovery_gotcha_single_target`.
* Two-target pseudoinverse sharpness witness: `sigma_plus_twoTarget_counterexample`
  (complementing `sigma_plus_typo_counterexample` in `PronySAR`).

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:method}` (`\label{eq:sigma-plus}`, line 440): `sigma_plus_twoTarget_counterexample`.
* `\label{sec:resolution}` (`\label{thm:resolution}`, lines 556–558 & 609–614; two-stage method
  items (i)–(ii), lines 780–793): `imagingFunctionalFOfData_re_ge_inv_norm`,
  `inv_imagingFunctionalFOfData_le_norm`, `inv_imagingFunctionalFOfData_lt_norm`,
  `thmResolution_global_maximum_counterexample`, `twoStageRecovery_exact`.
* `\label{sec:results}` & conclusions (`\label{sec:results}`, lines 952–986; independent
  `ε₁, ε₂ > 0`, lines 1630–1633): `twoStageRecovery_gotcha_single_target`.

## Formalization Notes

* In the proof of `\label{thm:resolution}` (`KimTsogka2021-arxiv.tex`, lines 556–558 and 609–614),
  the geometric ratio is written as `|x_n - y₀|² / |x_n - y|² ≤ 1` and used to claim that
  `1 / F_ε(y)` attains a global maximum of `|ρ₀|` at `y = y₀`. In fact, `F_ε(y)` multiplies
  `1 / ε - (1 / ε - 1) |Φ_n|² ≥ 1` by `‖x_n - y₀‖² / ‖x_n - y‖²`, so `1 / ‖F_ε(y)‖ ≤ ‖ρ₀‖`
  holds on the region `{y | ∀ n, x_n ≠ y ∧ ‖x_n - y‖ ≤ ‖x_n - y₀‖}` (points no farther from
  each sensor than `y₀`), whereas for search points `y` farther from the flight path than `y₀`
  (`‖x_n - y₀‖ < ‖x_n - y‖`), `‖ρ₀‖ < 1 / ‖F_ε(y)‖`. See
  `thmResolution_global_maximum_counterexample`.
* In `\label{eq:sigma-plus}` (`KimTsogka2021-arxiv.tex`, line 440), the prefactor `1 / σ₁`
  multiplies `σ_k / σ₁` to yield `σ_k / σ₁²` instead of `1 / σ_k` for `2 ≤ k ≤ P`; see
  `sigma_plus_twoTarget_counterexample` (and `sigma_plus_typo_counterexample`).
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Single-target maximum and strict peak of `1 / F_ε(y)` -/

section SubspaceExtremaBounds

private lemma singleTarget_summand_ge_one {M : ℕ} (hM : 0 < M) (ω : Fin M → ℝ) (c : ℝ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {x y₀ y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ y₀) (hy : x ≠ y)
    (hdist : ‖x - y‖ ≤ ‖x - y₀‖) :
    1 ≤ (1 / ε - (1 / ε - 1) * ‖phiFactor ω c x y₀ y‖ ^ 2) *
      (‖x - y₀‖ ^ 2 / ‖x - y‖ ^ 2) := by
  have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hr₀_pos : 0 < ‖x - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hPhi : ‖phiFactor ω c x y₀ y‖ ^ 2 ≤ 1 := norm_sq_phiFactor_le_one hM ω c x y₀ y
  have hε_inv : 0 ≤ 1 / ε - 1 := sub_nonneg.mpr ((one_le_div hε_pos).mpr hε_le)
  have hfac : 1 ≤ 1 / ε - (1 / ε - 1) * ‖phiFactor ω c x y₀ y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖phiFactor ω c x y₀ y‖]
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - y₀‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hdist 2
  have hratio : 1 ≤ ‖x - y₀‖ ^ 2 / ‖x - y‖ ^ 2 := (one_le_div (sq_pos_of_pos hr_pos)).mpr hsq
  nlinarith [sq_pos_of_pos hr₀_pos]

private lemma singleTarget_summand_gt_one {M : ℕ} (hM : 0 < M) (ω : Fin M → ℝ) (c : ℝ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {x y₀ y : EuclideanSpace ℝ (Fin 3)} (hy : x ≠ y)
    (hdist : ‖x - y‖ ≤ ‖x - y₀‖)
    (hstrict : ‖x - y‖ < ‖x - y₀‖ ∨ (ε < 1 ∧ ‖phiFactor ω c x y₀ y‖ ^ 2 < 1)) :
    1 < (1 / ε - (1 / ε - 1) * ‖phiFactor ω c x y₀ y‖ ^ 2) *
      (‖x - y₀‖ ^ 2 / ‖x - y‖ ^ 2) := by
  have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hPhi : ‖phiFactor ω c x y₀ y‖ ^ 2 ≤ 1 := norm_sq_phiFactor_le_one hM ω c x y₀ y
  have hε_inv : 0 ≤ 1 / ε - 1 := sub_nonneg.mpr ((one_le_div hε_pos).mpr hε_le)
  have hfac : 1 ≤ 1 / ε - (1 / ε - 1) * ‖phiFactor ω c x y₀ y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖phiFactor ω c x y₀ y‖]
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - y₀‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hdist 2
  have hratio : 1 ≤ ‖x - y₀‖ ^ 2 / ‖x - y‖ ^ 2 := (one_le_div (sq_pos_of_pos hr_pos)).mpr hsq
  rcases hstrict with hlt | ⟨hε_lt, hPhi_lt⟩
  · have hsq_lt : ‖x - y‖ ^ 2 < ‖x - y₀‖ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hr_pos, abs_of_pos (hr_pos.trans hlt)]; exact hlt)
    have hratio_lt : 1 < ‖x - y₀‖ ^ 2 / ‖x - y‖ ^ 2 :=
      (one_lt_div (sq_pos_of_pos hr_pos)).mpr hsq_lt
    nlinarith
  · have hε_inv_pos : 0 < 1 / ε - 1 := sub_pos.mpr ((one_lt_div hε_pos).mpr hε_lt)
    have hfac_lt : 1 < 1 / ε - (1 / ε - 1) * ‖phiFactor ω c x y₀ y‖ ^ 2 := by nlinarith
    nlinarith

/-- Lower bound `1 / ‖ρ₀‖ ≤ (imagingFunctionalFOfData ... y).re` on the closed sensor-ball
intersection `{y | ∀ n, x n ≠ y ∧ ‖x n - y‖ ≤ ‖x n - y₀‖}`. -/
theorem imagingFunctionalFOfData_re_ge_inv_norm {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (hy : ∀ n, x n ≠ y) (hdist : ∀ n, ‖x n - y‖ ≤ ‖x n - y₀‖) :
    1 / ‖ρ₀‖ ≤
      (imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y).re := by
  rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c ε hρ₀ x y₀ y hx, Complex.ofReal_re]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hsum : (N : ℝ) ≤ ∑ n : Fin N,
      (1 / ε - (1 / ε - 1) *
        ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
        (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2) := by
    calc (N : ℝ) = ∑ _n : Fin N, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun n _ ↦
          singleTarget_summand_ge_one hM _ c hε_pos hε_le (hx n) (hy n) (hdist n)
  calc 1 / ‖ρ₀‖ = 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * (N : ℝ)) := by field_simp [hN_pos.ne', hρ_pos.ne']
    _ ≤ 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * ∑ n : Fin N,
          (1 / ε - (1 / ε - 1) *
            ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
            (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)

/-- Upper bound `1 / ‖imagingFunctionalFOfData ... y‖ ≤ ‖ρ₀‖` on the closed sensor-ball
intersection `{y | ∀ n, x n ≠ y ∧ ‖x n - y‖ ≤ ‖x n - y₀‖}`. -/
theorem inv_imagingFunctionalFOfData_le_norm {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (hy : ∀ n, x n ≠ y) (hdist : ∀ n, ‖x n - y‖ ≤ ‖x n - y₀‖) :
    1 / ‖imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y‖ ≤ ‖ρ₀‖ := by
  let F := imagingFunctionalFOfData
    (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
    ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y
  have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hre : 1 / ‖ρ₀‖ ≤ F.re :=
    imagingFunctionalFOfData_re_ge_inv_norm hM hN ω₁ Δω c hε_pos hε_le hρ₀ x y₀ y hx hy hdist
  have him : F.im = 0 := imagingFunctionalFOfData_im_zero hM ω₁ Δω c ε hρ₀ x y₀ y hx
  have hre_pos : 0 < F.re := lt_of_lt_of_le (one_div_pos.mpr hρ_pos) hre
  have hnorm_eq : ‖F‖ = F.re := by
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hre_pos.le]
  rw [hnorm_eq, one_div_le (by positivity) hρ_pos]
  exact hre

/-- Strict peak inequality `1 / ‖imagingFunctionalFOfData ... y‖ < ‖ρ₀‖` whenever at least one
sensor is strictly closer to `y` than to `y₀` or `ε < 1` with `‖phiFactor ...‖² < 1` at some
sensor. -/
theorem inv_imagingFunctionalFOfData_lt_norm {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (hy : ∀ n, x n ≠ y) (hdist : ∀ n, ‖x n - y‖ ≤ ‖x n - y₀‖)
    (hstrict : (∃ n, ‖x n - y‖ < ‖x n - y₀‖) ∨
      (ε < 1 ∧ ∃ n, ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2 < 1)) :
    1 / ‖imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y‖ < ‖ρ₀‖ := by
  let F := imagingFunctionalFOfData
    (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
    ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hex : ∃ n ∈ (Finset.univ : Finset (Fin N)),
      (1 : ℝ) < (1 / ε - (1 / ε - 1) *
        ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
        (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2) := by
    rcases hstrict with ⟨n, hlt⟩ | ⟨hε_lt, n, hPhi_lt⟩
    · exact ⟨n, Finset.mem_univ n, singleTarget_summand_gt_one hM _ c hε_pos hε_le
        (hy n) (hdist n) (Or.inl hlt)⟩
    · exact ⟨n, Finset.mem_univ n, singleTarget_summand_gt_one hM _ c hε_pos hε_le
        (hy n) (hdist n) (Or.inr ⟨hε_lt, hPhi_lt⟩)⟩
  have hsum_lt : (N : ℝ) < ∑ n : Fin N,
      (1 / ε - (1 / ε - 1) *
        ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
        (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2) := by
    calc (N : ℝ) = ∑ _n : Fin N, (1 : ℝ) := by simp
      _ < _ := Finset.sum_lt_sum
          (fun n _ ↦ singleTarget_summand_ge_one hM _ c hε_pos hε_le (hx n) (hy n) (hdist n)) hex
  have hre_lt : 1 / ‖ρ₀‖ < F.re := by
    change 1 / ‖ρ₀‖ < (imagingFunctionalFOfData
      (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
      ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y).re
    rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c ε hρ₀ x y₀ y hx, Complex.ofReal_re]
    calc 1 / ‖ρ₀‖ = 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * (N : ℝ)) := by field_simp [hN_pos.ne', hρ_pos.ne']
      _ < 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * ∑ n : Fin N,
            (1 / ε - (1 / ε - 1) *
              ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
              (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)) := by
            exact mul_lt_mul_of_pos_left
              (mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hN_pos)) (one_div_pos.mpr hρ_pos)
  have him : F.im = 0 := imagingFunctionalFOfData_im_zero hM ω₁ Δω c ε hρ₀ x y₀ y hx
  have hre_pos : 0 < F.re := lt_trans (one_div_pos.mpr hρ_pos) hre_lt
  have hnorm_eq : ‖F‖ = F.re := by
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hre_pos.le]
  change 1 / ‖F‖ < ‖ρ₀‖
  rw [hnorm_eq, one_div_lt (by positivity) hρ_pos]
  exact hre_lt

/-- Counterexample on the GOTCHA geometry (`y₀ = (0, 0, 0)`, `ε = 1`, `ρ₀ = 3.4 * I`) illustrating
why `\label{thm:resolution}` (lines 556–558 & 609–614) requires `‖x n - y‖ ≤ ‖x n - y₀‖` rather
than `‖x n - y₀‖ ≤ ‖x n - y‖`: for `yFar = (0, -1, 0)` (farther from the flight path than `y₀`, so
`‖x n - y₀‖ < ‖x n - yFar‖`), `‖ρ₀‖ < 1 / ‖imagingFunctionalFOfData ... yFar‖`, whereas for
`yNear = (0, 1, 0)` (closer to the flight path than `y₀`, so `‖x n - yNear‖ < ‖x n - y₀‖`),
`1 / ‖imagingFunctionalFOfData ... yNear‖ < ‖ρ₀‖`. -/
theorem thmResolution_global_maximum_counterexample :
    let R : ℝ := 3550
    let H : ℝ := 7300
    let a : ℝ := 130
    let f₀ : ℝ := 9.6e9
    let B : ℝ := 6.22e8
    let c : ℝ := 3e8
    let M : ℕ := 20
    let N : ℕ := 32
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let yFar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
    let yNear : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let ρ₀ : ℂ := ((34 / 10 : ℝ) : ℂ) * Complex.I
    let ω₀ := 2 * Real.pi * f₀
    let β := B / f₀
    let ω₁ := ω₀ * (1 - β / 2)
    let Δω := ω₀ * β / ((M : ℝ) - 1)
    let D := fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀)
    let ωVec := fun m : Fin M ↦ uniformFreq ω₁ Δω m.val
    (∀ n : Fin N, ‖x n - y₀‖ < ‖x n - yFar‖) ∧
      ‖ρ₀‖ < 1 / ‖imagingFunctionalFOfData D 1 1 ωVec c x yFar‖ ∧
      (∀ n : Fin N, ‖x n - yNear‖ < ‖x n - y₀‖) ∧
      1 / ‖imagingFunctionalFOfData D 1 1 ωVec c x yNear‖ < ‖ρ₀‖ := by
  intro R H a f₀ B c M N x y₀ yFar yNear ρ₀ ω₀ β ω₁ Δω D ωVec
  have hM : 0 < M := by decide
  have hN : 0 < N := by decide
  have hR : R = 3550 := rfl
  have hH : H = 7300 := rfl
  have hρ₀ : ρ₀ ≠ 0 := by
    dsimp [ρ₀]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) Complex.I_ne_zero
  have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hx : ∀ n : Fin N, x n ≠ y₀ := by
    intro n h
    have hz := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 2
    simp only [x, y₀, linearFlightPos_z, hH, Matrix.cons_val_two] at hz
    norm_num at hz
  have hyFar_ne : ∀ n : Fin N, x n ≠ yFar := by
    intro n h
    have hz := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 2
    simp only [x, yFar, linearFlightPos_z, hH, Matrix.cons_val_two] at hz
    norm_num at hz
  have hyNear_ne : ∀ n : Fin N, x n ≠ yNear := by
    intro n h
    have hz := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 2
    simp only [x, yNear, linearFlightPos_z, hH, Matrix.cons_val_two] at hz
    norm_num at hz
  have hdist_far : ∀ n : Fin N, ‖x n - y₀‖ < ‖x n - yFar‖ := fun n ↦ by
    have hsq : ‖x n - y₀‖ ^ 2 < ‖x n - yFar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [x, y₀, yFar, linearFlightPos_y, linearFlightPos_z, hR, hH]
      nlinarith [sq_nonneg (linearFlightPos a 3550 7300 N n 0)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hdist_near : ∀ n : Fin N, ‖x n - yNear‖ < ‖x n - y₀‖ := fun n ↦ by
    have hsq : ‖x n - yNear‖ ^ 2 < ‖x n - y₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [x, y₀, yNear, linearFlightPos_y, linearFlightPos_z, hR, hH]
      nlinarith [sq_nonneg (linearFlightPos a 3550 7300 N n 0)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hfar_gt : ‖ρ₀‖ < 1 / ‖imagingFunctionalFOfData D 1 1 ωVec c x yFar‖ := by
    let F := imagingFunctionalFOfData D 1 1 ωVec c x yFar
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm_lt : ∀ n : Fin N,
        (1 / (1 : ℝ) - (1 / (1 : ℝ) - 1) * ‖phiFactor ωVec c (x n) y₀ yFar‖ ^ 2) *
          (‖x n - y₀‖ ^ 2 / ‖x n - yFar‖ ^ 2) < 1 := fun n ↦ by
      have hr_pos : 0 < ‖x n - yFar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hyFar_ne n))
      have hsq_lt : ‖x n - y₀‖ ^ 2 < ‖x n - yFar‖ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos]; exact hdist_far n)
      have hratio : ‖x n - y₀‖ ^ 2 / ‖x n - yFar‖ ^ 2 < 1 :=
        (div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq_lt
      linarith
    have hsum_lt : ∑ n : Fin N,
        (1 / (1 : ℝ) - (1 / (1 : ℝ) - 1) * ‖phiFactor ωVec c (x n) y₀ yFar‖ ^ 2) *
          (‖x n - y₀‖ ^ 2 / ‖x n - yFar‖ ^ 2) < (N : ℝ) := by
      calc ∑ n : Fin N, _ < ∑ _n : Fin N, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun n _ ↦ hterm_lt n
        _ = (N : ℝ) := by simp
    have hre_lt : F.re < 1 / ‖ρ₀‖ := by
      change (imagingFunctionalFOfData D 1 1 ωVec c x yFar).re < 1 / ‖ρ₀‖
      rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c 1 hρ₀ x y₀ yFar hx, Complex.ofReal_re]
      calc 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * ∑ n : Fin N, _)
          < 1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * (N : ℝ)) :=
            mul_lt_mul_of_pos_left
              (mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hN_pos)) (one_div_pos.mpr hρ_pos)
        _ = 1 / ‖ρ₀‖ := by field_simp [hN_pos.ne', hρ_pos.ne']
    have hre_pos : 0 < F.re :=
      imagingFunctionalFOfData_re_pos hM hN ω₁ Δω c zero_lt_one hρ₀ x y₀ yFar hx hyFar_ne
    have him : F.im = 0 := imagingFunctionalFOfData_im_zero hM ω₁ Δω c 1 hρ₀ x y₀ yFar hx
    have hnorm_eq : ‖F‖ = F.re := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq hre_pos.le]
    change ‖ρ₀‖ < 1 / ‖F‖
    rw [hnorm_eq, lt_one_div hρ_pos hre_pos]
    exact hre_lt
  have hnear_lt : 1 / ‖imagingFunctionalFOfData D 1 1 ωVec c x yNear‖ < ‖ρ₀‖ :=
    inv_imagingFunctionalFOfData_lt_norm hM hN ω₁ Δω c zero_lt_one le_rfl hρ₀ x y₀ yNear hx
      hyNear_ne (fun n ↦ (hdist_near n).le) (Or.inl ⟨⟨0, hN⟩, hdist_near ⟨0, hN⟩⟩)
  exact ⟨hdist_far, hfar_gt, hdist_near, hnear_lt⟩

end SubspaceExtremaBounds

/-! ### Section 2: Two-stage quantitative recovery with independent `ε₁, ε₂` -/

section TwoStageRecovery

/-- Two-stage quantitative signal subspace recovery (`\label{sec:resolution}`, items (i)–(ii),
lines 780–793, and independent `ε₁, ε₂`, lines 1630–1633): Stage (i) evaluates `1 / F_{ε₁}` at
the target location `y₀` to recover the reflectivity magnitude `‖ρ₀‖`, and Stage (ii) evaluates
`1 / R_{ε₂}` at `y₀` with an independently chosen regularization parameter `ε₂` to recover the
full complex reflectivity `ρ₀`. -/
theorem twoStageRecovery_exact {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε₁ ε₂ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    let D := fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀)
    let ωVec := fun m : Fin M ↦ uniformFreq ω₁ Δω m.val
    1 / imagingFunctionalFOfData D ε₁ 1 ωVec c x y₀ = (‖ρ₀‖ : ℂ) ∧
      1 / imagingFunctionalROfData D ε₂ 1 ωVec Δω c x y₀ = ρ₀ := by
  intro D ωVec
  exact ⟨inv_imagingFunctionalFOfData_at_target hM hN ω₁ Δω c ε₁ hρ₀ x y₀ hx,
    inv_imagingFunctionalROfData_target hM hN ω₁ Δω c ε₂ hρ₀ x y₀ hx⟩

/-- Concrete instantiation of the two-stage quantitative recovery method on the §7.1 GOTCHA
single-target benchmark (`x₀ = y₀ = 1` m, `ρ₀ = 3.4 * I`, `ε₁ = 10⁻¹⁰` for Stage (i)
localization/magnitude and `ε₂ = 10⁻⁸` for Stage (ii) complex reflectivity recovery). -/
theorem twoStageRecovery_gotcha_single_target :
    let R : ℝ := 3550
    let H : ℝ := 7300
    let a : ℝ := 130
    let f₀ : ℝ := 9.6e9
    let B : ℝ := 6.22e8
    let c : ℝ := 3e8
    let M : ℕ := 20
    let N : ℕ := 32
    let absρ₀ : ℝ := 3.4
    let ε₁ : ℝ := 1e-10
    let ε₂ : ℝ := 1e-8
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let ρ₀ : ℂ := ((34 / 10 : ℝ) : ℂ) * Complex.I
    let ω₀ := 2 * Real.pi * f₀
    let β := B / f₀
    let ω₁ := ω₀ * (1 - β / 2)
    let Δω := ω₀ * β / ((M : ℝ) - 1)
    let D := fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀)
    let ωVec := fun m : Fin M ↦ uniformFreq ω₁ Δω m.val
    (∀ n : Fin N, x n ≠ y₀) ∧
      ‖ρ₀‖ = absρ₀ ∧
      1 / imagingFunctionalFOfData D ε₁ 1 ωVec c x y₀ = (‖ρ₀‖ : ℂ) ∧
      1 / imagingFunctionalROfData D ε₂ 1 ωVec Δω c x y₀ = ρ₀ := by
  intro R H a f₀ B c M N absρ₀ ε₁ ε₂ x y₀ ρ₀ ω₀ β ω₁ Δω D ωVec
  have hM : 0 < M := by decide
  have hN : 0 < N := by decide
  have hρ₀ : ρ₀ ≠ 0 := by
    dsimp [ρ₀]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) Complex.I_ne_zero
  have hnorm : ‖ρ₀‖ = absρ₀ := by
    dsimp [ρ₀, absρ₀]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hH : H = 7300 := rfl
  have hx : ∀ n : Fin N, x n ≠ y₀ := by
    intro n h
    have hz := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 2
    simp [x, y₀, linearFlightPos_z, hH] at hz
  obtain ⟨hF, hR⟩ := twoStageRecovery_exact hM hN ω₁ Δω c ε₁ ε₂ hρ₀ x y₀ hx
  exact ⟨hx, hnorm, hF, hR⟩

end TwoStageRecovery

/-! ### Section 3: Two-target pseudoinverse formula witness -/

section PseudoinverseWitness

/-- Concrete two-target (`P = 2`, `M = 3`, `σ = ![2, 1, 0]`, `ε = 1 / 10`) sharpness witness
for `\label{eq:sigma-plus}` (`KimTsogka2021-arxiv.tex`, line 440, complementing
`sigma_plus_typo_counterexample` in `PronySAR`): at the second signal index `1 < 2`,
`(1 / σ 0) * (σ 1 / σ 0) = 1 / 4 ≠ 1 = (σ 1)⁻¹ = regSingularDiagInv (1 / 10) 2 σ 1`, while at
the noise index `2 ≥ 2`, `regSingularDiagInv (1 / 10) 2 σ 2 = 5 = ((1 / 10 * σ 0)⁻¹ : ℂ)`. -/
theorem sigma_plus_twoTarget_counterexample :
    let σ : Fin 3 → ℝ := ![(2 : ℝ), 1, 0]
    let ε : ℝ := 1 / 10
    ((1 / σ 0) * (σ 1 / σ 0) : ℂ) = 1 / 4 ∧
      ((σ 1)⁻¹ : ℂ) = 1 ∧
      regSingularDiagInv ε 2 σ 1 = 1 ∧
      ((1 / σ 0) * (σ 1 / σ 0) : ℂ) ≠ regSingularDiagInv ε 2 σ 1 ∧
      regSingularDiagInv ε 2 σ 2 = ((ε * σ 0)⁻¹ : ℂ) ∧
      ((ε * σ 0)⁻¹ : ℂ) = 5 := by
  intro σ ε
  have h1 : regSingularDiagInv ε 2 σ 1 = 1 := by
    rw [regSingularDiagInv_lt (by decide : (1 : Fin 3).val < 2)]
    dsimp [σ, ε]; norm_num
  have h2 : regSingularDiagInv ε 2 σ 2 = ((ε * σ 0)⁻¹ : ℂ) := by
    rw [regSingularDiagInv_ge (by decide : 2 ≤ (2 : Fin 3).val)]
    rfl
  refine ⟨?_, ?_, h1, ?_, h2, ?_⟩
  · dsimp [σ]; norm_num
  · dsimp [σ]; norm_num
  · rw [h1]; dsimp [σ]; norm_num
  · dsimp [σ, ε]; norm_num

end PseudoinverseWitness

end Papers.arxiv_2112_12270
