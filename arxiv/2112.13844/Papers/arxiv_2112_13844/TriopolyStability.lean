module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoliang Li, "Stability analysis of
   heterogeneous oligopoly games of increasing players with quadratic costs", arXiv:2112.13844
   (v1), https://arxiv.org/abs/2112.13844. Original paper copyright (c) 2021 Xiaoliang Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13844.Duopoly
public import Papers.arxiv_2112_13844.Triopoly

/-!
# Triopoly Local Stability and Comparison with Duopoly (Section 3, Part 2)

This module completes the formalization of Section 3 (`Game of Three Firms`) of Xiaoliang Li,
*Stability analysis of heterogeneous oligopoly games of increasing players with quadratic costs*,
`arXiv:2112.13844v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Building on the triopoly map `mapGBA`, positive symmetric equilibrium `eqGBA2`, Fréchet
derivative `hasFDerivAt_mapGBA_eqGBA2`, and Schur--Cohn quantities `cdGBA1`--`cdGBA4` in
`Papers.arxiv_2112_13844.Triopoly`, we establish:

## Main declarations

- `schurCohn_dim3_corollary`, `schurCohn_dim3_system_corollary`: 3-dimensional Schur--Cohn
  stability corollary (`\eqref{eq:cd4-stable}`) for monic real cubic polynomials and 3D discrete
  dynamical systems.
- `isDiscreteAttractingPt_mapGBA_eqGBA2_iff`: equivalence between
  `Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c)` and the four Schur--Cohn
  inequalities `\eqref{eq:inequality-4}`.
- `cdGBA_iff_cdGBA2`: algebraic reduction of the four Schur--Cohn inequalities to
  $CD_{GBA}^2 > 0$, i.e., $k\sqrt{c} < \frac{9(101 l - 200)}{2(252 l - 505)}$, for $k > 0$,
  $0 < l \le 1$, and $c > 0$.
- `isDiscreteLocallyAsymptoticallyStable_mapGBA_eqGBA2`,
  `not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt`, `triopoly_equilibrium_stability`:
  existence, uniqueness, and full local stability/instability dichotomy of `eqGBA2 c`.
- `sqrt_two_lt_gba_threshold`, `stability_region_GBA_strictly_larger_than_GB`: strict threshold
  dominance $\sqrt{2} < \frac{9(101 l - 200)}{2(252 l - 505)}$ for $l \le 1$, strict inclusion
  of the Model GB stability region inside the Model GBA stability region, and explicit witness
  $(k, l, c) = (3/2, 1/2, 1)$.

## Source correspondence

- `main.tex` lines 350–362 (`\eqref{eq:cd4-stable}`):
  `schurCohn_dim3_corollary`, `schurCohn_dim3_system_corollary`.
- `main.tex` lines 365–383 (`\eqref{eq:inequality-4}`):
  `isDiscreteAttractingPt_mapGBA_eqGBA2_iff`.
- `main.tex` lines 421–438: `cdGBA_iff_cdGBA2`,
  `isDiscreteLocallyAsymptoticallyStable_mapGBA_eqGBA2`,
  `not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt`, `triopoly_equilibrium_stability`.
- `main.tex` lines 440–455: `sqrt_two_lt_gba_threshold`,
  `stability_region_GBA_strictly_larger_than_GB`.

## Source notes

None.
-/

public section

open Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Three-Dimensional Schur--Cohn Stability Corollary (`\eqref{eq:cd4-stable}`) -/

/-- Three-dimensional Schur--Cohn polynomial stability criterion (`\eqref{eq:cd4-stable}`):
the monic real cubic polynomial $X^3 + a_2 X^2 + a_1 X + a_0$ has all complex roots in the open
unit disk if and only if $1 + a_2 + a_1 + a_0 > 0$, $1 - a_2 + a_1 - a_0 > 0$,
$-a_0^2 - a_0 a_2 + a_1 + 1 > 0$, and $-a_0^2 + a_0 a_2 - a_1 + 1 > 0$. -/
theorem schurCohn_dim3_corollary (a₂ a₁ a₀ : ℝ) :
    (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).IsSchur ↔
      1 + a₂ + a₁ + a₀ > 0 ∧
        1 - a₂ + a₁ - a₀ > 0 ∧
        -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 > 0 ∧
        -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 > 0 :=
  Polynomial.schurCohn_deg3_iff a₂ a₁ a₀

/-- Discrete-time 3-dimensional Jacobian stability criterion (`\eqref{eq:cd4-stable}`): if `E` is
a fixed point of `T : (Fin 3 → ℝ) → (Fin 3 → ℝ)` with Fréchet derivative `J` whose characteristic
polynomial is $X^3 + a_2 X^2 + a_1 X + a_0$, then `E` is a discrete attracting point of `T` if and
only if the four Schur--Cohn inequalities hold, and those inequalities imply local asymptotic
stability of `E`. -/
theorem schurCohn_dim3_system_corollary
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {E : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {a₂ a₁ a₀ : ℝ}
    (hfix : T E = E)
    (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (hchar : J.charpoly =
      Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) :
    (Dynamics.IsDiscreteAttractingPt T E ↔
      1 + a₂ + a₁ + a₀ > 0 ∧
        1 - a₂ + a₁ - a₀ > 0 ∧
        -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 > 0 ∧
        -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 > 0) ∧
      ((1 + a₂ + a₁ + a₀ > 0 ∧
        1 - a₂ + a₁ - a₀ > 0 ∧
        -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 > 0 ∧
        -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 > 0) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable T E) := by
  have hschur : J.IsSchurStable ↔
      1 + a₂ + a₁ + a₀ > 0 ∧
        1 - a₂ + a₁ - a₀ > 0 ∧
        -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 > 0 ∧
        -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 > 0 := by
    rw [Matrix.isSchurStable_iff_isSchur_charpoly, hchar]
    exact schurCohn_dim3_corollary a₂ a₁ a₀
  refine ⟨(isDiscreteAttractingPt_iff_of_hasFDerivAt hfix hT).trans hschur, fun hcond ↦ ?_⟩
  exact isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable hfix hT
    (hschur.mpr hcond)

/-! ### Schur--Cohn Characterization and Algebraic Reduction for Model GBA -/

/-- Characterization of `Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c)` for `c > 0`
in terms of the four Schur--Cohn stability quantities `\eqref{eq:inequality-4}`. -/
theorem isDiscreteAttractingPt_mapGBA_eqGBA2_iff {k l c : ℝ} (hc : 0 < c) :
    Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c) ↔
      0 < cdGBA1 k l c ∧ 0 < cdGBA2 k l c ∧ cdGBA3 k l c < 0 ∧ cdGBA4 k l c < 0 := by
  rw [isDiscreteAttractingPt_iff_of_hasFDerivAt (eqGBA2_isPositiveEquilibrium hc).2
    (hasFDerivAt_mapGBA_eqGBA2 hc)]
  exact isSchurStable_jacobianGBAEq_iff (le_of_lt hc)

/-- Algebraic reduction of the four Schur--Cohn stability inequalities `\eqref{eq:inequality-4}`
to $CD_{GBA}^2 > 0$, i.e., $k\sqrt{c} < \frac{9(101 l - 200)}{2(252 l - 505)}$, on the parameter
domain $k > 0$, $0 < l \le 1$, $c > 0$. -/
theorem cdGBA_iff_cdGBA2 {k l c : ℝ} (hk : 0 < k) (hl0 : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c) :
    (0 < cdGBA1 k l c ∧ 0 < cdGBA2 k l c ∧ cdGBA3 k l c < 0 ∧ cdGBA4 k l c < 0) ↔
      k * Real.sqrt c < 9 * (101 * l - 200) / (2 * (252 * l - 505)) := by
  set α : ℝ := k * Real.sqrt c
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_sq : c * k ^ 2 = α ^ 2 := by
    dsimp [α]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hc)]
    ring
  have hden_neg : 2 * (252 * l - 505) < 0 := by linarith
  have hcd2_iff : 0 < cdGBA2 k l c ↔ α < 9 * (101 * l - 200) / (2 * (252 * l - 505)) := by
    have hid : cdGBA2 k l c = 2 * (252 * l - 505) * α - 9 * (101 * l - 200) := by
      rw [cdGBA2_apply]
      dsimp [α]
      ring
    rw [hid, sub_pos, lt_div_iff_of_neg hden_neg]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact hcd2_iff.mp h.2.1
  · intro hbound
    have hcd1 : 0 < cdGBA1 k l c := by rw [cdGBA1_apply]; positivity
    have hcd2 : 0 < cdGBA2 k l c := hcd2_iff.mpr hbound
    have hα_lt_180 : α < 180 / 101 := by
      have h1 : 9 * (101 * l - 200) / (2 * (252 * l - 505)) < 180 / 101 := by
        rw [div_lt_iff_of_neg hden_neg]
        linarith
      exact lt_trans hbound h1
    have hα_lt_2 : α < 2 := lt_trans hα_lt_180 (by norm_num)
    have hcd3 : cdGBA3 k l c < 0 := by
      have hid3 : cdGBA3 k l c =
          (324 * l ^ 2 - 18360 * l + 10100) * α ^ 2 +
            (-16524 * l ^ 2 - 840420 * l + 891000) * α +
            (8181 * l ^ 2 + 801900 * l - 1620000) := by
        rw [cdGBA3_apply]
        dsimp [α]
        linear_combination (324 * l ^ 2 - 18360 * l + 10100) * hα_sq
      rw [hid3]
      have hl_sq : l ^ 2 ≤ l := by nlinarith
      have hl_sq_nonneg : 0 ≤ l ^ 2 := sq_nonneg l
      have hα_sq_nonneg : 0 ≤ α ^ 2 := sq_nonneg α
      have hα_sq_lt : α ^ 2 < (180 / 101 : ℝ) ^ 2 := by nlinarith
      have hterm2 : (324 * l ^ 2 - 18360 * l + 10100) * α ^ 2 < 10100 * (180 / 101 : ℝ) ^ 2 := by
        have hp2 : 324 * l ^ 2 - 18360 * l + 10100 ≤ 10100 := by nlinarith
        nlinarith
      have hterm1 : (-16524 * l ^ 2 - 840420 * l + 891000) * α <
          (891000 - 840420 * l) * (180 / 101 : ℝ) := by
        have hp1 : -16524 * l ^ 2 - 840420 * l + 891000 ≤ 891000 - 840420 * l := by nlinarith
        have hpos1 : 0 < 891000 - 840420 * l := by linarith
        nlinarith
      have hterm0 : 8181 * l ^ 2 + 801900 * l - 1620000 ≤ 810081 * l - 1620000 := by linarith
      linarith
    have hcd4 : cdGBA4 k l c < 0 := by
      have hid4 : cdGBA4 k l c =
          (36 * l ^ 2 + 1960 * l - 1100) * α ^ 2 +
            (1764 * l ^ 2 + 93420 * l - 99000) * α -
            (891 * l ^ 2 + 89100 * l) := by
        rw [cdGBA4_apply]
        dsimp [α]
        linear_combination (36 * l ^ 2 + 1960 * l - 1100) * hα_sq
      rw [hid4]
      have hl_sq : l ^ 2 ≤ 1 := by nlinarith
      have hq2 : (36 * l ^ 2 + 1960 * l - 1100) * α ^ 2 < 1792 * α := by
        have hp2 : 36 * l ^ 2 + 1960 * l - 1100 ≤ 896 := by linarith
        have hα2 : α ^ 2 < 2 * α := by nlinarith
        nlinarith [sq_nonneg α]
      have hq1 : (1764 * l ^ 2 + 93420 * l - 99000) * α ≤ -3816 * α := by
        have hp1 : 1764 * l ^ 2 + 93420 * l - 99000 ≤ -3816 := by linarith
        nlinarith
      have hq0 : 0 < 891 * l ^ 2 + 89100 * l := by positivity
      linarith
    exact ⟨hcd1, hcd2, hcd3, hcd4⟩

/-! ### Triopoly Equilibrium Stability and Strict Enlargement over Duopoly -/

/-- Local asymptotic stability of `eqGBA2 c` under `mapGBA k l c` when `k > 0`, `0 < l ≤ 1`,
`c > 0`, and $k\sqrt{c} < \frac{9(101 l - 200)}{2(252 l - 505)}$. -/
theorem isDiscreteLocallyAsymptoticallyStable_mapGBA_eqGBA2 {k l c : ℝ}
    (hk : 0 < k) (hl0 : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    (hlt : k * Real.sqrt c < 9 * (101 * l - 200) / (2 * (252 * l - 505))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c) :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable
    (eqGBA2_isPositiveEquilibrium hc).2 (hasFDerivAt_mapGBA_eqGBA2 hc)
    ((isSchurStable_jacobianGBAEq_iff (le_of_lt hc)).mpr
      ((cdGBA_iff_cdGBA2 hk hl0 hl1 hc).mpr hlt))

/-- Instability of `eqGBA2 c` under `mapGBA k l c` when `0 < l ≤ 1`, `c > 0`, and
$k\sqrt{c} > \frac{9(101 l - 200)}{2(252 l - 505)}$: failure of $CD_{GBA}^2 > 0$ produces a real
characteristic root $r < -1$, refuting discrete Lyapunov stability. -/
theorem not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt {k l c : ℝ}
    (_hl0 : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    (hgt : 9 * (101 * l - 200) / (2 * (252 * l - 505)) < k * Real.sqrt c) :
    ¬ Dynamics.IsDiscreteLyapunovStable (mapGBA k l c) (eqGBA2 c) := by
  refine not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root
    (eqGBA2_isPositiveEquilibrium hc).2 (hasFDerivAt_mapGBA_eqGBA2 hc) ?_
  rw [charpoly_jacobianGBAEq]
  refine exists_complex_root_norm_gt_one_of_cubic _ _ _ ?_
  have hden_neg : 2 * (252 * l - 505) < 0 := by linarith
  have hlt : (k * Real.sqrt c) * (2 * (252 * l - 505)) < 9 * (101 * l - 200) :=
    (div_lt_iff_of_neg hden_neg).mp hgt
  linarith

/-- Existence, uniqueness, and full local stability/instability dichotomy of the positive
equilibrium $E_{GBA}^2$ of Model GBA (Section 3 Proposition): for `k > 0`, `0 < l ≤ 1`, and
`c > 0`, `eqGBA2 c` is the unique positive equilibrium of `mapGBA k l c`, is attracting and
locally asymptotically stable when $k\sqrt{c} < \frac{9(101 l - 200)}{2(252 l - 505)}$, and is
not Lyapunov stable when $k\sqrt{c} > \frac{9(101 l - 200)}{2(252 l - 505)}$. -/
theorem triopoly_equilibrium_stability {k l c : ℝ} (hk : 0 < k) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hc : 0 < c) :
    (∃! E, IsPositiveEquilibrium (mapGBA k l c) E) ∧
      IsPositiveEquilibrium (mapGBA k l c) (eqGBA2 c) ∧
      (Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c) ↔
        k * Real.sqrt c < 9 * (101 * l - 200) / (2 * (252 * l - 505))) ∧
      (k * Real.sqrt c < 9 * (101 * l - 200) / (2 * (252 * l - 505)) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c) ∧
          Dynamics.IsDiscreteLyapunovStable (mapGBA k l c) (eqGBA2 c)) ∧
      (9 * (101 * l - 200) / (2 * (252 * l - 505)) < k * Real.sqrt c →
        ¬ Dynamics.IsDiscreteLyapunovStable (mapGBA k l c) (eqGBA2 c) ∧
          ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c)) := by
  refine ⟨⟨eqGBA2 c, eqGBA2_isPositiveEquilibrium hc,
      fun _ hE ↦ eqGBA2_unique_positive hk hl0 hc hE⟩,
    eqGBA2_isPositiveEquilibrium hc,
    (isDiscreteAttractingPt_mapGBA_eqGBA2_iff hc).trans (cdGBA_iff_cdGBA2 hk hl0 hl1 hc),
    ?_, ?_⟩
  · intro hlt
    have hlas := isDiscreteLocallyAsymptoticallyStable_mapGBA_eqGBA2 hk hl0 hl1 hc hlt
    exact ⟨hlas, hlas.isDiscreteLyapunovStable⟩
  · intro hgt
    have hnot := not_isDiscreteLyapunovStable_mapGBA_eqGBA2_of_gt hl0 hl1 hc hgt
    exact ⟨hnot, fun hlas ↦ hnot hlas.isDiscreteLyapunovStable⟩

/-- Strict threshold comparison: for every adaptive weight `l ≤ 1`, the triopoly stability bound
$\frac{9(101 l - 200)}{2(252 l - 505)}$ strictly exceeds the duopoly stability bound $\sqrt{2}$. -/
theorem sqrt_two_lt_gba_threshold {l : ℝ} (hl1 : l ≤ 1) :
    Real.sqrt 2 < 9 * (101 * l - 200) / (2 * (252 * l - 505)) := by
  have hden_neg : 2 * (252 * l - 505) < 0 := by linarith
  rw [lt_div_iff_of_neg hden_neg]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hslope_pos : 0 < 909 - 504 * Real.sqrt 2 := by nlinarith
  have hat_one : 909 - 504 * Real.sqrt 2 < 1800 - 1010 * Real.sqrt 2 := by nlinarith
  nlinarith

/-- Strict enlargement of the stability region: for every `l ∈ (0, 1]`, the Model GBA stability
threshold strictly exceeds $\sqrt{2}$, both discrete attractivity and local asymptotic stability
of `eqGB c` under `mapGB k c` imply the corresponding stability of `eqGBA2 c` under
`mapGBA k l c`, and the inclusion is strict as witnessed by `(k, l, c) = (3 / 2, 1 / 2, 1)`. -/
theorem stability_region_GBA_strictly_larger_than_GB :
    (∀ {l : ℝ}, l ≤ 1 →
      Real.sqrt 2 < 9 * (101 * l - 200) / (2 * (252 * l - 505))) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteAttractingPt (mapGB k c) (eqGB c) →
        Dynamics.IsDiscreteAttractingPt (mapGBA k l c) (eqGBA2 c)) ∧
      (∀ {k l c : ℝ}, 0 < k → 0 < l → l ≤ 1 → 0 < c →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB k c) (eqGB c) →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA k l c) (eqGBA2 c)) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (mapGB (3 / 2) 1) (eqGB 1) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB (3 / 2) 1) (eqGB 1) ∧
        ¬ Dynamics.IsDiscreteAttractingPt (mapGB (3 / 2) 1) (eqGB 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBA (3 / 2) (1 / 2) 1) (eqGBA2 1) ∧
        Dynamics.IsDiscreteAttractingPt (mapGBA (3 / 2) (1 / 2) 1) (eqGBA2 1)) := by
  refine ⟨fun hl1 ↦ sqrt_two_lt_gba_threshold hl1,
    fun {k l c} hk hl0 hl1 hc hgb ↦ ?_,
    fun {k l c} hk hl0 hl1 hc hgb ↦ ?_,
    ?_⟩
  · have hlt : k * Real.sqrt c < Real.sqrt 2 :=
      (isDiscreteAttractingPt_mapGB_eqGB_iff hk hc).mp hgb
    exact ((triopoly_equilibrium_stability hk hl0 hl1 hc).2.2.1).mpr
      (lt_trans hlt (sqrt_two_lt_gba_threshold hl1))
  · have hlyap : Dynamics.IsDiscreteLyapunovStable (mapGB k c) (eqGB c) :=
      hgb.isDiscreteLyapunovStable
    have hle : k * Real.sqrt c ≤ Real.sqrt 2 := by
      by_contra hgt
      exact not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt hk hc (not_le.mp hgt) hlyap
    exact ((triopoly_equilibrium_stability hk hl0 hl1 hc).2.2.2.1
      (lt_of_le_of_lt hle (sqrt_two_lt_gba_threshold hl1))).1
  · have hgt_gb : Real.sqrt 2 < (3 / 2 : ℝ) * Real.sqrt 1 := by
      rw [Real.sqrt_one, mul_one]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hnot_lyap : ¬ Dynamics.IsDiscreteLyapunovStable (mapGB (3 / 2) 1) (eqGB 1) :=
      not_isDiscreteLyapunovStable_mapGB_eqGB_of_gt (by norm_num) zero_lt_one hgt_gb
    have hnot_las : ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGB (3 / 2) 1) (eqGB 1) :=
      fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
    have hnot_attr : ¬ Dynamics.IsDiscreteAttractingPt (mapGB (3 / 2) 1) (eqGB 1) :=
      (isDiscreteAttractingPt_mapGB_eqGB_iff (by norm_num) zero_lt_one).not.mpr
        (not_lt.mpr (le_of_lt hgt_gb))
    have hlt_gba : (3 / 2 : ℝ) * Real.sqrt 1 <
        9 * (101 * (1 / 2 : ℝ) - 200) / (2 * (252 * (1 / 2 : ℝ) - 505)) := by
      rw [Real.sqrt_one]
      norm_num
    have hstab := triopoly_equilibrium_stability (k := 3 / 2) (l := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    exact ⟨hnot_lyap, hnot_las, hnot_attr,
      (hstab.2.2.2.1 hlt_gba).1, hstab.2.2.1.mpr hlt_gba⟩

end Papers.arxiv_2112_13844
